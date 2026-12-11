# 03: Direct Binary `NETLINK_NETFILTER`, Single-Thread `poll(2)` Probes, and Kubernetes Control-Plane Engineering

## Abstract

Achieving sub-second reconciliation at tens of thousands of Services and hundreds of thousands of network policy rules requires eliminating userspace process forks, thread-per-socket overhead, and text-format serialization. This paper documents the concrete Linux kernel and Kubernetes control-plane systems engineering decisions implemented in `crates/proxy-linux`, including register-aligned `nf_tables` concatenations, `TCP RST`-safe non-blocking `poll(2)` health probes, streaming List+Watch policy reflectors, kubeconfig `exec` credential refresh, and zero-overhead HTTPS OTLP tracing.

---

## 1. Direct Binary `NETLINK_NETFILTER` Dataplane (`crates/proxy-linux/src/netlink.rs`)

### 1.1 Register-Aligned `nf_tables` Concatenation Keys

Linux `nf_tables` evaluates concatenated lookup keys directly out of 32-bit VM registers (`NFT_REG_1`, `NFT_REG32_01..09`). Each field is 4-byte register-aligned:

- **IPv4 4-tuple (`KEY_IP_IP_PROTO_PORT`, 16 bytes)**:
  - `ip daddr` (net off `16`, len `4`) -> `NFT_REG_1` (`bytes 0..4`)
  - `ip saddr` (net off `12`, len `4`) -> `NFT_REG32_01` (`bytes 4..8`)
  - `meta l4proto` (len `1`, padded to `4`) -> `NFT_REG32_02` (`bytes 8..12`)
  - `th dport` (transport off `2`, len `2`, padded to `4`) -> `NFT_REG32_03` (`bytes 12..16`)
- **IPv6 4-tuple (`KEY_V6_IP_IP_PROTO_PORT`, 40 bytes)**:
  - `ip6 daddr` (net off `24`, len `16`) -> `NFT_REG_1` (`bytes 0..16`)
  - `ip6 saddr` (net off `8`, len `16`) -> `NFT_REG_2` (`bytes 16..32`)
  - `meta l4proto` (len `1`, padded to `4`) -> `NFT_REG_3` (`bytes 32..36`)
  - `th dport` (transport off `2`, len `2`, padded to `4`) -> `NFT_REG32_09` (`bytes 36..40`)

### 1.2 Subchain Verdict Composition (`NFT_RETURN` vs `NFT_CONTINUE` vs `NF_DROP`)

In `table ip x-policy` and `table ip6 x-policy`, the base `forward` chain executes:
1. `ct state established | related -> NF_ACCEPT`
2. `ct state invalid -> NF_DROP`
3. `NFT_JUMP policy_egress`
4. `NFT_JUMP policy_ingress`

Inside `policy_egress` and `policy_ingress`:
- `PolicyAction::Accept` maps to **`NFT_RETURN`** (`-5`), returning to `forward` so `policy_ingress` still runs after `policy_egress` accepts. (Using `NF_ACCEPT` inside `policy_egress` would exit `forward` early and bypass `policy_ingress`.)
- `PolicyAction::Pass` maps to **`NFT_CONTINUE`** (`-1`), continuing to the next rule/tier in the same subchain.
- `PolicyAction::Deny` maps to **`NF_DROP`** (`0`), dropping the packet immediately.

### 1.3 Batch Chunking & Incremental Semantics

`NlBatch::maybe_flush` streams `NFNL_MSG_BATCH` chunks within `SO_SNDBUFFORCE` so tables with 500K+ elements never hit `ENOBUFS`. On incremental updates (`apply_policy_ops_v4`, `apply_policy_ops_v6`), `DelRule` is always emitted before `AddRule` for in-place action flips (`Accept <-> Deny`) because `NFT_MSG_NEWSETELEM` (`NLM_F_CREATE`) is a no-op on existing keys.

---

## 2. Single-Thread `poll(2)` `HealthCheckManager` (`crates/proxy-linux/src/k8s.rs`)

### 2.1 Eliminating the Thread-Per-Port Bottleneck

The original `HealthCheckManager` spawned 1 OS thread per `Local`-policy `LoadBalancer` `healthCheckNodePort` Service (`305` threads at 300 Services). We replaced it with a single non-blocking `poll(2)` + wake `pipe(2)` event loop (`xproxy-hc-poll`, ABI-matched `PollFd` / `Nfds` for Linux `u64` and macOS `u32`), capping concurrent client connections (`HC_MAX_CONNS = 1024`, 2s idle deadline). Total daemon threads stay fixed at **6** regardless of `healthCheckNodePort` count.

### 2.2 Preventing Linux `tcp_close` `TCP RST` & Half-Close Drops

Two subtle Linux TCP edge cases were identified and fixed:
1. **Unread receive queue `TCP RST`**: On Linux, calling `close(fd)` with unread bytes remaining in `sk_receive_queue` (e.g., an LB health probe >512 bytes with `X-Forwarded-*` headers or split across two TCP segments) sends a `TCP RST` (`ECONNRESET`). `HcClient` now drains `stream.read` until `WouldBlock` and tracks a zero-allocation 4-byte sliding window (`tail: [u8; 4]`) until `\r\n\r\n` (or EOF / 16 KiB cap) before writing the HTTP response.
2. **Half-closed probes (`POLLIN | POLLHUP`)**: Clients that send `GET /healthz` and immediately `shutdown(SHUT_WR)` trigger `POLLIN | POLLHUP` together. The loop only aborts immediately on `POLLERR | POLLNVAL` or deadline expiry, draining `POLLIN` before closing.

---

## 3. Kubernetes Control-Plane & Observability Engineering

### 3.1 Streaming List+Watch Policy Reflectors (`--enable-policy`)

`spawn_policy_reconciler` runs 4 streaming `?watch=true&allowWatchBookmarks=true&resourceVersion=...` reflector threads (`/api/v1/namespaces`, `/api/v1/pods`, `/apis/networking.k8s.io/v1/networkpolicies`, and `/apis/policy.networking.k8s.io/v1beta1/clusternetworkpolicies`) into a persistent `PolicyStore`:
- **Deferred initial sync**: preserves any existing `table ip x-policy` across daemon restarts until all 4 reflectors deliver their initial `Reset` (`xproxy-pol-cnp` emits an empty `Reset` on HTTP `404` with 30s backoff when the `ClusterNetworkPolicy` CRD is absent).
- **Selector & range compilation**: supports `podSelector`, `namespaceSelector`, `matchExpressions` (`In`/`NotIn`/`Exists`/`DoesNotExist`), `ipBlock` (`cidr` minus `except`), CNP `networks` CIDRs, container named ports, `endPort`/`portRange`, and wildcard `ports` across dual-stack IPv4/IPv6 using 6 exact hash maps + 6 pairwise-disjoint `pipapo` concatenated interval verdict maps (`NFT_SET_INTERVAL | NFT_SET_MAP | NFT_SET_CONCAT`). Unrecognized future fields on `ClusterNetworkPolicy` `Deny` rules fail closed instead of leaving traffic unblocked.
- **Drift recovery**: falls back to full `apply_policy_table_v4` / `apply_policy_table_v6` if an incremental commit fails (e.g., external table flush `ENOENT`).

### 3.2 Kubeconfig `exec` Auth Plugins (GKE / EKS / AKS)

`parse_kubeconfig` parses `users[].user.exec` (`command`, `args`, `env` `name`/`value` pairs with indent-aware dedent tracking) and stores `exec_auth` on `K8sClientConfig`. `read_bearer_token` re-invokes `exec_kubeconfig_credential` on every API/watch connection so short-lived cloud IAM tokens refresh automatically across watch reconnects.

### 3.3 HTTPS OTLP Export (`crates/proxy-linux/src/obs.rs`)

`OtlpExporter::start` supports both `http://` and `https://` collectors reusing `rustls`:
- Builds `Arc<rustls::ClientConfig>` once at startup (checking `SSL_CERT_FILE`, `/etc/ssl/certs/ca-certificates.crt`, `/etc/pki/tls/certs/ca-bundle.crt`) rather than per span.
- Parses bracketed IPv6 (`https://[::1]:4318`) and IPv4/IPv6 literals into `ServerName::IpAddress`.
- Sends TLS 1.3 `close_notify` + `flush()` after each POST so strict collectors do not abort on `UnexpectedEof`.
