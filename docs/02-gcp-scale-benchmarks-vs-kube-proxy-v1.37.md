# 02: Empirical Scaling Analysis of `x-proxy` vs Upstream `kube-proxy v1.37.4` on GCP `n4-standard-4`

## Abstract

We evaluate `x-proxy` head-to-head against upstream Kubernetes **`kube-proxy v1.37.4`** (`--proxy-mode=nftables`) on a live Google Cloud Platform `n4-standard-4` VM (`4` vCPU, `16 GiB` RAM, `x86_64`, Debian 13, Linux `6.12.121`), and benchmark `x-proxy`'s flattened 3-tier `nf_tables` policy engine (`bench-policy` IPv4 16B keys and `bench-policy-v6` IPv6 40B keys) from `1,000` to `500,000` rules. At `20,000` Services, `x-proxy` is **182x faster end-to-end** (`432 ms` vs `78.77 s`) and **229x faster on kernel reconcile** (`336.9 ms` vs `77.07 s`) while using **2.65x less RAM** (`139.4 MiB` vs `369.2 MiB`). On 3-tier network policies, flattened $O(1)$-set netlink commits `10,000` policies in **10.49 ms** IPv4 (**2,574x faster** than per-policy $O(P)$ sets at `27 s`) / **11.35 ms** IPv6 and scales linearly to `500,000` policies in **451.40 ms** IPv4 (`47.9 MiB` RSS) / **531.84 ms** IPv6 (`163.5 MiB` RSS) with flat **3-4 $\mu$s** incremental updates.

---

## 1. Experimental Setup

- **Hardware**: GCP `n4-standard-4` (`4` Intel Emerald Rapids vCPUs, `16 GiB` RAM, `40 GB` `hyperdisk-balanced`, zone `us-central1-a`).
- **OS & Kernel**: Debian 13 (`trixie`), Linux `6.12.121+deb13-cloud-amd64`.
- **Subjects**:
  - **`x-proxy`**: `proxy-linux` (`--release`, `--content-type protobuf`, `--min-sync-ms 25`, single-thread `poll(2)` `HealthCheckManager`).
  - **Upstream `kube-proxy v1.37.4`**: official `dl.k8s.io/release/v1.37.4/bin/linux/amd64/kube-proxy`, `--proxy-mode=nftables`, `minSyncPeriod: 25ms`.
- **API Harness**: Local Go `mockapi` serving `/api/v1/services`, `/apis/discovery.k8s.io/v1/endpointslices`, `/api/v1/nodes`, and `/apis/networking.k8s.io/v1/servicecidrs` with both Kubernetes `k8s\0` Protobuf (for `x-proxy`) and `WatchList` GA `sendInitialEvents=true` + `BOOKMARK` (`k8s.io/initial-events-end: "true"`, required by `client-go` v1.37).
- **Metrics**: Wall-clock time to first ready sync (`/livez` or `kubeproxy_sync_proxy_rules_duration_seconds_count >= 1`), internal reconcile duration, process `VmRSS` / `VmHWM` from `/proc/<pid>/status`, thread & FD counts, `nft list table` set/chain counts, and 200-event `EndpointSlice` churn latency.

---

## 2. Head-to-Head Results: `x-proxy` vs `kube-proxy v1.37.4`

| Scenario | Implementation | Init Wall (ms) | Reconcile (ms) | RSS (MiB) | `nft` Sets / Chains | Threads / FDs | Churn (200 slices) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| **1K Svcs x 3 PodIPs** | `x-proxy` (pb)* | 546.3 (warm: 53.5) | 531.3 (warm: 20.8) | **10.8** | 26 / **16** | 6 / 10 | **30.9 ms** SLI |
| | `kube-proxy v1.37.4` | 670.1 | 228.8 | 64.0 | 8 / 1,015 | 7 / 14 | 59.2 ms sync |
| **5K Svcs x 3 PodIPs** | `x-proxy` (pb) | **123.8** | **87.9** | **36.7** | 26 / **16** | 6 / 10 | **32.4 ms** SLI |
| | `kube-proxy v1.37.4` | 5,633.3 | 4,918.3 | 129.7 | 8 / 5,015 | 7 / 14 | 112.8 ms sync |
| **10K Svcs x 3 PodIPs** | `x-proxy` (pb) | **226.3** | **173.8** | **69.4** | 26 / **16** | 6 / 10 | N/A |
| | `kube-proxy v1.37.4` | 20,712.3 | 19,738.9 | 208.4 | 8 / 10,015 | 7 / 14 | N/A |
| **20K Svcs x 3 PodIPs** | `x-proxy` (pb) | **432.0** | **336.9** | **139.4** | 26 / **16** | 6 / 10 | N/A |
| | `kube-proxy v1.37.4` | 78,770.3 | 77,065.4 | 369.2 | 8 / 20,015 | 7 / 14 | N/A |
| **Mega-Service (1 x 10K PodIPs)** | `x-proxy` (pb) | **61.9** | **37.3** | **11.2** | 26 / **16** | 6 / 10 | **57.8 ms** SLI |
| | `kube-proxy v1.37.4` | 617.3 | 192.3 | 70.0 | 8 / 16 | 7 / 14 | 127.8 ms sync |
| **300 `Local` LB `healthCheckNodePort`** | `x-proxy` (pb) | **102.8** | **75.5** | **6.5** | 26 / **17** | **6** / 310 | N/A |
| | `kube-proxy v1.37.4` | 566.4 | 136.0 | 53.5 | 8 / 915 | 7 / 14 | N/A |

*\*Note: Case 1 (`1K Services`) on `xproxy-n4-137b` absorbed cold `nf_tables` kernel module autoload (~500 ms) immediately after VM boot; warm 1K runs on `xproxy-n4-137` measured `53.5 ms` wall / `20.8–30.6 ms` reconcile.*

### Scaling Analysis

1. **Quadratic vs Linear Scaling**: Between Kubernetes `v1.33.0` and `v1.37.4`, upstream reduced per-Service `nf_tables` chains from $4S$ to $1S$ (`20,015` chains at 20K Services). Despite this 4x chain reduction, `kube-proxy v1.37.4` reconcile latency still grows quadratically ($O(S^2)$):
   - $5\text{K} \to 10\text{K}$ ($2\times$ Services): `4.92 s` $\to$ `19.74 s` ($4.01\times$)
   - $10\text{K} \to 20\text{K}$ ($2\times$ Services): `19.74 s` $\to$ `77.07 s` ($3.90\times$)
   `x-proxy` stays strictly linear ($O(S)$): `87.9 ms` $\to$ `173.8 ms` ($1.98\times$) $\to$ `336.9 ms` ($1.94\times$).
2. **`healthCheckNodePort` Thread Footprint**: Replacing `x-proxy`'s earlier thread-per-port `HealthCheckManager` (`305` threads for 300 `Local` LB Services) with a single-thread `poll(2)` event loop reduced total daemon threads to **6** (fewer than `kube-proxy v1.37.4`'s 7) at **6.5 MiB RSS** (8.2x lower than `kube-proxy`'s `53.5 MiB`).

---

## 3. Flattened 3-Tier Policy Scaling (`bench-policy` IPv4 & `bench-policy-v6` IPv6)

Measured on GCP `n4-standard-4` (`xproxy-n4-bench2`, Debian 13, Linux `6.12.121`, `nftables v1.1.3`) with kmod warm-up prior to timing, including the full 16-byte IPv4 (`KEY_IP_IP_PROTO_PORT`) / 40-byte IPv6 (`KEY_V6_IP_IP_PROTO_PORT`) verdict-map keys and all 12 static `forward`/`policy_egress`/`policy_ingress` rules:

### IPv4 (`table ip x-policy`, 16B keys)

| Policy Rules ($P$) | Total (ms) | Compile (ms) | Netlink Commit (ms) | Incremental Single-Rule ($\mu$s) | `nft` Sets / Chains | Peak RSS (MiB) |
| --- | --- | --- | --- | --- | --- | --- |
| **1,000** | 1.14 | 0.18 | 0.95 | 3 | 8 / 3 | 3.8 |
| **10,000** | **10.49** | 1.40 | 9.09 | 3 | 8 / 3 | 5.0 |
| **50,000** | 45.46 | 8.33 | 37.13 | 3 | 8 / 3 | 10.7 |
| **100,000** | 88.93 | 17.15 | 71.78 | 3 | 8 / 3 | 17.2 |
| **500,000** | **451.40** | 93.93 | 357.48 | 3 | 8 / 3 | 47.9 |

### IPv6 (`table ip6 x-policy`, 40B keys)

| Policy Rules ($P$) | Total (ms) | Compile (ms) | Netlink Commit (ms) | Incremental Single-Rule ($\mu$s) | `nft` Sets / Chains | Peak RSS (MiB) |
| --- | --- | --- | --- | --- | --- | --- |
| **1,000** | 1.37 | 0.27 | 1.10 | 3 | 8 / 3 | 4.0 |
| **10,000** | **11.35** | 2.73 | 8.62 | 4 | 8 / 3 | 7.0 |
| **50,000** | 53.22 | 14.87 | 38.35 | 3 | 8 / 3 | 19.9 |
| **100,000** | 106.80 | 30.48 | 76.32 | 3 | 8 / 3 | 35.6 |
| **500,000** | **531.84** | 162.42 | 369.42 | 3 | 8 / 3 | 163.5 |

At `10,000` policies, flattened $O(1)$-set netlink eliminates the **27 s** per-policy $O(P)$-set wall (**2,574x faster** on IPv4, **2,379x faster** on IPv6), sustaining **3-4 $\mu$s** incremental single-rule updates all the way to `500,000` rules.

---

## 4. Live Dataplane Throughput, Tail Latency & 1-Endpoint Churn

Measured on `xproxy-n4-bench2` using a routed `veth` network namespace (`10.244.0.2:8080` echo backend behind ClusterIP `10.96.0.10:80`). Every request opens a fresh TCP connection (forcing a full `nftables` DNAT lookup on every `SYN`), 2,000 requests at concurrency 1 and 8,000 requests at concurrency 8. Steady-state churn measures single `EndpointSlice` `MODIFIED` event watch-to-commit latency (`10` mutations):

| Services ($N$, $K=4$) | Implementation | `conc=1` req/s (p50 / p99 $\mu$s) | `conc=8` req/s (p50 / p99 $\mu$s) | 1-EP Churn p50 / p99 (ms, $n=10$) |
| --- | --- | --- | --- | --- |
| **0 (direct veth)** | Baseline (no DNAT) | 12,476 (77 / 126) | 39,210 (171 / 679) | N/A |
| **1,000** | `x-proxy` | 9,748 (100 / 156) | **32,054** (216 / 715) | **29.2** / 4,881* (`21 us` netlink) |
| | `kube-proxy v1.37.4` | 10,168 (96 / 146) | 25,824 (167 / 846, `ok=7998/8000`) | 61.6 / 30,002* |
| **5,000** | `x-proxy` | **9,624** (102 / **150**) | **33,232** (202 / **707**) | **30.4** / 4,881* (`30 us` netlink) |
| | `kube-proxy v1.37.4` | 3,224 (107 / 10,584) | 4,950 (114 / 13,690) | 106.0 / **114.0** |
| **20,000** | `x-proxy` | **9,716** (101 / **143**) | **32,651** (206 / **825**) | **3.5** / 4,891* (`bench-scale`: `33 us` at 10K, `51 us` at 25K) |

*\*Note: With $n=10$ watch mutations against the minimal `mockapi`, the single highest sample (`p99`) hit the harness poll deadline on 1 of 10 trials (`4.88 s` on `x-proxy` from watch-loop reconnect/relist, `30.0 s` on `kube-proxy` at `1K`). On `x-proxy` at `20K`, the lower `3.5 ms` median reflects zero debounce (`--min-sync-ms 0`) firing immediately after watch delivery without an intervening timer tick.*

`x-proxy`'s flattened $O(1)$ verdict-map dataplane stays completely flat from `1,000` to `20,000` Services (`~9,700` req/s at `conc=1`, `~32,600` req/s at `conc=8`, p99 `143-156 us`). At `5,000` Services, `kube-proxy v1.37.4` keeps flat `p50` (`107-114 us`, since upstream `nftables` mode also dispatches ClusterIPs via a `vmap`), but suffers severe `10.6-13.7 ms` `p99` tail stalls under burst connection load, dragging throughput down to `3,224` req/s (`conc=1`) and `4,950` req/s (`conc=8`) (**3.0x-6.7x slower** throughput, **70x worse** `conc=1` p99).

---

### 4b. Multi-Node Physical NIC (`gve` gVNIC, 4 RSS/XPS Queues) Cross-VM Benchmark

Measured across two separate `n4-standard-4` VMs (`xproxy-nic-client` `10.202.0.2` -> `xproxy-nic-server` `10.202.0.3`, Debian 13, Linux `6.12.121`, `gve` driver, `4` RX/TX queues, `nf_conntrack_max=1048576`): packets traverse the real GCP VPC gVNIC -> server `nf_tables` `nat_prerouting` NodePort DNAT -> `FORWARD` -> `veth-h0` -> `pod0` (`10.244.0.10`, 4-thread `SO_REUSEPORT` C TCP/UDP sink + `iperf3 -s`):

| Mode / Scale | `nft` Chains | TCP Fresh-SYN `conc=1` | TCP Fresh-SYN `conc=16` | TCP Fresh-SYN `conc=64` | UDP `64 B` RX Peak PPS (`4` thr) | TCP Bulk (`iperf3 -P 4`) |
| --- | --- | --- | --- | --- | --- | --- |
| **Direct gVNIC baseline** (`0` Svcs, no NAT) | `0` | `5,912` req/s (`p99 299 us`) | `75,811` req/s (`p99 387 us`) | `101,157` req/s (`p99 1,308 us`) | `2.17M` PPS | `8.50 Gbps` |
| **`kube-proxy v1.37.4 (nftables)` — 1,000 Svcs** | `1,018` | `3,309` req/s (`p99 397 us`) | `3,058` req/s (`p99 15,468 us`) | `2,686` req/s (`p99 1,034,728 us`) | `1.01M` PPS | `8.42 Gbps` |
| **`x-proxy` — 1,000 Svcs** | **`16`** | **`4,027`** req/s (`p99 392 us`) | **`19,339`** req/s (`p99 11,653 us`) | **`79,507`** req/s (**`p99 2,395 us`**) | `962K` PPS | **`8.45 Gbps`** |
| **`kube-proxy v1.37.4 (nftables)` — 5,000 Svcs** | `5,018` | `3,245` req/s (`p99 391 us`) | `3,057` req/s (`p99 15,186 us`) | `2,736` req/s (`p99 1,035,977 us`) | `937K` PPS | `8.42 Gbps` |
| **`x-proxy` — 5,000 Svcs** | **`16`** | **`5,304`** req/s (**`p99 344 us`**) | **`63,268`** req/s (**`p99 505 us`**) | **`79,212`** req/s (**`p99 2,426 us`**) | `912K` PPS | **`8.53 Gbps`** |

Key findings over physical gVNIC (`0` errors across all runs):
- **Fresh-connection rate & tail latency (`5,000` Services)**: `x-proxy` sustains **`79,212 req/s` (`p99 2.43 ms`)** at `conc=64` vs `kube-proxy`'s `2,736 req/s` (`p99 1,036 ms`, 1s SYN retransmit stall) — **29.0x higher RPS** and **427x lower p99** (`20.7x` higher RPS and `30.1x` lower p99 at `conc=16`).
- **Established-flow bulk throughput & UDP PPS**: both saturate the physical NIC line rate (`8.42–8.53 Gbps` vs `8.50 Gbps` direct baseline) and the Linux `nf_conntrack` + `veth` forwarding ceiling (`~0.91–1.01M` 64B UDP RX PPS vs `2.17M` direct host RX), because packets `2..N` of an established flow hit `nf_conntrack` directly without re-entering `nat_prerouting`.

---

## 5. 2-VM Real `kube-apiserver v1.37.4` + `etcd 3.5.17` Benchmark

To eliminate any `mockapi` synthetic bias, we ran a 2-VM GCP `n4-standard-4` setup in `us-central1-a`: `xproxy-cp` (`10.0.16.56`) running real `etcd v3.5.17` + real `kube-apiserver v1.37.4` over TLS, and `xproxy-worker` (`10.0.16.57`) running `x-proxy` (`--content-type protobuf --min-sync-ms 25`) vs `kube-proxy v1.37.4` (`--proxy-mode=nftables`, default Protobuf + WatchList GA). Steady-state churn issued `20` real strategic-merge `PATCH`es to `EndpointSlice/svc-0-es` via `kube-apiserver` (`100 ms` / `200 ms` pacing) and measured end-to-end `PATCH`-to-kernel-sync latency:

| Services ($N$, $K=3$) | Implementation | Init Wall (ms) | Reconcile (ms) | Peak RSS (MiB) | `nft` Sets / Chains | 20-PATCH Churn p50 / p99 (ms) |
| --- | --- | --- | --- | --- | --- | --- |
| **1,000** | `x-proxy` (pb) | **75.4** | **32.8** | **13.4** | 26 / **16** | **32.6 / 34.3** |
| | `kube-proxy v1.37.4` | 660.5 | 182.6 | 63.9 | 8 / 1,016 | 832.0 / 844.7 |
| **5,000** | `x-proxy` (pb) | **193.4** | **103.0** | **39.8** | 26 / **16** | **33.5 / 36.7** |
| | `kube-proxy v1.37.4` | 5,467.4 | 4,772.5 | 118.1 | 15 / 5,031 | 909.9 / 922.5 |
| **10,000** | `x-proxy` (pb) | **343.5** | **188.5** | **74.7** | 26 / **16** | N/A |
| | `kube-proxy v1.37.4` | 22,936.1 | 21,828.6 | 200.7 | 15 / 10,031 | N/A |

Against a real `kube-apiserver` + `etcd` control plane over VPC TLS, the scaling gap matches the `mockapi` curve: at `10,000` Services `x-proxy` is **66.8x faster end-to-end** (`343.5 ms` vs `22.94 s`) and **115.8x faster on kernel reconcile** (`188.5 ms` vs `21.83 s`) with **2.7x less RAM**. On real `EndpointSlice` `PATCH` churn, `x-proxy` converges in **32.6-33.5 ms p50 / 34.3-36.7 ms p99** (dominated by its `25 ms` `--min-sync-ms` debounce) vs `kube-proxy v1.37.4`'s **832-910 ms p50 / 845-923 ms p99** (**25.5x-27.2x faster**, with `kube-proxy` reflecting its default `1s` `minSyncPeriod` plus full-table sync overhead).

---

## 6. 4-CNI Compatibility Matrix & Live Zero-Downtime Cutover

Evaluated on identical GCP `n4-standard-4` VMs (`4` vCPU, `16 GiB` RAM, Debian 13, Linux `6.12.121`, `us-central1-a`), each running an isolated 2-node Kubernetes `v1.37` cluster (`x-proxy` via `deploy/daemonset.yaml`, in-cluster `ServiceAccount` auth, `--content-type protobuf`, direct `--api-server`):

| CNI | `x-proxy` Mode | Cross-Node ClusterIP | Hairpin NAT | NodePort (`Cluster`) | NodePort (`ETP: Local`) | Sync Errors |
| --- | --- | --- | --- | --- | --- | --- |
| **`kindnet`** | Services + `--enable-policy` | PASS (`from-cp`, `from-w1`) | PASS (`from-w1`) | PASS (`from-cp`) | PASS (`from-w1` only) | `0` |
| **`Calico v3.29.3`** (VXLAN + Felix) | Services-only | PASS (`from-cp`, `from-w1`) | PASS (`from-w1`) | PASS (`from-cp`) | PASS (`from-w1` only) | `0` |
| **`Cilium v1.17.2`** * | Services-only | PASS (`from-cp`, `from-w1`) | PASS (`from-w1`) | PASS (`from-w1`) | PASS (`from-w1` only) | `0` |
| **`Flannel`** (2-VM `kubeadm v1.37.4`) | Services + `--enable-policy` | PASS (`from-cp`, `from-w1`) | PASS (`from-w1`) | PASS (`from-w1`) | N/A | `0` |

*\*Note: `cilium-cli` auto-detected absent `kube-proxy` during `cilium install` and printed that it would replace `kube-proxy` despite `--set kubeProxyReplacement=false`; explicit Helm install is needed to isolate `x-proxy` as sole Service dataplane under Cilium.*

### Live Zero-Downtime `kube-proxy (nftables)` -> `x-proxy` Cutover

On a 2-node Kubernetes `v1.37.0` cluster (`xproxy-cutover`, `kubeProxyMode: nftables`), `cutover-worker` started with `kube-proxy` (`table ip/ip6 kube-proxy` active) and was relabeled to `proxy=x-proxy` (running `x-proxy` with deferred `--cleanup-kube-proxy`) while a continuous prober sent TCP requests every `20 ms` for `18 s` to cross-node ClusterIP `echo-both`:

- **Result**: **`872 / 872` requests succeeded (`0` errors, hitting both `from-cp` and `from-w1`)**.
- **Post-cutover kernel state**: `table ip x-proxy` active, both `table ip kube-proxy` and `table ip6 kube-proxy` removed automatically after `init_full`, `xproxy_sync_proxy_rules_errors_total == 0`.

### Upstream Kubernetes `v1.37.4` `[sig-network]` E2E & Live Cross-Node SCTP on Multi-Node GCP kOps

Evaluated on a 3-node GCP kOps `v1.37.4` cluster (`xproxy-e2e.k8s.local`, `1` control-plane + `2` workers, `n2-standard-4`, Ubuntu 24.04.5 LTS, Linux `7.0.0-1017-gcp`, `containerd 2.3.6`, Flannel VXLAN, `spec.kubeProxy.enabled: false`, `x-proxy` running with `--content-type protobuf --enable-policy --cluster-cidr 100.96.0.0/11` as sole Services + NetworkPolicy controller; `nft list tables` verified only `table ip x-proxy`, `table ip x-policy`, and `table ip6 x-policy`):

| Suite | Scope | Result | Duration |
| --- | --- | --- | --- |
| **Live cross-node SCTP ClusterIP DNAT** | `Proto::Sctp` (`IPPROTO_SCTP=132`), `worker-1 -> worker-2` over Flannel VXLAN | **PASS** (`sctp:hello`) | < 1 s |
| **`[sig-network] Netpol` (sole enforcer)** | Full non-`[Slow]`/`[Disruptive]`/`[Serial]`/`[Flaky]` (`namedPort`, `endPort`, `ipBlock`/`except`, egress, UDP, SCTP, NamespaceSelector, PodSelector, default-deny, cross-ns) | **51 Passed / 0 Failed** | 103.9 s |
| **`[sig-network] Services`** | Non-cloud, non-`[Slow]`/`[Disruptive]`/`[Serial]`/`[Flaky]` (ClusterIP, NodePort, session affinity, ExternalIP, `internalTrafficPolicy`, `preserve source pod IP`, headless) | **45 Passed / 1 Timed Out** (`should create endpoints for unready pods` hit 10m suite timeout; **46/46 Passed** on single-VM `kind v1.37.0`) | 600.5 s + 4.5 s |

*Operational note*: `deploy/daemonset.yaml` now defaults to `--detect-local-mode NodeCIDR`, deriving local pod CIDRs from `Node.spec.podCIDR`/`podCIDRs` automatically across kOps (`100.96.0.0/11`, `10.4.0.0/14`), `kind` (`10.244.0.0/16`), and dual-stack clusters.

### Head-to-Head on Multi-Node GCP kOps `v1.37.4`: `x-proxy` vs `kube-proxy (nftables)` (`kindnet` & `Cilium`)

Evaluated on two 3-node GCP kOps `v1.37.4` clusters (`1` control-plane + `2` workers `n2-standard-4`, Ubuntu 24.04.5 LTS, Linux `7.0.0-1017-gcp`, `containerd 2.3.6`). On the Cilium cluster, `spec.networking.cilium.enableNodePort: false` was set and `cilium status` confirmed `KubeProxyReplacement: False`. On each cluster, upstream `kube-proxy v1.37.4 (nftables)` was benchmarked first (`[sig-network] Services [Conformance]` + `500` Services x `3` PodIPs), then evicted and replaced in-place by `x-proxy` (`--detect-local-mode NodeCIDR --content-type protobuf --cleanup-kube-proxy`):

| kOps `v1.37.4` CNI | Proxy | Services `[Conformance]` | Worker RSS (500 Svcs) | `nft` Chains (`table ip`) | Full Sync / Notes |
| --- | --- | --- | --- | --- | --- |
| **`kindnet`** | `kube-proxy (nftables)` | **15 / 15** (`77.8 s`) | `52.9 MiB` (`54,132 KiB`) | `519` | `1,110.9 ms` cumulative (`49` syncs) |
| **`kindnet`** | **`x-proxy`** | **15 / 15** (`29.2 s`) | **`9.8 MiB`** (`10,080 KiB`, **5.4x less**) | **`18`** (**28.8x fewer**) | **`20.08 ms`** (`1` `init_full`, `0` errors, `table ip kube-proxy` removed) |
| **`Cilium`** (`KubeProxyReplacement: False`) | `kube-proxy (nftables)` | **15 / 15** (`68.1 s`) | `52.4 MiB` (`53,692 KiB`) | `519` | `1,166.4 ms` cumulative (`58` syncs) |
| **`Cilium`** (`KubeProxyReplacement: False`) | **`x-proxy`** | **15 / 15** (`66.2 s`) | **`10.6 MiB`** (`10,808 KiB`, **5.0x less**) | **`18`** (**28.8x fewer**) | **`35.41 ms`** (`1` `init_full`, `0` errors, `table ip kube-proxy` removed) |

### Head-to-Head Dual-Stack (`IPv4 + IPv6`) on GCE `IPV4_IPV6`: `[Feature:IPv6DualStack]` (`kindnet` & `Cilium`)

Because `kops 1.37.0` rejects IPv6/dual-stack on GCE (`new_cluster.go:1513: IPv6 support is available only on AWS` and single-CIDR `podCIDR`/`serviceClusterIPRange` validation), dual-stack head-to-head testing ran on two `n4-standard-4` VMs (`Debian 13`, Linux `6.12.121`, `kubeadm v1.37.4`, `podSubnet: 10.244.0.0/16,fd00:10:244::/56`, `serviceSubnet: 10.96.0.0/16,fd00:10:96::/112`) on a GCE `IPV4_IPV6` subnet with L2 VXLAN interconnect:

| Dual-Stack CNI (`v1.37.4`) | Proxy | `[Feature:IPv6DualStack]` (22 specs) | `x-proxy` Kernel Tables & Sync Errors |
| --- | --- | --- | --- |
| **`kindnet`** | `kube-proxy (nftables)` | **19 Passed / 3 Failed** (`510.2 s`) | baseline |
| **`kindnet`** | **`x-proxy`** | **19 Passed / 3 Failed** (`510.2 s`, identical 3 specs) | `table ip x-proxy` + `table ip6 x-proxy`, `0` errors (`init=1, inc=72`) |
| **`Cilium v1.17.2`** (Helm `kubeProxyReplacement=false`, verified via `cilium-dbg status`) | `kube-proxy (nftables)` | **17 Passed / 5 Failed** (`361.4 s`) | baseline |
| **`Cilium v1.17.2`** (Helm `kubeProxyReplacement=false`, verified via `cilium-dbg status`) | **`x-proxy`** | **17 Passed / 5 Failed** (`365.6 s`, identical 5 specs) | `table ip x-proxy` + `table ip6 x-proxy`, `0` errors (`init=1, inc=70`) |

*Identical failure parity*: under Cilium `KubeProxyReplacement: False` (`Routing: Tunnel [vxlan], Host: Legacy`), both `kube-proxy (nftables)` and `x-proxy` failed the exact same 5 `Services Secondary IP Family` specs (cross-node IPv6 ClusterIP succeeded, while same-node IPv6 hairpin under Cilium legacy host routing missed the local pod); under `kindnet`, both failed the exact same 3 specs.

---

## 7. Threats to Validity

- **Single-VM Routed `veth` & Multi-Node Physical gVNIC**: Section 4 isolates `nf_tables` lookup/conntrack overhead over a single-VM routed `veth` pair, while Section 4b validates cross-VM physical `gve` gVNIC (`4` RSS/XPS queues) fresh-SYN RPS, `64 B` UDP RX PPS, and bulk TCP line rate (`8.53 Gbps`).
- **VM Cleanup**: All ephemeral GCP VMs, VPCs, and kOps clusters (`xproxy-n4-137`, `xproxy-n4-137b`, `xproxy-n4-pol`, `xproxy-n4-pol2`, `xproxy-n4-bench2`, `xproxy-cp`, `xproxy-worker`, `xproxy-w1`, `xproxy-cni-kindnet`, `xproxy-cni-calico`, `xproxy-cni-cilium`, `xproxy-cutover`, `xproxy-e2e`, `xproxy-e2e-full`, `xproxy-builder`, `xproxy-e2e.k8s.local`, `xproxy-kops-kindnet.k8s.local`, `xproxy-kops-cilium.k8s.local`, `xproxy-ds-cp`, `xproxy-ds-w1`, `xproxy-ds-vpc`) were deleted immediately after data collection.
