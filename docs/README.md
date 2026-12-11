# `x-proxy` Technical Journal Series

This directory documents the formal methods, kernel dataplane design, systems engineering, and empirical GCP benchmarks developed for **`x-proxy`** (a formally verified, zero-fork, direct-netlink `nf_tables` replacement for Kubernetes `kube-proxy` with a unified 3-tier `NetworkPolicy` + `v1beta1.ClusterNetworkPolicy` engine).

## Papers

1. **[01: Formally Verified $O(1)$-Set Kubernetes Service & 3-Tier Network Policy Compilation for Linux `nf_tables`](./01-formal-verification-and-flattened-dataplane.md)**
   - Flattened $O(1)$-set `nf_tables` dataplane architecture (`@single_ep`, `@ep_ring`, `@service_dispatch`, `@admin_*`, `@np_*`, `@baseline_*`, `@isolated_*`).
   - Four-layer formal verification stack: Lean 4 (`policy_compiler_correct`, `admin_tier_cannot_be_overridden`, `isolated_pod_default_deny`, `policy_diff_equiv`), Aeneas Rust-to-Lean extraction, TLA+ model checking & chaos trace validation, and 6,000-case Lean 4 Differential Randomized Testing (DRT).
2. **[02: Empirical Scaling Analysis of `x-proxy` vs Upstream `kube-proxy v1.37.4` on GCP `n4-standard-4`](./02-gcp-scale-benchmarks-vs-kube-proxy-v1.37.md)**
   - Live head-to-head benchmarks on GCP `n4-standard-4` (`Debian 13`, Linux `6.12.121`) comparing `x-proxy` (Protobuf List/Watch + single-thread `poll(2)` health checks) against upstream `kube-proxy v1.37.4` (`--proxy-mode=nftables`, `WatchList` GA).
   - Flattened 3-tier policy kernel scaling (`bench-policy`) from `1,000` to `500,000` rules.
3. **[03: Direct Binary `NETLINK_NETFILTER`, Single-Thread `poll(2)` Probes, and Kubernetes Control-Plane Engineering](./03-linux-netlink-and-production-systems-engineering.md)**
   - Register-aligned `nf_tables` concatenations (16-byte IPv4 / 40-byte IPv6), `DelRule`-before-`AddRule` semantics, `NFT_RETURN` vs `NFT_CONTINUE` (`-1`), and transactional rollback.
   - Single-thread `poll(2)` `HealthCheckManager` (305 threads -> 6 threads) and Linux `tcp_close` `TCP RST` mitigation.
   - Dual-stack streaming List+Watch policy reflectors, kubeconfig `exec` auth plugins (GKE/EKS/AKS), and HTTPS OTLP (`rustls`).

## Reproducibility

```bash
# Full formal + Rust + 6,000-case DRT verification suite (macOS / Linux)
make check-all

# Privileged Linux kernel netlink test suite (36/36 tests)
docker run --rm --platform linux/arm64 --cap-add=NET_ADMIN \
  -v "$PWD:/work" -w /work rust:1-slim-trixie \
  sh -c 'RUSTFLAGS="-D warnings" cargo test --workspace --target-dir /tmp/t-pol'

# Direct-netlink 3-tier policy kernel benchmark (Linux with CAP_NET_ADMIN)
sudo ./target/release/proxy-linux bench-policy 10000
```
