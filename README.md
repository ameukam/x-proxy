# `x-proxy`

A formally verified, zero-fork, direct-netlink Linux `nf_tables` replacement for Kubernetes `kube-proxy`, with a unified dual-stack 3-tier `NetworkPolicy` + `v1beta1.ClusterNetworkPolicy` (`kubernetes-sigs/network-policy-api`) engine.

## Why `x-proxy`

Upstream `kube-proxy` (`nftables` mode) creates $O(S)$ per-Service chains and forks the `nft` CLI, hitting quadratic $O(S^2)$ reconciliation latency above ~10K Services. `x-proxy` flattens all Services into **26 fixed sets/maps and 16 chains** (`table ip x-proxy` / `table ip6 x-proxy`) and all 3-tier network policies into **8 fixed sets/maps and 3 chains** (`table ip x-policy` / `table ip6 x-policy`), committing directly over binary `NETLINK_NETFILTER` + `NFNETLINK_SUBSYS_CTNETLINK`.

### GCP `n4-standard-4` Benchmarks (`x-proxy` vs `kube-proxy v1.37.4`)

Measured on GCP `n4-standard-4` (`4` vCPU, `16 GiB` RAM, `x86_64`, Debian 13, Linux `6.12.121`; see [docs/02-gcp-scale-benchmarks-vs-kube-proxy-v1.37.md](docs/02-gcp-scale-benchmarks-vs-kube-proxy-v1.37.md) for full methodology and provenance):

| Scenario | `x-proxy` (Protobuf) | `kube-proxy v1.37.4` (`nftables`) | Speedup / Delta |
| --- | --- | --- | --- |
| **5K Services x 3 PodIPs** | **123.8 ms** wall / 36.7 MiB RSS | 5,633.3 ms wall / 129.7 MiB RSS | **45.5x faster**, 3.5x less RAM |
| **10K Services x 3 PodIPs** | **226.3 ms** wall / 69.4 MiB RSS | 20,712.3 ms wall / 208.4 MiB RSS | **91.5x faster**, 3.0x less RAM |
| **20K Services x 3 PodIPs** | **432.0 ms** wall / 139.4 MiB RSS | 78,770.3 ms wall / 369.2 MiB RSS | **182x faster** (229x reconcile), 2.65x less RAM |
| **Mega-Service (1 x 10K PodIPs)** | **61.9 ms** wall / 11.2 MiB RSS | 617.3 ms wall / 70.0 MiB RSS | **10.0x faster**, 6.2x less RAM |
| **300 `Local` LB `healthCheckNodePort`** | **102.8 ms** / **6 threads** / 6.5 MiB | 566.4 ms / 7 threads / 53.5 MiB | **5.5x faster**, 8.2x less RAM |
| **10K / 500K 3-Tier Policies (`bench-policy` v4 / v6)** | **10.49 ms** / **451.40 ms** v4; **11.35 ms** / **531.84 ms** v6 (3-4 us inc) | ~27 s at 10K (per-policy sets) | **2,574x faster** v4 at 10K |

## Formal Verification Stack

All proofs and checks run under `make check-all`:

1. **Lean 4 (`spec/lean/XProxy/`)**: 0 `sorry`, 0 warnings (`23/23` Lake jobs), proving `compile_sound_stateful`, `policy_compiler_correct`, `admin_tier_cannot_be_overridden`, `isolated_pod_default_deny`, and `policy_diff_equiv`.
2. **Aeneas (`spec/aeneas/`)**: machine-checked extraction from `#![no_std]` Rust (`crates/proxy-core/src/verified.rs`, `3,583` jobs).
3. **TLA+ (`spec/tla/XProxy.tla`)**: `2,342,357` states, 0 errors, plus positive/negative (`FlushBeforeDNAT`) runtime chaos trace validation.
4. **Differential Randomized Testing (`crates/proxy-drt/`)**: `6,000/6,000` randomized Service & 3-tier Policy cases matched bit-for-bit against the Lean 4 oracle.

## Usage & Deployment

```bash
# Run full formal + Rust + DRT verification
make check-all

# Run proxy-linux against a cluster (Protobuf List/Watch + dual-stack Policy engine)
sudo proxy-linux watch \
  --kubeconfig /etc/kubernetes/kube-proxy.conf \
  --node-name "$(hostname)" \
  --content-type protobuf \
  --enable-policy \
  --healthz-bind-address 0.0.0.0:10256 \
  --metrics-bind-address 0.0.0.0:10249

# Deploy as a Kubernetes DaemonSet
kubectl apply -f deploy/daemonset.yaml
```

Key flags: `--kubeconfig` (supports static tokens, mTLS, and `exec` auth plugins for GKE/EKS/AKS), `--content-type protobuf|json`, `--enable-policy` (dual-stack `table ip/ip6 x-policy` streaming List+Watch reflectors), `--detect-local-mode`, `--otlp-endpoint http(s)://...`, `--healthz-bind-address`, `--metrics-bind-address`, plus `bench-scale` / `bench-dual-scale` / `bench-policy` / `bench-policy-v6`.

## Technical Journals

See [`docs/README.md`](docs/README.md) for the complete 3-paper engineering and benchmark journal series.
