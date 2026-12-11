# 02: Empirical Scaling Analysis of `x-proxy` vs Upstream `kube-proxy v1.37.4` on GCP `n4-standard-4`

## Abstract

We evaluate `x-proxy` head-to-head against upstream Kubernetes **`kube-proxy v1.37.4`** (`--proxy-mode=nftables`) on a live Google Cloud Platform `n4-standard-4` VM (`4` vCPU, `16 GiB` RAM, `x86_64`, Debian 13, Linux `6.12.121`), and benchmark `x-proxy`'s flattened 3-tier `nf_tables` policy engine (`bench-policy`) from `1,000` to `500,000` rules. At `20,000` Services, `x-proxy` is **182x faster end-to-end** (`432 ms` vs `78.77 s`) and **229x faster on kernel reconcile** (`336.9 ms` vs `77.07 s`) while using **2.65x less RAM** (`139.4 MiB` vs `369.2 MiB`). On 3-tier network policies, flattened $O(1)$-set netlink commits `10,000` policies in **9.39 ms** (**2,875x faster** than per-policy $O(P)$ sets at `27 s`) and scales linearly to `500,000` policies in **444.85 ms** (`47.7 MiB` RSS) with flat **2–3 $\mu$s** incremental updates.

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

## 3. Flattened 3-Tier Policy Scaling (`bench-policy`)

Measured on GCP `n4-standard-4` (`Debian 13`, Linux `6.12.121`) with kmod warm-up prior to timing:

| Policy Rules ($P$) | Total (ms) | Compile (ms) | Netlink Commit (ms) | Incremental Single-Rule ($\mu$s) | `nft` Sets / Chains | Peak RSS (MiB) |
| --- | --- | --- | --- | --- | --- | --- |
| **1,000** | 0.95 | 0.14 | 0.82 | 2 | 8 / 3 | 3.8 |
| **10,000** | **9.39** | 1.31 | 8.08 | 3 | 8 / 3 | 4.8 |
| **50,000** | 45.04 | 7.81 | 37.22 | 3 | 8 / 3 | 11.1 |
| **100,000** | 91.42 | 14.22 | 77.20 | 2 | 8 / 3 | 16.9 |
| **500,000** | **444.85** | 85.16 | 359.69 | 3 | 8 / 3 | 47.7 |

At `10,000` policies, flattened $O(1)$-set netlink eliminates the **27 s** per-policy $O(P)$-set wall (**2,875x faster**), sustaining **2–3 $\mu$s** incremental single-rule updates all the way to `500,000` rules.

---

## 4. Threats to Validity

- **Dataplane Programming vs Packet Forwarding**: `bench-policy` measures policy compilation and kernel `nf_tables` netlink programming latency, not live packet forwarding PPS under line-rate NIC load. Furthermore, the `xproxy-n4-pol2` `bench-policy` numbers above (`0.95-444.85 ms`) were captured prior to widening policy verdict-map keys from 12B to 16B (`KEY_IP_IP_PROTO_PORT`) and adding the 12 static `forward`/`policy_egress`/`policy_ingress` rules (those subsequent changes were verified in the privileged Linux container test suite, not re-timed on GCP).
- **VM Cleanup**: All ephemeral GCP VMs (`xproxy-n4-137`, `xproxy-n4-137b`, `xproxy-n4-pol`, `xproxy-n4-pol2`) were deleted immediately after data collection.
