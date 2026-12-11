# 01: Formally Verified $O(1)$-Set Kubernetes Service & 3-Tier Network Policy Compilation for Linux `nf_tables`

## Abstract

Upstream Kubernetes `kube-proxy` (`nftables` mode) allocates $O(S)$ per-Service chains and sets and shells out to the `nft` CLI, causing quadratic $O(S^2)$ kernel reconciliation latency above ~10,000 Services. Similarly, naive `nf_tables` `NetworkPolicy` implementations allocate $O(P)$ per-policy sets/chains and stall at ~27 seconds for 10,000 policies. We present **`x-proxy`**, a `#![no_std]` Rust compiler (`crates/proxy-core`) and direct-netlink Linux daemon (`crates/proxy-linux`) that flattens both Kubernetes Service proxying and 3-tier `v1beta1.ClusterNetworkPolicy` + `NetworkPolicy` enforcement into a constant $O(1)$ number of kernel sets and chains, backed by a four-layer formal verification stack (Lean 4, Aeneas, TLA+, and 6,000-case Differential Randomized Testing).

---

## 1. Architectural Thesis: Constant Kernel Topology

Instead of creating one `nf_tables` chain or set per Kubernetes `Service` or `NetworkPolicy`, `x-proxy` compiles arbitrary cluster snapshots into a fixed topology:

| Plane | Kernel Table | Fixed Sets / Maps | Fixed Chains | Complexity |
| --- | --- | --- | --- | --- |
| **Services (IPv4 / IPv6)** | `table ip x-proxy`, `table ip6 x-proxy` | 26 fixed sets/maps (`@single_ep`, `@ep_ring`, `@service_dispatch`, `@affinity`, `@firewall_allow`, `@masq_vips`, `@pod_cidrs`) | 16–17 fixed chains | $O(S)$ full sync, $O(1)$ single-Service netlink commit |
| **3-Tier Policy (IPv4 / IPv6)** | `table ip x-policy`, `table ip6 x-policy` | 8 fixed sets/maps (`@admin_{egress,ingress}`, `@np_{egress,ingress}`, `@baseline_{egress,ingress}`, `@isolated_{egress,ingress}`) | 3 fixed chains (`forward`, `policy_egress`, `policy_ingress`) | $O(P \log P)$ compile, $O(1)$ single-rule netlink commit |

Every packet traverses a constant number of hash lookups regardless of whether the cluster hosts 100 or 500,000 Services/policies.

---

## 2. Formal Semantics of 3-Tier Kubernetes Network Policy

We model Kubernetes `networking.k8s.io/v1.NetworkPolicy` together with `kubernetes-sigs/network-policy-api` `v1beta1.ClusterNetworkPolicy` in both Rust (`crates/proxy-core/src/policy.rs`) and Lean 4 (`spec/lean/XProxy/Policy.lean`):

### 2.1 Evaluation Hierarchy & Pod Isolation

For each direction $d \in \{\text{Egress}, \text{Ingress}\}$ and 4-tuple flow key $k = (\text{dst\_ip}, \text{src\_ip}, \text{proto}, \text{dst\_port})$:

1. **`Admin` tier** (`ClusterNetworkPolicy`, priority `0..=1000`):
   - `Accept` or `Deny` terminates evaluation for direction $d$ immediately.
   - `Pass` (or no match) delegates to `NetworkPolicy`.
2. **`NetworkPolicy` tier** (`networking.k8s.io/v1`):
   - Explicit `Accept` terminates evaluation for direction $d$.
   - On miss: if the subject pod (`src_ip` for `Egress`, `dst_ip` for `Ingress`) is in `@isolated_egress` / `@isolated_ingress`, return **`Deny`** (default-deny for isolated pods; never falls through to `Baseline`).
   - Otherwise delegate to `Baseline`.
3. **`Baseline` tier** (`ClusterNetworkPolicy`, priority `0..=1000`):
   - `Accept` or `Deny` terminates evaluation; `Pass` or miss defaults to `Accept`.
4. **Bidirectional Composition**:
   $$\text{evalPolicySpec}(\text{snap}, k) = \text{Accept} \iff \text{evalPolicyDirSpec}(\text{snap}, \text{Egress}, k) = \text{Accept} \;\land\; \text{evalPolicyDirSpec}(\text{snap}, \text{Ingress}, k) = \text{Accept}$$

### 2.2 Fail-Closed Deterministic Tie-Breaking

When multiple rules in the same `(tier, direction, key)` share an equal `priority`, watch/map iteration order must never allow `Accept` to beat `Deny`. Both Rust (`action_rank`) and Lean 4 (`actionRank`) break ties lexicographically on `(priority, actionRank)` with:
$$\text{Deny}\;(0) < \text{Accept}\;(1) < \text{Pass}\;(2)$$

### 2.3 Incremental Diff Ordering (`DelRule` before `AddRule`)

In Linux `nf_tables`, `NFT_MSG_NEWSETELEM` with `NLM_F_CREATE` is a silent no-op if a key already exists in a verdict map. Consequently, flipping an existing rule from `Accept` to `Deny` must delete the old element before inserting the new verdict. Both `plan_policy_diff` (Rust) and `planMapDiff` (Lean 4) emit `DelRule(tier, dir, k)` before `AddRule(tier, dir, k, a)` whenever an existing key's action changes.

---

## 3. Four-Layer Formal Verification Stack

| Layer | Artifact | Verified Properties | Latest Result |
| --- | --- | --- | --- |
| **1. Lean 4 Denotational Proofs** | `spec/lean/XProxy/{K8sSpec,NftablesSem,Compiler,Proofs,Policy}.lean` | `compile_sound_stateful`, `policy_dir_compiler_correct`, `policy_compiler_correct`, `admin_tier_cannot_be_overridden`, `isolated_pod_default_deny`, `policy_diff_equiv` | **23/23 jobs, 0 `sorry`, 0 warnings** |
| **2. Aeneas Rust-to-Lean Extraction** | `crates/proxy-core/src/verified.rs` -> `spec/aeneas/ProxyCore/Proofs.lean` | Machine-checked equivalence of `#![no_std]` Rust core functions | **3,583 jobs, PASS** |
| **3. TLA+ Concurrency & Trace Validation** | `spec/tla/XProxy.tla`, `XProxyTrace.tla` | Atomic commit + conntrack flush ordering (`FlushBeforeDNAT` rejected) | **2,342,357 states, 0 errors; 10/10 chaos traces + negative test PASS** |
| **4. Differential Randomized Testing (DRT)** | `crates/proxy-drt/src/main.rs` + `spec/lean/XProxy/Oracle.lean` | Bit-for-bit Rust vs Lean 4 oracle equivalence across Service & 3-tier Policy compile + diff + eval | **6,000/6,000 cases PASS** (5,000 Service + 1,000 Policy, seed `0x5eedcafe12345678`) |

### Key Machine-Checked Policy Theorems (`spec/lean/XProxy/Policy.lean`)

- **`policy_compiler_correct`**:
  `evalPolicyNft (compilePolicy snap) key = evalPolicySpec snap key`
- **`admin_tier_cannot_be_overridden`**:
  Any `Admin` tier `Accept` or `Deny` decision holds regardless of `NetworkPolicy`, pod isolation, or `Baseline` rules.
- **`isolated_pod_default_deny`**:
  Any pod in `isolatedEgress` / `isolatedIngress` with no matching `Admin` or `NetworkPolicy` rule is `Deny` regardless of `Baseline` rules.
- **`policy_diff_equiv`**:
  `evalPolicyNft (applyPolicyBatch (compilePolicy s1) (planPolicyDiff (compilePolicy s1) (compilePolicy s2))) key = evalPolicySpec s2 key`

---

## 4. Scope & Limitations

- `PolicyStore` supports `matchLabels`, `matchExpressions` (`In`/`NotIn`/`Exists`/`DoesNotExist`), `ipBlock` (`cidr` minus `except`), CNP `networks` CIDRs, named ports, `endPort`/`portRange`, and wildcard (omitted) `ports` on both IPv4 and IPv6 via 6 exact hash maps plus 6 pairwise-disjoint `pipapo` 4D interval verdict maps (`boxMinus` / `compileRangeSorted_correct` proved in `XProxy/Policy.lean`). Any unrecognized future field on a `ClusterNetworkPolicy` `Deny` rule fails closed by widening to a subject-scoped wildcard `Deny`.
