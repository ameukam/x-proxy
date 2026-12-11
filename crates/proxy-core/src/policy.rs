//! Flattened O(1)-set 3-tier `NetworkPolicy` + `kubernetes-sigs/network-policy-api`
//! `v1beta1.ClusterNetworkPolicy` (`Admin` -> `NetworkPolicy` (with per-direction pod isolation
//! default-deny) -> `Baseline`) compiler, incremental diff planner, and evaluator matching
//! `spec/lean/XProxy/Policy.lean`.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use crate::verified::{IpAddr, Port, Proto};

/// Evaluation tiers defined by `kubernetes-sigs/network-policy-api` (`v1beta1.ClusterNetworkPolicy`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum PolicyTier {
    Admin,
    NetworkPolicy,
    Baseline,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum PolicyDirection {
    Egress,
    Ingress,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolicyAction {
    Accept,
    Deny,
    /// Delegates evaluation to the next lower tier (`Admin -> NetworkPolicy -> Baseline`).
    Pass,
}

/// Deterministic tie-breaking rank for equal-priority rules: `Deny < Accept < Pass`
/// (fail-closed: a same-priority `Deny` always beats `Accept` regardless of rule/watch order).
pub fn action_rank(a: PolicyAction) -> u8 {
    match a {
        PolicyAction::Deny => 0,
        PolicyAction::Accept => 1,
        PolicyAction::Pass => 2,
    }
}

/// 4-tuple flow key `(dst_ip, src_ip, proto, dst_port)` matching `nf_tables` verdict-map keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolicyKey {
    pub dst_ip: IpAddr,
    pub src_ip: IpAddr,
    pub proto: Proto,
    pub dst_port: Port,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolicyRule {
    pub tier: PolicyTier,
    pub direction: PolicyDirection,
    /// Precedence within tier (`0..=1000`, lower value = higher precedence).
    pub priority: u16,
    pub key: PolicyKey,
    pub action: PolicyAction,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PolicySnapshot {
    pub rules: Vec<PolicyRule>,
    /// Pods selected by at least one `NetworkPolicy` with `Egress` policyType (default-deny unmatched egress).
    pub isolated_egress: Vec<IpAddr>,
    /// Pods selected by at least one `NetworkPolicy` with `Ingress` policyType (default-deny unmatched ingress).
    pub isolated_ingress: Vec<IpAddr>,
}

/// Flattened O(1)-set 3-tier `nf_tables` policy table: fixed maps + 2 isolation sets regardless of rule count.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PolicyTable {
    pub admin_egress: Vec<(PolicyKey, PolicyAction)>,
    pub admin_ingress: Vec<(PolicyKey, PolicyAction)>,
    pub np_egress: Vec<(PolicyKey, PolicyAction)>,
    pub np_ingress: Vec<(PolicyKey, PolicyAction)>,
    pub baseline_egress: Vec<(PolicyKey, PolicyAction)>,
    pub baseline_ingress: Vec<(PolicyKey, PolicyAction)>,
    pub isolated_egress: Vec<IpAddr>,
    pub isolated_ingress: Vec<IpAddr>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolicyOp {
    AddRule(PolicyTier, PolicyDirection, PolicyKey, PolicyAction),
    DelRule(PolicyTier, PolicyDirection, PolicyKey),
    AddIso(PolicyDirection, IpAddr),
    DelIso(PolicyDirection, IpAddr),
}

fn proto_ord(p: Proto) -> u8 {
    match p {
        Proto::Tcp => 0,
        Proto::Udp => 1,
        Proto::Sctp => 2,
    }
}

fn key_ord(k: PolicyKey) -> (u32, u32, u8, u16) {
    (k.dst_ip, k.src_ip, proto_ord(k.proto), k.dst_port)
}

fn rule_better(p1: u16, a1: PolicyAction, p2: u16, a2: PolicyAction) -> bool {
    (p1, action_rank(a1)) < (p2, action_rank(a2))
}

fn lookup_tier(entries: &[(PolicyKey, PolicyAction)], key: &PolicyKey) -> Option<PolicyAction> {
    entries.iter().find(|(k, _)| k == key).map(|(_, a)| *a)
}

fn is_isolated_in(iso: &[IpAddr], dir: PolicyDirection, key: &PolicyKey) -> bool {
    let pod_ip = match dir {
        PolicyDirection::Egress => key.src_ip,
        PolicyDirection::Ingress => key.dst_ip,
    };
    iso.contains(&pod_ip)
}

/// Reference single-direction 3-tier Kubernetes policy semantics:
/// `Admin` -> `NetworkPolicy` (unmatched isolated pod = `Deny`, non-isolated = `Pass`) -> `Baseline` -> `Accept`.
pub fn eval_policy_dir_spec(
    snap: &PolicySnapshot,
    dir: PolicyDirection,
    key: &PolicyKey,
) -> PolicyAction {
    let best_in = |tier: PolicyTier| -> Option<PolicyAction> {
        let mut best: Option<(u16, PolicyAction)> = None;
        for r in &snap.rules {
            if r.tier == tier && r.direction == dir && r.key == *key {
                match best {
                    None => best = Some((r.priority, r.action)),
                    Some((bp, ba)) if rule_better(r.priority, r.action, bp, ba) => {
                        best = Some((r.priority, r.action))
                    }
                    _ => {}
                }
            }
        }
        match best {
            Some((_, PolicyAction::Accept)) => Some(PolicyAction::Accept),
            Some((_, PolicyAction::Deny)) => Some(PolicyAction::Deny),
            _ => None,
        }
    };

    if let Some(a) = best_in(PolicyTier::Admin) {
        return a;
    }
    if let Some(a) = best_in(PolicyTier::NetworkPolicy) {
        return a;
    }
    let iso = match dir {
        PolicyDirection::Egress => &snap.isolated_egress,
        PolicyDirection::Ingress => &snap.isolated_ingress,
    };
    if is_isolated_in(iso, dir, key) {
        return PolicyAction::Deny;
    }
    if let Some(a) = best_in(PolicyTier::Baseline) {
        return a;
    }
    PolicyAction::Accept
}

/// Combined Kubernetes packet decision: `Accept` iff both `Egress` and `Ingress` evaluate to `Accept`.
pub fn eval_policy_spec(snap: &PolicySnapshot, key: &PolicyKey) -> PolicyAction {
    if eval_policy_dir_spec(snap, PolicyDirection::Egress, key) == PolicyAction::Accept
        && eval_policy_dir_spec(snap, PolicyDirection::Ingress, key) == PolicyAction::Accept
    {
        PolicyAction::Accept
    } else {
        PolicyAction::Deny
    }
}

/// Compiles a `PolicySnapshot` into the flattened O(1)-set 3-tier `PolicyTable` in O(P log P).
pub fn compile_policy(snap: &PolicySnapshot) -> PolicyTable {
    type TierMap = BTreeMap<(u32, u32, u8, u16), (u16, PolicyKey, PolicyAction)>;
    let mut maps: [TierMap; 6] = Default::default();

    for r in &snap.rules {
        let idx = match (r.tier, r.direction) {
            (PolicyTier::Admin, PolicyDirection::Egress) => 0,
            (PolicyTier::Admin, PolicyDirection::Ingress) => 1,
            (PolicyTier::NetworkPolicy, PolicyDirection::Egress) => 2,
            (PolicyTier::NetworkPolicy, PolicyDirection::Ingress) => 3,
            (PolicyTier::Baseline, PolicyDirection::Egress) => 4,
            (PolicyTier::Baseline, PolicyDirection::Ingress) => 5,
        };
        let ko = key_ord(r.key);
        match maps[idx].get(&ko) {
            Some(&(bp, _, ba)) if !rule_better(r.priority, r.action, bp, ba) => {}
            _ => {
                maps[idx].insert(ko, (r.priority, r.key, r.action));
            }
        }
    }

    let finish = |m: TierMap| -> Vec<(PolicyKey, PolicyAction)> {
        m.into_values()
            .filter_map(|(_, k, a)| match a {
                PolicyAction::Pass => None,
                other => Some((k, other)),
            })
            .collect()
    };

    let [ae, ai, ne, ni, be, bi] = maps;
    let iso_e: BTreeSet<IpAddr> = snap.isolated_egress.iter().copied().collect();
    let iso_i: BTreeSet<IpAddr> = snap.isolated_ingress.iter().copied().collect();

    PolicyTable {
        admin_egress: finish(ae),
        admin_ingress: finish(ai),
        np_egress: finish(ne),
        np_ingress: finish(ni),
        baseline_egress: finish(be),
        baseline_ingress: finish(bi),
        isolated_egress: iso_e.into_iter().collect(),
        isolated_ingress: iso_i.into_iter().collect(),
    }
}

/// Evaluates one direction against the flattened O(1)-set `PolicyTable`.
pub fn eval_policy_dir_nft(
    tbl: &PolicyTable,
    dir: PolicyDirection,
    key: &PolicyKey,
) -> PolicyAction {
    let (admin, np, base, iso) = match dir {
        PolicyDirection::Egress => (
            &tbl.admin_egress,
            &tbl.np_egress,
            &tbl.baseline_egress,
            &tbl.isolated_egress,
        ),
        PolicyDirection::Ingress => (
            &tbl.admin_ingress,
            &tbl.np_ingress,
            &tbl.baseline_ingress,
            &tbl.isolated_ingress,
        ),
    };
    if let Some(a) = lookup_tier(admin, key) {
        if a != PolicyAction::Pass {
            return a;
        }
    }
    if let Some(a) = lookup_tier(np, key) {
        if a != PolicyAction::Pass {
            return a;
        }
    }
    if is_isolated_in(iso, dir, key) {
        return PolicyAction::Deny;
    }
    if let Some(a) = lookup_tier(base, key) {
        if a != PolicyAction::Pass {
            return a;
        }
    }
    PolicyAction::Accept
}

/// Evaluates combined `Egress && Ingress` against the flattened O(1)-set `PolicyTable`.
pub fn eval_policy_nft(tbl: &PolicyTable, key: &PolicyKey) -> PolicyAction {
    if eval_policy_dir_nft(tbl, PolicyDirection::Egress, key) == PolicyAction::Accept
        && eval_policy_dir_nft(tbl, PolicyDirection::Ingress, key) == PolicyAction::Accept
    {
        PolicyAction::Accept
    } else {
        PolicyAction::Deny
    }
}

/// O(P log P) incremental diff between two `PolicyTable`s.
pub fn plan_policy_diff(old: &PolicyTable, new: &PolicyTable) -> Vec<PolicyOp> {
    let mut ops = Vec::new();
    for (tier, dir, o_vec, n_vec) in [
        (PolicyTier::Admin, PolicyDirection::Egress, &old.admin_egress, &new.admin_egress),
        (PolicyTier::Admin, PolicyDirection::Ingress, &old.admin_ingress, &new.admin_ingress),
        (PolicyTier::NetworkPolicy, PolicyDirection::Egress, &old.np_egress, &new.np_egress),
        (PolicyTier::NetworkPolicy, PolicyDirection::Ingress, &old.np_ingress, &new.np_ingress),
        (PolicyTier::Baseline, PolicyDirection::Egress, &old.baseline_egress, &new.baseline_egress),
        (PolicyTier::Baseline, PolicyDirection::Ingress, &old.baseline_ingress, &new.baseline_ingress),
    ] {
        let o_map: BTreeMap<_, _> = o_vec.iter().map(|&(k, a)| (key_ord(k), a)).collect();
        let n_map: BTreeMap<_, _> = n_vec.iter().map(|&(k, a)| (key_ord(k), a)).collect();
        for &(k, _) in o_vec {
            if n_map.get(&key_ord(k)) != o_map.get(&key_ord(k)) {
                ops.push(PolicyOp::DelRule(tier, dir, k));
            }
        }
        for &(k, a) in n_vec {
            if o_map.get(&key_ord(k)) != Some(&a) {
                ops.push(PolicyOp::AddRule(tier, dir, k, a));
            }
        }
    }
    for (dir, o_iso, n_iso) in [
        (PolicyDirection::Egress, &old.isolated_egress, &new.isolated_egress),
        (PolicyDirection::Ingress, &old.isolated_ingress, &new.isolated_ingress),
    ] {
        let o_set: BTreeSet<_> = o_iso.iter().copied().collect();
        let n_set: BTreeSet<_> = n_iso.iter().copied().collect();
        for &ip in &n_set {
            if !o_set.contains(&ip) {
                ops.push(PolicyOp::AddIso(dir, ip));
            }
        }
        for &ip in &o_set {
            if !n_set.contains(&ip) {
                ops.push(PolicyOp::DelIso(dir, ip));
            }
        }
    }
    ops
}

pub fn apply_policy_batch(tbl: &PolicyTable, ops: &[PolicyOp]) -> PolicyTable {
    let mut out = tbl.clone();
    for &op in ops {
        match op {
            PolicyOp::AddRule(tier, dir, k, a) => {
                let v = match (tier, dir) {
                    (PolicyTier::Admin, PolicyDirection::Egress) => &mut out.admin_egress,
                    (PolicyTier::Admin, PolicyDirection::Ingress) => &mut out.admin_ingress,
                    (PolicyTier::NetworkPolicy, PolicyDirection::Egress) => &mut out.np_egress,
                    (PolicyTier::NetworkPolicy, PolicyDirection::Ingress) => &mut out.np_ingress,
                    (PolicyTier::Baseline, PolicyDirection::Egress) => &mut out.baseline_egress,
                    (PolicyTier::Baseline, PolicyDirection::Ingress) => &mut out.baseline_ingress,
                };
                v.retain(|(ek, _)| ek != &k);
                v.insert(0, (k, a));
            }
            PolicyOp::DelRule(tier, dir, k) => {
                let v = match (tier, dir) {
                    (PolicyTier::Admin, PolicyDirection::Egress) => &mut out.admin_egress,
                    (PolicyTier::Admin, PolicyDirection::Ingress) => &mut out.admin_ingress,
                    (PolicyTier::NetworkPolicy, PolicyDirection::Egress) => &mut out.np_egress,
                    (PolicyTier::NetworkPolicy, PolicyDirection::Ingress) => &mut out.np_ingress,
                    (PolicyTier::Baseline, PolicyDirection::Egress) => &mut out.baseline_egress,
                    (PolicyTier::Baseline, PolicyDirection::Ingress) => &mut out.baseline_ingress,
                };
                v.retain(|(ek, _)| ek != &k);
            }
            PolicyOp::AddIso(dir, ip) => {
                let v = match dir {
                    PolicyDirection::Egress => &mut out.isolated_egress,
                    PolicyDirection::Ingress => &mut out.isolated_ingress,
                };
                if !v.contains(&ip) {
                    v.push(ip);
                }
            }
            PolicyOp::DelIso(dir, ip) => {
                let v = match dir {
                    PolicyDirection::Egress => &mut out.isolated_egress,
                    PolicyDirection::Ingress => &mut out.isolated_ingress,
                };
                v.retain(|&x| x != ip);
            }
        }
    }
    out
}

/// IPv6 4-tuple flow key `(dst_ip, src_ip, proto, dst_port)` matching 40-byte `nf_tables` vmap keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolicyKey128 {
    pub dst_ip: u128,
    pub src_ip: u128,
    pub proto: Proto,
    pub dst_port: Port,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolicyRule128 {
    pub tier: PolicyTier,
    pub direction: PolicyDirection,
    pub priority: u16,
    pub key: PolicyKey128,
    pub action: PolicyAction,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PolicySnapshot128 {
    pub rules: Vec<PolicyRule128>,
    pub isolated_egress: Vec<u128>,
    pub isolated_ingress: Vec<u128>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PolicyTable128 {
    pub admin_egress: Vec<(PolicyKey128, PolicyAction)>,
    pub admin_ingress: Vec<(PolicyKey128, PolicyAction)>,
    pub np_egress: Vec<(PolicyKey128, PolicyAction)>,
    pub np_ingress: Vec<(PolicyKey128, PolicyAction)>,
    pub baseline_egress: Vec<(PolicyKey128, PolicyAction)>,
    pub baseline_ingress: Vec<(PolicyKey128, PolicyAction)>,
    pub isolated_egress: Vec<u128>,
    pub isolated_ingress: Vec<u128>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolicyOp128 {
    AddRule(PolicyTier, PolicyDirection, PolicyKey128, PolicyAction),
    DelRule(PolicyTier, PolicyDirection, PolicyKey128),
    AddIso(PolicyDirection, u128),
    DelIso(PolicyDirection, u128),
}

fn key_ord_v6(k: PolicyKey128) -> (u128, u128, u8, u16) {
    (k.dst_ip, k.src_ip, proto_ord(k.proto), k.dst_port)
}

fn lookup_tier_v6(entries: &[(PolicyKey128, PolicyAction)], key: &PolicyKey128) -> Option<PolicyAction> {
    entries.iter().find(|(k, _)| k == key).map(|(_, a)| *a)
}

fn is_isolated_v6(iso: &[u128], dir: PolicyDirection, key: &PolicyKey128) -> bool {
    let pod_ip = match dir {
        PolicyDirection::Egress => key.src_ip,
        PolicyDirection::Ingress => key.dst_ip,
    };
    iso.contains(&pod_ip)
}

pub fn eval_policy_dir_spec_v6(
    snap: &PolicySnapshot128,
    dir: PolicyDirection,
    key: &PolicyKey128,
) -> PolicyAction {
    let best_in = |tier: PolicyTier| -> Option<PolicyAction> {
        let mut best: Option<(u16, PolicyAction)> = None;
        for r in &snap.rules {
            if r.tier == tier && r.direction == dir && r.key == *key {
                match best {
                    None => best = Some((r.priority, r.action)),
                    Some((bp, ba)) if rule_better(r.priority, r.action, bp, ba) => {
                        best = Some((r.priority, r.action))
                    }
                    _ => {}
                }
            }
        }
        match best {
            Some((_, PolicyAction::Accept)) => Some(PolicyAction::Accept),
            Some((_, PolicyAction::Deny)) => Some(PolicyAction::Deny),
            _ => None,
        }
    };
    if let Some(a) = best_in(PolicyTier::Admin) {
        return a;
    }
    if let Some(a) = best_in(PolicyTier::NetworkPolicy) {
        return a;
    }
    let iso = match dir {
        PolicyDirection::Egress => &snap.isolated_egress,
        PolicyDirection::Ingress => &snap.isolated_ingress,
    };
    if is_isolated_v6(iso, dir, key) {
        return PolicyAction::Deny;
    }
    if let Some(a) = best_in(PolicyTier::Baseline) {
        return a;
    }
    PolicyAction::Accept
}

pub fn eval_policy_spec_v6(snap: &PolicySnapshot128, key: &PolicyKey128) -> PolicyAction {
    if eval_policy_dir_spec_v6(snap, PolicyDirection::Egress, key) == PolicyAction::Accept
        && eval_policy_dir_spec_v6(snap, PolicyDirection::Ingress, key) == PolicyAction::Accept
    {
        PolicyAction::Accept
    } else {
        PolicyAction::Deny
    }
}

pub fn compile_policy_v6(snap: &PolicySnapshot128) -> PolicyTable128 {
    type TierMap = BTreeMap<(u128, u128, u8, u16), (u16, PolicyKey128, PolicyAction)>;
    let mut maps: [TierMap; 6] = Default::default();
    for r in &snap.rules {
        let idx = match (r.tier, r.direction) {
            (PolicyTier::Admin, PolicyDirection::Egress) => 0,
            (PolicyTier::Admin, PolicyDirection::Ingress) => 1,
            (PolicyTier::NetworkPolicy, PolicyDirection::Egress) => 2,
            (PolicyTier::NetworkPolicy, PolicyDirection::Ingress) => 3,
            (PolicyTier::Baseline, PolicyDirection::Egress) => 4,
            (PolicyTier::Baseline, PolicyDirection::Ingress) => 5,
        };
        let ko = key_ord_v6(r.key);
        match maps[idx].get(&ko) {
            Some(&(bp, _, ba)) if !rule_better(r.priority, r.action, bp, ba) => {}
            _ => {
                maps[idx].insert(ko, (r.priority, r.key, r.action));
            }
        }
    }
    let finish = |m: TierMap| -> Vec<(PolicyKey128, PolicyAction)> {
        m.into_values()
            .filter_map(|(_, k, a)| match a {
                PolicyAction::Pass => None,
                other => Some((k, other)),
            })
            .collect()
    };
    let [ae, ai, ne, ni, be, bi] = maps;
    let iso_e: BTreeSet<u128> = snap.isolated_egress.iter().copied().collect();
    let iso_i: BTreeSet<u128> = snap.isolated_ingress.iter().copied().collect();
    PolicyTable128 {
        admin_egress: finish(ae),
        admin_ingress: finish(ai),
        np_egress: finish(ne),
        np_ingress: finish(ni),
        baseline_egress: finish(be),
        baseline_ingress: finish(bi),
        isolated_egress: iso_e.into_iter().collect(),
        isolated_ingress: iso_i.into_iter().collect(),
    }
}

pub fn eval_policy_dir_nft_v6(
    tbl: &PolicyTable128,
    dir: PolicyDirection,
    key: &PolicyKey128,
) -> PolicyAction {
    let (admin, np, base, iso) = match dir {
        PolicyDirection::Egress => (
            &tbl.admin_egress,
            &tbl.np_egress,
            &tbl.baseline_egress,
            &tbl.isolated_egress,
        ),
        PolicyDirection::Ingress => (
            &tbl.admin_ingress,
            &tbl.np_ingress,
            &tbl.baseline_ingress,
            &tbl.isolated_ingress,
        ),
    };
    if let Some(a) = lookup_tier_v6(admin, key) {
        if a != PolicyAction::Pass {
            return a;
        }
    }
    if let Some(a) = lookup_tier_v6(np, key) {
        if a != PolicyAction::Pass {
            return a;
        }
    }
    if is_isolated_v6(iso, dir, key) {
        return PolicyAction::Deny;
    }
    if let Some(a) = lookup_tier_v6(base, key) {
        if a != PolicyAction::Pass {
            return a;
        }
    }
    PolicyAction::Accept
}

pub fn eval_policy_nft_v6(tbl: &PolicyTable128, key: &PolicyKey128) -> PolicyAction {
    if eval_policy_dir_nft_v6(tbl, PolicyDirection::Egress, key) == PolicyAction::Accept
        && eval_policy_dir_nft_v6(tbl, PolicyDirection::Ingress, key) == PolicyAction::Accept
    {
        PolicyAction::Accept
    } else {
        PolicyAction::Deny
    }
}

pub fn plan_policy_diff_v6(old: &PolicyTable128, new: &PolicyTable128) -> Vec<PolicyOp128> {
    let mut ops = Vec::new();
    for (tier, dir, o_vec, n_vec) in [
        (PolicyTier::Admin, PolicyDirection::Egress, &old.admin_egress, &new.admin_egress),
        (PolicyTier::Admin, PolicyDirection::Ingress, &old.admin_ingress, &new.admin_ingress),
        (PolicyTier::NetworkPolicy, PolicyDirection::Egress, &old.np_egress, &new.np_egress),
        (PolicyTier::NetworkPolicy, PolicyDirection::Ingress, &old.np_ingress, &new.np_ingress),
        (PolicyTier::Baseline, PolicyDirection::Egress, &old.baseline_egress, &new.baseline_egress),
        (PolicyTier::Baseline, PolicyDirection::Ingress, &old.baseline_ingress, &new.baseline_ingress),
    ] {
        let o_map: BTreeMap<_, _> = o_vec.iter().map(|&(k, a)| (key_ord_v6(k), a)).collect();
        let n_map: BTreeMap<_, _> = n_vec.iter().map(|&(k, a)| (key_ord_v6(k), a)).collect();
        for &(k, _) in o_vec {
            if n_map.get(&key_ord_v6(k)) != o_map.get(&key_ord_v6(k)) {
                ops.push(PolicyOp128::DelRule(tier, dir, k));
            }
        }
        for &(k, a) in n_vec {
            if o_map.get(&key_ord_v6(k)) != Some(&a) {
                ops.push(PolicyOp128::AddRule(tier, dir, k, a));
            }
        }
    }
    for (dir, o_iso, n_iso) in [
        (PolicyDirection::Egress, &old.isolated_egress, &new.isolated_egress),
        (PolicyDirection::Ingress, &old.isolated_ingress, &new.isolated_ingress),
    ] {
        let o_set: BTreeSet<_> = o_iso.iter().copied().collect();
        let n_set: BTreeSet<_> = n_iso.iter().copied().collect();
        for &ip in &n_set {
            if !o_set.contains(&ip) {
                ops.push(PolicyOp128::AddIso(dir, ip));
            }
        }
        for &ip in &o_set {
            if !n_set.contains(&ip) {
                ops.push(PolicyOp128::DelIso(dir, ip));
            }
        }
    }
    ops
}

pub fn apply_policy_batch_v6(tbl: &PolicyTable128, ops: &[PolicyOp128]) -> PolicyTable128 {
    let mut out = tbl.clone();
    for &op in ops {
        match op {
            PolicyOp128::AddRule(tier, dir, k, a) => {
                let v = match (tier, dir) {
                    (PolicyTier::Admin, PolicyDirection::Egress) => &mut out.admin_egress,
                    (PolicyTier::Admin, PolicyDirection::Ingress) => &mut out.admin_ingress,
                    (PolicyTier::NetworkPolicy, PolicyDirection::Egress) => &mut out.np_egress,
                    (PolicyTier::NetworkPolicy, PolicyDirection::Ingress) => &mut out.np_ingress,
                    (PolicyTier::Baseline, PolicyDirection::Egress) => &mut out.baseline_egress,
                    (PolicyTier::Baseline, PolicyDirection::Ingress) => &mut out.baseline_ingress,
                };
                v.retain(|(ek, _)| ek != &k);
                v.insert(0, (k, a));
            }
            PolicyOp128::DelRule(tier, dir, k) => {
                let v = match (tier, dir) {
                    (PolicyTier::Admin, PolicyDirection::Egress) => &mut out.admin_egress,
                    (PolicyTier::Admin, PolicyDirection::Ingress) => &mut out.admin_ingress,
                    (PolicyTier::NetworkPolicy, PolicyDirection::Egress) => &mut out.np_egress,
                    (PolicyTier::NetworkPolicy, PolicyDirection::Ingress) => &mut out.np_ingress,
                    (PolicyTier::Baseline, PolicyDirection::Egress) => &mut out.baseline_egress,
                    (PolicyTier::Baseline, PolicyDirection::Ingress) => &mut out.baseline_ingress,
                };
                v.retain(|(ek, _)| ek != &k);
            }
            PolicyOp128::AddIso(dir, ip) => {
                let v = match dir {
                    PolicyDirection::Egress => &mut out.isolated_egress,
                    PolicyDirection::Ingress => &mut out.isolated_ingress,
                };
                if !v.contains(&ip) {
                    v.push(ip);
                }
            }
            PolicyOp128::DelIso(dir, ip) => {
                let v = match dir {
                    PolicyDirection::Egress => &mut out.isolated_egress,
                    PolicyDirection::Ingress => &mut out.isolated_ingress,
                };
                v.retain(|&x| x != ip);
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn three_tier_cnp_isolation_tiebreak_and_diff_match_spec() {
        let pod_a = 0x0a_f4_00_01;
        let pod_b = 0x0a_f4_00_02;
        let k_http = PolicyKey { dst_ip: pod_a, src_ip: pod_b, proto: Proto::Tcp, dst_port: 80 };
        let k_ssh = PolicyKey { dst_ip: pod_a, src_ip: pod_b, proto: Proto::Tcp, dst_port: 22 };

        let snap1 = PolicySnapshot {
            rules: vec![
                // Equal-priority tie in Admin: Accept listed FIRST, Deny listed SECOND -> Deny MUST win
                PolicyRule { tier: PolicyTier::Admin, direction: PolicyDirection::Ingress, priority: 10, key: k_http, action: PolicyAction::Accept },
                PolicyRule { tier: PolicyTier::Admin, direction: PolicyDirection::Ingress, priority: 10, key: k_http, action: PolicyAction::Deny },
                // NetworkPolicy allows TCP/80 to isolated pod_a, does NOT allow TCP/22
                PolicyRule { tier: PolicyTier::NetworkPolicy, direction: PolicyDirection::Ingress, priority: 0, key: k_http, action: PolicyAction::Accept },
                // Baseline allows TCP/22, but pod_a is ingress-isolated so NetworkPolicy default-deny MUST block TCP/22
                PolicyRule { tier: PolicyTier::Baseline, direction: PolicyDirection::Ingress, priority: 0, key: k_ssh, action: PolicyAction::Accept },
            ],
            isolated_egress: vec![],
            isolated_ingress: vec![pod_a],
        };
        let t1 = compile_policy(&snap1);
        assert_eq!(eval_policy_nft(&t1, &k_http), PolicyAction::Deny);
        assert_eq!(eval_policy_nft(&t1, &k_http), eval_policy_spec(&snap1, &k_http));
        assert_eq!(eval_policy_nft(&t1, &k_ssh), PolicyAction::Deny);
        assert_eq!(eval_policy_nft(&t1, &k_ssh), eval_policy_spec(&snap1, &k_ssh));

        // Flip Admin Deny on k_http to Pass -> NetworkPolicy Accept allows k_http; k_ssh still Denied by isolation
        let mut snap2 = snap1.clone();
        snap2.rules[0].action = PolicyAction::Pass;
        snap2.rules[1].action = PolicyAction::Pass;
        let t2 = compile_policy(&snap2);
        let t_inc = apply_policy_batch(&t1, &plan_policy_diff(&t1, &t2));
        assert_eq!(eval_policy_nft(&t_inc, &k_http), PolicyAction::Accept);
        assert_eq!(eval_policy_nft(&t_inc, &k_http), eval_policy_spec(&snap2, &k_http));
        assert_eq!(eval_policy_nft(&t_inc, &k_ssh), PolicyAction::Deny);
        assert_eq!(eval_policy_nft(&t_inc, &k_ssh), eval_policy_spec(&snap2, &k_ssh));
    }

    #[test]
    fn three_tier_cnp_v6_isolation_tiebreak_and_diff_match_spec() {
        let pod_a: u128 = 0xfd00_0010_0000_0000_0000_0000_0000_0001;
        let pod_b: u128 = 0xfd00_0010_0000_0000_0000_0000_0000_0002;
        let k80 = PolicyKey128 { dst_ip: pod_a, src_ip: pod_b, proto: Proto::Tcp, dst_port: 80 };
        let k22 = PolicyKey128 { dst_ip: pod_a, src_ip: pod_b, proto: Proto::Tcp, dst_port: 22 };
        let s1 = PolicySnapshot128 {
            rules: vec![
                PolicyRule128 { tier: PolicyTier::NetworkPolicy, direction: PolicyDirection::Ingress, priority: 0, key: k80, action: PolicyAction::Accept },
                PolicyRule128 { tier: PolicyTier::Admin, direction: PolicyDirection::Ingress, priority: 5, key: k80, action: PolicyAction::Deny },
            ],
            isolated_egress: vec![],
            isolated_ingress: vec![pod_a],
        };
        let t1 = compile_policy_v6(&s1);
        assert_eq!(eval_policy_nft_v6(&t1, &k80), PolicyAction::Deny);
        assert_eq!(eval_policy_nft_v6(&t1, &k22), PolicyAction::Deny);
        let mut s2 = s1.clone();
        s2.rules[1].action = PolicyAction::Pass;
        let t2 = compile_policy_v6(&s2);
        let t_inc = apply_policy_batch_v6(&t1, &plan_policy_diff_v6(&t1, &t2));
        assert_eq!(eval_policy_nft_v6(&t_inc, &k80), PolicyAction::Accept);
        assert_eq!(eval_policy_nft_v6(&t_inc, &k80), eval_policy_spec_v6(&s2, &k80));
        assert_eq!(eval_policy_nft_v6(&t_inc, &k22), PolicyAction::Deny);
    }
}
