//! Flattened O(1)-set 3-tier `NetworkPolicy` + `kubernetes-sigs/network-policy-api`
//! `v1beta1.ClusterNetworkPolicy` (`Admin` -> `NetworkPolicy` (with per-direction pod isolation
//! default-deny) -> `Baseline`) compiler, disjoint 4D interval range compiler (`pipapo`),
//! incremental diff planner, and evaluator matching `spec/lean/XProxy/Policy.lean`.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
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

pub fn proto_to_u8(p: Proto) -> u8 {
    match p {
        Proto::Tcp => 6,
        Proto::Udp => 17,
        Proto::Sctp => 132,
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

/// Inclusive 4D flow range matching Linux `nf_tables` `pipapo` concatenated interval verdict maps:
/// `(dst_lo..=dst_hi, src_lo..=src_hi, proto_lo..=proto_hi, port_lo..=port_hi)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PolicyRangeKey {
    pub dst_lo: IpAddr,
    pub dst_hi: IpAddr,
    pub src_lo: IpAddr,
    pub src_hi: IpAddr,
    pub proto_lo: u8,
    pub proto_hi: u8,
    pub port_lo: Port,
    pub port_hi: Port,
}

impl PolicyRangeKey {
    pub fn matches(&self, k: &PolicyKey) -> bool {
        let p = proto_to_u8(k.proto);
        self.dst_lo <= k.dst_ip
            && k.dst_ip <= self.dst_hi
            && self.src_lo <= k.src_ip
            && k.src_ip <= self.src_hi
            && self.proto_lo <= p
            && p <= self.proto_hi
            && self.port_lo <= k.dst_port
            && k.dst_port <= self.port_hi
    }

    pub fn singleton(k: &PolicyKey) -> Self {
        let p = proto_to_u8(k.proto);
        Self {
            dst_lo: k.dst_ip,
            dst_hi: k.dst_ip,
            src_lo: k.src_ip,
            src_hi: k.src_ip,
            proto_lo: p,
            proto_hi: p,
            port_lo: k.dst_port,
            port_hi: k.dst_port,
        }
    }

    pub fn overlaps(&self, b: &Self) -> bool {
        self.dst_lo <= b.dst_hi
            && b.dst_lo <= self.dst_hi
            && self.src_lo <= b.src_hi
            && b.src_lo <= self.src_hi
            && self.proto_lo <= b.proto_hi
            && b.proto_lo <= self.proto_hi
            && self.port_lo <= b.port_hi
            && b.port_lo <= self.port_hi
    }
}

/// Exact 4D box subtraction `a \ b`: returns up to 8 pairwise-disjoint sub-boxes covering
/// precisely the packets in `a` and not in `b` (matches `boxMinus` in `XProxy/Policy.lean`).
pub fn box_minus(a: PolicyRangeKey, b: PolicyRangeKey) -> Vec<PolicyRangeKey> {
    if !a.overlaps(&b) {
        return vec![a];
    }
    let mut out = Vec::with_capacity(8);
    if a.dst_lo < b.dst_lo {
        out.push(PolicyRangeKey { dst_hi: b.dst_lo - 1, ..a });
    }
    if b.dst_hi < a.dst_hi {
        out.push(PolicyRangeKey { dst_lo: b.dst_hi + 1, ..a });
    }
    let rd = PolicyRangeKey {
        dst_lo: a.dst_lo.max(b.dst_lo),
        dst_hi: a.dst_hi.min(b.dst_hi),
        ..a
    };
    if rd.src_lo < b.src_lo {
        out.push(PolicyRangeKey { src_hi: b.src_lo - 1, ..rd });
    }
    if b.src_hi < rd.src_hi {
        out.push(PolicyRangeKey { src_lo: b.src_hi + 1, ..rd });
    }
    let rs = PolicyRangeKey {
        src_lo: rd.src_lo.max(b.src_lo),
        src_hi: rd.src_hi.min(b.src_hi),
        ..rd
    };
    if rs.proto_lo < b.proto_lo {
        out.push(PolicyRangeKey { proto_hi: b.proto_lo - 1, ..rs });
    }
    if b.proto_hi < rs.proto_hi {
        out.push(PolicyRangeKey { proto_lo: b.proto_hi + 1, ..rs });
    }
    let rp = PolicyRangeKey {
        proto_lo: rs.proto_lo.max(b.proto_lo),
        proto_hi: rs.proto_hi.min(b.proto_hi),
        ..rs
    };
    if rp.port_lo < b.port_lo {
        out.push(PolicyRangeKey { port_hi: b.port_lo - 1, ..rp });
    }
    if b.port_hi < rp.port_hi {
        out.push(PolicyRangeKey { port_lo: b.port_hi + 1, ..rp });
    }
    out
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolicyRangeRule {
    pub tier: PolicyTier,
    pub direction: PolicyDirection,
    /// Precedence within tier (`0..=1000`, lower value = higher precedence).
    pub priority: u16,
    pub range: PolicyRangeKey,
    pub action: PolicyAction,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PolicySnapshot {
    pub rules: Vec<PolicyRule>,
    pub range_rules: Vec<PolicyRangeRule>,
    /// Pods selected by at least one `NetworkPolicy` with `Egress` policyType (default-deny unmatched egress).
    pub isolated_egress: Vec<IpAddr>,
    /// Pods selected by at least one `NetworkPolicy` with `Ingress` policyType (default-deny unmatched ingress).
    pub isolated_ingress: Vec<IpAddr>,
}

/// Flattened O(1)-set 3-tier `nf_tables` policy table:
/// 6 exact hash verdict maps + 6 disjoint `pipapo` interval verdict maps + 2 isolation sets.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PolicyTable {
    pub admin_egress: Vec<(PolicyKey, PolicyAction)>,
    pub admin_ingress: Vec<(PolicyKey, PolicyAction)>,
    pub np_egress: Vec<(PolicyKey, PolicyAction)>,
    pub np_ingress: Vec<(PolicyKey, PolicyAction)>,
    pub baseline_egress: Vec<(PolicyKey, PolicyAction)>,
    pub baseline_ingress: Vec<(PolicyKey, PolicyAction)>,
    pub admin_egress_ranges: Vec<(PolicyRangeKey, PolicyAction)>,
    pub admin_ingress_ranges: Vec<(PolicyRangeKey, PolicyAction)>,
    pub np_egress_ranges: Vec<(PolicyRangeKey, PolicyAction)>,
    pub np_ingress_ranges: Vec<(PolicyRangeKey, PolicyAction)>,
    pub baseline_egress_ranges: Vec<(PolicyRangeKey, PolicyAction)>,
    pub baseline_ingress_ranges: Vec<(PolicyRangeKey, PolicyAction)>,
    pub isolated_egress: Vec<IpAddr>,
    pub isolated_ingress: Vec<IpAddr>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolicyOp {
    AddRule(PolicyTier, PolicyDirection, PolicyKey, PolicyAction),
    DelRule(PolicyTier, PolicyDirection, PolicyKey),
    AddRange(PolicyTier, PolicyDirection, PolicyRangeKey, PolicyAction),
    DelRange(PolicyTier, PolicyDirection, PolicyRangeKey),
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

fn tier_idx(tier: PolicyTier, dir: PolicyDirection) -> usize {
    match (tier, dir) {
        (PolicyTier::Admin, PolicyDirection::Egress) => 0,
        (PolicyTier::Admin, PolicyDirection::Ingress) => 1,
        (PolicyTier::NetworkPolicy, PolicyDirection::Egress) => 2,
        (PolicyTier::NetworkPolicy, PolicyDirection::Ingress) => 3,
        (PolicyTier::Baseline, PolicyDirection::Egress) => 4,
        (PolicyTier::Baseline, PolicyDirection::Ingress) => 5,
    }
}

fn lookup_tier(
    exact: &[(PolicyKey, PolicyAction)],
    ranges: &[(PolicyRangeKey, PolicyAction)],
    key: &PolicyKey,
) -> Option<PolicyAction> {
    if let Some((_, a)) = exact.iter().find(|(k, _)| k == key) {
        return Some(*a);
    }
    ranges.iter().find(|(r, _)| r.matches(key)).map(|(_, a)| *a)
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
        for r in &snap.range_rules {
            if r.tier == tier && r.direction == dir && r.range.matches(key) {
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

fn compile_range_bucket(mut rules: Vec<(u16, PolicyRangeKey, PolicyAction)>) -> Vec<(PolicyRangeKey, PolicyAction)> {
    if rules.is_empty() {
        return Vec::new();
    }
    rules.sort_by(|a, b| (a.0, action_rank(a.2), a.1).cmp(&(b.0, action_rank(b.2), b.1)));
    let mut seen: Vec<PolicyRangeKey> = Vec::with_capacity(rules.len());
    let mut out: Vec<(PolicyRangeKey, PolicyAction)> = Vec::new();
    for (_, range, action) in rules {
        let mut pieces = vec![range];
        for &blocker in &seen {
            if pieces.is_empty() {
                break;
            }
            let mut next = Vec::with_capacity(pieces.len());
            for p in pieces {
                next.extend(box_minus(p, blocker));
            }
            pieces = next;
        }
        seen.push(range);
        if action != PolicyAction::Pass {
            for p in pieces {
                out.push((p, action));
            }
        }
    }
    out
}

/// Compiles a `PolicySnapshot` into the flattened O(1)-set 3-tier `PolicyTable`.
pub fn compile_policy(snap: &PolicySnapshot) -> PolicyTable {
    type TierMap = BTreeMap<(u32, u32, u8, u16), (u16, PolicyKey, PolicyAction)>;
    let mut maps: [TierMap; 6] = Default::default();

    for r in &snap.rules {
        let idx = tier_idx(r.tier, r.direction);
        let ko = key_ord(r.key);
        match maps[idx].get(&ko) {
            Some(&(bp, _, ba)) if !rule_better(r.priority, r.action, bp, ba) => {}
            _ => {
                maps[idx].insert(ko, (r.priority, r.key, r.action));
            }
        }
    }

    let mut range_buckets: [Vec<(u16, PolicyRangeKey, PolicyAction)>; 6] = Default::default();
    for r in &snap.range_rules {
        range_buckets[tier_idx(r.tier, r.direction)].push((r.priority, r.range, r.action));
    }

    // Reconcile exact keys against any overlapping range rules in the same (tier, dir).
    if !snap.range_rules.is_empty() {
        for idx in 0..6 {
            if range_buckets[idx].is_empty() {
                continue;
            }
            let mut pass_blockers = Vec::new();
            for (bp, k, ba) in maps[idx].values_mut() {
                let mut best_p = *bp;
                let mut best_a = *ba;
                for &(rp, rr, ra) in &range_buckets[idx] {
                    if rr.matches(k) && rule_better(rp, ra, best_p, best_a) {
                        best_p = rp;
                        best_a = ra;
                    }
                }
                *bp = best_p;
                *ba = best_a;
                if best_a == PolicyAction::Pass {
                    pass_blockers.push((best_p, PolicyRangeKey::singleton(k), PolicyAction::Pass));
                }
            }
            range_buckets[idx].extend(pass_blockers);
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
    let [aer, air, ner, nir, ber, bir] = range_buckets;
    let iso_e: BTreeSet<IpAddr> = snap.isolated_egress.iter().copied().collect();
    let iso_i: BTreeSet<IpAddr> = snap.isolated_ingress.iter().copied().collect();

    PolicyTable {
        admin_egress: finish(ae),
        admin_ingress: finish(ai),
        np_egress: finish(ne),
        np_ingress: finish(ni),
        baseline_egress: finish(be),
        baseline_ingress: finish(bi),
        admin_egress_ranges: compile_range_bucket(aer),
        admin_ingress_ranges: compile_range_bucket(air),
        np_egress_ranges: compile_range_bucket(ner),
        np_ingress_ranges: compile_range_bucket(nir),
        baseline_egress_ranges: compile_range_bucket(ber),
        baseline_ingress_ranges: compile_range_bucket(bir),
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
    let (admin, admin_r, np, np_r, base, base_r, iso) = match dir {
        PolicyDirection::Egress => (
            &tbl.admin_egress,
            &tbl.admin_egress_ranges,
            &tbl.np_egress,
            &tbl.np_egress_ranges,
            &tbl.baseline_egress,
            &tbl.baseline_egress_ranges,
            &tbl.isolated_egress,
        ),
        PolicyDirection::Ingress => (
            &tbl.admin_ingress,
            &tbl.admin_ingress_ranges,
            &tbl.np_ingress,
            &tbl.np_ingress_ranges,
            &tbl.baseline_ingress,
            &tbl.baseline_ingress_ranges,
            &tbl.isolated_ingress,
        ),
    };
    if let Some(a) = lookup_tier(admin, admin_r, key) {
        if a != PolicyAction::Pass {
            return a;
        }
    }
    if let Some(a) = lookup_tier(np, np_r, key) {
        if a != PolicyAction::Pass {
            return a;
        }
    }
    if is_isolated_in(iso, dir, key) {
        return PolicyAction::Deny;
    }
    if let Some(a) = lookup_tier(base, base_r, key) {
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

/// O(P log P) incremental diff between two `PolicyTable`s (`Del*` emitted before `Add*`).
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
    for (tier, dir, o_vec, n_vec) in [
        (PolicyTier::Admin, PolicyDirection::Egress, &old.admin_egress_ranges, &new.admin_egress_ranges),
        (PolicyTier::Admin, PolicyDirection::Ingress, &old.admin_ingress_ranges, &new.admin_ingress_ranges),
        (PolicyTier::NetworkPolicy, PolicyDirection::Egress, &old.np_egress_ranges, &new.np_egress_ranges),
        (PolicyTier::NetworkPolicy, PolicyDirection::Ingress, &old.np_ingress_ranges, &new.np_ingress_ranges),
        (PolicyTier::Baseline, PolicyDirection::Egress, &old.baseline_egress_ranges, &new.baseline_egress_ranges),
        (PolicyTier::Baseline, PolicyDirection::Ingress, &old.baseline_ingress_ranges, &new.baseline_ingress_ranges),
    ] {
        let o_map: BTreeMap<_, _> = o_vec.iter().copied().collect();
        let n_map: BTreeMap<_, _> = n_vec.iter().copied().collect();
        for &(r, a) in o_vec {
            if n_map.get(&r) != Some(&a) {
                ops.push(PolicyOp::DelRange(tier, dir, r));
            }
        }
        for &(r, a) in n_vec {
            if o_map.get(&r) != Some(&a) {
                ops.push(PolicyOp::AddRange(tier, dir, r, a));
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
            PolicyOp::AddRange(tier, dir, r, a) => {
                let v = match (tier, dir) {
                    (PolicyTier::Admin, PolicyDirection::Egress) => &mut out.admin_egress_ranges,
                    (PolicyTier::Admin, PolicyDirection::Ingress) => &mut out.admin_ingress_ranges,
                    (PolicyTier::NetworkPolicy, PolicyDirection::Egress) => &mut out.np_egress_ranges,
                    (PolicyTier::NetworkPolicy, PolicyDirection::Ingress) => &mut out.np_ingress_ranges,
                    (PolicyTier::Baseline, PolicyDirection::Egress) => &mut out.baseline_egress_ranges,
                    (PolicyTier::Baseline, PolicyDirection::Ingress) => &mut out.baseline_ingress_ranges,
                };
                v.retain(|(er, _)| er != &r);
                v.push((r, a));
            }
            PolicyOp::DelRange(tier, dir, r) => {
                let v = match (tier, dir) {
                    (PolicyTier::Admin, PolicyDirection::Egress) => &mut out.admin_egress_ranges,
                    (PolicyTier::Admin, PolicyDirection::Ingress) => &mut out.admin_ingress_ranges,
                    (PolicyTier::NetworkPolicy, PolicyDirection::Egress) => &mut out.np_egress_ranges,
                    (PolicyTier::NetworkPolicy, PolicyDirection::Ingress) => &mut out.np_ingress_ranges,
                    (PolicyTier::Baseline, PolicyDirection::Egress) => &mut out.baseline_egress_ranges,
                    (PolicyTier::Baseline, PolicyDirection::Ingress) => &mut out.baseline_ingress_ranges,
                };
                v.retain(|(er, _)| er != &r);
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

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PolicyRangeKey128 {
    pub dst_lo: u128,
    pub dst_hi: u128,
    pub src_lo: u128,
    pub src_hi: u128,
    pub proto_lo: u8,
    pub proto_hi: u8,
    pub port_lo: Port,
    pub port_hi: Port,
}

impl PolicyRangeKey128 {
    pub fn matches(&self, k: &PolicyKey128) -> bool {
        let p = proto_to_u8(k.proto);
        self.dst_lo <= k.dst_ip
            && k.dst_ip <= self.dst_hi
            && self.src_lo <= k.src_ip
            && k.src_ip <= self.src_hi
            && self.proto_lo <= p
            && p <= self.proto_hi
            && self.port_lo <= k.dst_port
            && k.dst_port <= self.port_hi
    }

    pub fn singleton(k: &PolicyKey128) -> Self {
        let p = proto_to_u8(k.proto);
        Self {
            dst_lo: k.dst_ip,
            dst_hi: k.dst_ip,
            src_lo: k.src_ip,
            src_hi: k.src_ip,
            proto_lo: p,
            proto_hi: p,
            port_lo: k.dst_port,
            port_hi: k.dst_port,
        }
    }

    pub fn overlaps(&self, b: &Self) -> bool {
        self.dst_lo <= b.dst_hi
            && b.dst_lo <= self.dst_hi
            && self.src_lo <= b.src_hi
            && b.src_lo <= self.src_hi
            && self.proto_lo <= b.proto_hi
            && b.proto_lo <= self.proto_hi
            && self.port_lo <= b.port_hi
            && b.port_lo <= self.port_hi
    }
}

pub fn box_minus_v6(a: PolicyRangeKey128, b: PolicyRangeKey128) -> Vec<PolicyRangeKey128> {
    if !a.overlaps(&b) {
        return vec![a];
    }
    let mut out = Vec::with_capacity(8);
    if a.dst_lo < b.dst_lo {
        out.push(PolicyRangeKey128 { dst_hi: b.dst_lo - 1, ..a });
    }
    if b.dst_hi < a.dst_hi {
        out.push(PolicyRangeKey128 { dst_lo: b.dst_hi + 1, ..a });
    }
    let rd = PolicyRangeKey128 {
        dst_lo: a.dst_lo.max(b.dst_lo),
        dst_hi: a.dst_hi.min(b.dst_hi),
        ..a
    };
    if rd.src_lo < b.src_lo {
        out.push(PolicyRangeKey128 { src_hi: b.src_lo - 1, ..rd });
    }
    if b.src_hi < rd.src_hi {
        out.push(PolicyRangeKey128 { src_lo: b.src_hi + 1, ..rd });
    }
    let rs = PolicyRangeKey128 {
        src_lo: rd.src_lo.max(b.src_lo),
        src_hi: rd.src_hi.min(b.src_hi),
        ..rd
    };
    if rs.proto_lo < b.proto_lo {
        out.push(PolicyRangeKey128 { proto_hi: b.proto_lo - 1, ..rs });
    }
    if b.proto_hi < rs.proto_hi {
        out.push(PolicyRangeKey128 { proto_lo: b.proto_hi + 1, ..rs });
    }
    let rp = PolicyRangeKey128 {
        proto_lo: rs.proto_lo.max(b.proto_lo),
        proto_hi: rs.proto_hi.min(b.proto_hi),
        ..rs
    };
    if rp.port_lo < b.port_lo {
        out.push(PolicyRangeKey128 { port_hi: b.port_lo - 1, ..rp });
    }
    if b.port_hi < rp.port_hi {
        out.push(PolicyRangeKey128 { port_lo: b.port_hi + 1, ..rp });
    }
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolicyRule128 {
    pub tier: PolicyTier,
    pub direction: PolicyDirection,
    pub priority: u16,
    pub key: PolicyKey128,
    pub action: PolicyAction,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolicyRangeRule128 {
    pub tier: PolicyTier,
    pub direction: PolicyDirection,
    pub priority: u16,
    pub range: PolicyRangeKey128,
    pub action: PolicyAction,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PolicySnapshot128 {
    pub rules: Vec<PolicyRule128>,
    pub range_rules: Vec<PolicyRangeRule128>,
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
    pub admin_egress_ranges: Vec<(PolicyRangeKey128, PolicyAction)>,
    pub admin_ingress_ranges: Vec<(PolicyRangeKey128, PolicyAction)>,
    pub np_egress_ranges: Vec<(PolicyRangeKey128, PolicyAction)>,
    pub np_ingress_ranges: Vec<(PolicyRangeKey128, PolicyAction)>,
    pub baseline_egress_ranges: Vec<(PolicyRangeKey128, PolicyAction)>,
    pub baseline_ingress_ranges: Vec<(PolicyRangeKey128, PolicyAction)>,
    pub isolated_egress: Vec<u128>,
    pub isolated_ingress: Vec<u128>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolicyOp128 {
    AddRule(PolicyTier, PolicyDirection, PolicyKey128, PolicyAction),
    DelRule(PolicyTier, PolicyDirection, PolicyKey128),
    AddRange(PolicyTier, PolicyDirection, PolicyRangeKey128, PolicyAction),
    DelRange(PolicyTier, PolicyDirection, PolicyRangeKey128),
    AddIso(PolicyDirection, u128),
    DelIso(PolicyDirection, u128),
}

fn key_ord_v6(k: PolicyKey128) -> (u128, u128, u8, u16) {
    (k.dst_ip, k.src_ip, proto_ord(k.proto), k.dst_port)
}

fn lookup_tier_v6(
    exact: &[(PolicyKey128, PolicyAction)],
    ranges: &[(PolicyRangeKey128, PolicyAction)],
    key: &PolicyKey128,
) -> Option<PolicyAction> {
    if let Some((_, a)) = exact.iter().find(|(k, _)| k == key) {
        return Some(*a);
    }
    ranges.iter().find(|(r, _)| r.matches(key)).map(|(_, a)| *a)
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
        for r in &snap.range_rules {
            if r.tier == tier && r.direction == dir && r.range.matches(key) {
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

fn compile_range_bucket_v6(
    mut rules: Vec<(u16, PolicyRangeKey128, PolicyAction)>,
) -> Vec<(PolicyRangeKey128, PolicyAction)> {
    if rules.is_empty() {
        return Vec::new();
    }
    rules.sort_by(|a, b| (a.0, action_rank(a.2), a.1).cmp(&(b.0, action_rank(b.2), b.1)));
    let mut seen: Vec<PolicyRangeKey128> = Vec::with_capacity(rules.len());
    let mut out: Vec<(PolicyRangeKey128, PolicyAction)> = Vec::new();
    for (_, range, action) in rules {
        let mut pieces = vec![range];
        for &blocker in &seen {
            if pieces.is_empty() {
                break;
            }
            let mut next = Vec::with_capacity(pieces.len());
            for p in pieces {
                next.extend(box_minus_v6(p, blocker));
            }
            pieces = next;
        }
        seen.push(range);
        if action != PolicyAction::Pass {
            for p in pieces {
                out.push((p, action));
            }
        }
    }
    out
}

pub fn compile_policy_v6(snap: &PolicySnapshot128) -> PolicyTable128 {
    type TierMap = BTreeMap<(u128, u128, u8, u16), (u16, PolicyKey128, PolicyAction)>;
    let mut maps: [TierMap; 6] = Default::default();
    for r in &snap.rules {
        let idx = tier_idx(r.tier, r.direction);
        let ko = key_ord_v6(r.key);
        match maps[idx].get(&ko) {
            Some(&(bp, _, ba)) if !rule_better(r.priority, r.action, bp, ba) => {}
            _ => {
                maps[idx].insert(ko, (r.priority, r.key, r.action));
            }
        }
    }
    let mut range_buckets: [Vec<(u16, PolicyRangeKey128, PolicyAction)>; 6] = Default::default();
    for r in &snap.range_rules {
        range_buckets[tier_idx(r.tier, r.direction)].push((r.priority, r.range, r.action));
    }
    if !snap.range_rules.is_empty() {
        for idx in 0..6 {
            if range_buckets[idx].is_empty() {
                continue;
            }
            let mut pass_blockers = Vec::new();
            for (bp, k, ba) in maps[idx].values_mut() {
                let mut best_p = *bp;
                let mut best_a = *ba;
                for &(rp, rr, ra) in &range_buckets[idx] {
                    if rr.matches(k) && rule_better(rp, ra, best_p, best_a) {
                        best_p = rp;
                        best_a = ra;
                    }
                }
                *bp = best_p;
                *ba = best_a;
                if best_a == PolicyAction::Pass {
                    pass_blockers.push((best_p, PolicyRangeKey128::singleton(k), PolicyAction::Pass));
                }
            }
            range_buckets[idx].extend(pass_blockers);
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
    let [aer, air, ner, nir, ber, bir] = range_buckets;
    let iso_e: BTreeSet<u128> = snap.isolated_egress.iter().copied().collect();
    let iso_i: BTreeSet<u128> = snap.isolated_ingress.iter().copied().collect();
    PolicyTable128 {
        admin_egress: finish(ae),
        admin_ingress: finish(ai),
        np_egress: finish(ne),
        np_ingress: finish(ni),
        baseline_egress: finish(be),
        baseline_ingress: finish(bi),
        admin_egress_ranges: compile_range_bucket_v6(aer),
        admin_ingress_ranges: compile_range_bucket_v6(air),
        np_egress_ranges: compile_range_bucket_v6(ner),
        np_ingress_ranges: compile_range_bucket_v6(nir),
        baseline_egress_ranges: compile_range_bucket_v6(ber),
        baseline_ingress_ranges: compile_range_bucket_v6(bir),
        isolated_egress: iso_e.into_iter().collect(),
        isolated_ingress: iso_i.into_iter().collect(),
    }
}

pub fn eval_policy_dir_nft_v6(
    tbl: &PolicyTable128,
    dir: PolicyDirection,
    key: &PolicyKey128,
) -> PolicyAction {
    let (admin, admin_r, np, np_r, base, base_r, iso) = match dir {
        PolicyDirection::Egress => (
            &tbl.admin_egress,
            &tbl.admin_egress_ranges,
            &tbl.np_egress,
            &tbl.np_egress_ranges,
            &tbl.baseline_egress,
            &tbl.baseline_egress_ranges,
            &tbl.isolated_egress,
        ),
        PolicyDirection::Ingress => (
            &tbl.admin_ingress,
            &tbl.admin_ingress_ranges,
            &tbl.np_ingress,
            &tbl.np_ingress_ranges,
            &tbl.baseline_ingress,
            &tbl.baseline_ingress_ranges,
            &tbl.isolated_ingress,
        ),
    };
    if let Some(a) = lookup_tier_v6(admin, admin_r, key) {
        if a != PolicyAction::Pass {
            return a;
        }
    }
    if let Some(a) = lookup_tier_v6(np, np_r, key) {
        if a != PolicyAction::Pass {
            return a;
        }
    }
    if is_isolated_v6(iso, dir, key) {
        return PolicyAction::Deny;
    }
    if let Some(a) = lookup_tier_v6(base, base_r, key) {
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
    for (tier, dir, o_vec, n_vec) in [
        (PolicyTier::Admin, PolicyDirection::Egress, &old.admin_egress_ranges, &new.admin_egress_ranges),
        (PolicyTier::Admin, PolicyDirection::Ingress, &old.admin_ingress_ranges, &new.admin_ingress_ranges),
        (PolicyTier::NetworkPolicy, PolicyDirection::Egress, &old.np_egress_ranges, &new.np_egress_ranges),
        (PolicyTier::NetworkPolicy, PolicyDirection::Ingress, &old.np_ingress_ranges, &new.np_ingress_ranges),
        (PolicyTier::Baseline, PolicyDirection::Egress, &old.baseline_egress_ranges, &new.baseline_egress_ranges),
        (PolicyTier::Baseline, PolicyDirection::Ingress, &old.baseline_ingress_ranges, &new.baseline_ingress_ranges),
    ] {
        let o_map: BTreeMap<_, _> = o_vec.iter().copied().collect();
        let n_map: BTreeMap<_, _> = n_vec.iter().copied().collect();
        for &(r, a) in o_vec {
            if n_map.get(&r) != Some(&a) {
                ops.push(PolicyOp128::DelRange(tier, dir, r));
            }
        }
        for &(r, a) in n_vec {
            if o_map.get(&r) != Some(&a) {
                ops.push(PolicyOp128::AddRange(tier, dir, r, a));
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
            PolicyOp128::AddRange(tier, dir, r, a) => {
                let v = match (tier, dir) {
                    (PolicyTier::Admin, PolicyDirection::Egress) => &mut out.admin_egress_ranges,
                    (PolicyTier::Admin, PolicyDirection::Ingress) => &mut out.admin_ingress_ranges,
                    (PolicyTier::NetworkPolicy, PolicyDirection::Egress) => &mut out.np_egress_ranges,
                    (PolicyTier::NetworkPolicy, PolicyDirection::Ingress) => &mut out.np_ingress_ranges,
                    (PolicyTier::Baseline, PolicyDirection::Egress) => &mut out.baseline_egress_ranges,
                    (PolicyTier::Baseline, PolicyDirection::Ingress) => &mut out.baseline_ingress_ranges,
                };
                v.retain(|(er, _)| er != &r);
                v.push((r, a));
            }
            PolicyOp128::DelRange(tier, dir, r) => {
                let v = match (tier, dir) {
                    (PolicyTier::Admin, PolicyDirection::Egress) => &mut out.admin_egress_ranges,
                    (PolicyTier::Admin, PolicyDirection::Ingress) => &mut out.admin_ingress_ranges,
                    (PolicyTier::NetworkPolicy, PolicyDirection::Egress) => &mut out.np_egress_ranges,
                    (PolicyTier::NetworkPolicy, PolicyDirection::Ingress) => &mut out.np_ingress_ranges,
                    (PolicyTier::Baseline, PolicyDirection::Egress) => &mut out.baseline_egress_ranges,
                    (PolicyTier::Baseline, PolicyDirection::Ingress) => &mut out.baseline_ingress_ranges,
                };
                v.retain(|(er, _)| er != &r);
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
            range_rules: vec![],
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
            range_rules: vec![],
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

    #[test]
    fn disjoint_4d_ranges_pass_holes_and_exact_interaction_match_spec() {
        let pod = 0x0a_c8_02_02; // 10.200.2.2
        let src_in = 0x0a_c8_01_02; // 10.200.1.2 (in 10.200.1.0/24)
        let src_out = 0x0a_c8_09_02; // 10.200.9.2
        let k80 = PolicyKey { dst_ip: pod, src_ip: src_in, proto: Proto::Tcp, dst_port: 80 };
        let k81 = PolicyKey { dst_ip: pod, src_ip: src_in, proto: Proto::Tcp, dst_port: 81 };
        let k82 = PolicyKey { dst_ip: pod, src_ip: src_in, proto: Proto::Tcp, dst_port: 82 };
        let k_out80 = PolicyKey { dst_ip: pod, src_ip: src_out, proto: Proto::Tcp, dst_port: 80 };

        let snap = PolicySnapshot {
            rules: vec![
                // Lower-priority exact Accept on :81 MUST lose to Admin prio 5 Deny range 80-81
                PolicyRule { tier: PolicyTier::Admin, direction: PolicyDirection::Ingress, priority: 20, key: k81, action: PolicyAction::Accept },
                // Higher-priority exact Pass on :80 MUST punch a hole in Admin prio 5 Deny 80-81 -> delegates to NP Accept!
                PolicyRule { tier: PolicyTier::Admin, direction: PolicyDirection::Ingress, priority: 1, key: k80, action: PolicyAction::Pass },
                PolicyRule { tier: PolicyTier::NetworkPolicy, direction: PolicyDirection::Ingress, priority: 0, key: k80, action: PolicyAction::Accept },
            ],
            range_rules: vec![
                // Admin prio 5: Deny 10.200.1.0/24 TCP 80..=81
                PolicyRangeRule {
                    tier: PolicyTier::Admin,
                    direction: PolicyDirection::Ingress,
                    priority: 5,
                    range: PolicyRangeKey { dst_lo: pod, dst_hi: pod, src_lo: 0x0a_c8_01_00, src_hi: 0x0a_c8_01_ff, proto_lo: 6, proto_hi: 6, port_lo: 80, port_hi: 81 },
                    action: PolicyAction::Deny,
                },
                // Admin prio 10: Accept 0.0.0.0/0 wildcard proto/port
                PolicyRangeRule {
                    tier: PolicyTier::Admin,
                    direction: PolicyDirection::Ingress,
                    priority: 10,
                    range: PolicyRangeKey { dst_lo: pod, dst_hi: pod, src_lo: 0, src_hi: u32::MAX, proto_lo: 0, proto_hi: 255, port_lo: 0, port_hi: 65535 },
                    action: PolicyAction::Accept,
                },
            ],
            isolated_egress: vec![],
            isolated_ingress: vec![pod],
        };
        let tbl = compile_policy(&snap);
        // Verify all emitted range boxes are pairwise disjoint!
        for i in 0..tbl.admin_ingress_ranges.len() {
            for j in (i + 1)..tbl.admin_ingress_ranges.len() {
                assert!(!tbl.admin_ingress_ranges[i].0.overlaps(&tbl.admin_ingress_ranges[j].0));
            }
        }
        for k in [k80, k81, k82, k_out80] {
            assert_eq!(eval_policy_nft(&tbl, &k), eval_policy_spec(&snap, &k));
        }
        assert_eq!(eval_policy_nft(&tbl, &k80), PolicyAction::Accept);
        assert_eq!(eval_policy_nft(&tbl, &k81), PolicyAction::Deny);
        assert_eq!(eval_policy_nft(&tbl, &k82), PolicyAction::Accept);
        assert_eq!(eval_policy_nft(&tbl, &k_out80), PolicyAction::Accept);
    }
}
