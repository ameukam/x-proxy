#![no_std]

extern crate alloc;
pub mod dual_stack;
pub mod policy;
pub mod verified;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

pub use verified::{
    cidr_contains, cidr_v6_contains, ipv6_le, is_external_src, is_external_src_v6, needs_masq,
    needs_masq_v6, select_endpoints_slice, select_ring_slot, source_allowed, to_target, Cidr,
    CidrV6, Endpoint, IpAddr, Port, Proto, SessionAffinity, Target, TrafficPolicy,
};
pub use dual_stack::{
    apply_affinity_ops_v6, apply_batch_v6, compile_v6, eval_nft_stateful_v6,
    plan_affinity_deletes_v6, plan_conntrack_flushes_v6, plan_diff_v6, prune_affinity_v6,
    AffinityCache128, AffinityKey128, Cidr128, ClusterSnapshot128, ConntrackFlush128, Endpoint128,
    IpAddr128, NetlinkOp128, NftTable128, Packet128, PathKey128, RingKey128, RoutingOutcome128,
    ServiceKey128, ServiceSpec128, Target128,
};
pub use policy::{
    action_rank, apply_policy_batch, apply_policy_batch_v6, box_minus, box_minus_v6,
    compile_policy, compile_policy_v6, eval_policy_dir_nft, eval_policy_dir_nft_v6,
    eval_policy_dir_spec, eval_policy_dir_spec_v6, eval_policy_nft, eval_policy_nft_v6,
    eval_policy_spec, eval_policy_spec_v6, plan_policy_diff, plan_policy_diff_v6, proto_to_u8,
    PolicyAction, PolicyDirection, PolicyKey, PolicyKey128, PolicyOp, PolicyOp128, PolicyRangeKey,
    PolicyRangeKey128, PolicyRangeRule, PolicyRangeRule128, PolicyRule, PolicyRule128,
    PolicySnapshot, PolicySnapshot128, PolicyTable, PolicyTable128, PolicyTier,
};
impl Cidr {
    pub fn contains(&self, ip: IpAddr) -> bool {
        cidr_contains(self, ip)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServiceKey {
    pub vip: IpAddr,
    pub proto: Proto,
    pub port: Port,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PathKey {
    pub key: ServiceKey,
    pub is_external: bool,
}

/// Real `nf_tables` global `@affinity` map key: `(ip saddr, ip daddr, l4proto, th dport)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffinityKey {
    pub key: ServiceKey,
    pub src_ip: IpAddr,
}


#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ServiceSpec {
    pub key: ServiceKey,
    pub cluster_ip: IpAddr,
    pub external_policy: TrafficPolicy,
    pub internal_policy: TrafficPolicy,
    pub session_affinity: SessionAffinity,
    pub source_ranges: Vec<Cidr>,
    pub endpoints: Vec<Endpoint>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClusterSnapshot {
    pub services: Vec<ServiceSpec>,
    pub service_cidrs: Vec<Cidr>,
    pub pod_cidrs: Vec<Cidr>,
}

/// Real IP + L4 packet header (external vs internal determined from `pod_cidrs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Packet {
    pub src_ip: IpAddr,
    pub dst_ip: IpAddr,
    pub proto: Proto,
    pub dst_port: Port,
}

impl Packet {
    pub fn service_key(&self) -> ServiceKey {
        ServiceKey {
            vip: self.dst_ip,
            proto: self.proto,
            port: self.dst_port,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RoutingOutcome {
    Dnat {
        ep_ip: IpAddr,
        ep_port: Port,
        masq: bool,
    },
    Drop,
    Reject,
    Pass,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RingKey {
    pub path: PathKey,
    pub slot: u32,
}

pub type AffinityCache = Vec<(AffinityKey, Target)>;

/// Netfilter base chain priorities matching KEP-3866 and `spec/lean/XProxy/NftablesSem.lean`.
pub const PRIO_FIREWALL: i32 = -110;
pub const PRIO_DNAT: i32 = -100;
pub const PRIO_FILTER: i32 = 0;
pub const PRIO_SRCNAT: i32 = 100;

/// Flattened O(1)-set `nf_tables` table representation.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NftTable {
    pub firewall_ranges: Vec<(ServiceKey, Vec<Cidr>)>,
    pub affinity_timeout_map: Vec<(PathKey, u32)>,
    pub single_ep_map: Vec<(PathKey, Target)>,
    pub dispatch_vmap: Vec<(PathKey, u32)>,
    pub ep_ring_map: Vec<(RingKey, Target)>,
    pub no_ep_drop_set: Vec<PathKey>,
    pub no_ep_reject_set: Vec<PathKey>,
    pub cluster_ips_set: Vec<IpAddr>,
    pub service_cidrs_set: Vec<Cidr>,
    pub pod_cidrs_set: Vec<Cidr>,
    pub lb_chains: Vec<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NetlinkOp {
    AddFirewall(ServiceKey, Vec<Cidr>),
    DelFirewall(ServiceKey),
    AddAffinityTimeout(PathKey, u32),
    DelAffinityTimeout(PathKey),
    DelAffinityElem(AffinityKey),
    AddSingleEp(PathKey, Target),
    DelSingleEp(PathKey),
    AddDispatch(PathKey, u32),
    DelDispatch(PathKey),
    AddRingElem(RingKey, Target),
    DelRingElem(RingKey),
    AddNoEpDrop(PathKey),
    DelNoEpDrop(PathKey),
    AddNoEpReject(PathKey),
    DelNoEpReject(PathKey),
    AddClusterIp(IpAddr),
    DelClusterIp(IpAddr),
    AddServiceCidr(Cidr),
    DelServiceCidr(Cidr),
    AddPodCidr(Cidr),
    DelPodCidr(Cidr),
    AddLbChain(u32),
    DelLbChain(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConntrackFlush {
    pub service: ServiceKey,
    pub ep_ip: IpAddr,
    pub ep_port: Port,
}

fn active_policy(svc: &ServiceSpec, is_external: bool) -> TrafficPolicy {
    verified::active_policy(svc.external_policy, svc.internal_policy, is_external)
}

fn affinity_timeout_of(svc: &ServiceSpec) -> Option<u32> {
    verified::affinity_timeout_of(svc.session_affinity)
}

pub fn select_endpoints(svc: &ServiceSpec, is_external: bool) -> Vec<Endpoint> {
    select_endpoints_slice(&svc.endpoints, active_policy(svc, is_external))
}

fn push_unique<T: PartialEq>(list: &mut Vec<T>, item: T) {
    if !list.iter().any(|x| x == &item) {
        list.push(item);
    }
}

fn upsert_map<K: PartialEq, V>(map: &mut Vec<(K, V)>, key: K, val: V) {
    // Front-insertion mirrors `XProxy.upsertMap` semantics (`(k, v) :: removeMap m k`).
    map.retain(|(k, _)| k != &key);
    map.insert(0, (key, val));
}

fn remove_map<K: PartialEq, V>(map: &mut Vec<(K, V)>, key: &K) {
    map.retain(|(k, _)| k != key);
}

pub fn lookup_map<'a, K: PartialEq, V>(map: &'a [(K, V)], key: &K) -> Option<&'a V> {
    map.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

/// Control-plane helper used by `prune_affinity` (never executed in kernel dataplane).
pub fn target_valid_in_table(tbl: &NftTable, pk: &PathKey, target: &Target) -> bool {
    if let Some(t) = lookup_map(&tbl.single_ep_map, pk) {
        return t == target;
    }
    if let Some(&k) = lookup_map(&tbl.dispatch_vmap, pk) {
        for slot in 0..k {
            if lookup_map(&tbl.ep_ring_map, &RingKey { path: *pk, slot }) == Some(target) {
                return true;
            }
        }
    }
    false
}

/// Userspace reconciliation cleanup removing stale/disabled `@affinity` entries so
/// the kernel dataplane performs a blind O(1) lookup with zero secondary scans.
pub fn prune_affinity(tbl: &NftTable, aff: &[(AffinityKey, Target)]) -> AffinityCache {
    aff.iter()
        .copied()
        .filter(|(ak, t)| {
            let pk = PathKey {
                key: ak.key,
                is_external: is_external_src(&tbl.pod_cidrs_set, ak.src_ip),
            };
            lookup_map(&tbl.affinity_timeout_map, &pk).is_some()
                && target_valid_in_table(tbl, &pk, t)
        })
        .collect()
}

/// Plans atomic `DelAffinityElem` netlink operations for every stale/disabled entry in `aff`.
/// These operations commit inside the same `NFNL_MSG_BATCH` transaction as DNAT updates.
pub fn plan_affinity_deletes(new_tbl: &NftTable, aff: &[(AffinityKey, Target)]) -> Vec<NetlinkOp> {
    let mut stale_keys: Vec<AffinityKey> = Vec::new();
    for (ak, t) in aff {
        let pk = PathKey {
            key: ak.key,
            is_external: is_external_src(&new_tbl.pod_cidrs_set, ak.src_ip),
        };
        let still_valid = lookup_map(&new_tbl.affinity_timeout_map, &pk).is_some()
            && target_valid_in_table(new_tbl, &pk, t);
        if !still_valid {
            push_unique(&mut stale_keys, *ak);
        }
    }
    stale_keys
        .into_iter()
        .map(NetlinkOp::DelAffinityElem)
        .collect()
}

/// Applies `DelAffinityElem` netlink ops to a dynamic `@affinity` cache.
pub fn apply_affinity_ops(aff: &[(AffinityKey, Target)], ops: &[NetlinkOp]) -> AffinityCache {
    let mut out = aff.to_vec();
    for op in ops {
        if let NetlinkOp::DelAffinityElem(ak) = op {
            out.retain(|(k, _)| k != ak);
        }
    }
    out
}

fn proto_ord(p: Proto) -> u8 {
    match p {
        Proto::Tcp => 0,
        Proto::Udp => 1,
        Proto::Sctp => 2,
    }
}

fn sk_ord(k: ServiceKey) -> (u32, u8, u16) {
    (k.vip, proto_ord(k.proto), k.port)
}

fn pk_ord(p: PathKey) -> (u32, u8, u16, bool) {
    (p.key.vip, proto_ord(p.key.proto), p.key.port, p.is_external)
}

fn rk_ord(r: RingKey) -> (u32, u8, u16, bool, u32) {
    (
        r.path.key.vip,
        proto_ord(r.path.key.proto),
        r.path.key.port,
        r.path.is_external,
        r.slot,
    )
}

fn cidr_ord(c: Cidr) -> (u32, u32) {
    (c.base, c.size)
}

/// Compiles a Kubernetes cluster snapshot into the O(1)-set flattened `nf_tables` IR in O(N log N).
pub fn compile(snap: &ClusterSnapshot) -> NftTable {
    let mut tbl = NftTable::default();

    let mut seen_svc_cidrs = BTreeSet::new();
    for &cidr in &snap.service_cidrs {
        if seen_svc_cidrs.insert(cidr_ord(cidr)) {
            tbl.service_cidrs_set.push(cidr);
        }
    }
    let mut seen_pod_cidrs = BTreeSet::new();
    for &cidr in &snap.pod_cidrs {
        if seen_pod_cidrs.insert(cidr_ord(cidr)) {
            tbl.pod_cidrs_set.push(cidr);
        }
    }

    let mut seen_cluster_ips = BTreeSet::new();
    let mut seen_lb_chains = BTreeSet::new();
    let mut fw_map: BTreeMap<(u32, u8, u16), (ServiceKey, Vec<Cidr>)> = BTreeMap::new();
    let mut aff_map: BTreeMap<(u32, u8, u16, bool), (PathKey, u32)> = BTreeMap::new();
    let mut single_map: BTreeMap<(u32, u8, u16, bool), (PathKey, Target)> = BTreeMap::new();
    let mut disp_map: BTreeMap<(u32, u8, u16, bool), (PathKey, u32)> = BTreeMap::new();
    let mut ring_map: BTreeMap<(u32, u8, u16, bool, u32), (RingKey, Target)> = BTreeMap::new();
    let mut seen_no_ep_drop = BTreeSet::new();
    let mut seen_no_ep_reject = BTreeSet::new();

    for svc in &snap.services {
        if seen_cluster_ips.insert(svc.cluster_ip) {
            tbl.cluster_ips_set.push(svc.cluster_ip);
        }
        if !svc.source_ranges.is_empty() {
            fw_map.insert(sk_ord(svc.key), (svc.key, svc.source_ranges.clone()));
        }

        for is_external in [false, true] {
            let path = PathKey {
                key: svc.key,
                is_external,
            };
            let pko = pk_ord(path);
            let eps = select_endpoints(svc, is_external);
            if !eps.is_empty() {
                if let Some(timeout) = affinity_timeout_of(svc) {
                    aff_map.insert(pko, (path, timeout));
                }
            }
            match eps.as_slice() {
                [] => {
                    if active_policy(svc, is_external) == TrafficPolicy::Local {
                        if seen_no_ep_drop.insert(pko) {
                            tbl.no_ep_drop_set.push(path);
                        }
                    } else if seen_no_ep_reject.insert(pko) {
                        tbl.no_ep_reject_set.push(path);
                    }
                }
                [ep] => {
                    single_map.insert(pko, (path, to_target(*ep)));
                }
                many => {
                    let k = many.len() as u32;
                    if seen_lb_chains.insert(k) {
                        tbl.lb_chains.push(k);
                    }
                    disp_map.insert(pko, (path, k));
                    for (idx, ep) in many.iter().enumerate() {
                        let rk = RingKey {
                            path,
                            slot: idx as u32,
                        };
                        ring_map.insert(rk_ord(rk), (rk, to_target(*ep)));
                    }
                }
            }
        }
    }

    tbl.firewall_ranges = fw_map.into_values().collect();
    tbl.affinity_timeout_map = aff_map.into_values().collect();
    tbl.single_ep_map = single_map.into_values().collect();
    tbl.dispatch_vmap = disp_map.into_values().collect();
    tbl.ep_ring_map = ring_map.into_values().collect();
    tbl
}

/// Faithful `nf_tables` dataplane evaluator matching `XProxy.evalNftStateful`:
/// performs a blind O(1) lookup in `@affinity` keyed by `(ServiceKey, src_ip)`
/// with zero in-dataplane ring scans (relying on control-plane `prune_affinity`).
pub fn eval_nft_stateful(
    tbl: &NftTable,
    aff: &[(AffinityKey, Target)],
    rng: u32,
    pkt: &Packet,
) -> (RoutingOutcome, AffinityCache) {
    let sk = pkt.service_key();
    let is_ext = is_external_src(&tbl.pod_cidrs_set, pkt.src_ip);
    let pk = PathKey {
        key: sk,
        is_external: is_ext,
    };
    let ak = AffinityKey {
        key: sk,
        src_ip: pkt.src_ip,
    };
    let next_aff = |target: Target| -> AffinityCache {
        let mut out = aff.to_vec();
        if lookup_map(&tbl.affinity_timeout_map, &pk).is_some() {
            upsert_map(&mut out, ak, target);
        }
        out
    };

    // 1. Pre-DNAT firewall (PRIO_FIREWALL)
    if is_ext {
        if let Some(ranges) = lookup_map(&tbl.firewall_ranges, &sk) {
            if !source_allowed(ranges, pkt.src_ip) {
                return (RoutingOutcome::Drop, aff.to_vec());
            }
        }
    }

    // 2a. Blind O(1) global @affinity lookup (PRIO_DNAT)
    if lookup_map(&tbl.affinity_timeout_map, &pk).is_some() {
        if let Some(&cached) = lookup_map(aff, &ak) {
            return (
                RoutingOutcome::Dnat {
                    ep_ip: cached.ep_ip,
                    ep_port: cached.ep_port,
                    masq: needs_masq(pkt.src_ip, is_ext, cached.ep_ip, cached.ep_is_local),
                },
                aff.to_vec(),
            );
        }
    }

    // 2b. Service DNAT (PRIO_DNAT)
    if let Some(&target) = lookup_map(&tbl.single_ep_map, &pk) {
        return (
            RoutingOutcome::Dnat {
                ep_ip: target.ep_ip,
                ep_port: target.ep_port,
                masq: needs_masq(pkt.src_ip, is_ext, target.ep_ip, target.ep_is_local),
            },
            next_aff(target),
        );
    }
    if let Some(&k) = lookup_map(&tbl.dispatch_vmap, &pk) {
        if tbl.lb_chains.contains(&k) {
            if let Some(slot) = select_ring_slot(rng, k) {
                if let Some(&target) = lookup_map(&tbl.ep_ring_map, &RingKey { path: pk, slot }) {
                    return (
                        RoutingOutcome::Dnat {
                            ep_ip: target.ep_ip,
                            ep_port: target.ep_port,
                            masq: needs_masq(pkt.src_ip, is_ext, target.ep_ip, target.ep_is_local),
                        },
                        next_aff(target),
                    );
                }
            }
            return (RoutingOutcome::Drop, aff.to_vec());
        }
        return (RoutingOutcome::Drop, aff.to_vec());
    }

    // 3. Filter hooks (PRIO_FILTER)
    if tbl.no_ep_drop_set.contains(&pk) {
        return (RoutingOutcome::Drop, aff.to_vec());
    }
    if tbl.no_ep_reject_set.contains(&pk) {
        return (RoutingOutcome::Reject, aff.to_vec());
    }
    if tbl.cluster_ips_set.contains(&pkt.dst_ip) {
        return (RoutingOutcome::Reject, aff.to_vec());
    }
    if tbl.service_cidrs_set.iter().any(|c| c.contains(pkt.dst_ip)) {
        return (RoutingOutcome::Drop, aff.to_vec());
    }

    (RoutingOutcome::Pass, aff.to_vec())
}

pub fn eval_nft(tbl: &NftTable, rng: u32, pkt: &Packet) -> RoutingOutcome {
    eval_nft_stateful(tbl, &[], rng, pkt).0
}

/// Computes minimal ordered netlink mutations transforming `old_tbl` into `new_tbl` in O(N log N).
pub fn plan_diff(old_tbl: &NftTable, new_tbl: &NftTable) -> Vec<NetlinkOp> {
    let mut ops = Vec::new();

    let old_lb: BTreeSet<u32> = old_tbl.lb_chains.iter().copied().collect();
    let new_lb: BTreeSet<u32> = new_tbl.lb_chains.iter().copied().collect();
    for &k in &new_tbl.lb_chains {
        if !old_lb.contains(&k) {
            ops.push(NetlinkOp::AddLbChain(k));
        }
    }

    let old_ring: BTreeMap<_, _> = old_tbl
        .ep_ring_map
        .iter()
        .map(|(rk, t)| (rk_ord(*rk), t))
        .collect();
    let new_ring: BTreeMap<_, _> = new_tbl
        .ep_ring_map
        .iter()
        .map(|(rk, t)| (rk_ord(*rk), t))
        .collect();
    for (rk, target) in &new_tbl.ep_ring_map {
        if old_ring.get(&rk_ord(*rk)) != Some(&target) {
            ops.push(NetlinkOp::AddRingElem(*rk, *target));
        }
    }

    let old_fw: BTreeMap<_, _> = old_tbl
        .firewall_ranges
        .iter()
        .map(|(k, r)| (sk_ord(*k), r))
        .collect();
    let new_fw: BTreeMap<_, _> = new_tbl
        .firewall_ranges
        .iter()
        .map(|(k, r)| (sk_ord(*k), r))
        .collect();
    for (k, _) in &old_tbl.firewall_ranges {
        if !new_fw.contains_key(&sk_ord(*k)) {
            ops.push(NetlinkOp::DelFirewall(*k));
        }
    }
    for (k, ranges) in &new_tbl.firewall_ranges {
        if old_fw.get(&sk_ord(*k)) != Some(&ranges) {
            ops.push(NetlinkOp::AddFirewall(*k, ranges.clone()));
        }
    }

    let old_aff: BTreeMap<_, _> = old_tbl
        .affinity_timeout_map
        .iter()
        .map(|(k, v)| (pk_ord(*k), v))
        .collect();
    let new_aff: BTreeMap<_, _> = new_tbl
        .affinity_timeout_map
        .iter()
        .map(|(k, v)| (pk_ord(*k), v))
        .collect();
    for (k, _) in &old_tbl.affinity_timeout_map {
        if !new_aff.contains_key(&pk_ord(*k)) {
            ops.push(NetlinkOp::DelAffinityTimeout(*k));
        }
    }
    for (k, v) in &new_tbl.affinity_timeout_map {
        if old_aff.get(&pk_ord(*k)) != Some(&v) {
            ops.push(NetlinkOp::AddAffinityTimeout(*k, *v));
        }
    }

    let old_se: BTreeMap<_, _> = old_tbl
        .single_ep_map
        .iter()
        .map(|(k, v)| (pk_ord(*k), v))
        .collect();
    let new_se: BTreeMap<_, _> = new_tbl
        .single_ep_map
        .iter()
        .map(|(k, v)| (pk_ord(*k), v))
        .collect();
    for (k, _) in &old_tbl.single_ep_map {
        if !new_se.contains_key(&pk_ord(*k)) {
            ops.push(NetlinkOp::DelSingleEp(*k));
        }
    }
    for (k, v) in &new_tbl.single_ep_map {
        if old_se.get(&pk_ord(*k)) != Some(&v) {
            ops.push(NetlinkOp::AddSingleEp(*k, *v));
        }
    }

    let old_dp: BTreeMap<_, _> = old_tbl
        .dispatch_vmap
        .iter()
        .map(|(k, v)| (pk_ord(*k), v))
        .collect();
    let new_dp: BTreeMap<_, _> = new_tbl
        .dispatch_vmap
        .iter()
        .map(|(k, v)| (pk_ord(*k), v))
        .collect();
    for (k, _) in &old_tbl.dispatch_vmap {
        if !new_dp.contains_key(&pk_ord(*k)) {
            ops.push(NetlinkOp::DelDispatch(*k));
        }
    }
    for (k, v) in &new_tbl.dispatch_vmap {
        if old_dp.get(&pk_ord(*k)) != Some(&v) {
            ops.push(NetlinkOp::AddDispatch(*k, *v));
        }
    }

    let old_nd: BTreeSet<_> = old_tbl.no_ep_drop_set.iter().map(|p| pk_ord(*p)).collect();
    let new_nd: BTreeSet<_> = new_tbl.no_ep_drop_set.iter().map(|p| pk_ord(*p)).collect();
    for p in &old_tbl.no_ep_drop_set {
        if !new_nd.contains(&pk_ord(*p)) {
            ops.push(NetlinkOp::DelNoEpDrop(*p));
        }
    }
    for p in &new_tbl.no_ep_drop_set {
        if !old_nd.contains(&pk_ord(*p)) {
            ops.push(NetlinkOp::AddNoEpDrop(*p));
        }
    }

    let old_nr: BTreeSet<_> = old_tbl
        .no_ep_reject_set
        .iter()
        .map(|p| pk_ord(*p))
        .collect();
    let new_nr: BTreeSet<_> = new_tbl
        .no_ep_reject_set
        .iter()
        .map(|p| pk_ord(*p))
        .collect();
    for p in &old_tbl.no_ep_reject_set {
        if !new_nr.contains(&pk_ord(*p)) {
            ops.push(NetlinkOp::DelNoEpReject(*p));
        }
    }
    for p in &new_tbl.no_ep_reject_set {
        if !old_nr.contains(&pk_ord(*p)) {
            ops.push(NetlinkOp::AddNoEpReject(*p));
        }
    }

    let old_ci: BTreeSet<u32> = old_tbl.cluster_ips_set.iter().copied().collect();
    let new_ci: BTreeSet<u32> = new_tbl.cluster_ips_set.iter().copied().collect();
    for ip in &old_tbl.cluster_ips_set {
        if !new_ci.contains(ip) {
            ops.push(NetlinkOp::DelClusterIp(*ip));
        }
    }
    for ip in &new_tbl.cluster_ips_set {
        if !old_ci.contains(ip) {
            ops.push(NetlinkOp::AddClusterIp(*ip));
        }
    }

    let old_sc: BTreeSet<_> = old_tbl
        .service_cidrs_set
        .iter()
        .map(|c| cidr_ord(*c))
        .collect();
    let new_sc: BTreeSet<_> = new_tbl
        .service_cidrs_set
        .iter()
        .map(|c| cidr_ord(*c))
        .collect();
    for c in &old_tbl.service_cidrs_set {
        if !new_sc.contains(&cidr_ord(*c)) {
            ops.push(NetlinkOp::DelServiceCidr(*c));
        }
    }
    for c in &new_tbl.service_cidrs_set {
        if !old_sc.contains(&cidr_ord(*c)) {
            ops.push(NetlinkOp::AddServiceCidr(*c));
        }
    }

    let old_pc: BTreeSet<_> = old_tbl
        .pod_cidrs_set
        .iter()
        .map(|c| cidr_ord(*c))
        .collect();
    let new_pc: BTreeSet<_> = new_tbl
        .pod_cidrs_set
        .iter()
        .map(|c| cidr_ord(*c))
        .collect();
    for c in &old_tbl.pod_cidrs_set {
        if !new_pc.contains(&cidr_ord(*c)) {
            ops.push(NetlinkOp::DelPodCidr(*c));
        }
    }
    for c in &new_tbl.pod_cidrs_set {
        if !old_pc.contains(&cidr_ord(*c)) {
            ops.push(NetlinkOp::AddPodCidr(*c));
        }
    }

    for (rk, _) in &old_tbl.ep_ring_map {
        if !new_ring.contains_key(&rk_ord(*rk)) {
            ops.push(NetlinkOp::DelRingElem(*rk));
        }
    }
    for &k in &old_tbl.lb_chains {
        if !new_lb.contains(&k) {
            ops.push(NetlinkOp::DelLbChain(k));
        }
    }

    ops
}

pub fn apply_batch(tbl: &NftTable, ops: &[NetlinkOp]) -> NftTable {
    let mut out = tbl.clone();
    for op in ops {
        match op {
            NetlinkOp::AddFirewall(k, r) => upsert_map(&mut out.firewall_ranges, *k, r.clone()),
            NetlinkOp::DelFirewall(k) => remove_map(&mut out.firewall_ranges, k),
            NetlinkOp::AddAffinityTimeout(k, t) => upsert_map(&mut out.affinity_timeout_map, *k, *t),
            NetlinkOp::DelAffinityTimeout(k) => remove_map(&mut out.affinity_timeout_map, k),
            NetlinkOp::DelAffinityElem(_) => {}
            NetlinkOp::AddSingleEp(k, t) => upsert_map(&mut out.single_ep_map, *k, *t),
            NetlinkOp::DelSingleEp(k) => remove_map(&mut out.single_ep_map, k),
            NetlinkOp::AddDispatch(k, d) => upsert_map(&mut out.dispatch_vmap, *k, *d),
            NetlinkOp::DelDispatch(k) => remove_map(&mut out.dispatch_vmap, k),
            NetlinkOp::AddRingElem(k, t) => upsert_map(&mut out.ep_ring_map, *k, *t),
            NetlinkOp::DelRingElem(k) => remove_map(&mut out.ep_ring_map, k),
            NetlinkOp::AddNoEpDrop(p) => push_unique(&mut out.no_ep_drop_set, *p),
            NetlinkOp::DelNoEpDrop(p) => out.no_ep_drop_set.retain(|x| x != p),
            NetlinkOp::AddNoEpReject(p) => push_unique(&mut out.no_ep_reject_set, *p),
            NetlinkOp::DelNoEpReject(p) => out.no_ep_reject_set.retain(|x| x != p),
            NetlinkOp::AddClusterIp(ip) => push_unique(&mut out.cluster_ips_set, *ip),
            NetlinkOp::DelClusterIp(ip) => out.cluster_ips_set.retain(|x| x != ip),
            NetlinkOp::AddServiceCidr(c) => push_unique(&mut out.service_cidrs_set, *c),
            NetlinkOp::DelServiceCidr(c) => out.service_cidrs_set.retain(|x| x != c),
            NetlinkOp::AddPodCidr(c) => push_unique(&mut out.pod_cidrs_set, *c),
            NetlinkOp::DelPodCidr(c) => out.pod_cidrs_set.retain(|x| x != c),
            NetlinkOp::AddLbChain(k) => push_unique(&mut out.lb_chains, *k),
            NetlinkOp::DelLbChain(k) => out.lb_chains.retain(|x| x != k),
        }
    }
    out
}

/// Plans UDP/SCTP conntrack flushes for endpoints present in `old_tbl` but absent in `new_tbl`.
pub fn plan_conntrack_flushes(old_tbl: &NftTable, new_tbl: &NftTable) -> Vec<ConntrackFlush> {
    let mut old_targets: Vec<(ServiceKey, IpAddr, Port)> = Vec::new();
    let mut new_targets: Vec<(ServiceKey, IpAddr, Port)> = Vec::new();

    for (path, t) in &old_tbl.single_ep_map {
        if matches!(path.key.proto, Proto::Udp | Proto::Sctp) {
            push_unique(&mut old_targets, (path.key, t.ep_ip, t.ep_port));
        }
    }
    for (rk, t) in &old_tbl.ep_ring_map {
        if matches!(rk.path.key.proto, Proto::Udp | Proto::Sctp) {
            push_unique(&mut old_targets, (rk.path.key, t.ep_ip, t.ep_port));
        }
    }

    for (path, t) in &new_tbl.single_ep_map {
        if matches!(path.key.proto, Proto::Udp | Proto::Sctp) {
            push_unique(&mut new_targets, (path.key, t.ep_ip, t.ep_port));
        }
    }
    for (rk, t) in &new_tbl.ep_ring_map {
        if matches!(rk.path.key.proto, Proto::Udp | Proto::Sctp) {
            push_unique(&mut new_targets, (rk.path.key, t.ep_ip, t.ep_port));
        }
    }

    let mut flushes = Vec::new();
    for (service, ep_ip, ep_port) in old_targets {
        if !new_targets.contains(&(service, ep_ip, ep_port)) {
            flushes.push(ConntrackFlush {
                service,
                ep_ip,
                ep_port,
            });
        }
    }
    flushes
}

/// Plans UDP/SCTP conntrack flushes against live kernel `ctnetlink` entries on drift recovery:
/// any live entry whose `(service, ep_ip, ep_port)` is no longer reachable in `desired` is flushed.
pub fn plan_conntrack_flushes_against_live(
    desired: &NftTable,
    live: &[ConntrackFlush],
) -> Vec<ConntrackFlush> {
    let mut valid_targets: Vec<(ServiceKey, IpAddr, Port)> = Vec::new();
    for (path, t) in &desired.single_ep_map {
        if matches!(path.key.proto, Proto::Udp | Proto::Sctp) {
            push_unique(&mut valid_targets, (path.key, t.ep_ip, t.ep_port));
        }
    }
    for (rk, t) in &desired.ep_ring_map {
        if matches!(rk.path.key.proto, Proto::Udp | Proto::Sctp) {
            push_unique(&mut valid_targets, (rk.path.key, t.ep_ip, t.ep_port));
        }
    }

    let mut flushes = Vec::new();
    for entry in live {
        if matches!(entry.service.proto, Proto::Udp | Proto::Sctp)
            && !valid_targets.contains(&(entry.service, entry.ep_ip, entry.ep_port))
        {
            push_unique(&mut flushes, *entry);
        }
    }
    flushes
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    fn sample_snapshot() -> ClusterSnapshot {
        let svc_key = ServiceKey {
            vip: 0x0a60_0001,
            proto: Proto::Udp,
            port: 53,
        };
        ClusterSnapshot {
            services: vec![ServiceSpec {
                key: svc_key,
                cluster_ip: 0x0a60_0001,
                external_policy: TrafficPolicy::Local,
                internal_policy: TrafficPolicy::Cluster,
                session_affinity: SessionAffinity::ClientIp(10800),
                source_ranges: vec![Cidr {
                    base: 0xc0a8_0000,
                    size: 256,
                }],
                endpoints: vec![
                    Endpoint {
                        ip: 0x0af4_0101,
                        port: 5353,
                        ready: true,
                        terminating: false,
                        is_local: true,
                    },
                    Endpoint {
                        ip: 0x0af4_0202,
                        port: 5353,
                        ready: true,
                        terminating: false,
                        is_local: false,
                    },
                ],
            }],
            service_cidrs: vec![Cidr {
                base: 0x0a60_0000,
                size: 65536,
            }],
            pod_cidrs: vec![Cidr {
                base: 0x0af4_0000,
                size: 65536,
            }],
        }
    }

    #[test]
    fn flattened_compile_and_eval_invariants() {
        let snap = sample_snapshot();
        let tbl = compile(&snap);

        // External client (outside pod_cidrs 10.244.0.0/16) in allowed LB source range.
        let ext_ok = Packet {
            src_ip: 0xc0a8_000a,
            dst_ip: 0x0a60_0001,
            proto: Proto::Udp,
            dst_port: 53,
        };
        assert_eq!(
            eval_nft(&tbl, 0, &ext_ok),
            RoutingOutcome::Dnat {
                ep_ip: 0x0af4_0101,
                ep_port: 5353,
                masq: false
            }
        );

        let ext_blocked = Packet {
            src_ip: 0x0102_0304,
            ..ext_ok
        };
        assert_eq!(eval_nft(&tbl, 0, &ext_blocked), RoutingOutcome::Drop);

        // Internal pod source (inside pod_cidrs 10.244.0.0/16) -> Cluster policy (2 EPs) + hairpin.
        let int_pkt = Packet {
            src_ip: 0x0af4_0101,
            dst_ip: 0x0a60_0001,
            proto: Proto::Udp,
            dst_port: 53,
        };
        assert_eq!(
            eval_nft(&tbl, 0, &int_pkt),
            RoutingOutcome::Dnat {
                ep_ip: 0x0af4_0101,
                ep_port: 5353,
                masq: true
            }
        );
        assert_eq!(
            eval_nft(&tbl, 1, &int_pkt),
            RoutingOutcome::Dnat {
                ep_ip: 0x0af4_0202,
                ep_port: 5353,
                masq: false
            }
        );

        let bad_port = Packet {
            dst_port: 80,
            ..int_pkt
        };
        assert_eq!(eval_nft(&tbl, 0, &bad_port), RoutingOutcome::Reject);
        let unalloc = Packet {
            dst_ip: 0x0a60_0099,
            ..int_pkt
        };
        assert_eq!(eval_nft(&tbl, 0, &unalloc), RoutingOutcome::Drop);
    }

    #[test]
    fn session_affinity_stickiness_and_control_plane_pruning() {
        let snap1 = sample_snapshot();
        let t1 = compile(&snap1);

        let int_pkt = Packet {
            src_ip: 0x0af4_0909,
            dst_ip: 0x0a60_0001,
            proto: Proto::Udp,
            dst_port: 53,
        };
        let (out1, aff1) = eval_nft_stateful(&t1, &[], 1, &int_pkt);
        assert_eq!(
            out1,
            RoutingOutcome::Dnat {
                ep_ip: 0x0af4_0202,
                ep_port: 5353,
                masq: false
            }
        );
        // Blind O(1) lookup sticks to ep1 even when rng = 0.
        let (out2, aff2) = eval_nft_stateful(&t1, &aff1, 0, &int_pkt);
        assert_eq!(out2, out1);
        assert_eq!(aff2, aff1);

        // Remove ep1 -> control-plane prune_affinity clears stale entry before dataplane eval.
        let mut snap2 = snap1.clone();
        snap2.services[0].endpoints.pop();
        let t2 = compile(&snap2);
        let del_ops = plan_affinity_deletes(&t2, &aff1);
        assert_eq!(del_ops.len(), 1);
        let aff_pruned = apply_affinity_ops(&aff1, &del_ops);
        assert_eq!(aff_pruned, prune_affinity(&t2, &aff1));
        assert!(aff_pruned.is_empty());
        let (out3, _) = eval_nft_stateful(&t2, &aff_pruned, 1, &int_pkt);
        assert_eq!(
            out3,
            RoutingOutcome::Dnat {
                ep_ip: 0x0af4_0101,
                ep_port: 5353,
                masq: false
            }
        );
    }

    #[test]
    fn incremental_diff_matches_full_compile_and_plans_udp_flush() {
        let snap1 = sample_snapshot();
        let t1 = compile(&snap1);

        let mut snap2 = snap1.clone();
        snap2.services[0].endpoints.pop();
        let t2 = compile(&snap2);

        let ops = plan_diff(&t1, &t2);
        let applied = apply_batch(&t1, &ops);

        for rng in 0..4 {
            for src_ip in [0xc0a8_000a, 0x0af4_0101] {
                let pkt = Packet {
                    src_ip,
                    dst_ip: 0x0a60_0001,
                    proto: Proto::Udp,
                    dst_port: 53,
                };
                assert_eq!(eval_nft(&applied, rng, &pkt), eval_nft(&t2, rng, &pkt));
            }
        }

        let flushes = plan_conntrack_flushes(&t1, &t2);
        assert_eq!(flushes.len(), 1);
        assert_eq!(flushes[0].ep_ip, 0x0af4_0202);
    }
}
