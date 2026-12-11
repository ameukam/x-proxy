//! Unified 128-bit dual-stack (IPv4-mapped + native IPv6) `nf_tables` compiler,
//! O(N log N) incremental diff planner, and stateful evaluator matching
//! `spec/lean/XProxy/` (`IpAddr := Nat`) and `crates/proxy-core/src/lib.rs`.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use crate::verified::{
    active_policy, affinity_timeout_of, select_ring_slot, Proto, SessionAffinity, TrafficPolicy,
};

pub type IpAddr128 = u128;
pub type Port = u16;

/// Half-open 128-bit IP interval `[base, base + size)` matching Lean `XProxy.Cidr`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cidr128 {
    pub base: IpAddr128,
    pub size: u128,
}

impl Cidr128 {
    pub fn contains(&self, ip: IpAddr128) -> bool {
        ip >= self.base && (ip - self.base) < self.size
    }

    /// Converts an inclusive `[start, end]` IPv6 address range into a half-open `Cidr128`.
    /// shortcut: full `::/0` (`0..=u128::MAX`) saturates `size` at `u128::MAX`, excluding `u128::MAX`; switch to inclusive bounds if `::/0` is ever modeled here.
    pub fn from_v6_inclusive(start: [u8; 16], end: [u8; 16]) -> Self {
        let base = u128::from_be_bytes(start);
        let hi = u128::from_be_bytes(end);
        let size = hi.saturating_sub(base).saturating_add(1);
        Self { base, size }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServiceKey128 {
    pub vip: IpAddr128,
    pub proto: Proto,
    pub port: Port,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PathKey128 {
    pub key: ServiceKey128,
    pub is_external: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffinityKey128 {
    pub key: ServiceKey128,
    pub src_ip: IpAddr128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RingKey128 {
    pub path: PathKey128,
    pub slot: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Endpoint128 {
    pub ip: IpAddr128,
    pub port: Port,
    pub ready: bool,
    pub terminating: bool,
    pub is_local: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Target128 {
    pub ep_ip: IpAddr128,
    pub ep_port: Port,
    pub ep_is_local: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ServiceSpec128 {
    pub key: ServiceKey128,
    pub cluster_ip: IpAddr128,
    pub external_policy: TrafficPolicy,
    pub internal_policy: TrafficPolicy,
    pub session_affinity: SessionAffinity,
    pub source_ranges: Vec<Cidr128>,
    pub endpoints: Vec<Endpoint128>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClusterSnapshot128 {
    pub services: Vec<ServiceSpec128>,
    pub service_cidrs: Vec<Cidr128>,
    pub pod_cidrs: Vec<Cidr128>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Packet128 {
    pub src_ip: IpAddr128,
    pub dst_ip: IpAddr128,
    pub proto: Proto,
    pub dst_port: Port,
}

impl Packet128 {
    pub fn service_key(&self) -> ServiceKey128 {
        ServiceKey128 {
            vip: self.dst_ip,
            proto: self.proto,
            port: self.dst_port,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RoutingOutcome128 {
    Dnat {
        ep_ip: IpAddr128,
        ep_port: Port,
        masq: bool,
    },
    Drop,
    Reject,
    Pass,
}

/// Stale UDP/SCTP IPv6 conntrack tuple to flush after DNAT commit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConntrackFlush128 {
    pub vip: IpAddr128,
    pub proto: Proto,
    pub port: Port,
    pub ep_ip: IpAddr128,
    pub ep_port: Port,
}

pub type AffinityCache128 = Vec<(AffinityKey128, Target128)>;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NftTable128 {
    pub firewall_ranges: Vec<(ServiceKey128, Vec<Cidr128>)>,
    pub affinity_timeout_map: Vec<(PathKey128, u32)>,
    pub single_ep_map: Vec<(PathKey128, Target128)>,
    pub dispatch_vmap: Vec<(PathKey128, u32)>,
    pub ep_ring_map: Vec<(RingKey128, Target128)>,
    pub no_ep_drop_set: Vec<PathKey128>,
    pub no_ep_reject_set: Vec<PathKey128>,
    pub cluster_ips_set: Vec<IpAddr128>,
    pub service_cidrs_set: Vec<Cidr128>,
    pub pod_cidrs_set: Vec<Cidr128>,
    pub lb_chains: Vec<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NetlinkOp128 {
    AddFirewall(ServiceKey128, Vec<Cidr128>),
    DelFirewall(ServiceKey128),
    AddAffinityTimeout(PathKey128, u32),
    DelAffinityTimeout(PathKey128),
    AddSingleEp(PathKey128, Target128),
    DelSingleEp(PathKey128),
    AddDispatch(PathKey128, u32),
    DelDispatch(PathKey128),
    AddEpRing(RingKey128, Target128),
    DelEpRing(RingKey128),
    AddNoEpDrop(PathKey128),
    DelNoEpDrop(PathKey128),
    AddNoEpReject(PathKey128),
    DelNoEpReject(PathKey128),
    AddClusterIp(IpAddr128),
    DelClusterIp(IpAddr128),
    AddServiceCidr(Cidr128),
    DelServiceCidr(Cidr128),
    AddPodCidr(Cidr128),
    DelPodCidr(Cidr128),
    AddLbChain(u32),
    DelLbChain(u32),
}

fn proto_ord(p: Proto) -> u8 {
    match p {
        Proto::Tcp => 0,
        Proto::Udp => 1,
        Proto::Sctp => 2,
    }
}

fn sk_ord(k: ServiceKey128) -> (u128, u8, u16) {
    (k.vip, proto_ord(k.proto), k.port)
}

fn pk_ord(p: PathKey128) -> (u128, u8, u16, bool) {
    (p.key.vip, proto_ord(p.key.proto), p.key.port, p.is_external)
}

fn rk_ord(r: RingKey128) -> (u128, u8, u16, bool, u32) {
    (
        r.path.key.vip,
        proto_ord(r.path.key.proto),
        r.path.key.port,
        r.path.is_external,
        r.slot,
    )
}

fn cidr_ord(c: Cidr128) -> (u128, u128) {
    (c.base, c.size)
}

fn is_external_src_128(pod_cidrs: &[Cidr128], src_ip: IpAddr128) -> bool {
    !pod_cidrs.iter().any(|c| c.contains(src_ip))
}

fn source_allowed_128(ranges: &[Cidr128], src_ip: IpAddr128) -> bool {
    ranges.is_empty() || ranges.iter().any(|c| c.contains(src_ip))
}

fn needs_masq_128(src_ip: IpAddr128, is_ext: bool, ep_ip: IpAddr128, ep_is_local: bool) -> bool {
    src_ip == ep_ip || (is_ext && !ep_is_local)
}

fn select_endpoints_128(endpoints: &[Endpoint128], policy: TrafficPolicy) -> Vec<Endpoint128> {
    let mut ready = Vec::new();
    let mut terminating = Vec::new();
    for &ep in endpoints {
        let local_ok = match policy {
            TrafficPolicy::Local => ep.is_local,
            TrafficPolicy::Cluster => true,
        };
        if local_ok {
            if ep.ready {
                ready.push(ep);
            } else if ep.terminating {
                terminating.push(ep);
            }
        }
    }
    if ready.is_empty() {
        terminating
    } else {
        ready
    }
}

fn lookup_kv<K: PartialEq, V: Clone>(entries: &[(K, V)], key: &K) -> Option<V> {
    entries.iter().find(|(k, _)| k == key).map(|(_, v)| v.clone())
}

fn put_kv<K: PartialEq, V>(entries: &mut Vec<(K, V)>, key: K, val: V) {
    entries.retain(|(k, _)| k != &key);
    entries.insert(0, (key, val));
}

fn del_kv<K: PartialEq, V>(entries: &mut Vec<(K, V)>, key: &K) {
    entries.retain(|(k, _)| k != key);
}

fn put_set<K: PartialEq>(entries: &mut Vec<K>, key: K) {
    if !entries.contains(&key) {
        entries.insert(0, key);
    }
}

fn del_set<K: PartialEq>(entries: &mut Vec<K>, key: &K) {
    entries.retain(|k| k != key);
}

/// Compiles a 128-bit dual-stack `ClusterSnapshot128` into a flattened O(1)-set `NftTable128`
/// in O(N log N), deduplicating CIDRs and enforcing clean last-wins semantics for duplicate keys.
pub fn compile_v6(snap: &ClusterSnapshot128) -> NftTable128 {
    let mut tbl = NftTable128::default();

    let mut seen_svc_cidrs = BTreeSet::new();
    for &c in &snap.service_cidrs {
        if seen_svc_cidrs.insert(cidr_ord(c)) {
            tbl.service_cidrs_set.push(c);
        }
    }
    let mut seen_pod_cidrs = BTreeSet::new();
    for &c in &snap.pod_cidrs {
        if seen_pod_cidrs.insert(cidr_ord(c)) {
            tbl.pod_cidrs_set.push(c);
        }
    }

    let mut seen_cluster_ips = BTreeSet::new();
    let mut fw_map: BTreeMap<(u128, u8, u16), (ServiceKey128, Vec<Cidr128>)> = BTreeMap::new();
    let mut aff_map: BTreeMap<(u128, u8, u16, bool), (PathKey128, u32)> = BTreeMap::new();
    let mut single_map: BTreeMap<(u128, u8, u16, bool), (PathKey128, Target128)> = BTreeMap::new();
    let mut disp_map: BTreeMap<(u128, u8, u16, bool), (PathKey128, u32)> = BTreeMap::new();
    let mut ring_map: BTreeMap<(u128, u8, u16, bool, u32), (RingKey128, Target128)> =
        BTreeMap::new();
    let mut drop_map: BTreeMap<(u128, u8, u16, bool), PathKey128> = BTreeMap::new();
    let mut reject_map: BTreeMap<(u128, u8, u16, bool), PathKey128> = BTreeMap::new();

    for svc in &snap.services {
        if seen_cluster_ips.insert(svc.cluster_ip) {
            tbl.cluster_ips_set.push(svc.cluster_ip);
        }
        let sko = sk_ord(svc.key);
        if svc.source_ranges.is_empty() {
            fw_map.remove(&sko);
        } else {
            fw_map.insert(sko, (svc.key, svc.source_ranges.clone()));
        }

        for is_external in [false, true] {
            let pk = PathKey128 {
                key: svc.key,
                is_external,
            };
            let pko = pk_ord(pk);
            // Clean last-wins overwrite across all mutually-exclusive path structures.
            aff_map.remove(&pko);
            single_map.remove(&pko);
            if let Some((_, old_k)) = disp_map.remove(&pko) {
                for slot in 0..old_k {
                    ring_map.remove(&rk_ord(RingKey128 { path: pk, slot }));
                }
            }
            drop_map.remove(&pko);
            reject_map.remove(&pko);

            let policy = active_policy(svc.external_policy, svc.internal_policy, is_external);
            let eps = select_endpoints_128(&svc.endpoints, policy);
            let k = eps.len() as u32;

            if k > 0 {
                if let Some(timeout) = affinity_timeout_of(svc.session_affinity) {
                    aff_map.insert(pko, (pk, timeout));
                }
            }

            match k {
                0 => match policy {
                    TrafficPolicy::Local => {
                        drop_map.insert(pko, pk);
                    }
                    TrafficPolicy::Cluster => {
                        reject_map.insert(pko, pk);
                    }
                },
                1 => {
                    let ep = eps[0];
                    single_map.insert(
                        pko,
                        (
                            pk,
                            Target128 {
                                ep_ip: ep.ip,
                                ep_port: ep.port,
                                ep_is_local: ep.is_local,
                            },
                        ),
                    );
                }
                _ => {
                    disp_map.insert(pko, (pk, k));
                    for (slot, ep) in eps.into_iter().enumerate() {
                        let rk = RingKey128 {
                            path: pk,
                            slot: slot as u32,
                        };
                        ring_map.insert(
                            rk_ord(rk),
                            (
                                rk,
                                Target128 {
                                    ep_ip: ep.ip,
                                    ep_port: ep.port,
                                    ep_is_local: ep.is_local,
                                },
                            ),
                        );
                    }
                }
            }
        }
    }

    let lb_set: BTreeSet<u32> = disp_map.values().map(|&(_, k)| k).collect();
    tbl.firewall_ranges = fw_map.into_values().collect();
    tbl.affinity_timeout_map = aff_map.into_values().collect();
    tbl.single_ep_map = single_map.into_values().collect();
    tbl.dispatch_vmap = disp_map.into_values().collect();
    tbl.ep_ring_map = ring_map.into_values().collect();
    tbl.no_ep_drop_set = drop_map.into_values().collect();
    tbl.no_ep_reject_set = reject_map.into_values().collect();
    tbl.lb_chains = lb_set.into_iter().collect();
    tbl
}

/// Computes an O(N log N) incremental netlink diff batch from `old` to `new` using per-element ops.
pub fn plan_diff_v6(old: &NftTable128, new: &NftTable128) -> Vec<NetlinkOp128> {
    let mut ops = Vec::new();

    let old_lb: BTreeSet<u32> = old.lb_chains.iter().copied().collect();
    let new_lb: BTreeSet<u32> = new.lb_chains.iter().copied().collect();
    for &k in &new.lb_chains {
        if !old_lb.contains(&k) {
            ops.push(NetlinkOp128::AddLbChain(k));
        }
    }

    let old_ci: BTreeSet<u128> = old.cluster_ips_set.iter().copied().collect();
    let new_ci: BTreeSet<u128> = new.cluster_ips_set.iter().copied().collect();
    for &ip in &new.cluster_ips_set {
        if !old_ci.contains(&ip) {
            ops.push(NetlinkOp128::AddClusterIp(ip));
        }
    }

    let old_ring: BTreeMap<_, _> = old.ep_ring_map.iter().map(|(k, v)| (rk_ord(*k), v)).collect();
    let new_ring: BTreeMap<_, _> = new.ep_ring_map.iter().map(|(k, v)| (rk_ord(*k), v)).collect();
    for (rk, t) in &new.ep_ring_map {
        if old_ring.get(&rk_ord(*rk)) != Some(&t) {
            ops.push(NetlinkOp128::AddEpRing(*rk, *t));
        }
    }

    let old_dp: BTreeMap<_, _> = old.dispatch_vmap.iter().map(|(k, v)| (pk_ord(*k), v)).collect();
    let new_dp: BTreeMap<_, _> = new.dispatch_vmap.iter().map(|(k, v)| (pk_ord(*k), v)).collect();
    for (pk, k) in &new.dispatch_vmap {
        if old_dp.get(&pk_ord(*pk)) != Some(&k) {
            ops.push(NetlinkOp128::AddDispatch(*pk, *k));
        }
    }

    let old_sp: BTreeMap<_, _> = old.single_ep_map.iter().map(|(k, v)| (pk_ord(*k), v)).collect();
    let new_sp: BTreeMap<_, _> = new.single_ep_map.iter().map(|(k, v)| (pk_ord(*k), v)).collect();
    for (pk, t) in &new.single_ep_map {
        if old_sp.get(&pk_ord(*pk)) != Some(&t) {
            ops.push(NetlinkOp128::AddSingleEp(*pk, *t));
        }
    }

    let old_af: BTreeMap<_, _> = old
        .affinity_timeout_map
        .iter()
        .map(|(k, v)| (pk_ord(*k), v))
        .collect();
    let new_af: BTreeMap<_, _> = new
        .affinity_timeout_map
        .iter()
        .map(|(k, v)| (pk_ord(*k), v))
        .collect();
    for (pk, timeout) in &new.affinity_timeout_map {
        if old_af.get(&pk_ord(*pk)) != Some(&timeout) {
            ops.push(NetlinkOp128::AddAffinityTimeout(*pk, *timeout));
        }
    }

    let old_fw: BTreeMap<_, _> = old
        .firewall_ranges
        .iter()
        .map(|(k, v)| (sk_ord(*k), v))
        .collect();
    let new_fw: BTreeMap<_, _> = new
        .firewall_ranges
        .iter()
        .map(|(k, v)| (sk_ord(*k), v))
        .collect();
    for (sk, ranges) in &new.firewall_ranges {
        if old_fw.get(&sk_ord(*sk)) != Some(&ranges) {
            ops.push(NetlinkOp128::AddFirewall(*sk, ranges.clone()));
        }
    }

    let old_nd: BTreeSet<_> = old.no_ep_drop_set.iter().map(|p| pk_ord(*p)).collect();
    let new_nd: BTreeSet<_> = new.no_ep_drop_set.iter().map(|p| pk_ord(*p)).collect();
    for pk in &new.no_ep_drop_set {
        if !old_nd.contains(&pk_ord(*pk)) {
            ops.push(NetlinkOp128::AddNoEpDrop(*pk));
        }
    }

    let old_nr: BTreeSet<_> = old.no_ep_reject_set.iter().map(|p| pk_ord(*p)).collect();
    let new_nr: BTreeSet<_> = new.no_ep_reject_set.iter().map(|p| pk_ord(*p)).collect();
    for pk in &new.no_ep_reject_set {
        if !old_nr.contains(&pk_ord(*pk)) {
            ops.push(NetlinkOp128::AddNoEpReject(*pk));
        }
    }

    let old_sc: BTreeSet<_> = old.service_cidrs_set.iter().map(|c| cidr_ord(*c)).collect();
    let new_sc: BTreeSet<_> = new.service_cidrs_set.iter().map(|c| cidr_ord(*c)).collect();
    for &c in &new.service_cidrs_set {
        if !old_sc.contains(&cidr_ord(c)) {
            ops.push(NetlinkOp128::AddServiceCidr(c));
        }
    }

    let old_pc: BTreeSet<_> = old.pod_cidrs_set.iter().map(|c| cidr_ord(*c)).collect();
    let new_pc: BTreeSet<_> = new.pod_cidrs_set.iter().map(|c| cidr_ord(*c)).collect();
    for &c in &new.pod_cidrs_set {
        if !old_pc.contains(&cidr_ord(c)) {
            ops.push(NetlinkOp128::AddPodCidr(c));
        }
    }

    // Deletions strictly after additions so no live lookup ever sees a dangling reference.
    for (pk, _) in &old.dispatch_vmap {
        if !new_dp.contains_key(&pk_ord(*pk)) {
            ops.push(NetlinkOp128::DelDispatch(*pk));
        }
    }
    for (pk, _) in &old.single_ep_map {
        if !new_sp.contains_key(&pk_ord(*pk)) {
            ops.push(NetlinkOp128::DelSingleEp(*pk));
        }
    }
    for (rk, _) in &old.ep_ring_map {
        if !new_ring.contains_key(&rk_ord(*rk)) {
            ops.push(NetlinkOp128::DelEpRing(*rk));
        }
    }
    for (pk, _) in &old.affinity_timeout_map {
        if !new_af.contains_key(&pk_ord(*pk)) {
            ops.push(NetlinkOp128::DelAffinityTimeout(*pk));
        }
    }
    for (sk, _) in &old.firewall_ranges {
        if !new_fw.contains_key(&sk_ord(*sk)) {
            ops.push(NetlinkOp128::DelFirewall(*sk));
        }
    }
    for pk in &old.no_ep_drop_set {
        if !new_nd.contains(&pk_ord(*pk)) {
            ops.push(NetlinkOp128::DelNoEpDrop(*pk));
        }
    }
    for pk in &old.no_ep_reject_set {
        if !new_nr.contains(&pk_ord(*pk)) {
            ops.push(NetlinkOp128::DelNoEpReject(*pk));
        }
    }
    for &ip in &old.cluster_ips_set {
        if !new_ci.contains(&ip) {
            ops.push(NetlinkOp128::DelClusterIp(ip));
        }
    }
    for &c in &old.service_cidrs_set {
        if !new_sc.contains(&cidr_ord(c)) {
            ops.push(NetlinkOp128::DelServiceCidr(c));
        }
    }
    for &c in &old.pod_cidrs_set {
        if !new_pc.contains(&cidr_ord(c)) {
            ops.push(NetlinkOp128::DelPodCidr(c));
        }
    }
    for &k in &old.lb_chains {
        if !new_lb.contains(&k) {
            ops.push(NetlinkOp128::DelLbChain(k));
        }
    }

    ops
}

pub fn apply_batch_v6(tbl: &NftTable128, ops: &[NetlinkOp128]) -> NftTable128 {
    let mut out = tbl.clone();
    for op in ops {
        match op {
            NetlinkOp128::AddFirewall(sk, r) => put_kv(&mut out.firewall_ranges, *sk, r.clone()),
            NetlinkOp128::DelFirewall(sk) => del_kv(&mut out.firewall_ranges, sk),
            NetlinkOp128::AddAffinityTimeout(pk, t) => {
                put_kv(&mut out.affinity_timeout_map, *pk, *t)
            }
            NetlinkOp128::DelAffinityTimeout(pk) => del_kv(&mut out.affinity_timeout_map, pk),
            NetlinkOp128::AddSingleEp(pk, t) => put_kv(&mut out.single_ep_map, *pk, *t),
            NetlinkOp128::DelSingleEp(pk) => del_kv(&mut out.single_ep_map, pk),
            NetlinkOp128::AddDispatch(pk, k) => put_kv(&mut out.dispatch_vmap, *pk, *k),
            NetlinkOp128::DelDispatch(pk) => del_kv(&mut out.dispatch_vmap, pk),
            NetlinkOp128::AddEpRing(rk, t) => put_kv(&mut out.ep_ring_map, *rk, *t),
            NetlinkOp128::DelEpRing(rk) => del_kv(&mut out.ep_ring_map, rk),
            NetlinkOp128::AddNoEpDrop(pk) => put_set(&mut out.no_ep_drop_set, *pk),
            NetlinkOp128::DelNoEpDrop(pk) => del_set(&mut out.no_ep_drop_set, pk),
            NetlinkOp128::AddNoEpReject(pk) => put_set(&mut out.no_ep_reject_set, *pk),
            NetlinkOp128::DelNoEpReject(pk) => del_set(&mut out.no_ep_reject_set, pk),
            NetlinkOp128::AddClusterIp(ip) => put_set(&mut out.cluster_ips_set, *ip),
            NetlinkOp128::DelClusterIp(ip) => del_set(&mut out.cluster_ips_set, ip),
            NetlinkOp128::AddServiceCidr(c) => put_set(&mut out.service_cidrs_set, *c),
            NetlinkOp128::DelServiceCidr(c) => del_set(&mut out.service_cidrs_set, c),
            NetlinkOp128::AddPodCidr(c) => put_set(&mut out.pod_cidrs_set, *c),
            NetlinkOp128::DelPodCidr(c) => del_set(&mut out.pod_cidrs_set, c),
            NetlinkOp128::AddLbChain(k) => put_set(&mut out.lb_chains, *k),
            NetlinkOp128::DelLbChain(k) => del_set(&mut out.lb_chains, k),
        }
    }
    out
}

/// Faithful 128-bit `nf_tables` dataplane evaluator matching `XProxy.evalNftStateful` and `lib.rs`.
pub fn eval_nft_stateful_v6(
    tbl: &NftTable128,
    aff: &[(AffinityKey128, Target128)],
    pkt: &Packet128,
    rng: u32,
) -> (RoutingOutcome128, AffinityCache128) {
    let sk = pkt.service_key();
    let is_ext = is_external_src_128(&tbl.pod_cidrs_set, pkt.src_ip);
    let pk = PathKey128 {
        key: sk,
        is_external: is_ext,
    };
    let ak = AffinityKey128 {
        key: sk,
        src_ip: pkt.src_ip,
    };
    let aff_enabled = lookup_kv(&tbl.affinity_timeout_map, &pk).is_some();

    // 1. Pre-DNAT firewall (PRIO_FIREWALL)
    if is_ext {
        if let Some(ranges) = lookup_kv(&tbl.firewall_ranges, &sk) {
            if !source_allowed_128(&ranges, pkt.src_ip) {
                return (RoutingOutcome128::Drop, aff.to_vec());
            }
        }
    }

    // 2a. Blind O(1) global @affinity lookup (PRIO_DNAT)
    if aff_enabled {
        if let Some(t) = lookup_kv(aff, &ak) {
            let masq = needs_masq_128(pkt.src_ip, is_ext, t.ep_ip, t.ep_is_local);
            return (
                RoutingOutcome128::Dnat {
                    ep_ip: t.ep_ip,
                    ep_port: t.ep_port,
                    masq,
                },
                aff.to_vec(),
            );
        }
    }

    // 2b. Service DNAT (PRIO_DNAT)
    if let Some(t) = lookup_kv(&tbl.single_ep_map, &pk) {
        let mut next_aff = aff.to_vec();
        if aff_enabled {
            put_kv(&mut next_aff, ak, t);
        }
        let masq = needs_masq_128(pkt.src_ip, is_ext, t.ep_ip, t.ep_is_local);
        return (
            RoutingOutcome128::Dnat {
                ep_ip: t.ep_ip,
                ep_port: t.ep_port,
                masq,
            },
            next_aff,
        );
    }
    if let Some(k) = lookup_kv(&tbl.dispatch_vmap, &pk) {
        if tbl.lb_chains.contains(&k) {
            if let Some(slot) = select_ring_slot(rng, k) {
                if let Some(t) = lookup_kv(&tbl.ep_ring_map, &RingKey128 { path: pk, slot }) {
                    let mut next_aff = aff.to_vec();
                    if aff_enabled {
                        put_kv(&mut next_aff, ak, t);
                    }
                    let masq = needs_masq_128(pkt.src_ip, is_ext, t.ep_ip, t.ep_is_local);
                    return (
                        RoutingOutcome128::Dnat {
                            ep_ip: t.ep_ip,
                            ep_port: t.ep_port,
                            masq,
                        },
                        next_aff,
                    );
                }
            }
        }
        // Dangling dispatch_vmap (k==0, missing lb chain, or missing ring slot) drops immediately.
        return (RoutingOutcome128::Drop, aff.to_vec());
    }

    // 3. Filter hooks (PRIO_FILTER)
    if tbl.no_ep_drop_set.contains(&pk) {
        (RoutingOutcome128::Drop, aff.to_vec())
    } else if tbl.no_ep_reject_set.contains(&pk) {
        (RoutingOutcome128::Reject, aff.to_vec())
    } else if tbl.cluster_ips_set.contains(&pkt.dst_ip) {
        (RoutingOutcome128::Reject, aff.to_vec())
    } else if tbl.service_cidrs_set.iter().any(|c| c.contains(pkt.dst_ip)) {
        (RoutingOutcome128::Drop, aff.to_vec())
    } else {
        (RoutingOutcome128::Pass, aff.to_vec())
    }
}

fn target_valid_128(tbl: &NftTable128, pk: PathKey128, target: &Target128) -> bool {
    if lookup_kv(&tbl.single_ep_map, &pk).as_ref() == Some(target) {
        return true;
    }
    if let Some(k) = lookup_kv(&tbl.dispatch_vmap, &pk) {
        if tbl.lb_chains.contains(&k) {
            for slot in 0..k {
                if lookup_kv(&tbl.ep_ring_map, &RingKey128 { path: pk, slot }).as_ref()
                    == Some(target)
                {
                    return true;
                }
            }
        }
    }
    false
}

pub fn plan_affinity_deletes_v6(
    _old: &NftTable128,
    new: &NftTable128,
    aff: &AffinityCache128,
) -> Vec<AffinityKey128> {
    let mut del = Vec::new();
    for (ak, target) in aff {
        let is_ext = is_external_src_128(&new.pod_cidrs_set, ak.src_ip);
        let pk = PathKey128 {
            key: ak.key,
            is_external: is_ext,
        };
        let keep = lookup_kv(&new.affinity_timeout_map, &pk).is_some()
            && target_valid_128(new, pk, target);
        if !keep {
            del.push(*ak);
        }
    }
    del
}

pub fn apply_affinity_ops_v6(
    aff: &AffinityCache128,
    dels: &[AffinityKey128],
) -> AffinityCache128 {
    aff.iter()
        .filter(|(ak, _)| !dels.contains(ak))
        .cloned()
        .collect()
}

pub fn prune_affinity_v6(tbl: &NftTable128, aff: &AffinityCache128) -> AffinityCache128 {
    let dels = plan_affinity_deletes_v6(tbl, tbl, aff);
    apply_affinity_ops_v6(aff, &dels)
}

/// Collects all `(vip, proto, port, ep_ip, ep_port)` UDP/SCTP backend mappings present in `tbl`.
fn collect_udp_sctp_v6(tbl: &NftTable128) -> BTreeSet<(u128, u8, u16, u128, u16)> {
    let mut out = BTreeSet::new();
    for (pk, t) in &tbl.single_ep_map {
        if matches!(pk.key.proto, Proto::Udp | Proto::Sctp) {
            out.insert((
                pk.key.vip,
                proto_ord(pk.key.proto),
                pk.key.port,
                t.ep_ip,
                t.ep_port,
            ));
        }
    }
    for (rk, t) in &tbl.ep_ring_map {
        if matches!(rk.path.key.proto, Proto::Udp | Proto::Sctp) {
            out.insert((
                rk.path.key.vip,
                proto_ord(rk.path.key.proto),
                rk.path.key.port,
                t.ep_ip,
                t.ep_port,
            ));
        }
    }
    out
}

/// Computes stale UDP/SCTP IPv6 conntrack entries removed between `old` and `new`.
pub fn plan_conntrack_flushes_v6(
    old: &NftTable128,
    new: &NftTable128,
) -> Vec<ConntrackFlush128> {
    let old_set = collect_udp_sctp_v6(old);
    let new_set = collect_udp_sctp_v6(new);
    let mut out = Vec::new();
    for (vip, p, port, ep_ip, ep_port) in old_set.difference(&new_set) {
        let proto = match p {
            1 => Proto::Udp,
            2 => Proto::Sctp,
            _ => continue,
        };
        out.push(ConntrackFlush128 {
            vip: *vip,
            proto,
            port: *port,
            ep_ip: *ep_ip,
            ep_port: *ep_port,
        });
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn dangling_dispatch_vmap_drops_instead_of_falling_through_to_filter() {
        let vip = 0xfd00_0096_0000_0000_0000_0000_0000_0001u128;
        let sk = ServiceKey128 {
            vip,
            proto: Proto::Tcp,
            port: 80,
        };
        let pk = PathKey128 {
            key: sk,
            is_external: true,
        };
        let tbl = NftTable128 {
            dispatch_vmap: vec![(pk, 2)],
            cluster_ips_set: vec![vip],
            // Deliberately missing lb_chains entry 2 and ep_ring_map slots.
            ..NftTable128::default()
        };
        let pkt = Packet128 {
            src_ip: 0x2001_0db8_0000_0000_0000_0000_0000_0001,
            dst_ip: vip,
            proto: Proto::Tcp,
            dst_port: 80,
        };
        let (out, _) = eval_nft_stateful_v6(&tbl, &[], &pkt, 0);
        assert_eq!(out, RoutingOutcome128::Drop);
    }

    #[test]
    fn compile_v6_deduplicates_cidrs_and_overwrites_duplicate_service_keys_last_wins() {
        let vip = 0xfd00_0096_0000_0000_0000_0000_0000_0002u128;
        let sk = ServiceKey128 {
            vip,
            proto: Proto::Tcp,
            port: 80,
        };
        let pod_cidr = Cidr128 {
            base: 0xfd00_0244_0000_0000_0000_0000_0000_0000,
            size: 65536,
        };
        let snap = ClusterSnapshot128 {
            service_cidrs: vec![
                Cidr128 { base: vip, size: 16 },
                Cidr128 { base: vip, size: 16 },
            ],
            pod_cidrs: vec![pod_cidr, pod_cidr],
            services: vec![
                ServiceSpec128 {
                    key: sk,
                    cluster_ip: vip,
                    external_policy: TrafficPolicy::Cluster,
                    internal_policy: TrafficPolicy::Cluster,
                    session_affinity: SessionAffinity::ClientIp(60),
                    source_ranges: vec![],
                    endpoints: vec![
                        Endpoint128 { ip: pod_cidr.base + 1, port: 8080, ready: true, terminating: false, is_local: true },
                        Endpoint128 { ip: pod_cidr.base + 2, port: 8080, ready: true, terminating: false, is_local: false },
                    ],
                },
                ServiceSpec128 {
                    key: sk,
                    cluster_ip: vip,
                    external_policy: TrafficPolicy::Cluster,
                    internal_policy: TrafficPolicy::Cluster,
                    session_affinity: SessionAffinity::None,
                    source_ranges: vec![],
                    endpoints: vec![
                        Endpoint128 { ip: pod_cidr.base + 3, port: 9090, ready: true, terminating: false, is_local: true },
                    ],
                },
            ],
        };
        let tbl = compile_v6(&snap);
        assert_eq!(tbl.service_cidrs_set.len(), 1);
        assert_eq!(tbl.pod_cidrs_set.len(), 1);
        assert!(tbl.dispatch_vmap.is_empty());
        assert!(tbl.ep_ring_map.is_empty());
        assert!(tbl.affinity_timeout_map.is_empty());
        assert_eq!(tbl.single_ep_map.len(), 2);
        assert!(tbl.single_ep_map.iter().all(|(_, t)| t.ep_port == 9090));

        // Verify per-element CIDR diff ops round-trip cleanly through apply_batch_v6.
        let mut snap2 = snap.clone();
        snap2.pod_cidrs = vec![Cidr128 {
            base: 0xfd00_0245_0000_0000_0000_0000_0000_0000,
            size: 65536,
        }];
        let tbl2 = compile_v6(&snap2);
        let ops = plan_diff_v6(&tbl, &tbl2);
        assert!(ops.iter().any(|op| matches!(op, NetlinkOp128::AddPodCidr(_))));
        assert!(ops.iter().any(|op| matches!(op, NetlinkOp128::DelPodCidr(_))));
        assert_eq!(apply_batch_v6(&tbl, &ops).pod_cidrs_set, tbl2.pod_cidrs_set);
    }
}
