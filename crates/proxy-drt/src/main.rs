use std::fmt::Write as _;
use std::env;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use proxy_core::{
    apply_affinity_ops, apply_affinity_ops_v6, apply_batch, apply_batch_v6, compile, compile_v6,
    eval_nft_stateful, eval_nft_stateful_v6, plan_affinity_deletes, plan_affinity_deletes_v6,
    plan_diff, plan_diff_v6, prune_affinity, prune_affinity_v6, AffinityCache, AffinityCache128,
    AffinityKey, AffinityKey128, Cidr, Cidr128, ClusterSnapshot, ClusterSnapshot128, Endpoint,
    Endpoint128, Packet, Packet128, Proto, RoutingOutcome, RoutingOutcome128, ServiceKey,
    ServiceKey128, ServiceSpec, ServiceSpec128, SessionAffinity, Target, Target128, TrafficPolicy,
};

const IPV6_ULA_BASE: u128 = 0xfd00_0010_0000_0000_0000_0000_0000_0000;
/// Deterministic SplitMix64 PRNG (zero external dependencies).
struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn range(&mut self, bound: usize) -> usize {
        if bound == 0 {
            0
        } else {
            (self.next_u64() as usize) % bound
        }
    }

    fn bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

fn proto_to_num(p: Proto) -> u8 {
    match p {
        Proto::Tcp => 0,
        Proto::Udp => 1,
        Proto::Sctp => 2,
    }
}

fn policy_to_num(p: TrafficPolicy) -> u8 {
    match p {
        TrafficPolicy::Cluster => 0,
        TrafficPolicy::Local => 1,
    }
}

fn bool_to_num(b: bool) -> u8 {
    if b { 1 } else { 0 }
}

fn fmt_outcome(o: RoutingOutcome) -> String {
    match o {
        RoutingOutcome::Drop => "0".to_string(),
        RoutingOutcome::Reject => "1".to_string(),
        RoutingOutcome::Pass => "2".to_string(),
        RoutingOutcome::Dnat {
            ep_ip,
            ep_port,
            masq,
        } => format!("3 {ep_ip} {ep_port} {}", bool_to_num(masq)),
    }
}

fn fmt_outcome_v6(o: RoutingOutcome128) -> String {
    match o {
        RoutingOutcome128::Drop => "0".to_string(),
        RoutingOutcome128::Reject => "1".to_string(),
        RoutingOutcome128::Pass => "2".to_string(),
        RoutingOutcome128::Dnat {
            ep_ip,
            ep_port,
            masq,
        } => format!("3 {ep_ip} {ep_port} {}", bool_to_num(masq)),
    }
}

fn fmt_affinity_v6(aff: &[(AffinityKey128, Target128)]) -> String {
    if aff.is_empty() {
        return "0".to_string();
    }
    let mut out = format!("{}", aff.len());
    for (ak, t) in aff {
        out.push_str(&format!(
            " {} {} {} {} {} {} {}",
            ak.key.vip,
            proto_to_num(ak.key.proto),
            ak.key.port,
            ak.src_ip,
            t.ep_ip,
            t.ep_port,
            bool_to_num(t.ep_is_local),
        ));
    }
    out
}

fn lift_snapshot_v6(s: &ClusterSnapshot) -> ClusterSnapshot128 {
    let lift_cidr = |c: &Cidr| Cidr128 {
        base: IPV6_ULA_BASE + (c.base as u128),
        size: c.size as u128,
    };
    ClusterSnapshot128 {
        services: s
            .services
            .iter()
            .map(|svc| ServiceSpec128 {
                key: ServiceKey128 {
                    vip: IPV6_ULA_BASE + (svc.key.vip as u128),
                    proto: svc.key.proto,
                    port: svc.key.port,
                },
                cluster_ip: IPV6_ULA_BASE + (svc.cluster_ip as u128),
                external_policy: svc.external_policy,
                internal_policy: svc.internal_policy,
                session_affinity: svc.session_affinity,
                source_ranges: svc.source_ranges.iter().map(lift_cidr).collect(),
                endpoints: svc
                    .endpoints
                    .iter()
                    .map(|e| Endpoint128 {
                        ip: IPV6_ULA_BASE + (e.ip as u128),
                        port: e.port,
                        ready: e.ready,
                        terminating: e.terminating,
                        is_local: e.is_local,
                    })
                    .collect(),
            })
            .collect(),
        service_cidrs: s.service_cidrs.iter().map(lift_cidr).collect(),
        pod_cidrs: s.pod_cidrs.iter().map(lift_cidr).collect(),
    }
}

fn encode_snapshot_v6(out: &mut String, snap: &ClusterSnapshot128) {
    out.push_str(&format!("{}", snap.pod_cidrs.len()));
    for c in &snap.pod_cidrs {
        out.push_str(&format!(" {} {}", c.base, c.size));
    }
    out.push_str(&format!(" {}", snap.service_cidrs.len()));
    for c in &snap.service_cidrs {
        out.push_str(&format!(" {} {}", c.base, c.size));
    }
    out.push_str(&format!(" {}", snap.services.len()));
    for svc in &snap.services {
        let (aff_kind, aff_timeout) = match svc.session_affinity {
            SessionAffinity::None => (0u8, 0u32),
            SessionAffinity::ClientIp(t) => (1u8, t),
        };
        out.push_str(&format!(
            " {} {} {} {} {} {} {} {} {}",
            svc.key.vip,
            proto_to_num(svc.key.proto),
            svc.key.port,
            svc.cluster_ip,
            policy_to_num(svc.external_policy),
            policy_to_num(svc.internal_policy),
            aff_kind,
            aff_timeout,
            svc.source_ranges.len(),
        ));
        for r in &svc.source_ranges {
            out.push_str(&format!(" {} {}", r.base, r.size));
        }
        out.push_str(&format!(" {}", svc.endpoints.len()));
        for ep in &svc.endpoints {
            out.push_str(&format!(
                " {} {} {} {} {}",
                ep.ip,
                ep.port,
                bool_to_num(ep.ready),
                bool_to_num(ep.terminating),
                bool_to_num(ep.is_local),
            ));
        }
    }
}
fn fmt_affinity(aff: &[(AffinityKey, Target)]) -> String {
    if aff.is_empty() {
        return "0".to_string();
    }
    let mut out = format!("{}", aff.len());
    for (ak, t) in aff {
        out.push_str(&format!(
            " {} {} {} {} {} {} {}",
            ak.key.vip,
            proto_to_num(ak.key.proto),
            ak.key.port,
            ak.src_ip,
            t.ep_ip,
            t.ep_port,
            bool_to_num(t.ep_is_local),
        ));
    }
    out
}

fn encode_snapshot(out: &mut String, snap: &ClusterSnapshot) {
    out.push_str(&format!("{}", snap.pod_cidrs.len()));
    for c in &snap.pod_cidrs {
        out.push_str(&format!(" {} {}", c.base, c.size));
    }
    out.push_str(&format!(" {}", snap.service_cidrs.len()));
    for c in &snap.service_cidrs {
        out.push_str(&format!(" {} {}", c.base, c.size));
    }
    out.push_str(&format!(" {}", snap.services.len()));
    for svc in &snap.services {
        let (aff_tag, aff_timeout) = match svc.session_affinity {
            SessionAffinity::None => (0u8, 0u32),
            SessionAffinity::ClientIp(t) => (1u8, t),
        };
        out.push_str(&format!(
            " {} {} {} {} {} {} {} {} {}",
            svc.key.vip,
            proto_to_num(svc.key.proto),
            svc.key.port,
            svc.cluster_ip,
            policy_to_num(svc.external_policy),
            policy_to_num(svc.internal_policy),
            aff_tag,
            aff_timeout,
            svc.source_ranges.len(),
        ));
        for r in &svc.source_ranges {
            out.push_str(&format!(" {} {}", r.base, r.size));
        }
        out.push_str(&format!(" {}", svc.endpoints.len()));
        for ep in &svc.endpoints {
            out.push_str(&format!(
                " {} {} {} {} {}",
                ep.ip,
                ep.port,
                bool_to_num(ep.ready),
                bool_to_num(ep.terminating),
                bool_to_num(ep.is_local),
            ));
        }
    }
}

fn random_proto(rng: &mut Rng) -> Proto {
    match rng.range(3) {
        0 => Proto::Tcp,
        1 => Proto::Udp,
        _ => Proto::Sctp,
    }
}

fn random_policy(rng: &mut Rng) -> TrafficPolicy {
    if rng.bool() {
        TrafficPolicy::Local
    } else {
        TrafficPolicy::Cluster
    }
}

fn random_affinity(rng: &mut Rng) -> SessionAffinity {
    match rng.range(4) {
        0 => SessionAffinity::None,
        1 => SessionAffinity::ClientIp(0),
        2 => SessionAffinity::ClientIp(60),
        _ => SessionAffinity::ClientIp(10800),
    }
}

fn gen_snapshot(rng: &mut Rng) -> ClusterSnapshot {
    let vip_pool: [u32; 5] = [1000, 1001, 1002, 1003, 1004];
    let ep_ip_pool: [u32; 6] = [2000, 2001, 2002, 2003, 2004, 2005];
    let port_pool: [u16; 3] = [80, 443, 53];

    let num_pod_cidrs = rng.range(3);
    let mut pod_cidrs = Vec::with_capacity(num_pod_cidrs);
    for _ in 0..num_pod_cidrs {
        let base = 2000 + (rng.range(3) as u32);
        let size = (rng.range(6) as u32) + 1;
        pod_cidrs.push(Cidr { base, size });
    }

    let num_cidrs = rng.range(3);
    let mut service_cidrs = Vec::with_capacity(num_cidrs);
    for _ in 0..num_cidrs {
        let base = 1000 + (rng.range(4) as u32);
        let size = (rng.range(6) as u32) + 1;
        service_cidrs.push(Cidr { base, size });
    }

    let num_svcs = rng.range(6);
    let mut services: Vec<ServiceSpec> = Vec::with_capacity(num_svcs);
    for _ in 0..num_svcs {
        let vip = vip_pool[rng.range(vip_pool.len())];
        let proto = random_proto(rng);
        let port = port_pool[rng.range(port_pool.len())];
        let key = ServiceKey { vip, proto, port };
        if services.iter().any(|s| s.key == key) {
            continue;
        }
        let num_ranges = rng.range(3);
        let mut source_ranges = Vec::with_capacity(num_ranges);
        for _ in 0..num_ranges {
            let base = if rng.bool() { 3000 } else { 2000 } + (rng.range(3) as u32);
            let size = (rng.range(4) as u32) + 1;
            source_ranges.push(Cidr { base, size });
        }
        let num_eps = rng.range(6);
        let mut endpoints = Vec::with_capacity(num_eps);
        for _ in 0..num_eps {
            endpoints.push(Endpoint {
                ip: ep_ip_pool[rng.range(ep_ip_pool.len())],
                port: 8000 + (rng.range(4) as u16),
                ready: rng.bool(),
                terminating: rng.bool(),
                is_local: rng.bool(),
            });
        }
        services.push(ServiceSpec {
            key,
            cluster_ip: vip,
            external_policy: random_policy(rng),
            internal_policy: random_policy(rng),
            session_affinity: random_affinity(rng),
            source_ranges,
            endpoints,
        });
    }

    ClusterSnapshot {
        services,
        service_cidrs,
        pod_cidrs,
    }
}

fn gen_affinity_cache(rng: &mut Rng, snap: &ClusterSnapshot) -> AffinityCache {
    let n = rng.range(4);
    let mut aff = Vec::with_capacity(n);
    for _ in 0..n {
        let (key, ep_ip, ep_port, ep_local) = if !snap.services.is_empty() && rng.bool() {
            let svc = &snap.services[rng.range(snap.services.len())];
            if !svc.endpoints.is_empty() && rng.bool() {
                let ep = &svc.endpoints[rng.range(svc.endpoints.len())];
                (svc.key, ep.ip, ep.port, ep.is_local)
            } else {
                // Intentionally inject stale/removed endpoint into affinity cache.
                (svc.key, 2099, 9999, rng.bool())
            }
        } else {
            (
                ServiceKey {
                    vip: 1000 + (rng.range(5) as u32),
                    proto: random_proto(rng),
                    port: [80, 443, 53][rng.range(3)],
                },
                2000 + (rng.range(6) as u32),
                8000 + (rng.range(4) as u16),
                rng.bool(),
            )
        };
        let src_ip = if rng.bool() {
            3000 + (rng.range(5) as u32)
        } else {
            2000 + (rng.range(6) as u32)
        };
        let ak = AffinityKey { key, src_ip };
        if aff.iter().any(|(existing, _)| existing == &ak) {
            continue;
        }
        aff.push((
            ak,
            Target {
                ep_ip,
                ep_port,
                ep_is_local: ep_local,
            },
        ));
    }
    aff
}

fn gen_packet(rng: &mut Rng, snap1: &ClusterSnapshot, snap2: &ClusterSnapshot) -> Packet {
    let pick_svc = |s: &ClusterSnapshot, r: &mut Rng| -> Option<(u32, Proto, u16, Option<u32>)> {
        if s.services.is_empty() {
            return None;
        }
        let svc = &s.services[r.range(s.services.len())];
        let ep_ip = if !svc.endpoints.is_empty() {
            Some(svc.endpoints[r.range(svc.endpoints.len())].ip)
        } else {
            None
        };
        Some((svc.key.vip, svc.key.proto, svc.key.port, ep_ip))
    };

    let (dst_ip, proto, dst_port, maybe_ep_ip) = match rng.range(5) {
        0 | 1 => pick_svc(snap1, rng).unwrap_or((1000, Proto::Tcp, 80, None)),
        2 => pick_svc(snap2, rng).unwrap_or((1001, Proto::Udp, 53, None)),
        3 => {
            let vip = 1000 + (rng.range(7) as u32);
            (vip, random_proto(rng), 9999, None)
        }
        _ => (9000, random_proto(rng), 80, None),
    };

    let src_ip = match (maybe_ep_ip, rng.range(4)) {
        (Some(ep), 0) => ep, // Force hairpin masquerade test case
        (_, 1) => 3000 + (rng.range(5) as u32),
        (_, 2) => 2000 + (rng.range(6) as u32),
        _ => 4000,
    };

    Packet {
        src_ip,
        dst_ip,
        proto,
        dst_port,
    }
}

fn main() {
    let cases: usize = env::var("DRT_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(5_000);
    let seed: u64 = env::var("DRT_SEED")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(0x5eed_cafe_1234_5678);
    let oracle_bin = env::var("XPROXY_ORACLE_BIN")
        .map(PathBuf::from)
        .unwrap_or_else(|_| PathBuf::from("spec/lean/.lake/build/bin/xproxy-oracle"));

    let mut rng = Rng(seed);
    let mut payload = String::with_capacity(cases * 200);
    let mut rust_expected: Vec<String> = Vec::with_capacity(cases);

    for idx in 0..cases {
        let snap1 = gen_snapshot(&mut rng);
        let snap2 = gen_snapshot(&mut rng);
        let aff_raw = gen_affinity_cache(&mut rng, &snap1);
        let rng1 = (rng.next_u64() & 0xffff) as u32;
        let rng2 = (rng.next_u64() & 0xffff) as u32;
        let pkt = gen_packet(&mut rng, &snap1, &snap2);

        if idx % 2 == 0 {
            encode_snapshot(&mut payload, &snap1);
            payload.push(' ');
            encode_snapshot(&mut payload, &snap2);
            payload.push(' ');
            payload.push_str(&fmt_affinity(&aff_raw));
            payload.push_str(&format!(
                " {rng1} {rng2} {} {} {} {}\n",
                pkt.src_ip,
                pkt.dst_ip,
                proto_to_num(pkt.proto),
                pkt.dst_port,
            ));

            let t1 = compile(&snap1);
            let aff0 = prune_affinity(&t1, &aff_raw);
            let (out1, aff1) = eval_nft_stateful(&t1, &aff0, rng1, &pkt);
            let (out2, _) = eval_nft_stateful(&t1, &aff1, rng2, &pkt);
            let t2 = compile(&snap2);
            let t_diff = apply_batch(&t1, &plan_diff(&t1, &t2));
            let aff2 = prune_affinity(&t_diff, &aff1);
            let aff_del_ops = plan_affinity_deletes(&t_diff, &aff1);
            assert_eq!(
                apply_affinity_ops(&aff1, &aff_del_ops),
                aff2,
                "atomic DelAffinityElem ops must match prune_affinity"
            );
            let (out3, _) = eval_nft_stateful(&t_diff, &aff2, rng2, &pkt);

            rust_expected.push(format!(
                "{} | {} | {} | {}",
                fmt_outcome(out1),
                fmt_outcome(out2),
                fmt_outcome(out3),
                fmt_affinity(&aff2),
            ));
        } else {
            let snap1_v6 = lift_snapshot_v6(&snap1);
            let snap2_v6 = lift_snapshot_v6(&snap2);
            let aff_raw_v6: AffinityCache128 = aff_raw
                .iter()
                .map(|(ak, t)| {
                    (
                        AffinityKey128 {
                            key: ServiceKey128 {
                                vip: IPV6_ULA_BASE + (ak.key.vip as u128),
                                proto: ak.key.proto,
                                port: ak.key.port,
                            },
                            src_ip: IPV6_ULA_BASE + (ak.src_ip as u128),
                        },
                        Target128 {
                            ep_ip: IPV6_ULA_BASE + (t.ep_ip as u128),
                            ep_port: t.ep_port,
                            ep_is_local: t.ep_is_local,
                        },
                    )
                })
                .collect();
            let pkt_v6 = Packet128 {
                src_ip: IPV6_ULA_BASE + (pkt.src_ip as u128),
                dst_ip: IPV6_ULA_BASE + (pkt.dst_ip as u128),
                proto: pkt.proto,
                dst_port: pkt.dst_port,
            };

            encode_snapshot_v6(&mut payload, &snap1_v6);
            payload.push(' ');
            encode_snapshot_v6(&mut payload, &snap2_v6);
            payload.push(' ');
            payload.push_str(&fmt_affinity_v6(&aff_raw_v6));
            payload.push_str(&format!(
                " {rng1} {rng2} {} {} {} {}\n",
                pkt_v6.src_ip,
                pkt_v6.dst_ip,
                proto_to_num(pkt_v6.proto),
                pkt_v6.dst_port,
            ));

            let t1 = compile_v6(&snap1_v6);
            let aff0 = prune_affinity_v6(&t1, &aff_raw_v6);
            let (out1, aff1) = eval_nft_stateful_v6(&t1, &aff0, &pkt_v6, rng1);
            let (out2, _) = eval_nft_stateful_v6(&t1, &aff1, &pkt_v6, rng2);
            let t2 = compile_v6(&snap2_v6);
            let t_diff = apply_batch_v6(&t1, &plan_diff_v6(&t1, &t2));
            let aff2 = prune_affinity_v6(&t_diff, &aff1);
            let aff_del_ops = plan_affinity_deletes_v6(&t1, &t_diff, &aff1);
            assert_eq!(
                apply_affinity_ops_v6(&aff1, &aff_del_ops),
                aff2,
                "atomic IPv6 DelAffinityElem ops must match prune_affinity_v6"
            );
            let (out3, _) = eval_nft_stateful_v6(&t_diff, &aff2, &pkt_v6, rng2);

            rust_expected.push(format!(
                "{} | {} | {} | {}",
                fmt_outcome_v6(out1),
                fmt_outcome_v6(out2),
                fmt_outcome_v6(out3),
                fmt_affinity_v6(&aff2),
            ));
        }
    }

    // 1,000 randomized 3-tier NetworkPolicy + v1beta1.ClusterNetworkPolicy DRT cases
    let policy_cases = 1000usize;
    let fmt_pol_snap = |s: &proxy_core::PolicySnapshot, out: &mut String| {
        let _ = write!(out, " {}", s.rules.len());
        for r in &s.rules {
            let t = match r.tier {
                proxy_core::PolicyTier::Admin => 0,
                proxy_core::PolicyTier::NetworkPolicy => 1,
                proxy_core::PolicyTier::Baseline => 2,
            };
            let d = match r.direction {
                proxy_core::PolicyDirection::Egress => 0,
                proxy_core::PolicyDirection::Ingress => 1,
            };
            let p = match r.key.proto {
                proxy_core::Proto::Tcp => 0,
                proxy_core::Proto::Udp => 1,
                proxy_core::Proto::Sctp => 2,
            };
            let a = match r.action {
                proxy_core::PolicyAction::Deny => 0,
                proxy_core::PolicyAction::Accept => 1,
                proxy_core::PolicyAction::Pass => 2,
            };
            let _ = write!(
                out,
                " {t} {d} {} {} {} {p} {} {a}",
                r.priority, r.key.dst_ip, r.key.src_ip, r.key.dst_port
            );
        }
        let _ = write!(out, " {}", s.isolated_egress.len());
        for &ip in &s.isolated_egress {
            let _ = write!(out, " {ip}");
        }
        let _ = write!(out, " {}", s.isolated_ingress.len());
        for &ip in &s.isolated_ingress {
            let _ = write!(out, " {ip}");
        }
    };
    let gen_pol_snap = |rng: &mut Rng| -> proxy_core::PolicySnapshot {
        let nr = rng.range(13) as usize;
        let mut rules = Vec::with_capacity(nr);
        for _ in 0..nr {
            let tier = match rng.range(3) {
                0 => proxy_core::PolicyTier::Admin,
                1 => proxy_core::PolicyTier::NetworkPolicy,
                _ => proxy_core::PolicyTier::Baseline,
            };
            let direction = if rng.range(2) == 0 {
                proxy_core::PolicyDirection::Egress
            } else {
                proxy_core::PolicyDirection::Ingress
            };
            let priority = rng.range(4) as u16;
            let key = proxy_core::PolicyKey {
                dst_ip: 100 + rng.range(3) as u32,
                src_ip: 100 + rng.range(3) as u32,
                proto: match rng.range(3) {
                    0 => proxy_core::Proto::Tcp,
                    1 => proxy_core::Proto::Udp,
                    _ => proxy_core::Proto::Sctp,
                },
                dst_port: [80u16, 443, 22][rng.range(3) as usize],
            };
            let action = match rng.range(3) {
                0 => proxy_core::PolicyAction::Deny,
                1 => proxy_core::PolicyAction::Accept,
                _ => proxy_core::PolicyAction::Pass,
            };
            rules.push(proxy_core::PolicyRule { tier, direction, priority, key, action });
        }
        let mut isolated_egress = Vec::new();
        let mut isolated_ingress = Vec::new();
        for ip in 100u32..103 {
            if rng.range(2) == 0 {
                isolated_egress.push(ip);
            }
            if rng.range(2) == 0 {
                isolated_ingress.push(ip);
            }
        }
        proxy_core::PolicySnapshot { rules, range_rules: vec![], isolated_egress, isolated_ingress }
    };
    let act_num = |a: proxy_core::PolicyAction| match a {
        proxy_core::PolicyAction::Deny => 0,
        proxy_core::PolicyAction::Accept => 1,
        proxy_core::PolicyAction::Pass => 2,
    };
    for _ in 0..policy_cases {
        let s1 = gen_pol_snap(&mut rng);
        let s2 = gen_pol_snap(&mut rng);
        let k = proxy_core::PolicyKey {
            dst_ip: 100 + rng.range(3) as u32,
            src_ip: 100 + rng.range(3) as u32,
            proto: match rng.range(3) {
                0 => proxy_core::Proto::Tcp,
                1 => proxy_core::Proto::Udp,
                _ => proxy_core::Proto::Sctp,
            },
            dst_port: [80u16, 443, 22][rng.range(3) as usize],
        };
        let t1 = proxy_core::compile_policy(&s1);
        let t2 = proxy_core::compile_policy(&s2);
        let a1 = proxy_core::eval_policy_nft(&t1, &k);
        assert_eq!(a1, proxy_core::eval_policy_spec(&s1, &k));
        let t_diff = proxy_core::apply_policy_batch(&t1, &proxy_core::plan_policy_diff(&t1, &t2));
        let a2 = proxy_core::eval_policy_nft(&t_diff, &k);
        assert_eq!(a2, proxy_core::eval_policy_spec(&s2, &k));
        let lift_pol = |s: &proxy_core::PolicySnapshot| proxy_core::PolicySnapshot128 {
            rules: s
                .rules
                .iter()
                .map(|r| proxy_core::PolicyRule128 {
                    tier: r.tier,
                    direction: r.direction,
                    priority: r.priority,
                    key: proxy_core::PolicyKey128 {
                        dst_ip: IPV6_ULA_BASE + r.key.dst_ip as u128,
                        src_ip: IPV6_ULA_BASE + r.key.src_ip as u128,
                        proto: r.key.proto,
                        dst_port: r.key.dst_port,
                    },
                    action: r.action,
                })
                .collect(),
            range_rules: vec![],
            isolated_egress: s.isolated_egress.iter().map(|&ip| IPV6_ULA_BASE + ip as u128).collect(),
            isolated_ingress: s.isolated_ingress.iter().map(|&ip| IPV6_ULA_BASE + ip as u128).collect(),
        };
        let k6 = proxy_core::PolicyKey128 {
            dst_ip: IPV6_ULA_BASE + k.dst_ip as u128,
            src_ip: IPV6_ULA_BASE + k.src_ip as u128,
            proto: k.proto,
            dst_port: k.dst_port,
        };
        let s1_6 = lift_pol(&s1);
        let s2_6 = lift_pol(&s2);
        let t1_6 = proxy_core::compile_policy_v6(&s1_6);
        let t2_6 = proxy_core::compile_policy_v6(&s2_6);
        assert_eq!(proxy_core::eval_policy_nft_v6(&t1_6, &k6), a1);
        let t_diff_6 = proxy_core::apply_policy_batch_v6(&t1_6, &proxy_core::plan_policy_diff_v6(&t1_6, &t2_6));
        assert_eq!(proxy_core::eval_policy_nft_v6(&t_diff_6, &k6), a2);
        payload.push('P');
        fmt_pol_snap(&s1, &mut payload);
        fmt_pol_snap(&s2, &mut payload);
        let p = match k.proto {
            proxy_core::Proto::Tcp => 0,
            proxy_core::Proto::Udp => 1,
            proxy_core::Proto::Sctp => 2,
        };
        let _ = writeln!(payload, " {} {} {p} {}", k.dst_ip, k.src_ip, k.dst_port);
        rust_expected.push(format!("P {} {}", act_num(a1), act_num(a2)));
    }

    let mut child = Command::new(&oracle_bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| {
            panic!(
                "failed to spawn Lean oracle at {}: {e} (run `make check-lean` first)",
                oracle_bin.display()
            )
        });

    child
        .stdin
        .take()
        .expect("stdin pipe")
        .write_all(payload.as_bytes())
        .expect("write DRT batch to Lean oracle");

    let output = child.wait_with_output().expect("wait for Lean oracle");
    if !output.status.success() {
        panic!(
            "Lean oracle failed ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
    }

    let stdout = String::from_utf8(output.stdout).expect("UTF-8 oracle output");
    let total_cases = cases + policy_cases;
    let lean_lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lean_lines.len(),
        total_cases,
        "oracle output line count mismatch: got {}, expected {total_cases}",
        lean_lines.len()
    );

    let mut mismatches = 0usize;
    for (idx, (rust_out, lean_out)) in rust_expected.iter().zip(lean_lines.iter()).enumerate() {
        if rust_out != lean_out {
            if mismatches < 5 {
                eprintln!(
                    "DRT MISMATCH at case {idx}:\n  rust: {rust_out}\n  lean: {lean_out}"
                );
            }
            mismatches += 1;
        }
    }

    assert_eq!(
        mismatches, 0,
        "DRT failed with {mismatches}/{total_cases} mismatches (seed={seed:#x})"
    );
    // Randomized 4D range + exact + Pass + isolation + incremental diff DRT (IPv4 + IPv6)
    for _ in 0..500usize {
        let gen_rng_snap = |rng: &mut Rng| -> proxy_core::PolicySnapshot {
            let mut rules = Vec::new();
            let mut range_rules = Vec::new();
            for _ in 0..rng.range(6) {
                let tier = match rng.range(3) {
                    0 => proxy_core::PolicyTier::Admin,
                    1 => proxy_core::PolicyTier::NetworkPolicy,
                    _ => proxy_core::PolicyTier::Baseline,
                };
                let direction = if rng.range(2) == 0 {
                    proxy_core::PolicyDirection::Egress
                } else {
                    proxy_core::PolicyDirection::Ingress
                };
                let action = match rng.range(3) {
                    0 => proxy_core::PolicyAction::Accept,
                    1 => proxy_core::PolicyAction::Deny,
                    _ => proxy_core::PolicyAction::Pass,
                };
                let priority = rng.range(4) as u16;
                if rng.range(2) == 0 {
                    rules.push(proxy_core::PolicyRule {
                        tier,
                        direction,
                        priority,
                        key: proxy_core::PolicyKey {
                            dst_ip: 100 + rng.range(4) as u32,
                            src_ip: 100 + rng.range(4) as u32,
                            proto: match rng.range(3) {
                                0 => proxy_core::Proto::Tcp,
                                1 => proxy_core::Proto::Udp,
                                _ => proxy_core::Proto::Sctp,
                            },
                            dst_port: 80 + rng.range(4) as u16,
                        },
                        action,
                    });
                } else {
                    let d1 = 100 + rng.range(4) as u32;
                    let d2 = 100 + rng.range(4) as u32;
                    let s1 = 100 + rng.range(4) as u32;
                    let s2 = 100 + rng.range(4) as u32;
                    let (proto_lo, proto_hi) = match rng.range(4) {
                        0 => (6u8, 6u8),
                        1 => (17u8, 17u8),
                        2 => (132u8, 132u8),
                        _ => (0u8, 255u8),
                    };
                    let p1 = 80 + rng.range(4) as u16;
                    let p2 = 80 + rng.range(4) as u16;
                    range_rules.push(proxy_core::PolicyRangeRule {
                        tier,
                        direction,
                        priority,
                        range: proxy_core::PolicyRangeKey {
                            dst_lo: d1.min(d2),
                            dst_hi: d1.max(d2),
                            src_lo: s1.min(s2),
                            src_hi: s1.max(s2),
                            proto_lo,
                            proto_hi,
                            port_lo: p1.min(p2),
                            port_hi: p1.max(p2),
                        },
                        action,
                    });
                }
            }
            let mut isolated_egress = Vec::new();
            let mut isolated_ingress = Vec::new();
            for ip in 100u32..104 {
                if rng.range(2) == 0 {
                    isolated_egress.push(ip);
                }
                if rng.range(2) == 0 {
                    isolated_ingress.push(ip);
                }
            }
            proxy_core::PolicySnapshot { rules, range_rules, isolated_egress, isolated_ingress }
        };
        let s1 = gen_rng_snap(&mut rng);
        let s2 = gen_rng_snap(&mut rng);
        let t1 = proxy_core::compile_policy(&s1);
        let t2 = proxy_core::compile_policy(&s2);
        let td = proxy_core::apply_policy_batch(&t1, &proxy_core::plan_policy_diff(&t1, &t2));
        // Assert all 6 range maps in t1 & t2 are pairwise disjoint (pipapo EEXIST-free)
        for v in [
            &t1.admin_egress_ranges, &t1.admin_ingress_ranges,
            &t1.np_egress_ranges, &t1.np_ingress_ranges,
            &t1.baseline_egress_ranges, &t1.baseline_ingress_ranges,
            &t2.admin_egress_ranges, &t2.admin_ingress_ranges,
            &t2.np_egress_ranges, &t2.np_ingress_ranges,
            &t2.baseline_egress_ranges, &t2.baseline_ingress_ranges,
        ] {
            for i in 0..v.len() {
                for j in (i + 1)..v.len() {
                    assert!(!v[i].0.overlaps(&v[j].0), "non-disjoint compiled range boxes");
                }
            }
        }
        let k = proxy_core::PolicyKey {
            dst_ip: 100 + rng.range(4) as u32,
            src_ip: 100 + rng.range(4) as u32,
            proto: match rng.range(3) {
                0 => proxy_core::Proto::Tcp,
                1 => proxy_core::Proto::Udp,
                _ => proxy_core::Proto::Sctp,
            },
            dst_port: 80 + rng.range(4) as u16,
        };
        assert_eq!(proxy_core::eval_policy_nft(&t1, &k), proxy_core::eval_policy_spec(&s1, &k));
        assert_eq!(proxy_core::eval_policy_nft(&td, &k), proxy_core::eval_policy_spec(&s2, &k));
    }
    println!("DRT PASSED: {total_cases}/{total_cases} randomized cases matched Lean 4 oracle bit-for-bit (seed={seed:#x})");
}
