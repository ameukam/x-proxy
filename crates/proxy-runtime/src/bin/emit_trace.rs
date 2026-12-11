use std::env;
use std::fs;
use std::process;

use proxy_core::{
    apply_affinity_ops, apply_batch, compile, eval_nft_stateful, is_external_src, lookup_map,
    target_valid_in_table, Cidr, ClusterSnapshot, ConntrackFlush, Endpoint, NetlinkOp, NftTable,
    Packet, PathKey, Proto, RoutingOutcome, ServiceKey, ServiceSpec, SessionAffinity,
    TrafficPolicy,
};
use proxy_runtime::{ConntrackBackend, NetlinkBackend, Reconciler, TraceEvent};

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
}

struct SimKernel {
    gen_id: u64,
    table: NftTable,
    affinity: proxy_core::AffinityCache,
}

impl NetlinkBackend for SimKernel {
    type Error = &'static str;

    fn current_gen_id(&self) -> Result<u64, Self::Error> {
        Ok(self.gen_id)
    }

    fn dump_table(&self) -> Result<(u64, NftTable), Self::Error> {
        Ok((self.gen_id, self.table.clone()))
    }

    fn dump_affinity(&self) -> Result<proxy_core::AffinityCache, Self::Error> {
        Ok(self.affinity.clone())
    }

    fn commit_batch(&mut self, ops: &[NetlinkOp]) -> Result<u64, Self::Error> {
        self.table = apply_batch(&self.table, ops);
        self.affinity = apply_affinity_ops(&self.affinity, ops);
        self.gen_id += 1;
        Ok(self.gen_id)
    }
}

#[derive(Default)]
struct SimConntrack {
    entries: Vec<ConntrackFlush>,
}

impl ConntrackBackend for SimConntrack {
    type Error = &'static str;

    fn list_entries(&self) -> Result<Vec<ConntrackFlush>, Self::Error> {
        Ok(self.entries.clone())
    }

    fn flush_entry(&mut self, entry: ConntrackFlush) -> Result<(), Self::Error> {
        self.entries.retain(|e| e != &entry);
        Ok(())
    }
}

fn make_snapshot(ep_ids: &[u32]) -> ClusterSnapshot {
    let svc_key = ServiceKey {
        vip: 1,
        proto: Proto::Udp,
        port: 53,
    };
    let endpoints = ep_ids
        .iter()
        .map(|&id| Endpoint {
            ip: id,
            port: 5353,
            ready: true,
            terminating: false,
            is_local: true,
        })
        .collect();
    ClusterSnapshot {
        services: vec![ServiceSpec {
            key: svc_key,
            cluster_ip: 1,
            external_policy: TrafficPolicy::Cluster,
            internal_policy: TrafficPolicy::Cluster,
            session_affinity: SessionAffinity::ClientIp(3600),
            source_ranges: vec![],
            endpoints,
        }],
        service_cidrs: vec![],
        pod_cidrs: vec![Cidr { base: 100, size: 10 }],
    }
}

fn assert_affinity_valid(kernel: &SimKernel) {
    for (ak, t) in &kernel.affinity {
        let pk = PathKey {
            key: ak.key,
            is_external: is_external_src(&kernel.table.pod_cidrs_set, ak.src_ip),
        };
        assert!(
            lookup_map(&kernel.table.affinity_timeout_map, &pk).is_some()
                && target_valid_in_table(&kernel.table, &pk, t),
            "AffinityValid violated after Reconciler commit: ({ak:?}, {t:?})"
        );
    }
}

fn active_kernel_eps(table: &NftTable) -> Vec<u32> {
    let mut eps = Vec::new();
    for (pk, t) in &table.single_ep_map {
        if pk.key.vip == 1 && !pk.is_external && !eps.contains(&t.ep_ip) {
            eps.push(t.ep_ip);
        }
    }
    for (rk, t) in &table.ep_ring_map {
        if rk.path.key.vip == 1 && !rk.path.is_external && !eps.contains(&t.ep_ip) {
            eps.push(t.ep_ip);
        }
    }
    eps.sort_unstable();
    eps
}

/// Generates a randomized multi-fault chaos trace driven by the real `Reconciler`,
/// bounded by `max_rv` and `max_faults` to match `XProxyTrace.cfg`.
fn run_random_chaos_trace(seed: u64, max_rv: usize, max_faults: usize) -> Vec<TraceEvent> {
    let all_subsets: [&[u32]; 4] = [&[], &[1], &[2], &[1, 2]];
    let svc_key = ServiceKey {
        vip: 1,
        proto: Proto::Udp,
        port: 53,
    };
    let pkt = Packet {
        src_ip: 101,
        dst_ip: 1,
        proto: Proto::Udp,
        dst_port: 53,
    };

    let mut rng = Rng(seed);
    let kernel = SimKernel {
        gen_id: 0,
        table: compile(&make_snapshot(&[])),
        affinity: vec![],
    };
    let mut rec = Reconciler::new(kernel, SimConntrack::default());
    rec.bootstrap().expect("bootstrap");

    let mut api_eps: Vec<u32> = vec![];
    let mut api_rv: usize = 0;
    let mut relay_eps: Vec<u32> = vec![];
    let mut relay_rv: usize = 0;
    let mut informer_eps: Vec<u32> = vec![];
    let mut informer_rv: usize = 0;
    let mut watch_up = true;
    let mut faults_left = max_faults;

    // Seed with an initial non-empty API mutation so packets, affinity, and removal races are exercised.
    let init_eps = all_subsets[1 + rng.range(3)].to_vec();
    api_eps = init_eps.clone();
    api_rv += 1;
    rec.push_trace(TraceEvent::ApiMutate {
        service: 1,
        endpoints: init_eps,
    });

    // Random chaotic interleaving of API mutations, watch drops/reconnects, packet pinning,
    // external nftables drift, and real Reconciler commits.
    for _ in 0..24 {
        let mut choices: Vec<u8> = Vec::new();
        if api_rv < max_rv {
            choices.push(0); // ApiMutate
        }
        if relay_rv < api_rv {
            choices.push(1); // RelaySync
        }
        if watch_up && informer_rv < relay_rv {
            choices.push(2); // NodeWatchDeliver
        }
        if faults_left > 0 && watch_up {
            choices.push(3); // WatchDrop
        }
        if !watch_up {
            choices.push(4); // WatchReconnect
        }
        let k_eps = active_kernel_eps(&rec.netlink.table);
        let unpinned: Vec<u32> = k_eps
            .iter()
            .copied()
            .filter(|&e| !rec.conntrack.entries.iter().any(|c| c.ep_ip == e))
            .collect();
        if !unpinned.is_empty() {
            choices.push(5); // PacketPinConntrack + affinity pin
        }
        if faults_left > 0 {
            choices.push(6); // ExternalDrift
        }
        // Reconcile whenever informer differs from shadow OR kernel drifted.
        let desired = compile(&make_snapshot(&informer_eps));
        let k_gen = rec.netlink.current_gen_id().unwrap();
        let needs_reconcile = active_kernel_eps(&desired) != k_eps || k_gen == 0 || !rec.trace().is_empty();
        if needs_reconcile {
            choices.push(7); // Reconciler::reconcile
        }

        if choices.is_empty() {
            break;
        }
        let action = choices[rng.range(choices.len())];
        match action {
            0 => {
                // Pick a distinct endpoint subset
                let mut next = all_subsets[rng.range(4)].to_vec();
                if next == api_eps {
                    next = all_subsets[(rng.range(3) + 1) % 4].to_vec();
                    if next == api_eps {
                        next = if api_eps.is_empty() { vec![1, 2] } else { vec![] };
                    }
                }
                api_eps = next.clone();
                api_rv += 1;
                rec.push_trace(TraceEvent::ApiMutate {
                    service: 1,
                    endpoints: next,
                });
            }
            1 => {
                relay_eps = api_eps.clone();
                relay_rv = api_rv;
                rec.push_trace(TraceEvent::RelaySync);
            }
            2 => {
                informer_eps = relay_eps.clone();
                informer_rv = relay_rv;
                rec.push_trace(TraceEvent::NodeWatchDeliver);
            }
            3 => {
                watch_up = false;
                faults_left -= 1;
                rec.push_trace(TraceEvent::WatchDrop);
            }
            4 => {
                watch_up = true;
                informer_eps = relay_eps.clone();
                informer_rv = relay_rv;
                rec.push_trace(TraceEvent::WatchReconnect);
            }
            5 => {
                // Drive real dataplane eval_nft_stateful to pin affinity and conntrack
                let ep = unpinned[rng.range(unpinned.len())];
                let slot_rng = if k_eps.len() == 2 && k_eps[1] == ep { 1 } else { 0 };
                let (out, aff_next) =
                    eval_nft_stateful(&rec.netlink.table, &rec.netlink.affinity, slot_rng, &pkt);
                assert!(matches!(out, RoutingOutcome::Dnat { .. }));
                rec.netlink.affinity = aff_next;
                rec.conntrack.entries.push(ConntrackFlush {
                    service: svc_key,
                    ep_ip: ep,
                    ep_port: 5353,
                });
                rec.push_trace(TraceEvent::PacketPinConntrack {
                    service: 1,
                    endpoint: ep,
                });
            }
            6 => {
                // External actor tampers with kernel table to a different subset
                let cur_k = active_kernel_eps(&rec.netlink.table);
                let mut tampered = all_subsets[rng.range(4)].to_vec();
                if tampered == cur_k {
                    tampered = if cur_k.is_empty() { vec![2] } else { vec![] };
                }
                rec.netlink.table = compile(&make_snapshot(&tampered));
                rec.netlink.gen_id += 1;
                faults_left -= 1;
                rec.push_trace(TraceEvent::ExternalDrift {
                    service: 1,
                    endpoints: tampered,
                });
            }
            7 => {
                let before_len = rec.trace().len();
                rec.reconcile(&make_snapshot(&informer_eps))
                    .expect("reconcile");
                if rec.trace().len() > before_len {
                    assert_affinity_valid(&rec.netlink);
                }
            }
            _ => unreachable!(),
        }
    }

    // Quiescence phase: drain relay/watch and run final reconciliation so convergence
    // and NoStaleUDPPinning hold at trace end.
    if relay_rv < api_rv {
        relay_eps = api_eps.clone();
        relay_rv = api_rv;
        rec.push_trace(TraceEvent::RelaySync);
    }
    if !watch_up {
        informer_eps = relay_eps.clone();
        rec.push_trace(TraceEvent::WatchReconnect);
    } else if informer_rv < relay_rv {
        informer_eps = relay_eps.clone();
        rec.push_trace(TraceEvent::NodeWatchDeliver);
    }
    rec.reconcile(&make_snapshot(&informer_eps))
        .expect("final reconcile");
    assert_affinity_valid(&rec.netlink);

    // Every remaining conntrack entry must belong to final api_eps.
    for ct in &rec.conntrack.entries {
        assert!(
            api_eps.contains(&ct.ep_ip),
            "stale UDP conntrack entry {:?} survived quiescence (api_eps={api_eps:?})",
            ct
        );
    }

    rec.trace().to_vec()
}

fn run_deterministic_invalid_flush_trace() -> Vec<TraceEvent> {
    let mut events = run_random_chaos_trace(0xdead_beef_0001, 3, 2);
    // Ensure a FlushConntrack exists and swap it immediately before its preceding commit.
    let pos = events
        .iter()
        .position(|e| matches!(e, TraceEvent::FlushConntrack { .. }))
        .unwrap_or_else(|| {
            // Fallback seed guaranteed to pin and remove an endpoint.
            events = run_random_chaos_trace(7, 3, 2);
            events
                .iter()
                .position(|e| matches!(e, TraceEvent::FlushConntrack { .. }))
                .expect("FlushConntrack present in seed 7")
        });
    assert!(pos > 0);
    events.swap(pos - 1, pos);
    events
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut seed: u64 = 1;
    let mut invalid_flush = false;
    let mut out_path: Option<String> = None;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--seed" => {
                i += 1;
                seed = args
                    .get(i)
                    .expect("missing value for --seed")
                    .parse()
                    .expect("invalid u64 seed");
            }
            "--invalid-flush-order" => {
                invalid_flush = true;
            }
            path => {
                out_path = Some(path.to_string());
            }
        }
        i += 1;
    }

    let out_path = out_path.unwrap_or_else(|| {
        eprintln!("usage: emit_trace [--seed <u64>] [--invalid-flush-order] <output.ndjson>");
        process::exit(2);
    });

    let events = if invalid_flush {
        run_deterministic_invalid_flush_trace()
    } else {
        run_random_chaos_trace(seed, 3, 2)
    };

    let mut ndjson = String::new();
    for ev in &events {
        ndjson.push_str(&ev.to_ndjson());
        ndjson.push('\n');
    }
    fs::write(&out_path, ndjson).expect("write trace ndjson");
}
