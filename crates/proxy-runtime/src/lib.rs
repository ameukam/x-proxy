use proxy_core::{
    apply_batch, compile, plan_affinity_deletes, plan_conntrack_flushes,
    plan_conntrack_flushes_against_live, plan_diff, AffinityCache, ClusterSnapshot,
    ConntrackFlush, NetlinkOp, NftTable,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TraceEvent {
    ApiMutate {
        service: u32,
        endpoints: Vec<u32>,
    },
    RelaySync,
    NodeWatchDeliver,
    WatchDrop,
    WatchReconnect,
    PacketPinConntrack {
        service: u32,
        endpoint: u32,
    },
    IncrementalSyncCommit {
        gen_id: u64,
        op_count: usize,
        affinity_pruned: usize,
        flushes_enqueued: usize,
    },
    ExternalDrift {
        service: u32,
        endpoints: Vec<u32>,
    },
    DriftFullResync {
        observed_gen_id: u64,
        gen_id: u64,
        op_count: usize,
        affinity_pruned: usize,
        flushes_enqueued: usize,
    },
    FlushConntrack {
        service: u32,
        endpoint: u32,
    },
}

fn fmt_u32_array(xs: &[u32]) -> String {
    let mut s = String::from("[");
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&x.to_string());
    }
    s.push(']');
    s
}

impl TraceEvent {
    /// Serializes event as a single NDJSON line consumed directly by `spec/tla/XProxyTrace.tla`
    /// via TLC's `Json!ndJsonDeserialize`.
    pub fn to_ndjson(&self) -> String {
        match self {
            TraceEvent::ApiMutate { service, endpoints } => format!(
                "{{\"action\":\"ApiMutate\",\"service\":{service},\"endpoints\":{}}}",
                fmt_u32_array(endpoints)
            ),
            TraceEvent::RelaySync => "{\"action\":\"RelaySync\"}".to_string(),
            TraceEvent::NodeWatchDeliver => "{\"action\":\"NodeWatchDeliver\"}".to_string(),
            TraceEvent::WatchDrop => "{\"action\":\"WatchDrop\"}".to_string(),
            TraceEvent::WatchReconnect => "{\"action\":\"WatchReconnect\"}".to_string(),
            TraceEvent::PacketPinConntrack { service, endpoint } => format!(
                "{{\"action\":\"PacketPinConntrack\",\"service\":{service},\"endpoint\":{endpoint}}}"
            ),
            TraceEvent::IncrementalSyncCommit {
                gen_id,
                op_count,
                affinity_pruned,
                flushes_enqueued,
            } => format!(
                "{{\"action\":\"IncrementalSyncCommit\",\"gen_id\":{gen_id},\"op_count\":{op_count},\"affinity_pruned\":{affinity_pruned},\"flushes_enqueued\":{flushes_enqueued}}}"
            ),
            TraceEvent::ExternalDrift { service, endpoints } => format!(
                "{{\"action\":\"ExternalDrift\",\"service\":{service},\"endpoints\":{}}}",
                fmt_u32_array(endpoints)
            ),
            TraceEvent::DriftFullResync {
                observed_gen_id,
                gen_id,
                op_count,
                affinity_pruned,
                flushes_enqueued,
            } => format!(
                "{{\"action\":\"DriftFullResync\",\"observed_gen_id\":{observed_gen_id},\"gen_id\":{gen_id},\"op_count\":{op_count},\"affinity_pruned\":{affinity_pruned},\"flushes_enqueued\":{flushes_enqueued}}}"
            ),
            TraceEvent::FlushConntrack { service, endpoint } => format!(
                "{{\"action\":\"FlushConntrack\",\"service\":{service},\"endpoint\":{endpoint}}}"
            ),
        }
    }
}

pub trait NetlinkBackend {
    type Error;
    /// Queries kernel `NFTA_GEN_ID` in O(1) without dumping table contents.
    fn current_gen_id(&self) -> Result<u64, Self::Error>;
    /// Dumps current kernel `nf_tables` table state (startup or `gen_id` drift only).
    fn dump_table(&self) -> Result<(u64, NftTable), Self::Error>;
    /// Dumps active entries from the single global `@affinity` dynamic map (`NFT_MSG_GETSETELEM`).
    fn dump_affinity(&self) -> Result<AffinityCache, Self::Error>;
    /// Atomically commits a netlink batch (`NFNL_MSG_BATCH_BEGIN..END`) covering both table
    /// updates and `NetlinkOp::DelAffinityElem` pruning, returning the new `NFTA_GEN_ID`.
    fn commit_batch(&mut self, ops: &[NetlinkOp]) -> Result<u64, Self::Error>;
}

pub trait ConntrackBackend {
    type Error;
    /// Lists live UDP/SCTP VIP conntrack entries (`ctnetlink` dump, invoked on drift recovery).
    fn list_entries(&self) -> Result<Vec<ConntrackFlush>, Self::Error>;
    /// Deletes a stale UDP/SCTP conntrack entry via `ctnetlink`.
    fn flush_entry(&mut self, entry: ConntrackFlush) -> Result<(), Self::Error>;
}

#[derive(Debug, PartialEq, Eq)]
pub enum ReconcileError<NE, CE> {
    Netlink(NE),
    Conntrack(CE),
}

/// Impure control loop enforcing the TLA+ and Lean 4 invariants:
/// 1. O(1) `NFTA_GEN_ID` check avoids `ListAll` unless external drift occurred.
/// 2. Stale `@affinity` entries are deleted atomically inside the same netlink batch (`DelAffinityElem`),
///    preserving `AffinityValid` for blind O(1) dataplane lookups.
/// 3. DNAT batch commit always completes strictly before UDP/SCTP conntrack flushing (`FlushAfterDNAT`).
/// 4. On drift recovery, live `ctnetlink` entries are swept against `desired` (`NoStaleUDPPinning`).
pub struct Reconciler<N, C> {
    pub netlink: N,
    pub conntrack: C,
    shadow: NftTable,
    committed_gen_id: Option<u64>,
    trace: Vec<TraceEvent>,
}

impl<N, C> Reconciler<N, C>
where
    N: NetlinkBackend,
    C: ConntrackBackend,
{
    pub fn new(netlink: N, conntrack: C) -> Self {
        Self {
            netlink,
            conntrack,
            shadow: NftTable::default(),
            committed_gen_id: None,
            trace: Vec::new(),
        }
    }

    /// Bootstraps shadow state from current kernel `nf_tables` snapshot without mutating it.
    pub fn bootstrap(&mut self) -> Result<(), ReconcileError<N::Error, C::Error>> {
        let (gen_id, dumped) = self
            .netlink
            .dump_table()
            .map_err(ReconcileError::Netlink)?;
        self.shadow = dumped;
        self.committed_gen_id = Some(gen_id);
        Ok(())
    }

    pub fn trace(&self) -> &[TraceEvent] {
        &self.trace
    }

    pub fn push_trace(&mut self, ev: TraceEvent) {
        self.trace.push(ev);
    }

    pub fn reconcile(
        &mut self,
        snap: &ClusterSnapshot,
    ) -> Result<(), ReconcileError<N::Error, C::Error>> {
        let desired = compile(snap);
        let kernel_gen = self
            .netlink
            .current_gen_id()
            .map_err(ReconcileError::Netlink)?;

        let (base_table, drift_detected) = match self.committed_gen_id {
            Some(expected) if expected == kernel_gen => (self.shadow.clone(), false),
            _ => {
                let (_, dumped) = self
                    .netlink
                    .dump_table()
                    .map_err(ReconcileError::Netlink)?;
                (dumped, true)
            }
        };

        let mut ops = plan_diff(&base_table, &desired);

        // Step 1a: Pre-commit @affinity pruning minimizes the stale window atomically with DNAT.
        let check_affinity = (!ops.is_empty() || drift_detected)
            && (!base_table.affinity_timeout_map.is_empty()
                || !desired.affinity_timeout_map.is_empty()
                || drift_detected);
        let mut affinity_pruned = 0usize;
        if check_affinity {
            let current_aff = self
                .netlink
                .dump_affinity()
                .map_err(ReconcileError::Netlink)?;
            let aff_deletes = plan_affinity_deletes(&desired, &current_aff);
            affinity_pruned = aff_deletes.len();
            ops.extend(aff_deletes);
        }
        // Conntrack flush planning:
        // - Incremental path diffs shadow vs desired.
        // - Drift path ALSO sweeps live ctnetlink entries so externally removed endpoints
        //   cannot leave stale UDP/SCTP flows pinned (matching XProxy.tla DriftFullResync).
        let mut flushes = plan_conntrack_flushes(&base_table, &desired);
        if drift_detected {
            let live = self
                .conntrack
                .list_entries()
                .map_err(ReconcileError::Conntrack)?;
            for stale in plan_conntrack_flushes_against_live(&desired, &live) {
                if !flushes.contains(&stale) {
                    flushes.push(stale);
                }
            }
        }

        // Step 1b: Atomic netlink batch commit (DNAT + pre-commit DelAffinityElem, strictly BEFORE conntrack flush).
        if !ops.is_empty() || drift_detected {
            let mut committed_gen = self
                .netlink
                .commit_batch(&ops)
                .map_err(ReconcileError::Netlink)?;
            self.shadow = apply_batch(&base_table, &ops);
            self.committed_gen_id = Some(committed_gen);

            // Step 1c: Post-commit @affinity sweep closes the TOCTOU window for packets that
            // hit the old DNAT rule between dump_affinity() and commit_batch(). Once `desired`
            // is active in DNAT, no new packet can re-insert a removed endpoint into @affinity.
            if check_affinity {
                let post_aff = self
                    .netlink
                    .dump_affinity()
                    .map_err(ReconcileError::Netlink)?;
                let post_deletes = plan_affinity_deletes(&desired, &post_aff);
                if !post_deletes.is_empty() {
                    affinity_pruned += post_deletes.len();
                    committed_gen = self
                        .netlink
                        .commit_batch(&post_deletes)
                        .map_err(ReconcileError::Netlink)?;
                    self.committed_gen_id = Some(committed_gen);
                }
            }

            if drift_detected {
                self.trace.push(TraceEvent::DriftFullResync {
                    observed_gen_id: kernel_gen,
                    gen_id: committed_gen,
                    op_count: ops.len(),
                    affinity_pruned,
                    flushes_enqueued: flushes.len(),
                });
            } else {
                self.trace.push(TraceEvent::IncrementalSyncCommit {
                    gen_id: committed_gen,
                    op_count: ops.len(),
                    affinity_pruned,
                    flushes_enqueued: flushes.len(),
                });
            }
        }
        // Step 2: Flush removed UDP/SCTP conntrack entries strictly AFTER DNAT commit.
        for flush in flushes {
            self.conntrack
                .flush_entry(flush)
                .map_err(ReconcileError::Conntrack)?;
            self.trace.push(TraceEvent::FlushConntrack {
                service: flush.service.vip,
                endpoint: flush.ep_ip,
            });
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proxy_core::{
        apply_affinity_ops, eval_nft_stateful, Cidr, Endpoint, Packet, Proto, RoutingOutcome,
        ServiceKey, ServiceSpec, SessionAffinity, TrafficPolicy,
    };

    struct FakeKernel {
        gen_id: u64,
        table: NftTable,
        affinity: AffinityCache,
    }

    impl NetlinkBackend for FakeKernel {
        type Error = ();

        fn current_gen_id(&self) -> Result<u64, ()> {
            Ok(self.gen_id)
        }

        fn dump_table(&self) -> Result<(u64, NftTable), ()> {
            Ok((self.gen_id, self.table.clone()))
        }

        fn dump_affinity(&self) -> Result<AffinityCache, ()> {
            Ok(self.affinity.clone())
        }

        fn commit_batch(&mut self, ops: &[NetlinkOp]) -> Result<u64, ()> {
            self.table = apply_batch(&self.table, ops);
            self.affinity = apply_affinity_ops(&self.affinity, ops);
            self.gen_id += 1;
            Ok(self.gen_id)
        }
    }

    #[derive(Default)]
    struct FakeConntrack {
        entries: Vec<ConntrackFlush>,
        flushed: Vec<ConntrackFlush>,
    }

    impl ConntrackBackend for FakeConntrack {
        type Error = ();

        fn list_entries(&self) -> Result<Vec<ConntrackFlush>, ()> {
            Ok(self.entries.clone())
        }

        fn flush_entry(&mut self, entry: ConntrackFlush) -> Result<(), ()> {
            self.entries.retain(|e| e != &entry);
            self.flushed.push(entry);
            Ok(())
        }
    }

    #[test]
    fn incremental_atomically_prunes_affinity_and_drift_sweeps_live_conntrack() {
        let kernel = FakeKernel {
            gen_id: 0,
            table: NftTable::default(),
            affinity: vec![],
        };
        let mut rec = Reconciler::new(kernel, FakeConntrack::default());
        rec.bootstrap().unwrap();

        let svc_key = ServiceKey {
            vip: 1,
            proto: Proto::Udp,
            port: 53,
        };
        let ep1 = Endpoint {
            ip: 1,
            port: 5353,
            ready: true,
            terminating: false,
            is_local: true,
        };
        let ep2 = Endpoint {
            ip: 2,
            port: 5353,
            ready: true,
            terminating: false,
            is_local: true,
        };
        let snap_both = ClusterSnapshot {
            services: vec![ServiceSpec {
                key: svc_key,
                cluster_ip: 1,
                external_policy: TrafficPolicy::Cluster,
                internal_policy: TrafficPolicy::Cluster,
                session_affinity: SessionAffinity::ClientIp(3600),
                source_ranges: vec![],
                endpoints: vec![ep1, ep2],
            }],
            service_cidrs: vec![],
            pod_cidrs: vec![Cidr { base: 100, size: 10 }],
        };

        // 1. Incremental sync installs {ep1, ep2} (gen_id: 0 -> 1).
        rec.reconcile(&snap_both).unwrap();
        assert!(matches!(
            rec.trace()[0],
            TraceEvent::IncrementalSyncCommit {
                gen_id: 1,
                affinity_pruned: 0,
                flushes_enqueued: 0,
                ..
            }
        ));

        // 2. Packet pins affinity to ep2 (rng = 1) and pins both UDP conntrack entries.
        let pkt = Packet {
            src_ip: 101,
            dst_ip: 1,
            proto: Proto::Udp,
            dst_port: 53,
        };
        let (out, aff_after) = eval_nft_stateful(&rec.netlink.table, &rec.netlink.affinity, 1, &pkt);
        assert_eq!(
            out,
            RoutingOutcome::Dnat {
                ep_ip: 2,
                ep_port: 5353,
                masq: false
            }
        );
        rec.netlink.affinity = aff_after;
        assert_eq!(rec.netlink.affinity.len(), 1);
        rec.conntrack.entries.push(ConntrackFlush {
            service: svc_key,
            ep_ip: 1,
            ep_port: 5353,
        });
        rec.conntrack.entries.push(ConntrackFlush {
            service: svc_key,
            ep_ip: 2,
            ep_port: 5353,
        });

        // 3. Remove ep2 -> IncrementalSyncCommit atomically prunes @affinity AND flushes ep2 conntrack.
        let mut snap_ep1 = snap_both.clone();
        snap_ep1.services[0].endpoints.pop();
        rec.reconcile(&snap_ep1).unwrap();
        assert!(rec.netlink.affinity.is_empty());
        assert!(matches!(
            rec.trace()[1],
            TraceEvent::IncrementalSyncCommit {
                gen_id: 2,
                affinity_pruned: 1,
                flushes_enqueued: 1,
                ..
            }
        ));
        assert_eq!(
            rec.trace()[2],
            TraceEvent::FlushConntrack {
                service: 1,
                endpoint: 2
            }
        );

        // 4. Reproduce the exact TLA+ m2_drift_miss_conntrack scenario:
        //    Desired state removes ep1, AND external drift ALREADY cleared kernel table
        //    while ep1 is still pinned in live UDP conntrack.
        let mut snap_empty = snap_ep1.clone();
        snap_empty.services[0].endpoints.clear();
        rec.netlink.table = compile(&snap_empty);
        rec.netlink.gen_id += 1; // external tampering: gen_id -> 3

        rec.reconcile(&snap_empty).unwrap();
        assert!(rec.conntrack.entries.is_empty());
        assert!(matches!(
            rec.trace()[3],
            TraceEvent::DriftFullResync {
                observed_gen_id: 3,
                gen_id: 4,
                flushes_enqueued: 1,
                ..
            }
        ));
        assert_eq!(
            rec.trace()[4],
            TraceEvent::FlushConntrack {
                service: 1,
                endpoint: 1
            }
        );
    }

    #[test]
    fn post_commit_affinity_sweep_closes_toctou_race() {
        struct RacingKernel {
            inner: FakeKernel,
            race_packet_pending: bool,
            raced_entry: (proxy_core::AffinityKey, proxy_core::Target),
        }

        impl NetlinkBackend for RacingKernel {
            type Error = ();
            fn current_gen_id(&self) -> Result<u64, ()> {
                self.inner.current_gen_id()
            }
            fn dump_table(&self) -> Result<(u64, NftTable), ()> {
                self.inner.dump_table()
            }
            fn dump_affinity(&self) -> Result<AffinityCache, ()> {
                self.inner.dump_affinity()
            }
            fn commit_batch(&mut self, ops: &[NetlinkOp]) -> Result<u64, ()> {
                // Simulate an in-flight packet arriving AFTER pre-commit dump_affinity()
                // and BEFORE commit_batch() switches DNAT rules.
                if self.race_packet_pending {
                    self.race_packet_pending = false;
                    self.inner.affinity.push(self.raced_entry);
                }
                self.inner.commit_batch(ops)
            }
        }

        let svc_key = ServiceKey {
            vip: 1,
            proto: Proto::Udp,
            port: 53,
        };
        let ep1 = Endpoint {
            ip: 1,
            port: 5353,
            ready: true,
            terminating: false,
            is_local: true,
        };
        let ep2 = Endpoint {
            ip: 2,
            port: 5353,
            ready: true,
            terminating: false,
            is_local: true,
        };
        let snap_both = ClusterSnapshot {
            services: vec![ServiceSpec {
                key: svc_key,
                cluster_ip: 1,
                external_policy: TrafficPolicy::Cluster,
                internal_policy: TrafficPolicy::Cluster,
                session_affinity: SessionAffinity::ClientIp(3600),
                source_ranges: vec![],
                endpoints: vec![ep1, ep2],
            }],
            service_cidrs: vec![],
            pod_cidrs: vec![Cidr { base: 100, size: 10 }],
        };
        let mut snap_ep1 = snap_both.clone();
        snap_ep1.services[0].endpoints.pop();

        let kernel = RacingKernel {
            inner: FakeKernel {
                gen_id: 0,
                table: NftTable::default(),
                affinity: vec![],
            },
            race_packet_pending: false,
            raced_entry: (
                proxy_core::AffinityKey {
                    key: svc_key,
                    src_ip: 101,
                },
                proxy_core::to_target(ep2),
            ),
        };
        let mut rec = Reconciler::new(kernel, FakeConntrack::default());
        rec.bootstrap().unwrap();
        rec.reconcile(&snap_both).unwrap();

        // Arm TOCTOU race: packet inserts ep2 into @affinity after dump_affinity() returns empty.
        rec.netlink.race_packet_pending = true;
        rec.reconcile(&snap_ep1).unwrap();

        // Post-commit sweep must have eliminated the raced stale entry.
        assert!(
            rec.netlink.inner.affinity.is_empty(),
            "raced stale @affinity entry must be deleted by post-commit sweep"
        );
        assert!(matches!(
            rec.trace()[1],
            TraceEvent::IncrementalSyncCommit {
                affinity_pruned: 1,
                ..
            }
        ));
    }
}
