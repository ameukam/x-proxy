mod k8s;
mod k8s_proto;
mod netlink;
mod obs;
use std::collections::{HashMap, HashSet};
use std::env;
use std::io::{self, Read};
use std::net::Ipv4Addr;
use std::process;
use std::sync::mpsc::{self, RecvTimeoutError};
use std::sync::Arc;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use k8s::{
    fetch_node_info, load_kubeconfig, parse_ipv4_cidr_opt, parse_ipv6_cidr_range,
    spawn_watch_threads, DetectLocalMode, HealthCheckManager, K8sClientConfig, K8sStore,
    NodePortEntry, NodePortEntryV6,
};
use netlink::{
    apply_full_table, apply_full_table_v6, apply_incremental_ops, apply_incremental_ops_v6,
    cleanup_kube_proxy_tables, delete_table, delete_table_v6, dump_affinity,
    flush_conntrack_entries, flush_stale_live_conntrack, flush_stale_live_conntrack_v6,
    sync_masq_vips_v4, sync_nodeports_v4, sync_nodeports_v6, NftSocket,
};
use obs::{
    install_signal_handlers, is_shutting_down, log_json, start_healthz_server,
    start_metrics_server, OtlpExporter, ProxyObservability, ReconcileSpan,
};
use proxy_core::{
    apply_batch, compile, compile_v6, plan_affinity_deletes, plan_conntrack_flushes,
    plan_conntrack_flushes_v6, plan_diff, plan_diff_v6, Cidr, ClusterSnapshot, ConntrackFlush,
    ConntrackFlush128, Endpoint, NetlinkOp, NetlinkOp128, NftTable, NftTable128, PathKey, Proto,
    ServiceKey, ServiceSpec, SessionAffinity, Target, TrafficPolicy,
};

fn parse_ip(s: &str) -> u32 {
    let ip: Ipv4Addr = s
        .parse()
        .unwrap_or_else(|e| panic!("invalid IPv4 '{s}': {e}"));
    u32::from(ip)
}

fn parse_cidr(s: &str) -> Cidr {
    let (ip_str, prefix_str) = s
        .split_once('/')
        .unwrap_or_else(|| panic!("invalid CIDR '{s}'"));
    let prefix: u32 = prefix_str.parse().expect("prefix");
    let mask: u32 = if prefix == 0 {
        0
    } else {
        u32::MAX.checked_shl(32 - prefix).unwrap_or(0)
    };
    let base = parse_ip(ip_str) & mask;
    let size = if prefix == 0 {
        u32::MAX
    } else {
        1u32.checked_shl(32 - prefix).unwrap_or(u32::MAX)
    };
    Cidr { base, size }
}

fn parse_proto(s: &str) -> Proto {
    match s {
        "TCP" | "tcp" => Proto::Tcp,
        "UDP" | "udp" => Proto::Udp,
        "SCTP" | "sctp" => Proto::Sctp,
        other => panic!("unsupported proto '{other}'"),
    }
}

/// Parses compact line-based service dump:
/// `SVC <vip> <proto> <port> <affinity_timeout> <ep_ip:ep_port,...>`
fn parse_compact_snapshot(input: &str) -> ClusterSnapshot {
    let mut services = Vec::new();
    let mut pod_cidrs = vec![parse_cidr("10.244.0.0/16")];
    let mut service_cidrs = vec![parse_cidr("10.96.0.0/12")];

    for raw in input.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let parts: Vec<&str> = line.split_whitespace().collect();
        match parts[0] {
            "POD_CIDR" => {
                pod_cidrs.clear();
                pod_cidrs.push(parse_cidr(parts[1]));
            }
            "SVC_CIDR" => {
                service_cidrs.clear();
                service_cidrs.push(parse_cidr(parts[1]));
            }
            "SVC" => {
                let vip = parse_ip(parts[1]);
                let proto = parse_proto(parts[2]);
                let port: u16 = parts[3].parse().expect("port");
                let aff_timeout: u32 = parts[4].parse().expect("affinity_timeout");
                let mut endpoints = Vec::new();
                if parts.len() > 5 && parts[5] != "-" {
                    for ep_str in parts[5].split(',') {
                        if ep_str.is_empty() {
                            continue;
                        }
                        let (ip_s, port_s) = ep_str.split_once(':').expect("ep ip:port");
                        endpoints.push(Endpoint {
                            ip: parse_ip(ip_s),
                            port: port_s.parse().expect("ep port"),
                            ready: true,
                            terminating: false,
                            is_local: true,
                        });
                    }
                }
                services.push(ServiceSpec {
                    key: ServiceKey { vip, proto, port },
                    cluster_ip: vip,
                    external_policy: TrafficPolicy::Cluster,
                    internal_policy: TrafficPolicy::Cluster,
                    session_affinity: if aff_timeout > 0 {
                        SessionAffinity::ClientIp(aff_timeout)
                    } else {
                        SessionAffinity::None
                    },
                    source_ranges: vec![],
                    endpoints,
                });
            }
            other => panic!("unknown directive '{other}'"),
        }
    }

    ClusterSnapshot {
        services,
        service_cidrs,
        pod_cidrs,
    }
}

fn gen_synthetic_snapshot(num_services: usize, eps_per_svc: usize) -> ClusterSnapshot {
    let mut services = Vec::with_capacity(num_services);
    for i in 0..num_services {
        let vip = 0x0a60_0001u32 + (i as u32);
        let mut endpoints = Vec::with_capacity(eps_per_svc);
        for j in 0..eps_per_svc {
            endpoints.push(Endpoint {
                ip: 0x0af4_0001u32 + ((i * eps_per_svc + j) as u32),
                port: 8080,
                ready: true,
                terminating: false,
                is_local: true,
            });
        }
        services.push(ServiceSpec {
            key: ServiceKey {
                vip,
                proto: Proto::Tcp,
                port: 80,
            },
            cluster_ip: vip,
            external_policy: TrafficPolicy::Cluster,
            internal_policy: TrafficPolicy::Cluster,
            session_affinity: SessionAffinity::None,
            source_ranges: vec![],
            endpoints,
        });
    }
    ClusterSnapshot {
        services,
        service_cidrs: vec![parse_cidr("10.96.0.0/12")],
        pod_cidrs: vec![parse_cidr("10.244.0.0/16")],
    }
}

fn read_vm_hwm_kib() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            return rest.split_whitespace().next()?.parse().ok();
        }
    }
    None
}

fn flag_val(args: &[String], flag: &str) -> Option<String> {
    args.windows(2)
        .find(|w| w[0] == flag)
        .map(|w| w[1].clone())
}

fn tune_node_sysctls(conntrack_max: Option<u32>, route_localnet: bool) {
    #[cfg(target_os = "linux")]
    {
        if let Some(max_ct) = conntrack_max {
            let path = "/proc/sys/net/netfilter/nf_conntrack_max";
            let cur = std::fs::read_to_string(path)
                .ok()
                .and_then(|s| s.trim().parse::<u32>().ok())
                .unwrap_or(0);
            if cur < max_ct {
                if let Err(e) = std::fs::write(path, format!("{max_ct}\n")) {
                    log_json("warn", "sysctl_skipped", &[("path", path.into()), ("error", e.to_string())]);
                }
            }
        }
        if route_localnet {
            let path = "/proc/sys/net/ipv4/conf/all/route_localnet";
            if let Err(e) = std::fs::write(path, "1\n") {
                log_json("warn", "sysctl_skipped", &[("path", path.into()), ("error", e.to_string())]);
            }
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (conntrack_max, route_localnet);
}

fn run_watch_daemon(sock: &mut NftSocket, args: &[String]) {
    let kubeconfig_path = flag_val(args, "--kubeconfig").or_else(|| env::var("KUBECONFIG").ok());
    let base_cfg = kubeconfig_path.as_deref().map(|p| {
        load_kubeconfig(p).unwrap_or_else(|e| {
            log_json(
                "error",
                "kubeconfig_load_failed",
                &[("path", p.into()), ("error", e.to_string())],
            );
            process::exit(2);
        })
    });
    let default_api = match (
        env::var("KUBERNETES_SERVICE_HOST").ok(),
        env::var("KUBERNETES_SERVICE_PORT").ok(),
    ) {
        (Some(h), Some(p)) if h.contains(':') && !h.starts_with('[') => format!("https://[{h}]:{p}"),
        (Some(h), Some(p)) => format!("https://{h}:{p}"),
        _ => "https://127.0.0.1:6443".to_string(),
    };
    let api_server = flag_val(args, "--api-server")
        .or_else(|| base_cfg.as_ref().map(|c| c.api_server.clone()))
        .unwrap_or(default_api);
    let ca_cert_path = flag_val(args, "--ca-cert")
        .or_else(|| base_cfg.as_ref().and_then(|c| c.ca_cert_path.clone()))
        .or_else(|| {
            if base_cfg.is_none() {
                Some("/var/run/secrets/kubernetes.io/serviceaccount/ca.crt".into())
            } else {
                None
            }
        });
    let ca_cert_pem = if flag_val(args, "--ca-cert").is_some() {
        None
    } else {
        base_cfg.as_ref().and_then(|c| c.ca_cert_pem.clone())
    };
    let token_file = flag_val(args, "--token-file")
        .or_else(|| base_cfg.as_ref().and_then(|c| c.token_file.clone()))
        .or_else(|| {
            if base_cfg.is_none() {
                Some("/var/run/secrets/kubernetes.io/serviceaccount/token".into())
            } else {
                None
            }
        });
    let bearer_token = flag_val(args, "--token")
        .or_else(|| base_cfg.as_ref().and_then(|c| c.bearer_token.clone()));
    let node_name = flag_val(args, "--node-name")
        .or_else(|| env::var("NODE_NAME").ok())
        .unwrap_or_default();
    let explicit_zone = flag_val(args, "--node-zone")
        .or_else(|| env::var("NODE_ZONE").ok())
        .unwrap_or_default();
    let service_proxy_name = flag_val(args, "--service-proxy-name")
        .or_else(|| env::var("SERVICE_PROXY_NAME").ok())
        .unwrap_or_default();
    let detect_local_flag = flag_val(args, "--detect-local-mode").unwrap_or_else(|| "ClusterCIDR".into());
    let detect_local = match detect_local_flag.as_str() {
        "NodeCIDR" => DetectLocalMode::NodeCidr,
        "InterfaceNamePrefix" => match flag_val(args, "--interface-name-prefix") {
            Some(pfx) => DetectLocalMode::InterfaceNamePrefix(pfx),
            None => {
                log_json(
                    "error",
                    "invalid_flag",
                    &[("message", "--detect-local-mode=InterfaceNamePrefix requires --interface-name-prefix".into())],
                );
                process::exit(2);
            }
        },
        "BridgeInterface" => match flag_val(args, "--bridge-interface") {
            Some(br) => DetectLocalMode::BridgeInterface(br),
            None => {
                log_json(
                    "error",
                    "invalid_flag",
                    &[("message", "--detect-local-mode=BridgeInterface requires --bridge-interface".into())],
                );
                process::exit(2);
            }
        },
        _ => DetectLocalMode::ClusterCidr,
    };
    let cluster_cidr_raw = flag_val(args, "--cluster-cidr")
        .or_else(|| flag_val(args, "--pod-cidr"))
        .unwrap_or_else(|| "10.244.0.0/16".into());
    let mut pod_cidrs_v4: Vec<Cidr> = Vec::new();
    let mut pod_cidrs_v6: Vec<([u8; 16], [u8; 16])> = Vec::new();
    for entry in cluster_cidr_raw.split(',').map(str::trim).filter(|s| !s.is_empty()) {
        if let Some(v4) = parse_ipv4_cidr_opt(entry) {
            pod_cidrs_v4.push(v4);
        } else if let Some(v6) = parse_ipv6_cidr_range(entry) {
            pod_cidrs_v6.push(v6);
        }
    }
    if pod_cidrs_v4.is_empty() {
        pod_cidrs_v4.push(parse_cidr("10.244.0.0/16"));
    }
    let nodeport_addrs_raw = flag_val(args, "--nodeport-addresses").unwrap_or_default();
    let nodeport_primary = nodeport_addrs_raw.eq_ignore_ascii_case("primary");
    let mut static_np_v4: Vec<Cidr> = Vec::new();
    let mut static_np_v6: Vec<([u8; 16], [u8; 16])> = Vec::new();
    if !nodeport_primary {
        for entry in nodeport_addrs_raw.split(',').map(str::trim).filter(|s| !s.is_empty()) {
            if let Some(v4) = parse_ipv4_cidr_opt(entry) {
                static_np_v4.push(v4);
            } else if let Some(v6) = parse_ipv6_cidr_range(entry) {
                static_np_v6.push(v6);
            }
        }
    }
    let service_cidr_raw = flag_val(args, "--service-cidr").unwrap_or_else(|| "10.96.0.0/12".into());
    let service_cidr = parse_ipv4_cidr_opt(&service_cidr_raw).unwrap_or_else(|| {
        log_json(
            "error",
            "invalid_flag",
            &[("flag", "--service-cidr".into()), ("value", service_cidr_raw)],
        );
        process::exit(2);
    });
    let min_sync_ms: u64 = flag_val(args, "--min-sync-ms")
        .and_then(|v| v.parse().ok())
        .unwrap_or(25);
    let drift_check_secs: u64 = flag_val(args, "--drift-check-secs")
        .and_then(|v| v.parse().ok())
        .unwrap_or(5);
    let healthz_bind = flag_val(args, "--healthz-bind-address")
        .unwrap_or_else(|| "0.0.0.0:10256".into());
    let metrics_bind = flag_val(args, "--metrics-bind-address")
        .unwrap_or_else(|| "0.0.0.0:10249".into());
    let drain_secs: u64 = flag_val(args, "--drain-secs")
        .and_then(|v| v.parse().ok())
        .unwrap_or(0);
    let affinity_max_size: u32 = flag_val(args, "--affinity-max-size")
        .and_then(|v| v.parse().ok())
        .unwrap_or(262_144);
    sock.set_affinity_max_size(affinity_max_size);
    sock.set_detect_local(detect_local.clone());
    let cleanup_on_exit = args.iter().any(|a| a == "--cleanup-on-exit");
    let cleanup_kube_proxy = args.iter().any(|a| a == "--cleanup-kube-proxy");
    let conntrack_max: Option<u32> = flag_val(args, "--conntrack-max").and_then(|v| v.parse().ok());
    let route_localnet = args.iter().any(|a| a == "--route-localnet");

    let mut pending_cleanup_kp = cleanup_kube_proxy;
    tune_node_sysctls(conntrack_max, route_localnet);

    install_signal_handlers();
    let obs = Arc::new(ProxyObservability::new());
    obs.set_affinity_capacity(sock.affinity_max_size());
    let _healthz_srv = start_healthz_server(&healthz_bind, Arc::clone(&obs));
    let _metrics_srv = start_metrics_server(&metrics_bind, Arc::clone(&obs));
    let otlp_endpoint =
        flag_val(args, "--otlp-endpoint").or_else(|| env::var("OTEL_EXPORTER_OTLP_ENDPOINT").ok());
    let otlp = otlp_endpoint.as_deref().and_then(OtlpExporter::start);
    let cfg = K8sClientConfig {
        api_server: api_server.clone(),
        ca_cert_path,
        ca_cert_pem,
        client_cert_path: base_cfg.as_ref().and_then(|c| c.client_cert_path.clone()),
        client_cert_pem: base_cfg.as_ref().and_then(|c| c.client_cert_pem.clone()),
        client_key_path: base_cfg.as_ref().and_then(|c| c.client_key_path.clone()),
        client_key_pem: base_cfg.as_ref().and_then(|c| c.client_key_pem.clone()),
        token_file,
        bearer_token,
        exec_auth: base_cfg.as_ref().and_then(|c| c.exec_auth.clone()),
        use_protobuf: flag_val(args, "--content-type")
            .is_some_and(|v| v.eq_ignore_ascii_case("protobuf")),
    };
    if args.iter().any(|a| a == "--enable-policy") {
        if let Err(e) = k8s::spawn_policy_reconciler(cfg.clone()) {
            obs::log_json("error", "policy_reconciler_start_failed", &[("err", e.to_string())]);
        }
    }
    let explicit_pod_cidrs_v6 = !pod_cidrs_v6.is_empty();
    let mut last_node_info = fetch_node_info(&cfg, &node_name).unwrap_or_default();
    obs.set_excluded_from_lb(last_node_info.excluded_from_lb);
    if detect_local == DetectLocalMode::NodeCidr {
        if !last_node_info.pod_cidrs_v4.is_empty() {
            pod_cidrs_v4 = last_node_info.pod_cidrs_v4.clone();
        }
        if !last_node_info.pod_cidrs_v6.is_empty() {
            pod_cidrs_v6 = last_node_info.pod_cidrs_v6.clone();
        }
    } else if !explicit_pod_cidrs_v6 && !last_node_info.pod_cidrs_v6.is_empty() {
        pod_cidrs_v6 = last_node_info.pod_cidrs_v6.clone();
    }
    sock.set_pod_cidrs_v6(pod_cidrs_v6.clone());
    if nodeport_primary {
        let np4: Vec<Cidr> = last_node_info
            .node_ips_v4
            .iter()
            .map(|&ip| Cidr { base: ip, size: 1 })
            .collect();
        let np6: Vec<([u8; 16], [u8; 16])> = last_node_info
            .node_ips_v6
            .iter()
            .map(|&ip| (ip, ip))
            .collect();
        sock.set_nodeport_addrs(np4, np6);
    } else {
        sock.set_nodeport_addrs(static_np_v4, static_np_v6);
    }
    let node_zone = if !explicit_zone.is_empty() {
        explicit_zone
    } else {
        last_node_info.zone.clone()
    };
    log_json(
        "info",
        "daemon_start",
        &[
            ("api_server", api_server.clone()),
            ("node", node_name.clone()),
            ("zone", node_zone.clone()),
            ("detect_local", format!("{detect_local:?}")),
            ("healthz", healthz_bind.clone()),
            ("metrics", metrics_bind.clone()),
            ("otlp", otlp_endpoint.unwrap_or_default()),
            ("min_sync_ms", min_sync_ms.to_string()),
        ],
    );

    let (tx, rx) = mpsc::channel();
    if let Err(e) = spawn_watch_threads(cfg.clone(), tx, Arc::clone(&obs)) {
        log_json("error", "watch_start_failed", &[("error", e.to_string())]);
        process::exit(1);
    }
    let mut store = K8sStore::new(node_name.clone(), pod_cidrs_v4[0], service_cidr)
        .with_pod_cidrs(pod_cidrs_v4)
        .with_node_zone(node_zone)
        .with_service_proxy_name(service_proxy_name);
    let mut health_mgr = HealthCheckManager::new();
    let mut initialized = false;
    let mut v4_by_svc: HashMap<(String, String), NftTable> = HashMap::new();
    let mut v6_by_svc: HashMap<(String, String), NftTable128> = HashMap::new();
    let mut np_by_svc: HashMap<(String, String), Vec<NodePortEntry>> = HashMap::new();
    let mut np6_by_svc: HashMap<(String, String), Vec<NodePortEntryV6>> = HashMap::new();
    let mut masq4_by_svc: HashMap<(String, String), Vec<(u32, Proto, u16)>> = HashMap::new();
    let mut mirror = None;
    let mut mirror_v6 = None;
    let mut last_gen: Option<u32> = None;
    let mut last_handles: (Option<u64>, Option<u64>) = (None, None);
    let mut dirty = false;
    let mut last_drift_check = Instant::now();
    loop {
        if is_shutting_down() {
            log_json("info", "shutdown_start", &[("drain_secs", drain_secs.to_string())]);
            if drain_secs > 0 {
                // Mark local healthCheckNodePort endpoints unhealthy during cloud LB drain window.
                let mut drain_hcs = store.to_health_checks();
                for hc in &mut drain_hcs {
                    hc.local_endpoints = 0;
                }
                health_mgr.sync(&drain_hcs);
                std::thread::sleep(Duration::from_secs(drain_secs));
            }
            health_mgr.sync(&[]);
            if cleanup_on_exit {
                let _ = delete_table(sock);
                let _ = delete_table_v6(sock);
            }
            log_json("info", "shutdown_complete", &[]);
            break;
        }

        let wait_dur = if dirty && store.is_ready() {
            Duration::from_millis(min_sync_ms)
        } else {
            Duration::from_millis(200)
        };

        match rx.recv_timeout(wait_dur) {
            Ok(msg) => {
                store.apply_msg(msg);
                dirty = true;
                // Drain any immediately queued events before waiting out the debounce window
                while let Ok(more) = rx.try_recv() {
                    store.apply_msg(more);
                }
                if initialized {
                    continue;
                }
            }
            Err(RecvTimeoutError::Timeout) => {}
            Err(RecvTimeoutError::Disconnected) => {
                log_json("error", "watch_channels_closed", &[]);
                if !is_shutting_down() {
                    process::exit(1);
                }
                break;
            }
        }

        if !store.is_ready() {
            continue;
        }

        let drift_due = last_drift_check.elapsed() >= Duration::from_secs(drift_check_secs);
        if !dirty && initialized && !drift_due {
            continue;
        }
        if drift_due {
            last_drift_check = Instant::now();
            if let Some(info) = fetch_node_info(&cfg, &node_name) {
                obs.set_excluded_from_lb(info.excluded_from_lb);
                let mut node_net_changed = false;
                if detect_local == DetectLocalMode::NodeCidr {
                    if !info.pod_cidrs_v4.is_empty() && info.pod_cidrs_v4 != last_node_info.pod_cidrs_v4 {
                        store.set_pod_cidrs(info.pod_cidrs_v4.clone());
                        node_net_changed = true;
                    }
                    if !info.pod_cidrs_v6.is_empty() && info.pod_cidrs_v6 != last_node_info.pod_cidrs_v6 {
                        sock.set_pod_cidrs_v6(info.pod_cidrs_v6.clone());
                        node_net_changed = true;
                    }
                } else if !explicit_pod_cidrs_v6
                    && !info.pod_cidrs_v6.is_empty()
                    && info.pod_cidrs_v6 != last_node_info.pod_cidrs_v6
                {
                    sock.set_pod_cidrs_v6(info.pod_cidrs_v6.clone());
                    node_net_changed = true;
                }
                if nodeport_primary
                    && (info.node_ips_v4 != last_node_info.node_ips_v4
                        || info.node_ips_v6 != last_node_info.node_ips_v6)
                {
                    let np4: Vec<Cidr> = info
                        .node_ips_v4
                        .iter()
                        .map(|&ip| Cidr { base: ip, size: 1 })
                        .collect();
                    let np6: Vec<([u8; 16], [u8; 16])> = info
                        .node_ips_v6
                        .iter()
                        .map(|&ip| (ip, ip))
                        .collect();
                    sock.set_nodeport_addrs(np4, np6);
                    node_net_changed = true;
                }
                if node_net_changed {
                    dirty = true;
                    initialized = false;
                }
                last_node_info = info;
            }
        }

        let live_gen = match sock.query_gen_id() {
            Ok(g) => g,
            Err(e) => {
                obs.record_error();
                eprintln!("[x-proxy] NFT_MSG_GETGEN error: {e}");
                continue;
            }
        };
        // Per-table drift detection: global nf_tables gen_id is also bumped by other CNIs (e.g. kindnet).
        // Only trigger drift_full when x-proxy's own IPv4/IPv6 table was deleted or replaced.
        let gen_changed = last_gen.is_some_and(|g| g != live_gen);
        let drifted = if gen_changed && initialized {
            match sock.query_table_handles() {
                Ok((h4, h6)) => {
                    let v4_lost = h4.is_none() || h4 != last_handles.0;
                    let v6_lost = mirror_v6.is_some() && (h6.is_none() || h6 != last_handles.1);
                    if !v4_lost && !v6_lost {
                        last_gen = Some(live_gen);
                        false
                    } else {
                        true
                    }
                }
                Err(_) => true,
            }
        } else {
            false
        };
        if !dirty && !drifted && initialized {
            continue;
        }
        let t0 = Instant::now();
        let (needs_full, dirty_keys) = store.take_dirty();
        let do_full = !initialized || drifted || needs_full;

        let (kind, svc_count, svc_v6_count, ops_count, aff_pruned, udp_flushed) = if do_full {
            // Single-pass init_full: compile each IPv4 service once while populating per-service caches
            v4_by_svc.clear();
            v6_by_svc.clear();
            np_by_svc.clear();
            np6_by_svc.clear();
            masq4_by_svc.clear();
            let mut desired = NftTable {
                service_cidrs_set: vec![store.service_cidr()],
                pod_cidrs_set: store.pod_cidrs().to_vec(),
                ..NftTable::default()
            };
            let mut seen_lb: HashSet<u32> = HashSet::new();
            let mut seen_cips: HashSet<u32> = HashSet::new();
            let mut s4 = 0usize;
            let mut all_nps: Vec<NodePortEntry> = Vec::new();
            let mut all_np6: Vec<NodePortEntryV6> = Vec::new();
            let mut all_masq4: Vec<(u32, Proto, u16)> = Vec::new();

            for key in store.service_keys() {
                let sub_snap = store.build_v4_snapshot_for(&key);
                if !sub_snap.services.is_empty() {
                    s4 += sub_snap.services.len();
                    let sub4 = compile(&sub_snap);
                    desired.single_ep_map.extend(sub4.single_ep_map.iter().cloned());
                    desired.ep_ring_map.extend(sub4.ep_ring_map.iter().cloned());
                    desired.dispatch_vmap.extend(sub4.dispatch_vmap.iter().cloned());
                    desired
                        .affinity_timeout_map
                        .extend(sub4.affinity_timeout_map.iter().cloned());
                    desired.no_ep_reject_set.extend(sub4.no_ep_reject_set.iter().cloned());
                    desired.no_ep_drop_set.extend(sub4.no_ep_drop_set.iter().cloned());
                    desired.firewall_ranges.extend(sub4.firewall_ranges.iter().cloned());
                    for &cip in &sub4.cluster_ips_set {
                        if seen_cips.insert(cip) {
                            desired.cluster_ips_set.push(cip);
                        }
                    }
                    for &k in &sub4.lb_chains {
                        if seen_lb.insert(k) {
                            desired.lb_chains.push(k);
                        }
                    }
                    v4_by_svc.insert(key.clone(), sub4);
                }
                let sub6 = compile_v6(&store.build_v6_snapshot_for(&key));
                if !sub6.single_ep_map.is_empty()
                    || !sub6.dispatch_vmap.is_empty()
                    || !sub6.no_ep_drop_set.is_empty()
                    || !sub6.no_ep_reject_set.is_empty()
                {
                    v6_by_svc.insert(key.clone(), sub6);
                }
                let sub_np = store.build_nodeports_for(&key);
                if !sub_np.is_empty() {
                    all_nps.extend(sub_np.iter().cloned());
                    np_by_svc.insert(key.clone(), sub_np);
                }
                let sub_np6 = store.build_nodeports_v6_for(&key);
                if !sub_np6.is_empty() {
                    all_np6.extend(sub_np6.iter().cloned());
                    np6_by_svc.insert(key.clone(), sub_np6);
                }
                let sub_mq4 = store.build_ext_masq_vips_v4_for(&key);
                if !sub_mq4.is_empty() {
                    all_masq4.extend(sub_mq4.iter().copied());
                    masq4_by_svc.insert(key, sub_mq4);
                }
            }
            let desired_v6 = compile_v6(&store.to_v6_snapshot());
            let s6 = v6_by_svc.len();
            match apply_full_table(sock, &desired, true) {
                Ok(m) => {
                    mirror = Some(m);
                    let mut flushed =
                        flush_stale_live_conntrack(sock, &desired).unwrap_or_else(|e| {
                            eprintln!("[x-proxy] ctnetlink full sweep error: {e}");
                            0
                        });
                    if s6 > 0 || !all_np6.is_empty() {
                        match apply_full_table_v6(sock, &desired_v6, true) {
                            Ok(m6) => {
                                flushed += flush_stale_live_conntrack_v6(sock, &m6).unwrap_or(0);
                                mirror_v6 = Some(m6);
                            }
                            Err(e) => eprintln!("[x-proxy] apply_full_table_v6 error: {e}"),
                        }
                    }
                    if let Some(m) = &mut mirror {
                        if let Err(e) = sync_nodeports_v4(sock, m, &[], &all_nps) {
                            eprintln!("[x-proxy] sync_nodeports_v4 full error: {e}");
                        }
                    }
                    if let Err(e) = sync_masq_vips_v4(sock, &[], &all_masq4) {
                        eprintln!("[x-proxy] sync_masq_vips_v4 full error: {e}");
                    }
                    if let Some(m6) = &mut mirror_v6 {
                        if let Err(e) = sync_nodeports_v6(sock, m6, &[], &all_np6) {
                            eprintln!("[x-proxy] sync_nodeports_v6 full error: {e}");
                        }
                    }
                    initialized = true;
                    if pending_cleanup_kp {
                        pending_cleanup_kp = false;
                        match cleanup_kube_proxy_tables(sock) {
                            Ok(()) => log_json("info", "cleanup_kube_proxy_ok", &[]),
                            Err(e) => log_json("warn", "cleanup_kube_proxy_error", &[("error", e.to_string())]),
                        }
                    }
                    (
                        if drifted { "drift_full" } else { "init_full" },
                        s4,
                        s6,
                        0usize,
                        0usize,
                        flushed,
                    )
                }
                Err(e) => {
                    obs.record_error();
                    eprintln!("[x-proxy] apply_full_table error: {e}");
                    continue;
                }
            }
        } else {
            let empty_tbl = NftTable {
                service_cidrs_set: vec![store.service_cidr()],
                pod_cidrs_set: store.pod_cidrs().to_vec(),
                ..NftTable::default()
            };
            let mut ops: Vec<NetlinkOp> = Vec::new();
            let mut udp_plan: Vec<ConntrackFlush> = Vec::new();
            let mut ops6: Vec<NetlinkOp128> = Vec::new();
            let mut udp_plan_v6: Vec<ConntrackFlush128> = Vec::new();
            let mut old_np_all: Vec<NodePortEntry> = Vec::new();
            let mut new_np_all: Vec<NodePortEntry> = Vec::new();
            let mut old_np6_all: Vec<NodePortEntryV6> = Vec::new();
            let mut new_np6_all: Vec<NodePortEntryV6> = Vec::new();
            let mut old_masq4_all: Vec<(u32, Proto, u16)> = Vec::new();
            let mut new_masq4_all: Vec<(u32, Proto, u16)> = Vec::new();
            for key in &dirty_keys {
                let old4 = v4_by_svc.get(key).unwrap_or(&empty_tbl);
                let new4 = compile(&store.build_v4_snapshot_for(key));
                for op in plan_diff(old4, &new4) {
                    if !matches!(op, NetlinkOp::DelLbChain(_)) {
                        ops.push(op);
                    }
                }
                udp_plan.extend(plan_conntrack_flushes(old4, &new4));
                if new4.single_ep_map.is_empty()
                    && new4.dispatch_vmap.is_empty()
                    && new4.no_ep_drop_set.is_empty()
                    && new4.no_ep_reject_set.is_empty()
                {
                    v4_by_svc.remove(key);
                } else {
                    v4_by_svc.insert(key.clone(), new4);
                }

                let empty_tbl_v6 = NftTable128::default();
                let old6 = v6_by_svc.get(key).unwrap_or(&empty_tbl_v6);
                let new6 = compile_v6(&store.build_v6_snapshot_for(key));
                for op in plan_diff_v6(old6, &new6) {
                    if !matches!(op, NetlinkOp128::DelLbChain(_)) {
                        ops6.push(op);
                    }
                }
                udp_plan_v6.extend(plan_conntrack_flushes_v6(old6, &new6));
                if new6.single_ep_map.is_empty()
                    && new6.dispatch_vmap.is_empty()
                    && new6.no_ep_drop_set.is_empty()
                    && new6.no_ep_reject_set.is_empty()
                {
                    v6_by_svc.remove(key);
                } else {
                    v6_by_svc.insert(key.clone(), new6);
                }
                if let Some(prev_np) = np_by_svc.remove(key) {
                    old_np_all.extend(prev_np);
                }
                let next_np = store.build_nodeports_for(key);
                if !next_np.is_empty() {
                    new_np_all.extend(next_np.clone());
                    np_by_svc.insert(key.clone(), next_np);
                }
                if let Some(prev_np6) = np6_by_svc.remove(key) {
                    old_np6_all.extend(prev_np6);
                }
                let next_np6 = store.build_nodeports_v6_for(key);
                if !next_np6.is_empty() {
                    new_np6_all.extend(next_np6.clone());
                    np6_by_svc.insert(key.clone(), next_np6);
                }
                if let Some(prev_mq4) = masq4_by_svc.remove(key) {
                    old_masq4_all.extend(prev_mq4);
                }
                let next_mq4 = store.build_ext_masq_vips_v4_for(key);
                if !next_mq4.is_empty() {
                    new_masq4_all.extend(next_mq4.clone());
                    masq4_by_svc.insert(key.clone(), next_mq4);
                }
            }
            let ops_len = ops.len();
            let had_aff = mirror.as_ref().is_some_and(|m| m.has_affinity());
            let commit_res = if let Some(m) = &mut mirror {
                apply_incremental_ops(sock, m, &ops)
            } else {
                Err(io::Error::new(io::ErrorKind::Other, "missing mirror"))
            };
            if let Err(e) = commit_res {
                eprintln!("[x-proxy] incremental v4 commit failed ({e}), will full-sync next");
                initialized = false;
                continue;
            }
            let np_ops = if let Some(m) = &mut mirror {
                sync_nodeports_v4(sock, m, &old_np_all, &new_np_all).unwrap_or_else(|e| {
                    eprintln!("[x-proxy] sync_nodeports_v4 error: {e}");
                    0
                })
            } else {
                0
            };

            let mut aff_pruned = 0usize;
            if (ops_len > 0 || np_ops > 0)
                && (had_aff || mirror.as_ref().is_some_and(|m| m.has_affinity()))
            {
                if let Ok(raw_aff) = dump_affinity(sock) {
                    if !raw_aff.is_empty() {
                        let mut aff_dels = Vec::new();
                        for (ak, ep_ip, ep_port) in raw_aff {
                            let pk = PathKey {
                                key: ak.key,
                                is_external: proxy_core::is_external_src(store.pod_cidrs(), ak.src_ip),
                            };
                            let valid_vip = v4_by_svc.values().any(|sub| {
                                let ep_is_local = sub
                                    .single_ep_map
                                    .iter()
                                    .find(|(p, t)| {
                                        *p == pk && t.ep_ip == ep_ip && t.ep_port == ep_port
                                    })
                                    .map(|(_, t)| t.ep_is_local)
                                    .or_else(|| {
                                        sub.ep_ring_map
                                            .iter()
                                            .find(|(rk, t)| {
                                                rk.path == pk
                                                    && t.ep_ip == ep_ip
                                                    && t.ep_port == ep_port
                                            })
                                            .map(|(_, t)| t.ep_is_local)
                                    });
                                if let Some(loc) = ep_is_local {
                                    let t = Target {
                                        ep_ip,
                                        ep_port,
                                        ep_is_local: loc,
                                    };
                                    plan_affinity_deletes(sub, &[(ak, t)]).is_empty()
                                } else {
                                    false
                                }
                            });
                            let valid_np = np_by_svc.values().any(|nps| {
                                nps.iter().any(|np| {
                                    np.affinity_timeout.is_some()
                                        && np.proto == ak.key.proto
                                        && np.node_port == ak.key.port
                                        && np.endpoints.contains(&(ep_ip, ep_port))
                                })
                            });
                            if !valid_vip && !valid_np {
                                aff_dels.push(NetlinkOp::DelAffinityElem(ak));
                            }
                        }
                        aff_pruned = aff_dels.len();
                        if !aff_dels.is_empty() {
                            if let Some(m) = &mut mirror {
                                let _ = apply_incremental_ops(sock, m, &aff_dels);
                            }
                        }
                    }
                }
            }
            let flushed = flush_conntrack_entries(sock, &udp_plan).unwrap_or_else(|e| {
                eprintln!("[x-proxy] ctnetlink flush error: {e}");
                0
            });

            let (v6_ops, v6_aff_pruned, v6_udp_flushed) =
                if !ops6.is_empty() || !udp_plan_v6.is_empty() {
                    if let Some(m6) = &mut mirror_v6 {
                        apply_incremental_ops_v6(sock, m6, &ops6, &udp_plan_v6).unwrap_or_else(|e| {
                            eprintln!("[x-proxy] apply_incremental_ops_v6 error: {e}");
                            (0, 0, 0)
                        })
                    } else {
                        let desired_v6 = compile_v6(&store.to_v6_snapshot());
                        match apply_full_table_v6(sock, &desired_v6, true) {
                            Ok(m6) => {
                                let f6 = flush_stale_live_conntrack_v6(sock, &m6).unwrap_or(0);
                                mirror_v6 = Some(m6);
                                (ops6.len(), 0, f6)
                            }
                            Err(e) => {
                                eprintln!("[x-proxy] apply_full_table_v6 (inc init) error: {e}");
                                (0, 0, 0)
                            }
                        }
                    }
                } else {
                    (0, 0, 0)
                };

            let masq4_ops =
                sync_masq_vips_v4(sock, &old_masq4_all, &new_masq4_all).unwrap_or_else(|e| {
                    eprintln!("[x-proxy] sync_masq_vips_v4 error: {e}");
                    0
                });
            if mirror_v6.is_none() && !new_np6_all.is_empty() {
                match apply_full_table_v6(sock, &NftTable128::default(), true) {
                    Ok(m6) => mirror_v6 = Some(m6),
                    Err(e) => eprintln!("[x-proxy] apply_full_table_v6 (np6 init) error: {e}"),
                }
            }
            let np6_ops = if let Some(m6) = &mut mirror_v6 {
                sync_nodeports_v6(sock, m6, &old_np6_all, &new_np6_all).unwrap_or_else(|e| {
                    eprintln!("[x-proxy] sync_nodeports_v6 error: {e}");
                    0
                })
            } else {
                0
            };

            (
                "incremental",
                v4_by_svc.len(),
                v6_by_svc.len(),
                ops_len + v6_ops + np_ops + masq4_ops + np6_ops,
                aff_pruned + v6_aff_pruned,
                flushed + v6_udp_flushed,
            )
        };

        let hcs = store.to_health_checks();
        health_mgr.sync(&hcs);
        last_gen = sock.query_gen_id().ok();
        if let Ok(handles) = sock.query_table_handles() {
            last_handles = handles;
        }
        dirty = false;
        let elapsed_us = t0.elapsed().as_micros() as u64;
        let now_ns = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos() as u64)
            .unwrap_or(0);
        let now_ms = now_ns / 1_000_000;
        for trig_ms in store.take_trigger_times() {
            if now_ms >= trig_ms {
                obs.record_network_programming_us((now_ms - trig_ms).saturating_mul(1_000));
            }
        }
        let gen_id = last_gen.unwrap_or(0);
        obs.record_reconcile(
            kind,
            svc_count,
            svc_v6_count,
            np_by_svc.values().map(Vec::len).sum(),
            np6_by_svc.values().map(Vec::len).sum(),
            hcs.len(),
            ops_count,
            aff_pruned,
            udp_flushed,
            elapsed_us,
            gen_id,
        );
        if let Some(exp) = &otlp {
            exp.emit_reconcile_span(ReconcileSpan {
                kind: kind.to_string(),
                start_unix_ns: now_ns.saturating_sub(elapsed_us.saturating_mul(1_000)),
                end_unix_ns: now_ns,
                services_v4: svc_count,
                services_v6: svc_v6_count,
                ops: ops_count,
                gen_id,
            });
        }
        log_json(
            "info",
            "reconcile",
            &[
                ("kind", kind.into()),
                ("services_v4", svc_count.to_string()),
                ("services_v6", svc_v6_count.to_string()),
                ("ops", ops_count.to_string()),
                ("aff_pruned", aff_pruned.to_string()),
                ("udp_flushed", udp_flushed.to_string()),
                ("elapsed_us", elapsed_us.to_string()),
                ("gen_id", gen_id.to_string()),
            ],
        );
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!(
            "usage: proxy-linux <gen-id | delete | apply-stdin [--no-hooks] | apply-inc-stdin | flush-udp <vip> <port> <ep_ip> <ep_port> | bench-scale <N> <K> | watch [--api-server URL] [--ca-cert PATH] [--token-file PATH | --token STR] [--node-name NAME]>"
        );
        process::exit(2);
    }

    let mut sock = NftSocket::open().expect("open NETLINK_NETFILTER socket");

    match args[1].as_str() {
        "gen-id" => {
            let t0 = Instant::now();
            let id = sock.query_gen_id().expect("query_gen_id");
            let us = t0.elapsed().as_micros();
            println!("gen_id={id} elapsed_us={us}");
        }
        "delete" => {
            delete_table(&mut sock).expect("delete ip table");
            let _ = delete_table_v6(&mut sock);
        }
        "flush-udp" => {
            let vip = parse_ip(&args[2]);
            let port: u16 = args[3].parse().expect("port");
            let ep_ip = parse_ip(&args[4]);
            let ep_port: u16 = args[5].parse().expect("ep_port");
            let t0 = Instant::now();
            let flushed = flush_conntrack_entries(
                &mut sock,
                &[ConntrackFlush {
                    service: ServiceKey {
                        vip,
                        proto: Proto::Udp,
                        port,
                    },
                    ep_ip,
                    ep_port,
                }],
            )
            .expect("flush_conntrack_entries");
            println!("flushed={flushed} elapsed_us={}", t0.elapsed().as_micros());
        }
        "apply-stdin" => {
            let attach_hooks = !args.iter().any(|a| a == "--no-hooks");
            let mut buf = String::new();
            io::stdin().read_to_string(&mut buf).expect("read stdin");
            let snap = parse_compact_snapshot(&buf);
            let t0 = Instant::now();
            let tbl = compile(&snap);
            let compile_ms = t0.elapsed().as_secs_f64() * 1000.0;
            let t1 = Instant::now();
            apply_full_table(&mut sock, &tbl, attach_hooks).expect("netlink apply_full_table");
            let nl_ms = t1.elapsed().as_secs_f64() * 1000.0;
            let gen_id = sock.query_gen_id().unwrap_or(0);
            println!(
                "services={} compile_ms={compile_ms:.2} netlink_ms={nl_ms:.2} total_ms={:.2} gen_id={gen_id}",
                snap.services.len(),
                compile_ms + nl_ms
            );
        }
        "apply-inc-stdin" => {
            let mut buf = String::new();
            io::stdin().read_to_string(&mut buf).expect("read stdin");
            let (s1, s2) = buf.split_once("\n---\n").expect("expected --- separator");
            let snap1 = parse_compact_snapshot(s1);
            let snap2 = parse_compact_snapshot(s2);
            let tbl1 = compile(&snap1);
            let tbl2 = compile(&snap2);
            let mut mirror = apply_full_table(&mut sock, &tbl1, true).expect("full sync");
            let ops = plan_diff(&tbl1, &tbl2);
            let t0 = Instant::now();
            apply_incremental_ops(&mut sock, &mut mirror, &ops).expect("incremental sync");
            let nl_us = t0.elapsed().as_micros();
            println!("inc_ops={} netlink_us={nl_us}", ops.len());
        }
        "bench-scale" => {
            let n: usize = args[2].parse().expect("N services");
            let k: usize = args[3].parse().expect("K endpoints/svc");

            let snap1 = gen_synthetic_snapshot(n, k);
            let t_full0 = Instant::now();
            let tbl1 = compile(&snap1);
            let compile_ms = t_full0.elapsed().as_secs_f64() * 1000.0;
            let t_nl0 = Instant::now();
            let mut mirror = apply_full_table(&mut sock, &tbl1, true).expect("netlink full sync");
            let full_nl_ms = t_nl0.elapsed().as_secs_f64() * 1000.0;
            let full_total_ms = t_full0.elapsed().as_secs_f64() * 1000.0;
            let mut cur_gen = sock.query_gen_id().expect("gen_id after full");

            let mut cur_snap = snap1;
            let mut cur_tbl = tbl1;
            let mut inc_totals_ms = Vec::with_capacity(10);
            let mut inc_nl_us = Vec::with_capacity(10);
            let mut gen_us_list = Vec::with_capacity(10);
            let mut last_ops = 0usize;

            for trial in 0..10u32 {
                let mut next_snap = cur_snap.clone();
                next_snap.services[0].endpoints[0].ip = 0x0af4_fe01 + trial;

                let t_inc0 = Instant::now();
                let g = sock.query_gen_id().expect("O(1) gen_id check");
                assert_eq!(g, cur_gen, "unexpected external drift");
                let g_us = t_inc0.elapsed().as_micros();

                let next_tbl = compile(&next_snap);
                let diff_ops = plan_diff(&cur_tbl, &next_tbl);
                last_ops = diff_ops.len();
                let _shadow = apply_batch(&cur_tbl, &diff_ops);

                let t_inc_nl = Instant::now();
                apply_incremental_ops(&mut sock, &mut mirror, &diff_ops)
                    .expect("netlink incremental sync");
                let nl_us = t_inc_nl.elapsed().as_micros();
                let tot_ms = t_inc0.elapsed().as_secs_f64() * 1000.0;

                cur_gen = sock.query_gen_id().expect("gen_id after inc");
                cur_snap = next_snap;
                cur_tbl = next_tbl;
                gen_us_list.push(g_us);
                inc_nl_us.push(nl_us);
                inc_totals_ms.push(tot_ms);
            }

            inc_totals_ms.sort_by(|a, b| a.total_cmp(b));
            inc_nl_us.sort_unstable();
            gen_us_list.sort_unstable();
            let med_tot = inc_totals_ms[inc_totals_ms.len() / 2];
            let med_nl_us = inc_nl_us[inc_nl_us.len() / 2];
            let med_gen_us = gen_us_list[gen_us_list.len() / 2];
            let rss_kib = read_vm_hwm_kib().unwrap_or(0);

            println!(
                "x-proxy-netlink N={n} K={k} | full_total_ms={full_total_ms:.2} (compile={compile_ms:.2} netlink={full_nl_ms:.2}) | inc_med_ms={med_tot:.3} (gen_id={med_gen_us}us netlink={med_nl_us}us ops={last_ops}) | peak_rss_mib={:.1}",
                rss_kib as f64 / 1024.0
            );
        }
        "bench-policy" => {
            let p: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(10_000);
            let mut rules = Vec::with_capacity(p);
            let mut iso_i = Vec::with_capacity(p / 10 + 1);
            for i in 0..p {
                let tier = match i % 3 {
                    0 => proxy_core::PolicyTier::Admin,
                    1 => proxy_core::PolicyTier::NetworkPolicy,
                    _ => proxy_core::PolicyTier::Baseline,
                };
                let direction = if i % 2 == 0 {
                    proxy_core::PolicyDirection::Ingress
                } else {
                    proxy_core::PolicyDirection::Egress
                };
                let dst_ip = 0x0a_f4_00_01u32 + (i as u32);
                let src_ip = 0x0a_f5_00_01u32 + ((i % 4096) as u32);
                if i % 10 == 0 {
                    iso_i.push(dst_ip);
                }
                rules.push(proxy_core::PolicyRule {
                    tier,
                    direction,
                    priority: (i % 1000) as u16,
                    key: proxy_core::PolicyKey {
                        dst_ip,
                        src_ip,
                        proto: Proto::Tcp,
                        dst_port: 80 + (i % 100) as u16,
                    },
                    action: if i % 4 == 0 {
                        proxy_core::PolicyAction::Deny
                    } else {
                        proxy_core::PolicyAction::Accept
                    },
                });
            }
            let snap = proxy_core::PolicySnapshot {
                rules,
                range_rules: vec![],
                isolated_egress: vec![],
                isolated_ingress: iso_i,
            };
            let mut sock = NftSocket::open().expect("open netlink");
            // Warm up nf_tables kmods before timing
            let _ = netlink::apply_policy_table_v4(&mut sock, &proxy_core::PolicyTable::default());
            let t0 = Instant::now();
            let tbl = proxy_core::compile_policy(&snap);
            let compile_ms = t0.elapsed().as_secs_f64() * 1000.0;
            let t_nl = Instant::now();
            netlink::apply_policy_table_v4(&mut sock, &tbl).expect("apply_policy_table_v4");
            let nl_ms = t_nl.elapsed().as_secs_f64() * 1000.0;
            let total_ms = t0.elapsed().as_secs_f64() * 1000.0;
            let mut inc_us = Vec::with_capacity(10);
            for trial in 0..10u32 {
                let op = proxy_core::PolicyOp::AddRule(
                    proxy_core::PolicyTier::Admin,
                    proxy_core::PolicyDirection::Ingress,
                    proxy_core::PolicyKey {
                        dst_ip: 0x0a_fe_00_01 + trial,
                        src_ip: 0x0a_ff_00_01,
                        proto: Proto::Tcp,
                        dst_port: 443,
                    },
                    proxy_core::PolicyAction::Deny,
                );
                let ti = Instant::now();
                netlink::apply_policy_ops_v4(&mut sock, &[op]).expect("inc policy op");
                inc_us.push(ti.elapsed().as_micros());
            }
            inc_us.sort_unstable();
            let med_us = inc_us[inc_us.len() / 2];
            let rss_mib = read_vm_hwm_kib().unwrap_or(0) as f64 / 1024.0;
            let _ = netlink::delete_policy_table_v4(&mut sock);
            println!(
                "x-proxy-policy P={p} | total_ms={total_ms:.2} (compile={compile_ms:.2} netlink={nl_ms:.2}) | inc_med_us={med_us} | sets=8 chains=3 | peak_rss_mib={rss_mib:.1}"
            );
        }
        "bench-policy-v6" => {
            let p: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(10_000);
            let mut rules = Vec::with_capacity(p);
            let mut iso_i = Vec::with_capacity(p / 10 + 1);
            for i in 0..p {
                let tier = match i % 3 {
                    0 => proxy_core::PolicyTier::Admin,
                    1 => proxy_core::PolicyTier::NetworkPolicy,
                    _ => proxy_core::PolicyTier::Baseline,
                };
                let direction = if i % 2 == 0 {
                    proxy_core::PolicyDirection::Ingress
                } else {
                    proxy_core::PolicyDirection::Egress
                };
                let dst_ip = 0xfd00_0000_0000_0000_0000_0000_0a_f4_00_01u128 + (i as u128);
                let src_ip = 0xfd00_0000_0000_0000_0000_0000_0a_f5_00_01u128 + ((i % 4096) as u128);
                if i % 10 == 0 {
                    iso_i.push(dst_ip);
                }
                rules.push(proxy_core::PolicyRule128 {
                    tier,
                    direction,
                    priority: (i % 1000) as u16,
                    key: proxy_core::PolicyKey128 {
                        dst_ip,
                        src_ip,
                        proto: Proto::Tcp,
                        dst_port: 80 + (i % 100) as u16,
                    },
                    action: if i % 4 == 0 {
                        proxy_core::PolicyAction::Deny
                    } else {
                        proxy_core::PolicyAction::Accept
                    },
                });
            }
            let snap = proxy_core::PolicySnapshot128 {
                rules,
                range_rules: vec![],
                isolated_egress: vec![],
                isolated_ingress: iso_i,
            };
            let mut sock = NftSocket::open().expect("open netlink");
            let _ = netlink::apply_policy_table_v6(&mut sock, &proxy_core::PolicyTable128::default());
            let t0 = Instant::now();
            let tbl = proxy_core::compile_policy_v6(&snap);
            let compile_ms = t0.elapsed().as_secs_f64() * 1000.0;
            let t_nl = Instant::now();
            netlink::apply_policy_table_v6(&mut sock, &tbl).expect("apply_policy_table_v6");
            let nl_ms = t_nl.elapsed().as_secs_f64() * 1000.0;
            let total_ms = t0.elapsed().as_secs_f64() * 1000.0;
            let mut inc_us = Vec::with_capacity(10);
            for trial in 0..10u32 {
                let op = proxy_core::PolicyOp128::AddRule(
                    proxy_core::PolicyTier::Admin,
                    proxy_core::PolicyDirection::Ingress,
                    proxy_core::PolicyKey128 {
                        dst_ip: 0xfd00_0000_0000_0000_0000_0000_0a_fe_00_01u128 + (trial as u128),
                        src_ip: 0xfd00_0000_0000_0000_0000_0000_0a_ff_00_01u128,
                        proto: Proto::Tcp,
                        dst_port: 443,
                    },
                    proxy_core::PolicyAction::Deny,
                );
                let ti = Instant::now();
                netlink::apply_policy_ops_v6(&mut sock, &[op]).expect("inc policy v6 op");
                inc_us.push(ti.elapsed().as_micros());
            }
            inc_us.sort_unstable();
            let med_us = inc_us[inc_us.len() / 2];
            let rss_mib = read_vm_hwm_kib().unwrap_or(0) as f64 / 1024.0;
            let _ = netlink::delete_policy_table_v6(&mut sock);
            println!(
                "x-proxy-policy-v6 P={p} | total_ms={total_ms:.2} (compile={compile_ms:.2} netlink={nl_ms:.2}) | inc_med_us={med_us} | sets=8 chains=3 | peak_rss_mib={rss_mib:.1}"
            );
        }
        "bench-dual-scale" => {
            let n: usize = args[2].parse().expect("N dual-stack services");
            let k: usize = args[3].parse().expect("K endpoints/svc");

            let snap4 = gen_synthetic_snapshot(n, k);
            let mut svcs6: Vec<proxy_core::ServiceSpec128> = Vec::with_capacity(n);
            for i in 0..n {
                let mut vip = [0u8; 16];
                vip[0] = 0xfd;
                vip[3] = 0x10;
                vip[5] = 0x01;
                let off = (i as u32) + 256;
                vip[12..16].copy_from_slice(&off.to_be_bytes());
                let vip_u128 = u128::from_be_bytes(vip);
                let mut endpoints = Vec::with_capacity(k);
                for j in 0..k {
                    let mut ep = [0u8; 16];
                    ep[0] = 0xfd;
                    ep[3] = 0x10;
                    ep[5] = 0x04;
                    let eoff = ((i * k + j) as u32) + 256;
                    ep[12..16].copy_from_slice(&eoff.to_be_bytes());
                    endpoints.push(proxy_core::Endpoint128 {
                        ip: u128::from_be_bytes(ep),
                        port: 8080,
                        ready: true,
                        terminating: false,
                        is_local: true,
                    });
                }
                svcs6.push(proxy_core::ServiceSpec128 {
                    key: proxy_core::ServiceKey128 {
                        vip: vip_u128,
                        proto: Proto::Tcp,
                        port: 80,
                    },
                    cluster_ip: vip_u128,
                    external_policy: TrafficPolicy::Cluster,
                    internal_policy: TrafficPolicy::Cluster,
                    session_affinity: SessionAffinity::None,
                    source_ranges: Vec::new(),
                    endpoints,
                });
            }
            let snap6 = proxy_core::ClusterSnapshot128 {
                services: svcs6,
                service_cidrs: Vec::new(),
                pod_cidrs: Vec::new(),
            };

            let t_all = Instant::now();
            let t_c4 = Instant::now();
            let tbl4 = compile(&snap4);
            let compile_v4_ms = t_c4.elapsed().as_secs_f64() * 1000.0;
            let t_n4 = Instant::now();
            let _m4 = apply_full_table(&mut sock, &tbl4, true).expect("apply_full_table v4");
            let nl_v4_ms = t_n4.elapsed().as_secs_f64() * 1000.0;

            let t_n6 = Instant::now();
            let tbl6 = compile_v6(&snap6);
            let _m6 = apply_full_table_v6(&mut sock, &tbl6, true).expect("apply_full_table_v6");
            let nl_v6_ms = t_n6.elapsed().as_secs_f64() * 1000.0;
            let create_total_ms = t_all.elapsed().as_secs_f64() * 1000.0;

            let t_del = Instant::now();
            delete_table(&mut sock).expect("delete_table v4");
            delete_table_v6(&mut sock).expect("delete_table_v6");
            let delete_total_ms = t_del.elapsed().as_secs_f64() * 1000.0;
            let total_ms = t_all.elapsed().as_secs_f64() * 1000.0;
            let rss_kib = read_vm_hwm_kib().unwrap_or(0);

            println!(
                "x-proxy-dual-stack N={n} K={k} (v4+v6={} VIPs) | create_ms={create_total_ms:.2} (compile_v4={compile_v4_ms:.2} nl_v4={nl_v4_ms:.2} nl_v6={nl_v6_ms:.2}) | delete_ms={delete_total_ms:.2} | total_ms={total_ms:.2} | peak_rss_mib={:.1}",
                n * 2,
                rss_kib as f64 / 1024.0
            );
        }
        "watch" => run_watch_daemon(&mut sock, &args[2..]),
        other => {
            eprintln!("unknown subcommand '{other}'");
            process::exit(2);
        }
    }
}
