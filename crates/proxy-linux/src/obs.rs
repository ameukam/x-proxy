//! Node `/healthz`, `/livez` (KEP-3836), Prometheus `/metrics` (counters, gauges, histograms,
//! Kubernetes `network_programming_duration_seconds` SLI), structured JSON logging,
//! zero-dependency OTLP/HTTP+JSON trace exporter, and graceful `SIGTERM`/`SIGINT` drain.

use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::{self, SyncSender};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

const SIGINT: i32 = 2;
const SIGTERM: i32 = 15;

static SHUTTING_DOWN: AtomicBool = AtomicBool::new(false);

unsafe extern "C" {
    fn signal(sig: i32, handler: usize) -> usize;
}

extern "C" fn handle_shutdown_signal(_sig: i32) {
    SHUTTING_DOWN.store(true, Ordering::SeqCst);
}

/// Installs `SIGINT` and `SIGTERM` handlers that flip the process shutdown flag.
pub fn install_signal_handlers() {
    SHUTTING_DOWN.store(false, Ordering::SeqCst);
    unsafe {
        signal(SIGINT, handle_shutdown_signal as *const () as usize);
        signal(SIGTERM, handle_shutdown_signal as *const () as usize);
    }
}

pub fn is_shutting_down() -> bool {
    SHUTTING_DOWN.load(Ordering::Acquire)
}

#[cfg(test)]
fn set_shutting_down_for_test(v: bool) {
    SHUTTING_DOWN.store(v, Ordering::SeqCst);
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push(' '),
            c => out.push(c),
        }
    }
    out
}

/// Emits one structured JSON log line to stderr (zero-dependency SRE-friendly format).
pub fn log_json(level: &str, event: &str, fields: &[(&str, String)]) {
    let ts_ms = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis())
        .unwrap_or(0);
    let mut line = format!(
        "{{\"ts_ms\":{ts_ms},\"level\":\"{}\",\"event\":\"{}\"",
        json_escape(level),
        json_escape(event)
    );
    for (k, v) in fields {
        line.push_str(",\"");
        line.push_str(&json_escape(k));
        line.push_str("\":\"");
        line.push_str(&json_escape(v));
        line.push('"');
    }
    line.push('}');
    eprintln!("{line}");
}

/// Parses an RFC3339 UTC timestamp (`YYYY-MM-DDTHH:MM:SS[.fff]Z`) into Unix milliseconds.
/// Used to compute the Kubernetes `network_programming_duration_seconds` SLI from
/// `endpoints.kubernetes.io/last-change-trigger-time`.
pub fn parse_rfc3339_unix_ms(s: &str) -> Option<u64> {
    let s = s.trim();
    let (date_s, rest) = s.split_once('T').or_else(|| s.split_once('t'))?;
    let rest = rest.strip_suffix('Z').or_else(|| rest.strip_suffix('z'))?;
    let mut d_parts = date_s.split('-');
    let year: i64 = d_parts.next()?.parse().ok()?;
    let month: u32 = d_parts.next()?.parse().ok()?;
    let day: u32 = d_parts.next()?.parse().ok()?;
    if d_parts.next().is_some()
        || !(1..=12).contains(&month)
        || !(1..=31).contains(&day)
        || year < 1970
    {
        return None;
    }
    let (hms_s, frac_s) = match rest.split_once('.') {
        Some((a, b)) => (a, Some(b)),
        None => (rest, None),
    };
    let mut t_parts = hms_s.split(':');
    let hour: u64 = t_parts.next()?.parse().ok()?;
    let min: u64 = t_parts.next()?.parse().ok()?;
    let sec: u64 = t_parts.next()?.parse().ok()?;
    if t_parts.next().is_some() || hour > 23 || min > 59 || sec > 60 {
        return None;
    }
    let ms: u64 = if let Some(f) = frac_s {
        let digits: String = f.chars().take(3).collect();
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let val: u64 = digits.parse().ok()?;
        match digits.len() {
            1 => val * 100,
            2 => val * 10,
            _ => val,
        }
    } else {
        0
    };
    // Howard Hinnant's civil-from-days inverse algorithm (exact for Gregorian dates >= 1970).
    let y = year - i64::from(month <= 2);
    let era = y.div_euclid(400);
    let yoe = (y - era * 400) as u64;
    let m_adj = if month > 2 { month - 3 } else { month + 9 } as u64;
    let doy = (153 * m_adj + 2) / 5 + (day as u64) - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    let days = era * 146_097 + (doe as i64) - 719_468;
    if days < 0 {
        return None;
    }
    let total_secs = (days as u64) * 86_400 + hour * 3_600 + min * 60 + sec;
    Some(total_secs.saturating_mul(1_000).saturating_add(ms))
}

const HIST_BOUNDS_US: [u64; 8] = [
    1_000,     // 0.001s (1ms)
    5_000,     // 0.005s
    10_000,    // 0.01s
    50_000,    // 0.05s
    100_000,   // 0.1s
    500_000,   // 0.5s
    1_000_000, // 1s
    5_000_000, // 5s
];
const HIST_LABELS: [&str; 8] = ["0.001", "0.005", "0.01", "0.05", "0.1", "0.5", "1", "5"];

struct AtomicHistogram {
    buckets: [AtomicU64; 8],
    count: AtomicU64,
    sum_us: AtomicU64,
}

impl AtomicHistogram {
    fn new() -> Self {
        Self {
            buckets: std::array::from_fn(|_| AtomicU64::new(0)),
            count: AtomicU64::new(0),
            sum_us: AtomicU64::new(0),
        }
    }

    fn observe_us(&self, us: u64) {
        for (i, &bound) in HIST_BOUNDS_US.iter().enumerate() {
            if us <= bound {
                self.buckets[i].fetch_add(1, Ordering::Relaxed);
            }
        }
        self.count.fetch_add(1, Ordering::Relaxed);
        self.sum_us.fetch_add(us, Ordering::Relaxed);
    }

    fn render(&self, name: &str, help: &str) -> String {
        let count = self.count.load(Ordering::Relaxed);
        let sum_s = (self.sum_us.load(Ordering::Relaxed) as f64) / 1_000_000.0;
        let mut out = format!("# HELP {name} {help}\n# TYPE {name} histogram\n");
        for (i, label) in HIST_LABELS.iter().enumerate() {
            let v = self.buckets[i].load(Ordering::Relaxed);
            out.push_str(&format!("{name}_bucket{{le=\"{label}\"}} {v}\n"));
        }
        out.push_str(&format!("{name}_bucket{{le=\"+Inf\"}} {count}\n"));
        out.push_str(&format!("{name}_sum {sum_s:.6}\n"));
        out.push_str(&format!("{name}_count {count}\n"));
        out
    }
}

#[derive(Clone, Debug)]
pub struct ReconcileSpan {
    pub kind: String,
    pub start_unix_ns: u64,
    pub end_unix_ns: u64,
    pub services_v4: usize,
    pub services_v6: usize,
    pub ops: usize,
    pub gen_id: u32,
}

/// Zero-dependency non-blocking OTLP/HTTP+JSON trace exporter (`POST <endpoint>/v1/traces`).
/// Uses a bounded `sync_channel` with `try_send` so collector slowness never stalls reconciles.
#[derive(Clone)]
pub struct OtlpExporter {
    tx: SyncSender<ReconcileSpan>,
}

impl OtlpExporter {
    pub fn start(endpoint: &str) -> Option<Self> {
        let trimmed = endpoint.trim();
        let (use_tls, rest) = if let Some(r) = trimmed.strip_prefix("https://") {
            (true, r)
        } else if let Some(r) = trimmed.strip_prefix("http://") {
            (false, r)
        } else {
            return None;
        };
        let rest = rest.trim_end_matches('/');
        let (host_port_raw, base_path) = match rest.split_once('/') {
            Some((hp, p)) => (hp.to_string(), format!("/{}", p.trim_matches('/'))),
            None => (rest.to_string(), String::new()),
        };
        if host_port_raw.is_empty() {
            return None;
        }
        let (host_port, server_host) = if let Some(rest_v6) = host_port_raw.strip_prefix('[') {
            let (host, after) = rest_v6.split_once(']')?;
            let port = after
                .strip_prefix(':')
                .unwrap_or(if use_tls { "443" } else { "80" });
            (format!("[{host}]:{port}"), host.to_string())
        } else if let Some((host, port)) = host_port_raw.rsplit_once(':') {
            (format!("{host}:{port}"), host.to_string())
        } else {
            let port = if use_tls { 443 } else { 80 };
            (format!("{host_port_raw}:{port}"), host_port_raw.clone())
        };
        let tls_cfg: Option<(Arc<rustls::ClientConfig>, rustls::pki_types::ServerName<'static>)> =
            if use_tls {
                let mut roots = rustls::RootCertStore::empty();
                let ca_paths = [
                    std::env::var("SSL_CERT_FILE").ok(),
                    Some("/etc/ssl/certs/ca-certificates.crt".into()),
                    Some("/etc/pki/tls/certs/ca-bundle.crt".into()),
                ];
                for path in ca_paths.into_iter().flatten() {
                    if let Ok(pem) = std::fs::read(&path) {
                        let mut rd = std::io::Cursor::new(pem);
                        for cert in rustls_pemfile::certs(&mut rd).flatten() {
                            let _ = roots.add(cert);
                        }
                        break;
                    }
                }
                let cfg = Arc::new(
                    rustls::ClientConfig::builder()
                        .with_root_certificates(roots)
                        .with_no_client_auth(),
                );
                let sn = if let Ok(ip) = server_host.parse::<std::net::IpAddr>() {
                    rustls::pki_types::ServerName::IpAddress(ip.into())
                } else {
                    rustls::pki_types::ServerName::try_from(server_host.clone()).ok()?
                };
                Some((cfg, sn))
            } else {
                None
            };
        let trace_path = format!("{base_path}/v1/traces");
        let (tx, rx) = mpsc::sync_channel::<ReconcileSpan>(256);
        let seq = Arc::new(AtomicU64::new(1));
        let _ = thread::Builder::new()
            .name("xproxy-otlp".into())
            .spawn(move || {
                while let Ok(sp) = rx.recv() {
                    let id = seq.fetch_add(1, Ordering::Relaxed);
                    let trace_id = format!("{:016x}{:016x}", sp.start_unix_ns, id);
                    let span_id = format!("{:016x}", id);
                    let body = format!(
                        concat!(
                            "{{\"resourceSpans\":[{{\"resource\":{{\"attributes\":[",
                            "{{\"key\":\"service.name\",\"value\":{{\"stringValue\":\"x-proxy\"}}}}]}},",
                            "\"scopeSpans\":[{{\"scope\":{{\"name\":\"x-proxy\"}},\"spans\":[{{",
                            "\"traceId\":\"{trace_id}\",\"spanId\":\"{span_id}\",",
                            "\"name\":\"xproxy.reconcile.{kind}\",\"kind\":1,",
                            "\"startTimeUnixNano\":\"{start}\",\"endTimeUnixNano\":\"{end}\",",
                            "\"attributes\":[",
                            "{{\"key\":\"reconcile.kind\",\"value\":{{\"stringValue\":\"{kind}\"}}}},",
                            "{{\"key\":\"services.v4\",\"value\":{{\"intValue\":\"{s4}\"}}}},",
                            "{{\"key\":\"services.v6\",\"value\":{{\"intValue\":\"{s6}\"}}}},",
                            "{{\"key\":\"netlink.ops\",\"value\":{{\"intValue\":\"{ops}\"}}}},",
                            "{{\"key\":\"nft.gen_id\",\"value\":{{\"intValue\":\"{gen}\"}}}}",
                            "]}}]}}]}}]}}"
                        ),
                        trace_id = trace_id,
                        span_id = span_id,
                        kind = json_escape(&sp.kind),
                        start = sp.start_unix_ns,
                        end = sp.end_unix_ns,
                        s4 = sp.services_v4,
                        s6 = sp.services_v6,
                        ops = sp.ops,
                        gen = sp.gen_id,
                    );
                    if let Ok(mut stream) = TcpStream::connect(&host_port) {
                        let _ = stream.set_write_timeout(Some(Duration::from_secs(2)));
                        let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
                        let req = format!(
                            "POST {trace_path} HTTP/1.1\r\nHost: {host_port}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                            body.len()
                        );
                        if let Some((ref cfg, ref sn)) = tls_cfg {
                            if let Ok(conn) = rustls::ClientConnection::new(cfg.clone(), sn.clone())
                            {
                                let mut tls = rustls::StreamOwned::new(conn, stream);
                                let _ = tls.write_all(req.as_bytes());
                                tls.conn.send_close_notify();
                                let _ = tls.flush();
                            }
                        } else {
                            let _ = stream.write_all(req.as_bytes());
                        }
                    }
                }
            });
        Some(Self { tx })
    }

    pub fn emit_reconcile_span(&self, span: ReconcileSpan) {
        let _ = self.tx.try_send(span);
    }
}

/// Lock-free runtime state shared between the reconciler loop, `/healthz` + `/livez`, and `/metrics`.
pub struct ProxyObservability {
    synced: AtomicBool,
    excluded_from_lb: AtomicBool,
    reconciles_init_full: AtomicU64,
    reconciles_drift_full: AtomicU64,
    reconciles_incremental: AtomicU64,
    reconcile_errors: AtomicU64,
    reconcile_duration_us_sum: AtomicU64,
    reconcile_duration_us_count: AtomicU64,
    reconcile_duration_us_last: AtomicU64,
    netlink_ops_total: AtomicU64,
    services_v4: AtomicU64,
    services_v6: AtomicU64,
    nodeports_v4: AtomicU64,
    nodeports_v6: AtomicU64,
    health_checks: AtomicU64,
    affinity_pruned_total: AtomicU64,
    affinity_capacity: AtomicU64,
    conntrack_flushed_total: AtomicU64,
    nft_gen_id: AtomicU64,
    last_sync_unix_secs: AtomicU64,
    watch_reconnects_services: AtomicU64,
    watch_reconnects_slices: AtomicU64,
    watch_errors_services: AtomicU64,
    watch_errors_slices: AtomicU64,
    sync_duration_hist: AtomicHistogram,
    network_programming_hist: AtomicHistogram,
}

impl ProxyObservability {
    pub fn new() -> Self {
        Self {
            synced: AtomicBool::new(false),
            excluded_from_lb: AtomicBool::new(false),
            reconciles_init_full: AtomicU64::new(0),
            reconciles_drift_full: AtomicU64::new(0),
            reconciles_incremental: AtomicU64::new(0),
            reconcile_errors: AtomicU64::new(0),
            reconcile_duration_us_sum: AtomicU64::new(0),
            reconcile_duration_us_count: AtomicU64::new(0),
            reconcile_duration_us_last: AtomicU64::new(0),
            netlink_ops_total: AtomicU64::new(0),
            services_v4: AtomicU64::new(0),
            services_v6: AtomicU64::new(0),
            nodeports_v4: AtomicU64::new(0),
            nodeports_v6: AtomicU64::new(0),
            health_checks: AtomicU64::new(0),
            affinity_pruned_total: AtomicU64::new(0),
            affinity_capacity: AtomicU64::new(262_144),
            conntrack_flushed_total: AtomicU64::new(0),
            nft_gen_id: AtomicU64::new(0),
            last_sync_unix_secs: AtomicU64::new(0),
            watch_reconnects_services: AtomicU64::new(0),
            watch_reconnects_slices: AtomicU64::new(0),
            watch_errors_services: AtomicU64::new(0),
            watch_errors_slices: AtomicU64::new(0),
            sync_duration_hist: AtomicHistogram::new(),
            network_programming_hist: AtomicHistogram::new(),
        }
    }

    pub fn set_affinity_capacity(&self, cap: u32) {
        self.affinity_capacity.store(cap as u64, Ordering::Relaxed);
    }

    pub fn record_watch_reconnect(&self, resource: &str) {
        if resource.contains("endpointslices") {
            self.watch_reconnects_slices.fetch_add(1, Ordering::Relaxed);
        } else {
            self.watch_reconnects_services.fetch_add(1, Ordering::Relaxed);
        }
    }

    pub fn record_watch_error(&self, resource: &str) {
        if resource.contains("endpointslices") {
            self.watch_errors_slices.fetch_add(1, Ordering::Relaxed);
        } else {
            self.watch_errors_services.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// Records Kubernetes `network_programming_duration_seconds` SLI observation in microseconds.
    pub fn record_network_programming_us(&self, us: u64) {
        self.network_programming_hist.observe_us(us);
    }

    pub fn set_excluded_from_lb(&self, excluded: bool) {
        self.excluded_from_lb.store(excluded, Ordering::Release);
    }

    pub fn record_error(&self) {
        self.reconcile_errors.fetch_add(1, Ordering::Relaxed);
    }

    #[allow(clippy::too_many_arguments)]
    pub fn record_reconcile(
        &self,
        kind: &str,
        services_v4: usize,
        services_v6: usize,
        nodeports_v4: usize,
        nodeports_v6: usize,
        health_checks: usize,
        ops: usize,
        aff_pruned: usize,
        udp_flushed: usize,
        elapsed_us: u64,
        gen_id: u32,
    ) {
        match kind {
            "init_full" => {
                self.reconciles_init_full.fetch_add(1, Ordering::Relaxed);
            }
            "drift_full" => {
                self.reconciles_drift_full.fetch_add(1, Ordering::Relaxed);
            }
            _ => {
                self.reconciles_incremental.fetch_add(1, Ordering::Relaxed);
            }
        }
        self.reconcile_duration_us_sum
            .fetch_add(elapsed_us, Ordering::Relaxed);
        self.reconcile_duration_us_count
            .fetch_add(1, Ordering::Relaxed);
        self.reconcile_duration_us_last
            .store(elapsed_us, Ordering::Relaxed);
        self.sync_duration_hist.observe_us(elapsed_us);
        self.netlink_ops_total
            .fetch_add(ops as u64, Ordering::Relaxed);
        self.services_v4.store(services_v4 as u64, Ordering::Relaxed);
        self.services_v6.store(services_v6 as u64, Ordering::Relaxed);
        self.nodeports_v4
            .store(nodeports_v4 as u64, Ordering::Relaxed);
        self.nodeports_v6
            .store(nodeports_v6 as u64, Ordering::Relaxed);
        self.health_checks
            .store(health_checks as u64, Ordering::Relaxed);
        self.affinity_pruned_total
            .fetch_add(aff_pruned as u64, Ordering::Relaxed);
        self.conntrack_flushed_total
            .fetch_add(udp_flushed as u64, Ordering::Relaxed);
        self.nft_gen_id.store(gen_id as u64, Ordering::Relaxed);
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0);
        self.last_sync_unix_secs.store(now, Ordering::Relaxed);
        self.synced.store(true, Ordering::Release);
    }

    pub fn is_live(&self) -> bool {
        self.synced.load(Ordering::Acquire) && !is_shutting_down()
    }

    /// KEP-3836 `/healthz`: unhealthy when not yet synced, shutting down, or node carries
    /// `node.kubernetes.io/exclude-from-external-load-balancers`.
    pub fn is_healthy(&self) -> bool {
        self.is_live() && !self.excluded_from_lb.load(Ordering::Acquire)
    }

    /// Renders Prometheus text exposition format (`0.0.4`).
    pub fn render_prometheus(&self) -> String {
        let init_full = self.reconciles_init_full.load(Ordering::Relaxed);
        let drift_full = self.reconciles_drift_full.load(Ordering::Relaxed);
        let inc = self.reconciles_incremental.load(Ordering::Relaxed);
        let errs = self.reconcile_errors.load(Ordering::Relaxed);
        let dur_sum = self.reconcile_duration_us_sum.load(Ordering::Relaxed);
        let dur_cnt = self.reconcile_duration_us_count.load(Ordering::Relaxed);
        let dur_last = self.reconcile_duration_us_last.load(Ordering::Relaxed);
        let ops = self.netlink_ops_total.load(Ordering::Relaxed);
        let s4 = self.services_v4.load(Ordering::Relaxed);
        let s6 = self.services_v6.load(Ordering::Relaxed);
        let np4 = self.nodeports_v4.load(Ordering::Relaxed);
        let np6 = self.nodeports_v6.load(Ordering::Relaxed);
        let hc = self.health_checks.load(Ordering::Relaxed);
        let aff = self.affinity_pruned_total.load(Ordering::Relaxed);
        let ct = self.conntrack_flushed_total.load(Ordering::Relaxed);
        let gen_id = self.nft_gen_id.load(Ordering::Relaxed);
        let last_ts = self.last_sync_unix_secs.load(Ordering::Relaxed);
        let excluded = u64::from(self.excluded_from_lb.load(Ordering::Acquire));
        let shutting = u64::from(is_shutting_down());
        let aff_cap = self.affinity_capacity.load(Ordering::Relaxed);
        let wr_svc = self.watch_reconnects_services.load(Ordering::Relaxed);
        let wr_sl = self.watch_reconnects_slices.load(Ordering::Relaxed);
        let we_svc = self.watch_errors_services.load(Ordering::Relaxed);
        let we_sl = self.watch_errors_slices.load(Ordering::Relaxed);
        let sync_hist = self.sync_duration_hist.render(
            "xproxy_sync_proxy_rules_duration_seconds",
            "Sync proxy rules latency distribution in seconds.",
        );
        let prog_hist = self.network_programming_hist.render(
            "xproxy_network_programming_duration_seconds",
            "Kubernetes SLI: latency from EndpointSlice last-change-trigger-time to nftables commit in seconds.",
        );

        let mut body = format!(
            concat!(
                "# HELP xproxy_sync_proxy_rules_total Total proxy rule reconciles by kind.\n",
                "# TYPE xproxy_sync_proxy_rules_total counter\n",
                "xproxy_sync_proxy_rules_total{{kind=\"init_full\"}} {init_full}\n",
                "xproxy_sync_proxy_rules_total{{kind=\"drift_full\"}} {drift_full}\n",
                "xproxy_sync_proxy_rules_total{{kind=\"incremental\"}} {inc}\n",
                "# HELP xproxy_sync_proxy_rules_errors_total Total proxy rule sync errors.\n",
                "# TYPE xproxy_sync_proxy_rules_errors_total counter\n",
                "xproxy_sync_proxy_rules_errors_total {errs}\n",
                "# HELP xproxy_sync_proxy_rules_duration_microseconds_sum Cumulative reconcile time in microseconds.\n",
                "# TYPE xproxy_sync_proxy_rules_duration_microseconds_sum counter\n",
                "xproxy_sync_proxy_rules_duration_microseconds_sum {dur_sum}\n",
                "# HELP xproxy_sync_proxy_rules_duration_microseconds_count Total timed reconciles.\n",
                "# TYPE xproxy_sync_proxy_rules_duration_microseconds_count counter\n",
                "xproxy_sync_proxy_rules_duration_microseconds_count {dur_cnt}\n",
                "# HELP xproxy_sync_proxy_rules_duration_microseconds_last Last reconcile duration in microseconds.\n",
                "# TYPE xproxy_sync_proxy_rules_duration_microseconds_last gauge\n",
                "xproxy_sync_proxy_rules_duration_microseconds_last {dur_last}\n",
                "# HELP xproxy_sync_proxy_rules_last_timestamp_seconds Unix timestamp of last successful sync.\n",
                "# TYPE xproxy_sync_proxy_rules_last_timestamp_seconds gauge\n",
                "xproxy_sync_proxy_rules_last_timestamp_seconds {last_ts}\n",
                "# HELP xproxy_netlink_ops_total Total incremental nftables netlink operations committed.\n",
                "# TYPE xproxy_netlink_ops_total counter\n",
                "xproxy_netlink_ops_total {ops}\n",
                "# HELP xproxy_services_v4 Current IPv4 services programmed.\n",
                "# TYPE xproxy_services_v4 gauge\n",
                "xproxy_services_v4 {s4}\n",
                "# HELP xproxy_services_v6 Current IPv6 services programmed.\n",
                "# TYPE xproxy_services_v6 gauge\n",
                "xproxy_services_v6 {s6}\n",
                "# HELP xproxy_nodeports_v4 Current IPv4 NodePorts programmed.\n",
                "# TYPE xproxy_nodeports_v4 gauge\n",
                "xproxy_nodeports_v4 {np4}\n",
                "# HELP xproxy_nodeports_v6 Current IPv6 NodePorts programmed.\n",
                "# TYPE xproxy_nodeports_v6 gauge\n",
                "xproxy_nodeports_v6 {np6}\n",
                "# HELP xproxy_health_checks Current KEP-3836 healthCheckNodePort listeners.\n",
                "# TYPE xproxy_health_checks gauge\n",
                "xproxy_health_checks {hc}\n",
                "# HELP xproxy_affinity_pruned_total Total stale affinity entries pruned.\n",
                "# TYPE xproxy_affinity_pruned_total counter\n",
                "xproxy_affinity_pruned_total {aff}\n",
                "# HELP xproxy_affinity_capacity Configured maximum element capacity of @affinity map.\n",
                "# TYPE xproxy_affinity_capacity gauge\n",
                "xproxy_affinity_capacity {aff_cap}\n",
                "# HELP xproxy_conntrack_flushed_total Total stale UDP/SCTP conntrack entries flushed.\n",
                "# TYPE xproxy_conntrack_flushed_total counter\n",
                "xproxy_conntrack_flushed_total {ct}\n",
                "# HELP xproxy_nft_gen_id Latest nf_tables kernel generation ID observed.\n",
                "# TYPE xproxy_nft_gen_id gauge\n",
                "xproxy_nft_gen_id {gen_id}\n",
                "# HELP xproxy_node_excluded_from_lb 1 if node has exclude-from-external-load-balancers label.\n",
                "# TYPE xproxy_node_excluded_from_lb gauge\n",
                "xproxy_node_excluded_from_lb {excluded}\n",
                "# HELP xproxy_shutting_down 1 if graceful SIGTERM/SIGINT drain is active.\n",
                "# TYPE xproxy_shutting_down gauge\n",
                "xproxy_shutting_down {shutting}\n",
                "# HELP xproxy_watch_reconnects_total Total Kubernetes watch reconnects by resource.\n",
                "# TYPE xproxy_watch_reconnects_total counter\n",
                "xproxy_watch_reconnects_total{{resource=\"services\"}} {wr_svc}\n",
                "xproxy_watch_reconnects_total{{resource=\"endpointslices\"}} {wr_sl}\n",
                "# HELP xproxy_watch_errors_total Total Kubernetes watch/list errors by resource.\n",
                "# TYPE xproxy_watch_errors_total counter\n",
                "xproxy_watch_errors_total{{resource=\"services\"}} {we_svc}\n",
                "xproxy_watch_errors_total{{resource=\"endpointslices\"}} {we_sl}\n",
            ),
            init_full = init_full,
            drift_full = drift_full,
            inc = inc,
            errs = errs,
            dur_sum = dur_sum,
            dur_cnt = dur_cnt,
            dur_last = dur_last,
            last_ts = last_ts,
            ops = ops,
            s4 = s4,
            s6 = s6,
            np4 = np4,
            np6 = np6,
            hc = hc,
            aff = aff,
            aff_cap = aff_cap,
            ct = ct,
            gen_id = gen_id,
            excluded = excluded,
            shutting = shutting,
            wr_svc = wr_svc,
            wr_sl = wr_sl,
            we_svc = we_svc,
            we_sl = we_sl,
        );
        body.push_str(&sync_hist);
        body.push_str(&prog_hist);
        body
    }
}

#[derive(Clone, Copy)]
enum ServerKind {
    Healthz,
    Metrics,
}

/// Handle to a background stdlib HTTP listener stopped cleanly on `Drop`.
pub struct HttpServerHandle {
    local_addr: SocketAddr,
    stop: Arc<AtomicBool>,
}

impl HttpServerHandle {
    #[cfg(test)]
    pub fn local_addr(&self) -> SocketAddr {
        self.local_addr
    }

    pub fn stop(&self) {
        self.stop.store(true, Ordering::Release);
        let wake_addr = if self.local_addr.ip().is_unspecified() {
            if self.local_addr.is_ipv6() {
                SocketAddr::from((std::net::Ipv6Addr::LOCALHOST, self.local_addr.port()))
            } else {
                SocketAddr::from(([127, 0, 0, 1], self.local_addr.port()))
            }
        } else {
            self.local_addr
        };
        let _ = TcpStream::connect_timeout(&wake_addr, Duration::from_millis(50));
    }
}

impl Drop for HttpServerHandle {
    fn drop(&mut self) {
        self.stop();
    }
}

fn spawn_http_server(
    bind_addr: &str,
    name: &'static str,
    kind: ServerKind,
    obs: Arc<ProxyObservability>,
) -> Option<HttpServerHandle> {
    if bind_addr.is_empty() {
        return None;
    }
    let listener = match TcpListener::bind(bind_addr) {
        Ok(l) => l,
        Err(e) => {
            eprintln!("[x-proxy] {name} bind {bind_addr} failed: {e}");
            return None;
        }
    };
    let local_addr = listener.local_addr().ok()?;
    let stop = Arc::new(AtomicBool::new(false));
    let stop_cl = Arc::clone(&stop);
    let _ = thread::Builder::new().name(name.into()).spawn(move || {
        for stream in listener.incoming() {
            if stop_cl.load(Ordering::Acquire) {
                break;
            }
            let Ok(mut conn) = stream else {
                continue;
            };
            let _ = conn.set_read_timeout(Some(Duration::from_secs(2)));
            let mut req_buf = [0u8; 1024];
            let n = conn.read(&mut req_buf).unwrap_or(0);
            let req_line = std::str::from_utf8(&req_buf[..n])
                .unwrap_or("")
                .lines()
                .next()
                .unwrap_or("");
            let path = req_line
                .split_whitespace()
                .nth(1)
                .unwrap_or("/")
                .split('?')
                .next()
                .unwrap_or("/");

            let (status, content_type, body) = match kind {
                ServerKind::Healthz => match path {
                    "/livez" => {
                        if obs.is_live() {
                            ("200 OK", "text/plain; charset=utf-8", "ok\n".to_string())
                        } else {
                            (
                                "503 Service Unavailable",
                                "text/plain; charset=utf-8",
                                "not live\n".to_string(),
                            )
                        }
                    }
                    "/healthz" | "/" => {
                        let ts = obs.last_sync_unix_secs.load(Ordering::Relaxed);
                        let now = SystemTime::now()
                            .duration_since(UNIX_EPOCH)
                            .map(|d| d.as_secs())
                            .unwrap_or(0);
                        let status = if obs.is_healthy() {
                            "200 OK"
                        } else {
                            "503 Service Unavailable"
                        };
                        (
                            status,
                            "application/json",
                            format!("{{\"lastUpdated\":{ts},\"currentTime\":{now}}}\n"),
                        )
                    }
                    _ => (
                        "404 Not Found",
                        "text/plain; charset=utf-8",
                        "not found\n".to_string(),
                    ),
                },
                ServerKind::Metrics => match path {
                    "/metrics" | "/" => (
                        "200 OK",
                        "text/plain; version=0.0.4; charset=utf-8",
                        obs.render_prometheus(),
                    ),
                    _ => (
                        "404 Not Found",
                        "text/plain; charset=utf-8",
                        "not found\n".to_string(),
                    ),
                },
            };
            let resp = format!(
                "HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = conn.write_all(resp.as_bytes());
        }
    });
    Some(HttpServerHandle { local_addr, stop })
}

pub fn start_healthz_server(
    bind_addr: &str,
    obs: Arc<ProxyObservability>,
) -> Option<HttpServerHandle> {
    spawn_http_server(bind_addr, "xproxy-healthz", ServerKind::Healthz, obs)
}

pub fn start_metrics_server(
    bind_addr: &str,
    obs: Arc<ProxyObservability>,
) -> Option<HttpServerHandle> {
    spawn_http_server(bind_addr, "xproxy-metrics", ServerKind::Metrics, obs)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn http_get(addr: SocketAddr, path: &str) -> String {
        let mut s = TcpStream::connect(addr).unwrap();
        s.write_all(format!("GET {path} HTTP/1.1\r\nHost: localhost\r\n\r\n").as_bytes())
            .unwrap();
        let mut out = String::new();
        s.read_to_string(&mut out).unwrap();
        out
    }

    #[test]
    fn healthz_livez_drain_and_prometheus_metrics() {
        set_shutting_down_for_test(false);
        let obs = Arc::new(ProxyObservability::new());
        let hz = start_healthz_server("127.0.0.1:0", Arc::clone(&obs)).unwrap();
        let mt = start_metrics_server("127.0.0.1:0", Arc::clone(&obs)).unwrap();

        // Before initial sync: both /livez and /healthz return 503.
        assert!(http_get(hz.local_addr(), "/livez").starts_with("HTTP/1.1 503"));
        assert!(http_get(hz.local_addr(), "/healthz").starts_with("HTTP/1.1 503"));

        // After first reconcile: both return 200 and /metrics exposes counters & gauges.
        obs.record_reconcile("init_full", 12, 4, 2, 1, 1, 0, 0, 3, 2450, 77);
        assert!(http_get(hz.local_addr(), "/livez").starts_with("HTTP/1.1 200 OK"));
        assert!(http_get(hz.local_addr(), "/healthz").starts_with("HTTP/1.1 200 OK"));

        let metrics = http_get(mt.local_addr(), "/metrics");
        assert!(metrics.starts_with("HTTP/1.1 200 OK"));
        assert!(metrics.contains("xproxy_sync_proxy_rules_total{kind=\"init_full\"} 1"));
        assert!(metrics.contains("xproxy_services_v4 12"));
        assert!(metrics.contains("xproxy_services_v6 4"));
        assert!(metrics.contains("xproxy_nft_gen_id 77"));

        // Node exclude-from-external-load-balancers label: /livez stays 200, /healthz flips to 503.
        obs.set_excluded_from_lb(true);
        assert!(http_get(hz.local_addr(), "/livez").starts_with("HTTP/1.1 200 OK"));
        assert!(http_get(hz.local_addr(), "/healthz").starts_with("HTTP/1.1 503"));

        // Graceful SIGTERM drain: BOTH /livez and /healthz flip to 503.
        set_shutting_down_for_test(true);
        assert!(http_get(hz.local_addr(), "/livez").starts_with("HTTP/1.1 503"));
        assert!(http_get(hz.local_addr(), "/healthz").starts_with("HTTP/1.1 503"));
        set_shutting_down_for_test(false);
    }

    #[test]
    fn rfc3339_parser_histograms_and_otlp_json_export() {
        assert_eq!(parse_rfc3339_unix_ms("1970-01-01T00:00:00Z"), Some(0));
        assert_eq!(
            parse_rfc3339_unix_ms("2026-12-11T00:00:00.250Z"),
            Some(1_796_947_200_250)
        );
        assert_eq!(parse_rfc3339_unix_ms("not-a-timestamp"), None);
        assert_eq!(parse_rfc3339_unix_ms("2026-99-99T00:00:00Z"), None);

        let obs = ProxyObservability::new();
        obs.record_reconcile("incremental", 5, 5, 0, 0, 0, 2, 0, 0, 2_500, 10);
        obs.record_network_programming_us(12_000);
        obs.record_watch_reconnect("/api/v1/services");
        obs.record_watch_error("/apis/discovery.k8s.io/v1/endpointslices");
        let m = obs.render_prometheus();
        assert!(m.contains("xproxy_sync_proxy_rules_duration_seconds_bucket{le=\"0.005\"} 1"));
        assert!(m.contains("xproxy_network_programming_duration_seconds_bucket{le=\"0.05\"} 1"));
        assert!(m.contains("xproxy_watch_reconnects_total{resource=\"services\"} 1"));
        assert!(m.contains("xproxy_watch_errors_total{resource=\"endpointslices\"} 1"));

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let exporter = OtlpExporter::start(&format!("http://{addr}")).unwrap();
        exporter.emit_reconcile_span(ReconcileSpan {
            kind: "incremental".into(),
            start_unix_ns: 1_000_000,
            end_unix_ns: 3_500_000,
            services_v4: 5,
            services_v6: 5,
            ops: 2,
            gen_id: 10,
        });
        let (mut conn, _) = listener.accept().unwrap();
        conn.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
        let mut req = Vec::new();
        let mut buf = [0u8; 4096];
        let n = conn.read(&mut buf).unwrap();
        req.extend_from_slice(&buf[..n]);
        let text = String::from_utf8_lossy(&req);
        assert!(text.starts_with("POST /v1/traces HTTP/1.1\r\n"));
        assert!(text.contains("\"service.name\""));
        assert!(text.contains("\"xproxy.reconcile.incremental\""));
    }
}
