//! Minimal synchronous Kubernetes Service + EndpointSlice List+Watch client.
//!
//! Uses direct HTTP/1.1 chunked streaming over `rustls` (TLS) or plain TCP with two
//! dedicated watch threads feeding a single coalesced reconciler channel.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{IpAddr, Ipv4Addr, TcpListener, TcpStream};
use std::os::fd::AsRawFd;
use std::sync::mpsc::{self, Sender, SyncSender};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};
use proxy_core::{
    Cidr, ClusterSnapshot, Endpoint, Proto, ServiceKey, ServiceSpec, SessionAffinity, TrafficPolicy,
};
use rustls::pki_types::ServerName;
use rustls::{ClientConfig, ClientConnection, RootCertStore, StreamOwned};
use serde::Deserialize;

#[derive(Clone, Debug, Default)]
pub struct K8sClientConfig {
    pub api_server: String,
    pub ca_cert_path: Option<String>,
    pub ca_cert_pem: Option<Vec<u8>>,
    pub client_cert_path: Option<String>,
    pub client_cert_pem: Option<Vec<u8>>,
    pub client_key_path: Option<String>,
    pub client_key_pem: Option<Vec<u8>>,
    pub token_file: Option<String>,
    pub bearer_token: Option<String>,
    pub exec_auth: Option<(String, Vec<String>, Vec<(String, String)>)>,
    pub use_protobuf: bool,
}
#[derive(Debug)]
pub enum WatchMsg {
    ServicesReset(Vec<K8sService>),
    ServiceEvent(String, K8sService),
    SlicesReset(Vec<K8sEndpointSlice>),
    SliceEvent(String, K8sEndpointSlice),
}

// --- Kubernetes API JSON schemas (minimal subset needed for kube-proxy) ---

fn de_null_default<'de, D, T>(d: D) -> Result<T, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Default + Deserialize<'de>,
{
    Ok(Option::<T>::deserialize(d)?.unwrap_or_default())
}

fn de_null_vec<'de, D, T>(d: D) -> Result<Vec<T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de>,
{
    Ok(Option::<Vec<T>>::deserialize(d)?.unwrap_or_default())
}

#[derive(Clone, Debug, Deserialize)]
pub struct ObjectMeta {
    pub name: String,
    #[serde(default, deserialize_with = "de_null_default")]
    pub namespace: String,
    #[serde(default, deserialize_with = "de_null_default")]
    pub labels: BTreeMap<String, String>,
    #[serde(default, deserialize_with = "de_null_default")]
    pub annotations: BTreeMap<String, String>,
}
#[derive(Debug, Deserialize)]
struct ListMeta {
    #[serde(default, rename = "resourceVersion")]
    resource_version: Option<String>,
    #[serde(default, rename = "continue")]
    cont: Option<String>,
}

#[derive(Debug, Deserialize)]
#[serde(bound(deserialize = "T: Deserialize<'de>"))]
struct K8sList<T> {
    metadata: ListMeta,
    #[serde(default = "Vec::new", deserialize_with = "de_null_vec")]
    items: Vec<T>,
}

#[derive(Debug, Deserialize)]
struct WatchEvent {
    #[serde(rename = "type")]
    event_type: String,
    object: serde_json::Value,
}

#[derive(Clone, Debug, Deserialize)]
pub struct K8sService {
    pub metadata: ObjectMeta,
    pub spec: K8sServiceSpec,
    #[serde(default)]
    pub status: Option<K8sServiceStatus>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct K8sServiceStatus {
    #[serde(default, rename = "loadBalancer")]
    pub load_balancer: Option<K8sLoadBalancerStatus>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct K8sLoadBalancerStatus {
    #[serde(default = "Vec::new", deserialize_with = "de_null_vec")]
    pub ingress: Vec<K8sLoadBalancerIngress>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct K8sLoadBalancerIngress {
    #[serde(default)]
    pub ip: Option<String>,
    #[serde(default, rename = "ipMode")]
    pub ip_mode: Option<String>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct K8sServiceSpec {
    #[serde(default, rename = "clusterIP")]
    pub cluster_ip: Option<String>,
    #[serde(default = "Vec::new", rename = "clusterIPs", deserialize_with = "de_null_vec")]
    pub cluster_ips: Vec<String>,
    #[serde(default = "Vec::new", rename = "externalIPs", deserialize_with = "de_null_vec")]
    pub external_ips: Vec<String>,
    #[serde(default = "Vec::new", deserialize_with = "de_null_vec")]
    pub ports: Vec<K8sServicePort>,
    #[serde(default, rename = "sessionAffinity")]
    pub session_affinity: Option<String>,
    #[serde(default, rename = "sessionAffinityConfig")]
    pub session_affinity_config: Option<K8sSessionAffinityConfig>,
    #[serde(default, rename = "externalTrafficPolicy")]
    pub external_traffic_policy: Option<String>,
    #[serde(default, rename = "internalTrafficPolicy")]
    pub internal_traffic_policy: Option<String>,
    #[serde(default, rename = "healthCheckNodePort")]
    pub health_check_node_port: Option<u16>,
    #[serde(
        default = "Vec::new",
        rename = "loadBalancerSourceRanges",
        deserialize_with = "de_null_vec"
    )]
    pub load_balancer_source_ranges: Vec<String>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct K8sSessionAffinityConfig {
    #[serde(default, rename = "clientIP")]
    pub client_ip: Option<K8sClientIpConfig>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct K8sClientIpConfig {
    #[serde(default, rename = "timeoutSeconds")]
    pub timeout_seconds: Option<u32>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct K8sServicePort {
    #[serde(default, deserialize_with = "de_null_default")]
    pub name: String,
    #[serde(default = "default_tcp")]
    pub protocol: String,
    pub port: u16,
    #[serde(default, rename = "nodePort")]
    pub node_port: Option<u16>,
}
fn default_tcp() -> String {
    "TCP".to_string()
}

#[derive(Clone, Debug, Deserialize)]
pub struct K8sEndpointSlice {
    pub metadata: ObjectMeta,
    #[serde(default, rename = "addressType", deserialize_with = "de_null_default")]
    pub address_type: String,
    #[serde(default = "Vec::new", deserialize_with = "de_null_vec")]
    pub endpoints: Vec<K8sEndpoint>,
    #[serde(default = "Vec::new", deserialize_with = "de_null_vec")]
    pub ports: Vec<K8sEndpointPort>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct K8sEndpoint {
    #[serde(default = "Vec::new", deserialize_with = "de_null_vec")]
    pub addresses: Vec<String>,
    #[serde(default)]
    pub conditions: Option<K8sEndpointConditions>,
    #[serde(default, rename = "nodeName")]
    pub node_name: Option<String>,
    #[serde(default)]
    pub hints: Option<K8sEndpointHints>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct K8sEndpointHints {
    #[serde(default = "Vec::new", rename = "forZones", deserialize_with = "de_null_vec")]
    pub for_zones: Vec<K8sHintName>,
    #[serde(default = "Vec::new", rename = "forNodes", deserialize_with = "de_null_vec")]
    pub for_nodes: Vec<K8sHintName>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct K8sHintName {
    pub name: String,
}

#[derive(Clone, Debug, Deserialize)]
pub struct K8sEndpointConditions {
    pub ready: Option<bool>,
    pub serving: Option<bool>,
    pub terminating: Option<bool>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct K8sEndpointPort {
    #[serde(default)]
    pub name: Option<String>,
    #[serde(default)]
    pub protocol: Option<String>,
    pub port: Option<u16>,
}

// --- In-memory Kubernetes store -> proxy_core::ClusterSnapshot ---

pub struct K8sStore {
    services: HashMap<(String, String), K8sService>,
    slices: HashMap<(String, String), K8sEndpointSlice>,
    slices_by_svc: HashMap<(String, String), HashSet<String>>,
    dirty_svcs: HashSet<(String, String)>,
    pending_trigger_ms: Vec<u64>,
    needs_full_sync: bool,
    pub services_synced: bool,
    pub slices_synced: bool,
    node_name: String,
    node_zone: String,
    service_proxy_name: String,
    pod_cidrs: Vec<Cidr>,
    service_cidr: Cidr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DetectLocalMode {
    ClusterCidr,
    NodeCidr,
    InterfaceNamePrefix(String),
    BridgeInterface(String),
}

impl K8sStore {
    pub fn new(node_name: String, pod_cidr: Cidr, service_cidr: Cidr) -> Self {
        Self {
            services: HashMap::new(),
            slices: HashMap::new(),
            slices_by_svc: HashMap::new(),
            dirty_svcs: HashSet::new(),
            pending_trigger_ms: Vec::new(),
            needs_full_sync: true,
            services_synced: false,
            slices_synced: false,
            node_name,
            node_zone: String::new(),
            service_proxy_name: String::new(),
            pod_cidrs: vec![pod_cidr],
            service_cidr,
        }
    }

    pub fn with_pod_cidrs(mut self, pod_cidrs: Vec<Cidr>) -> Self {
        if !pod_cidrs.is_empty() {
            self.pod_cidrs = pod_cidrs;
        }
        self
    }

    pub fn set_pod_cidrs(&mut self, pod_cidrs: Vec<Cidr>) {
        if !pod_cidrs.is_empty() && self.pod_cidrs != pod_cidrs {
            self.pod_cidrs = pod_cidrs;
            self.needs_full_sync = true;
        }
    }

    pub fn with_node_zone(mut self, node_zone: String) -> Self {
        self.node_zone = node_zone;
        self
    }

    pub fn with_service_proxy_name(mut self, service_proxy_name: String) -> Self {
        self.service_proxy_name = service_proxy_name;
        self
    }

    /// KEP-2447: skip headless-labeled Services and Services whose
    /// `service.kubernetes.io/service-proxy-name` label does not match this proxy.
    fn should_proxy_service(&self, svc: &K8sService) -> bool {
        if svc.metadata.labels.contains_key("service.kubernetes.io/headless") {
            return false;
        }
        let label_proxy = svc
            .metadata
            .labels
            .get("service.kubernetes.io/service-proxy-name")
            .map(String::as_str)
            .unwrap_or("");
        label_proxy == self.service_proxy_name
    }

    fn index_slice(&mut self, sl: &K8sEndpointSlice) -> Option<(String, String)> {
        if sl.metadata.labels.contains_key("service.kubernetes.io/headless") {
            return None;
        }
        let svc_name = sl.metadata.labels.get("kubernetes.io/service-name")?;
        let owner = (sl.metadata.namespace.clone(), svc_name.clone());
        self.slices_by_svc
            .entry(owner.clone())
            .or_default()
            .insert(sl.metadata.name.clone());
        Some(owner)
    }

    fn unindex_slice(&mut self, sl: &K8sEndpointSlice) -> Option<(String, String)> {
        let svc_name = sl.metadata.labels.get("kubernetes.io/service-name")?;
        let owner = (sl.metadata.namespace.clone(), svc_name.clone());
        if let Some(set) = self.slices_by_svc.get_mut(&owner) {
            set.remove(&sl.metadata.name);
            if set.is_empty() {
                self.slices_by_svc.remove(&owner);
            }
        }
        Some(owner)
    }

    pub fn apply_msg(&mut self, msg: WatchMsg) {
        match msg {
            WatchMsg::ServicesReset(items) => {
                self.services.clear();
                for svc in items {
                    let key = (svc.metadata.namespace.clone(), svc.metadata.name.clone());
                    self.services.insert(key, svc);
                }
                self.services_synced = true;
                self.needs_full_sync = true;
                self.dirty_svcs.clear();
            }
            WatchMsg::ServiceEvent(ev, svc) => {
                let key = (svc.metadata.namespace.clone(), svc.metadata.name.clone());
                if ev == "DELETED" {
                    self.services.remove(&key);
                } else {
                    self.services.insert(key.clone(), svc);
                }
                self.dirty_svcs.insert(key);
            }
            WatchMsg::SlicesReset(items) => {
                self.slices.clear();
                self.slices_by_svc.clear();
                for sl in items {
                    self.index_slice(&sl);
                    let key = (sl.metadata.namespace.clone(), sl.metadata.name.clone());
                    self.slices.insert(key, sl);
                }
                self.slices_synced = true;
                self.needs_full_sync = true;
                self.dirty_svcs.clear();
            }
            WatchMsg::SliceEvent(ev, sl) => {
                let key = (sl.metadata.namespace.clone(), sl.metadata.name.clone());
                if let Some(old_sl) = self.slices.remove(&key) {
                    if let Some(old_owner) = self.unindex_slice(&old_sl) {
                        self.dirty_svcs.insert(old_owner);
                    }
                }
                if ev != "DELETED" {
                    if let Some(ts_str) = sl
                        .metadata
                        .annotations
                        .get("endpoints.kubernetes.io/last-change-trigger-time")
                    {
                        if let Some(ms) = crate::obs::parse_rfc3339_unix_ms(ts_str) {
                            self.pending_trigger_ms.push(ms);
                        }
                    }
                    if let Some(owner) = self.index_slice(&sl) {
                        self.dirty_svcs.insert(owner);
                    }
                    self.slices.insert(key, sl);
                } else if let Some(owner) = self.unindex_slice(&sl) {
                    self.dirty_svcs.insert(owner);
                }
            }
        }
    }

    pub fn is_ready(&self) -> bool {
        self.services_synced && self.slices_synced
    }

    pub fn take_dirty(&mut self) -> (bool, Vec<(String, String)>) {
        let full = self.needs_full_sync;
        self.needs_full_sync = false;
        let keys = self.dirty_svcs.drain().collect();
        (full, keys)
    }

    pub fn take_trigger_times(&mut self) -> Vec<u64> {
        std::mem::take(&mut self.pending_trigger_ms)
    }
    pub fn service_keys(&self) -> Vec<(String, String)> {
        self.services.keys().cloned().collect()
    }

    pub fn pod_cidrs(&self) -> &[Cidr] {
        &self.pod_cidrs
    }

    pub fn service_cidr(&self) -> Cidr {
        self.service_cidr
    }

    /// O(1)-lookup IPv4 single-service `ClusterSnapshot` for dirty-service incremental compilation.
    pub fn build_v4_snapshot_for(&self, key: &(String, String)) -> ClusterSnapshot {
        let mut services = Vec::new();
        if let Some(svc) = self.services.get(key).filter(|s| self.should_proxy_service(s)) {
            let v4_vip = svc
                .spec
                .cluster_ips
                .iter()
                .filter_map(|s| s.parse::<Ipv4Addr>().ok())
                .next()
                .or_else(|| {
                    svc.spec
                        .cluster_ip
                        .as_deref()
                        .and_then(|s| s.parse::<Ipv4Addr>().ok())
                });
            if let Some(vip_addr) = v4_vip {
                {
                    {
                        let vip = u32::from(vip_addr);
                        let external_policy = match svc.spec.external_traffic_policy.as_deref() {
                            Some("Local") => TrafficPolicy::Local,
                            _ => TrafficPolicy::Cluster,
                        };
                        let internal_policy = match svc.spec.internal_traffic_policy.as_deref() {
                            Some("Local") => TrafficPolicy::Local,
                            _ => TrafficPolicy::Cluster,
                        };
                        let session_affinity = match svc.spec.session_affinity.as_deref() {
                            Some("ClientIP") => {
                                let timeout = svc
                                    .spec
                                    .session_affinity_config
                                    .as_ref()
                                    .and_then(|c| c.client_ip.as_ref())
                                    .and_then(|c| c.timeout_seconds)
                                    .unwrap_or(10_800);
                                SessionAffinity::ClientIp(timeout)
                            }
                            _ => SessionAffinity::None,
                        };
                        let source_ranges: Vec<Cidr> = svc
                            .spec
                            .load_balancer_source_ranges
                            .iter()
                            .filter_map(|s| parse_ipv4_cidr(s))
                            .collect();

                        let slices: Vec<&K8sEndpointSlice> = self
                            .slices_by_svc
                            .get(key)
                            .map(|names| {
                                names
                                    .iter()
                                    .filter_map(|n| self.slices.get(&(key.0.clone(), n.clone())))
                                    .filter(|sl| sl.address_type == "IPv4")
                                    .collect()
                            })
                            .unwrap_or_default();

                        for sp in &svc.spec.ports {
                            let Some(proto) = parse_proto_opt(&sp.protocol) else {
                                continue;
                            };
                            let mut raw_eps: Vec<(Endpoint, Option<&K8sEndpointHints>)> = Vec::new();
                            for sl in &slices {
                                let matched_port = sl
                                    .ports
                                    .iter()
                                    .find(|ep_p| {
                                        ep_p.name.as_deref().unwrap_or("") == sp.name.as_str()
                                            && ep_p.protocol.as_deref().unwrap_or("TCP")
                                                == sp.protocol.as_str()
                                    })
                                    .or_else(|| {
                                        if sl.ports.len() == 1 {
                                            Some(&sl.ports[0])
                                        } else {
                                            None
                                        }
                                    })
                                    .and_then(|ep_p| ep_p.port);
                                let Some(target_port) = matched_port else {
                                    continue;
                                };
                                for ep in &sl.endpoints {
                                    let (ready, terminating) =
                                        classify_endpoint_conditions(ep.conditions.as_ref());
                                    let is_local = !self.node_name.is_empty()
                                        && ep.node_name.as_deref() == Some(self.node_name.as_str());
                                    for addr_str in &ep.addresses {
                                        if let Ok(ip) = addr_str.parse::<Ipv4Addr>() {
                                            raw_eps.push((
                                                Endpoint {
                                                    ip: u32::from(ip),
                                                    port: target_port,
                                                    ready,
                                                    terminating,
                                                    is_local,
                                                },
                                                ep.hints.as_ref(),
                                            ));
                                        }
                                    }
                                }
                            }
                            let uses_cluster = internal_policy == TrafficPolicy::Cluster
                                || external_policy == TrafficPolicy::Cluster;
                            let uses_local = internal_policy == TrafficPolicy::Local
                                || external_policy == TrafficPolicy::Local;
                            let topo_mode = if uses_cluster {
                                topology_mode_from_hints(
                                    raw_eps.iter().map(|(e, h)| (e.ready, *h)),
                                    &self.node_name,
                                    &self.node_zone,
                                )
                            } else {
                                TopologyMode::None
                            };
                            // shortcut: mixed Cluster+Local on same IPv4 VIP retains local ready endpoint for Local path if KEP-2433 sheds it from Cluster; split Cluster/Local endpoint lists in ServiceSpec if needed.
                            let mut endpoints: Vec<Endpoint> = raw_eps
                                .into_iter()
                                .filter(|(e, h)| {
                                    !e.ready
                                        || available_for_topology(
                                            *h,
                                            topo_mode,
                                            &self.node_name,
                                            &self.node_zone,
                                        )
                                        || (uses_local && e.is_local)
                                })
                                .map(|(e, _)| e)
                                .collect();
                            endpoints.sort_by_key(|e| {
                                (e.ip, e.port, !e.ready, !e.terminating, !e.is_local)
                            });
                            endpoints.dedup_by_key(|e| (e.ip, e.port));
                            // Emit ClusterIP + every IPv4 ExternalIP + every non-Proxy IPv4 LoadBalancer ingress IP
                            let mut vips = vec![vip];
                            for ext_str in &svc.spec.external_ips {
                                if let Ok(ip) = ext_str.parse::<Ipv4Addr>() {
                                    let v = u32::from(ip);
                                    if !vips.contains(&v) {
                                        vips.push(v);
                                    }
                                }
                            }
                            if let Some(lb) = svc.status.as_ref().and_then(|s| s.load_balancer.as_ref()) {
                                for ing in &lb.ingress {
                                    // KEP-1860: Proxy ipMode lets traffic route out to the external LB.
                                    if ing.ip_mode.as_deref() == Some("Proxy") {
                                        continue;
                                    }
                                    if let Some(ip_str) = &ing.ip {
                                        if let Ok(ip) = ip_str.parse::<Ipv4Addr>() {
                                            let v = u32::from(ip);
                                            if !vips.contains(&v) {
                                                vips.push(v);
                                            }
                                        }
                                    }
                                }
                            }
                            for target_vip in vips {
                                services.push(ServiceSpec {
                                    key: ServiceKey {
                                        vip: target_vip,
                                        proto,
                                        port: sp.port,
                                    },
                                    cluster_ip: vip,
                                    external_policy: if target_vip == vip {
                                        internal_policy
                                    } else {
                                        external_policy
                                    },
                                    internal_policy,
                                    session_affinity,
                                    source_ranges: if target_vip == vip {
                                        Vec::new()
                                    } else {
                                        source_ranges.clone()
                                    },
                                    endpoints: endpoints.clone(),
                                });
                            }
                        }
                    }
                }
            }
        }
        ClusterSnapshot {
            services,
            service_cidrs: vec![self.service_cidr],
            pod_cidrs: self.pod_cidrs.clone(),
        }
    }

    /// O(1)-lookup IPv4 NodePort entries for a single Service key.
    pub fn build_nodeports_for(&self, key: &(String, String)) -> Vec<NodePortEntry> {
        let mut out = Vec::new();
        let Some(svc) = self.services.get(key).filter(|s| self.should_proxy_service(s)) else {
            return out;
        };
        let external_policy = match svc.spec.external_traffic_policy.as_deref() {
            Some("Local") => TrafficPolicy::Local,
            _ => TrafficPolicy::Cluster,
        };
        let affinity_timeout = if svc.spec.session_affinity.as_deref() == Some("ClientIP") {
            Some(
                svc.spec
                    .session_affinity_config
                    .as_ref()
                    .and_then(|c| c.client_ip.as_ref())
                    .and_then(|c| c.timeout_seconds)
                    .unwrap_or(10_800),
            )
        } else {
            None
        };
        let slices: Vec<&K8sEndpointSlice> = self
            .slices_by_svc
            .get(key)
            .map(|names| {
                names
                    .iter()
                    .filter_map(|n| self.slices.get(&(key.0.clone(), n.clone())))
                    .filter(|sl| sl.address_type == "IPv4")
                    .collect()
            })
            .unwrap_or_default();

        for sp in &svc.spec.ports {
            let Some(node_port) = sp.node_port.filter(|&p| p > 0) else {
                continue;
            };
            let Some(proto) = parse_proto_opt(&sp.protocol) else {
                continue;
            };
            let mut candidates: Vec<((u32, u16), bool, bool, bool, Option<&K8sEndpointHints>)> =
                Vec::new();
            for sl in &slices {
                let matched_port = sl
                    .ports
                    .iter()
                    .find(|ep_p| {
                        ep_p.name.as_deref().unwrap_or("") == sp.name.as_str()
                            && ep_p.protocol.as_deref().unwrap_or("TCP") == sp.protocol.as_str()
                    })
                    .or_else(|| if sl.ports.len() == 1 { Some(&sl.ports[0]) } else { None })
                    .and_then(|ep_p| ep_p.port);
                let Some(target_port) = matched_port else {
                    continue;
                };
                for ep in &sl.endpoints {
                    let (ready, terminating) =
                        classify_endpoint_conditions(ep.conditions.as_ref());
                    let is_local = !self.node_name.is_empty()
                        && ep.node_name.as_deref() == Some(self.node_name.as_str());
                    for addr_str in &ep.addresses {
                        if let Ok(ip) = addr_str.parse::<Ipv4Addr>() {
                            candidates.push((
                                (u32::from(ip), target_port),
                                ready,
                                terminating,
                                is_local,
                                ep.hints.as_ref(),
                            ));
                        }
                    }
                }
            }
            let eps = select_endpoints_with_topology(
                &candidates,
                external_policy,
                &self.node_name,
                &self.node_zone,
            );
            out.push(NodePortEntry {
                proto,
                node_port,
                external_policy,
                affinity_timeout,
                endpoints: eps,
            });
        }
        out
    }

    #[cfg(test)]
    pub fn to_nodeports(&self) -> Vec<NodePortEntry> {
        let mut out = Vec::new();
        for key in self.services.keys() {
            out.extend(self.build_nodeports_for(key));
        }
        out
    }

    /// O(1)-lookup IPv4 external-path masquerade VIPs (`Cluster` policy ExternalIPs/LB VIPs + ClusterIP).
    pub fn build_ext_masq_vips_v4_for(&self, key: &(String, String)) -> Vec<(u32, Proto, u16)> {
        let mut out = Vec::new();
        let Some(svc) = self.services.get(key).filter(|s| self.should_proxy_service(s)) else {
            return out;
        };
        let v4_cip = svc
            .spec
            .cluster_ips
            .iter()
            .filter_map(|s| s.parse::<Ipv4Addr>().ok())
            .next()
            .or_else(|| {
                svc.spec
                    .cluster_ip
                    .as_deref()
                    .and_then(|s| s.parse::<Ipv4Addr>().ok())
            })
            .map(u32::from);
        let ext_cluster = svc.spec.external_traffic_policy.as_deref() != Some("Local");
        let mut vips: Vec<u32> = Vec::new();
        if let Some(cip) = v4_cip {
            vips.push(cip);
        }
        if ext_cluster {
            for ext_str in &svc.spec.external_ips {
                if let Ok(ip) = ext_str.parse::<Ipv4Addr>() {
                    let v = u32::from(ip);
                    if !vips.contains(&v) {
                        vips.push(v);
                    }
                }
            }
            if let Some(lb) = svc.status.as_ref().and_then(|s| s.load_balancer.as_ref()) {
                for ing in &lb.ingress {
                    if ing.ip_mode.as_deref() == Some("Proxy") {
                        continue;
                    }
                    if let Some(ip_str) = &ing.ip {
                        if let Ok(ip) = ip_str.parse::<Ipv4Addr>() {
                            let v = u32::from(ip);
                            if !vips.contains(&v) {
                                vips.push(v);
                            }
                        }
                    }
                }
            }
        }
        for sp in &svc.spec.ports {
            let Some(proto) = parse_proto_opt(&sp.protocol) else {
                continue;
            };
            for &vip in &vips {
                out.push((vip, proto, sp.port));
            }
        }
        out
    }

    #[cfg(test)]
    pub fn to_ext_masq_vips_v4(&self) -> Vec<(u32, Proto, u16)> {
        let mut out = Vec::new();
        for key in self.services.keys() {
            out.extend(self.build_ext_masq_vips_v4_for(key));
        }
        out
    }

    /// O(1)-lookup IPv6 NodePort entries for a single Service key.
    pub fn build_nodeports_v6_for(&self, key: &(String, String)) -> Vec<NodePortEntryV6> {
        let mut out = Vec::new();
        let Some(svc) = self.services.get(key).filter(|s| self.should_proxy_service(s)) else {
            return out;
        };
        let has_v6 = svc
            .spec
            .cluster_ips
            .iter()
            .any(|s| s.parse::<std::net::Ipv6Addr>().is_ok())
            || svc
                .spec
                .cluster_ip
                .as_deref()
                .is_some_and(|s| s.parse::<std::net::Ipv6Addr>().is_ok());
        if !has_v6 {
            return out;
        }
        let external_policy = match svc.spec.external_traffic_policy.as_deref() {
            Some("Local") => TrafficPolicy::Local,
            _ => TrafficPolicy::Cluster,
        };
        let affinity_timeout = if svc.spec.session_affinity.as_deref() == Some("ClientIP") {
            Some(
                svc.spec
                    .session_affinity_config
                    .as_ref()
                    .and_then(|c| c.client_ip.as_ref())
                    .and_then(|c| c.timeout_seconds)
                    .unwrap_or(10_800),
            )
        } else {
            None
        };
        let slices: Vec<&K8sEndpointSlice> = self
            .slices_by_svc
            .get(key)
            .map(|names| {
                names
                    .iter()
                    .filter_map(|n| self.slices.get(&(key.0.clone(), n.clone())))
                    .filter(|sl| sl.address_type == "IPv6")
                    .collect()
            })
            .unwrap_or_default();
        for sp in &svc.spec.ports {
            let Some(node_port) = sp.node_port.filter(|&p| p > 0) else {
                continue;
            };
            let Some(proto) = parse_proto_opt(&sp.protocol) else {
                continue;
            };
            let mut candidates: Vec<(([u8; 16], u16), bool, bool, bool, Option<&K8sEndpointHints>)> =
                Vec::new();
            for sl in &slices {
                let matched_port = sl
                    .ports
                    .iter()
                    .find(|ep_p| {
                        ep_p.name.as_deref().unwrap_or("") == sp.name.as_str()
                            && ep_p.protocol.as_deref().unwrap_or("TCP") == sp.protocol.as_str()
                    })
                    .or_else(|| if sl.ports.len() == 1 { Some(&sl.ports[0]) } else { None })
                    .and_then(|ep_p| ep_p.port);
                let Some(target_port) = matched_port else {
                    continue;
                };
                for ep in &sl.endpoints {
                    let (ready, terminating) =
                        classify_endpoint_conditions(ep.conditions.as_ref());
                    let is_local = !self.node_name.is_empty()
                        && ep.node_name.as_deref() == Some(self.node_name.as_str());
                    for addr_str in &ep.addresses {
                        if let Ok(ip6) = addr_str.parse::<std::net::Ipv6Addr>() {
                            candidates.push((
                                (ip6.octets(), target_port),
                                ready,
                                terminating,
                                is_local,
                                ep.hints.as_ref(),
                            ));
                        }
                    }
                }
            }
            let eps = select_endpoints_with_topology(
                &candidates,
                external_policy,
                &self.node_name,
                &self.node_zone,
            );
            out.push(NodePortEntryV6 {
                proto,
                node_port,
                external_policy,
                affinity_timeout,
                endpoints: eps,
            });
        }
        out
    }

    #[cfg(test)]
    pub fn to_nodeports_v6(&self) -> Vec<NodePortEntryV6> {
        let mut out = Vec::new();
        for key in self.services.keys() {
            out.extend(self.build_nodeports_v6_for(key));
        }
        out
    }

    #[cfg(test)]
    pub fn build_v6_entries_for(&self, key: &(String, String)) -> Vec<V6ServiceEntry> {
        let mut out = Vec::new();
        let Some(svc) = self.services.get(key).filter(|s| self.should_proxy_service(s)) else {
            return out;
        };
        let v6_cip = svc
            .spec
            .cluster_ips
            .iter()
            .filter_map(|s| s.parse::<std::net::Ipv6Addr>().ok())
            .next()
            .or_else(|| {
                svc.spec
                    .cluster_ip
                    .as_deref()
                    .and_then(|s| s.parse::<std::net::Ipv6Addr>().ok())
            })
            .map(|a| a.octets());
        let mut ext_vips: Vec<[u8; 16]> = Vec::new();
        for ext_str in &svc.spec.external_ips {
            if let Ok(ip6) = ext_str.parse::<std::net::Ipv6Addr>() {
                let oct = ip6.octets();
                if v6_cip != Some(oct) && !ext_vips.contains(&oct) {
                    ext_vips.push(oct);
                }
            }
        }
        if let Some(lb) = svc.status.as_ref().and_then(|s| s.load_balancer.as_ref()) {
            for ing in &lb.ingress {
                // KEP-1860: Proxy ipMode lets traffic route out to the external LB.
                if ing.ip_mode.as_deref() == Some("Proxy") {
                    continue;
                }
                if let Some(ip_str) = &ing.ip {
                    if let Ok(ip6) = ip_str.parse::<std::net::Ipv6Addr>() {
                        let oct = ip6.octets();
                        if v6_cip != Some(oct) && !ext_vips.contains(&oct) {
                            ext_vips.push(oct);
                        }
                    }
                }
            }
        }
        if v6_cip.is_none() && ext_vips.is_empty() {
            return out;
        }
        let external_policy = match svc.spec.external_traffic_policy.as_deref() {
            Some("Local") => TrafficPolicy::Local,
            _ => TrafficPolicy::Cluster,
        };
        let internal_policy = match svc.spec.internal_traffic_policy.as_deref() {
            Some("Local") => TrafficPolicy::Local,
            _ => TrafficPolicy::Cluster,
        };
        let affinity_timeout = match svc.spec.session_affinity.as_deref() {
            Some("ClientIP") => Some(
                svc.spec
                    .session_affinity_config
                    .as_ref()
                    .and_then(|c| c.client_ip.as_ref())
                    .and_then(|c| c.timeout_seconds)
                    .unwrap_or(10_800),
            ),
            _ => None,
        };
        let slices: Vec<&K8sEndpointSlice> = self
            .slices_by_svc
            .get(key)
            .map(|names| {
                names
                    .iter()
                    .filter_map(|n| self.slices.get(&(key.0.clone(), n.clone())))
                    .filter(|sl| sl.address_type == "IPv6")
                    .collect()
            })
            .unwrap_or_default();

        for sp in &svc.spec.ports {
            let Some(proto) = parse_proto_opt(&sp.protocol) else {
                continue;
            };
            let mut candidates: Vec<(([u8; 16], u16), bool, bool, bool, Option<&K8sEndpointHints>)> =
                Vec::new();
            for sl in &slices {
                let matched_port = sl
                    .ports
                    .iter()
                    .find(|ep_p| {
                        ep_p.name.as_deref().unwrap_or("") == sp.name.as_str()
                            && ep_p.protocol.as_deref().unwrap_or("TCP") == sp.protocol.as_str()
                    })
                    .or_else(|| {
                        if sl.ports.len() == 1 {
                            Some(&sl.ports[0])
                        } else {
                            None
                        }
                    })
                    .and_then(|ep_p| ep_p.port);
                let Some(target_port) = matched_port else {
                    continue;
                };
                for ep in &sl.endpoints {
                    let (ready, terminating) =
                        classify_endpoint_conditions(ep.conditions.as_ref());
                    let is_local = !self.node_name.is_empty()
                        && ep.node_name.as_deref() == Some(self.node_name.as_str());
                    for addr_str in &ep.addresses {
                        if let Ok(ip6) = addr_str.parse::<std::net::Ipv6Addr>() {
                            candidates.push((
                                (ip6.octets(), target_port),
                                ready,
                                terminating,
                                is_local,
                                ep.hints.as_ref(),
                            ));
                        }
                    }
                }
            }
            let v6_source_ranges: Vec<([u8; 16], [u8; 16])> = svc
                .spec
                .load_balancer_source_ranges
                .iter()
                .filter_map(|s| parse_ipv6_cidr(s))
                .collect();
            let int_endpoints = select_endpoints_with_topology(
                &candidates,
                internal_policy,
                &self.node_name,
                &self.node_zone,
            );
            let ext_endpoints = select_endpoints_with_topology(
                &candidates,
                external_policy,
                &self.node_name,
                &self.node_zone,
            );
            if let Some(vip) = v6_cip {
                out.push(V6ServiceEntry {
                    vip,
                    proto,
                    port: sp.port,
                    affinity_timeout,
                    drop_on_no_ep: internal_policy == TrafficPolicy::Local,
                    drop_on_no_ep_ext: internal_policy == TrafficPolicy::Local,
                    masq_external: false,
                    source_ranges: Vec::new(),
                    endpoints: int_endpoints.clone(),
                    endpoints_ext: int_endpoints.clone(),
                });
            }
            if !ext_vips.is_empty() {
                for vip in &ext_vips {
                    out.push(V6ServiceEntry {
                        vip: *vip,
                        proto,
                        port: sp.port,
                        affinity_timeout,
                        drop_on_no_ep: internal_policy == TrafficPolicy::Local,
                        drop_on_no_ep_ext: external_policy == TrafficPolicy::Local,
                        masq_external: external_policy == TrafficPolicy::Cluster,
                        source_ranges: v6_source_ranges.clone(),
                        endpoints: int_endpoints.clone(),
                        endpoints_ext: ext_endpoints.clone(),
                    });
                }
            }
        }
        out
    }

    /// O(1)-lookup IPv6 single-service `ClusterSnapshot128` for `proxy_core::compile_v6` + `plan_diff_v6`.
    pub fn build_v6_snapshot_for(&self, key: &(String, String)) -> proxy_core::ClusterSnapshot128 {
        let mut services = Vec::new();
        let Some(svc) = self.services.get(key).filter(|s| self.should_proxy_service(s)) else {
            return proxy_core::ClusterSnapshot128 {
                services,
                service_cidrs: Vec::new(),
                pod_cidrs: Vec::new(),
            };
        };
        let v6_cip = svc
            .spec
            .cluster_ips
            .iter()
            .filter_map(|s| s.parse::<std::net::Ipv6Addr>().ok())
            .next()
            .or_else(|| {
                svc.spec
                    .cluster_ip
                    .as_deref()
                    .and_then(|s| s.parse::<std::net::Ipv6Addr>().ok())
            })
            .map(u128::from);
        let mut ext_vips: Vec<u128> = Vec::new();
        for ext_str in &svc.spec.external_ips {
            if let Ok(ip6) = ext_str.parse::<std::net::Ipv6Addr>() {
                let v = u128::from(ip6);
                if v6_cip != Some(v) && !ext_vips.contains(&v) {
                    ext_vips.push(v);
                }
            }
        }
        if let Some(lb) = svc.status.as_ref().and_then(|s| s.load_balancer.as_ref()) {
            for ing in &lb.ingress {
                if ing.ip_mode.as_deref() == Some("Proxy") {
                    continue;
                }
                if let Some(ip_str) = &ing.ip {
                    if let Ok(ip6) = ip_str.parse::<std::net::Ipv6Addr>() {
                        let v = u128::from(ip6);
                        if v6_cip != Some(v) && !ext_vips.contains(&v) {
                            ext_vips.push(v);
                        }
                    }
                }
            }
        }
        if v6_cip.is_none() && ext_vips.is_empty() {
            return proxy_core::ClusterSnapshot128 {
                services,
                service_cidrs: Vec::new(),
                pod_cidrs: Vec::new(),
            };
        }
        let external_policy = match svc.spec.external_traffic_policy.as_deref() {
            Some("Local") => TrafficPolicy::Local,
            _ => TrafficPolicy::Cluster,
        };
        let internal_policy = match svc.spec.internal_traffic_policy.as_deref() {
            Some("Local") => TrafficPolicy::Local,
            _ => TrafficPolicy::Cluster,
        };
        let session_affinity = match svc.spec.session_affinity.as_deref() {
            Some("ClientIP") => {
                let timeout = svc
                    .spec
                    .session_affinity_config
                    .as_ref()
                    .and_then(|c| c.client_ip.as_ref())
                    .and_then(|c| c.timeout_seconds)
                    .unwrap_or(10_800);
                SessionAffinity::ClientIp(timeout)
            }
            _ => SessionAffinity::None,
        };
        let slices: Vec<&K8sEndpointSlice> = self
            .slices_by_svc
            .get(key)
            .map(|names| {
                names
                    .iter()
                    .filter_map(|n| self.slices.get(&(key.0.clone(), n.clone())))
                    .filter(|sl| sl.address_type == "IPv6")
                    .collect()
            })
            .unwrap_or_default();
        let v6_source_ranges: Vec<proxy_core::Cidr128> = svc
            .spec
            .load_balancer_source_ranges
            .iter()
            .filter_map(|s| parse_ipv6_cidr(s))
            .map(|(lo, hi)| proxy_core::Cidr128::from_v6_inclusive(lo, hi))
            .collect();

        for sp in &svc.spec.ports {
            let proto = match sp.protocol.as_str() {
                "UDP" => Proto::Udp,
                "SCTP" => Proto::Sctp,
                _ => Proto::Tcp,
            };
            let mut raw_eps: Vec<(proxy_core::Endpoint128, Option<&K8sEndpointHints>)> = Vec::new();
            for sl in &slices {
                let matched_port = sl
                    .ports
                    .iter()
                    .find(|ep| {
                        let ep_proto = match ep.protocol.as_deref() {
                            Some("UDP") => Proto::Udp,
                            Some("SCTP") => Proto::Sctp,
                            _ => Proto::Tcp,
                        };
                        ep_proto == proto
                            && ep.name.as_deref().unwrap_or("") == sp.name.as_str()
                    })
                    .or_else(|| {
                        if sl.ports.len() == 1 {
                            sl.ports.first()
                        } else {
                            None
                        }
                    })
                    .and_then(|ep| ep.port);
                let Some(target_port) = matched_port else {
                    continue;
                };
                for ep in &sl.endpoints {
                    let (ready, terminating) = classify_endpoint_conditions(ep.conditions.as_ref());
                    let is_local = !self.node_name.is_empty()
                        && ep.node_name.as_deref() == Some(self.node_name.as_str());
                    for addr_str in &ep.addresses {
                        if let Ok(ip6) = addr_str.parse::<std::net::Ipv6Addr>() {
                            raw_eps.push((
                                proxy_core::Endpoint128 {
                                    ip: u128::from(ip6),
                                    port: target_port,
                                    ready,
                                    terminating,
                                    is_local,
                                },
                                ep.hints.as_ref(),
                            ));
                        }
                    }
                }
            }
            let uses_cluster = internal_policy == TrafficPolicy::Cluster
                || external_policy == TrafficPolicy::Cluster;
            let uses_local =
                internal_policy == TrafficPolicy::Local || external_policy == TrafficPolicy::Local;
            let topo_mode = if uses_cluster {
                topology_mode_from_hints(
                    raw_eps.iter().map(|(e, h)| (e.ready, *h)),
                    &self.node_name,
                    &self.node_zone,
                )
            } else {
                TopologyMode::None
            };
            let mut endpoints: Vec<proxy_core::Endpoint128> = raw_eps
                .into_iter()
                .filter(|(e, h)| {
                    !e.ready
                        || available_for_topology(*h, topo_mode, &self.node_name, &self.node_zone)
                        || (uses_local && e.is_local)
                })
                .map(|(e, _)| e)
                .collect();
            endpoints.sort_by_key(|e| (e.ip, e.port, !e.ready, !e.terminating, !e.is_local));
            endpoints.dedup_by_key(|e| (e.ip, e.port));

            let cip_val = v6_cip.unwrap_or(0);
            if let Some(vip) = v6_cip {
                services.push(proxy_core::ServiceSpec128 {
                    key: proxy_core::ServiceKey128 {
                        vip,
                        proto,
                        port: sp.port,
                    },
                    cluster_ip: vip,
                    // KEP-2086: ClusterIP always applies internalTrafficPolicy on both paths.
                    external_policy: internal_policy,
                    internal_policy,
                    session_affinity,
                    source_ranges: Vec::new(),
                    endpoints: endpoints.clone(),
                });
            }
            for &vip in &ext_vips {
                services.push(proxy_core::ServiceSpec128 {
                    key: proxy_core::ServiceKey128 {
                        vip,
                        proto,
                        port: sp.port,
                    },
                    cluster_ip: cip_val,
                    external_policy,
                    internal_policy,
                    session_affinity,
                    source_ranges: v6_source_ranges.clone(),
                    endpoints: endpoints.clone(),
                });
            }
        }
        proxy_core::ClusterSnapshot128 {
            services,
            service_cidrs: Vec::new(),
            pod_cidrs: Vec::new(),
        }
    }

    /// Builds the full IPv6 `ClusterSnapshot128` across all proxied Services.
    pub fn to_v6_snapshot(&self) -> proxy_core::ClusterSnapshot128 {
        let mut services = Vec::new();
        for key in self.services.keys() {
            services.extend(self.build_v6_snapshot_for(key).services);
        }
        proxy_core::ClusterSnapshot128 {
            services,
            service_cidrs: Vec::new(),
            pod_cidrs: Vec::new(),
        }
    }
    #[cfg(test)]
    pub fn to_snapshot(&self) -> ClusterSnapshot {
        let mut services = Vec::new();
        for key in self.services.keys() {
            services.extend(self.build_v4_snapshot_for(key).services);
        }
        services.sort_by_key(|s| {
            (
                s.key.vip,
                match s.key.proto {
                    Proto::Tcp => 0u8,
                    Proto::Udp => 1u8,
                    Proto::Sctp => 2u8,
                },
                s.key.port,
            )
        });
        ClusterSnapshot {
            services,
            service_cidrs: vec![self.service_cidr],
            pod_cidrs: self.pod_cidrs.clone(),
        }
    }

    /// Extracts IPv6 Service + EndpointSlice targets for dual-stack `table ip6 x-proxy`.
    #[cfg(test)]
    pub fn to_v6_services(&self) -> Vec<V6ServiceEntry> {
        let mut out = Vec::new();
        for key in self.services.keys() {
            out.extend(self.build_v6_entries_for(key));
        }
        out
    }
    /// KEP-3836: returns desired `healthCheckNodePort` states for all proxied Services with
    /// `externalTrafficPolicy: Local` and `healthCheckNodePort > 0`, counting ready non-terminating
    /// local endpoints across both IPv4 and IPv6 EndpointSlices.
    pub fn to_health_checks(&self) -> Vec<HealthCheckEntry> {
        let mut out = Vec::new();
        for (key, svc) in &self.services {
            if !self.should_proxy_service(svc) {
                continue;
            }
            if svc.spec.external_traffic_policy.as_deref() != Some("Local") {
                continue;
            }
            let Some(port) = svc.spec.health_check_node_port.filter(|&p| p > 0) else {
                continue;
            };
            let mut local_ready_ips: HashSet<&str> = HashSet::new();
            if let Some(names) = self.slices_by_svc.get(key) {
                for name in names {
                    if let Some(sl) = self.slices.get(&(key.0.clone(), name.clone())) {
                        for ep in &sl.endpoints {
                            let (ep_ready, _) = classify_endpoint_conditions(ep.conditions.as_ref());
                            let is_local = !self.node_name.is_empty()
                                && ep.node_name.as_deref() == Some(self.node_name.as_str());
                            // KEP-1669 + KEP-3836: healthCheckNodePort counts only ready non-terminating local endpoints.
                            if ep_ready && is_local {
                                for addr in &ep.addresses {
                                    local_ready_ips.insert(addr.as_str());
                                }
                            }
                        }
                    }
                }
            }
            out.push(HealthCheckEntry {
                port,
                namespace: svc.metadata.namespace.clone(),
                name: svc.metadata.name.clone(),
                local_endpoints: local_ready_ips.len(),
            });
        }
        out.sort_by_key(|e| e.port);
        out
    }
}

#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
#[derive(Clone, Debug)]
pub struct NodePortEntry {
    pub proto: Proto,
    pub node_port: u16,
    pub external_policy: TrafficPolicy,
    pub affinity_timeout: Option<u32>,
    pub endpoints: Vec<(u32, u16)>,
}

#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
#[derive(Clone, Debug)]
pub struct NodePortEntryV6 {
    pub proto: Proto,
    pub node_port: u16,
    pub external_policy: TrafficPolicy,
    pub affinity_timeout: Option<u32>,
    pub endpoints: Vec<([u8; 16], u16)>,
}

#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
#[cfg(test)]
#[allow(dead_code)]
#[derive(Clone, Debug)]
pub struct V6ServiceEntry {
    pub vip: [u8; 16],
    pub proto: Proto,
    pub port: u16,
    pub affinity_timeout: Option<u32>,
    pub drop_on_no_ep: bool,
    pub drop_on_no_ep_ext: bool,
    pub masq_external: bool,
    pub source_ranges: Vec<([u8; 16], [u8; 16])>,
    pub endpoints: Vec<([u8; 16], u16)>,
    pub endpoints_ext: Vec<([u8; 16], u16)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HealthCheckEntry {
    pub port: u16,
    pub namespace: String,
    pub name: String,
    pub local_endpoints: usize,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct PollFd {
    fd: i32,
    events: i16,
    revents: i16,
}

const POLLIN: i16 = 0x0001;
const POLLOUT: i16 = 0x0004;
const POLLERR: i16 = 0x0008;
const POLLHUP: i16 = 0x0010;
const POLLNVAL: i16 = 0x0020;

#[cfg(target_os = "linux")]
type Nfds = u64;
#[cfg(not(target_os = "linux"))]
type Nfds = u32;

unsafe extern "C" {
    fn poll(fds: *mut PollFd, nfds: Nfds, timeout: i32) -> i32;
    fn pipe(fds: *mut i32) -> i32;
    fn read(fd: i32, buf: *mut std::ffi::c_void, count: usize) -> isize;
    fn write(fd: i32, buf: *const std::ffi::c_void, count: usize) -> isize;
    fn close(fd: i32) -> i32;
}

enum HcCmd {
    Sync(Vec<HealthCheckEntry>, SyncSender<()>),
    Stop,
}

struct HcClient {
    stream: TcpStream,
    req_done: bool,
    req_bytes: usize,
    tail: [u8; 4],
    resp: Vec<u8>,
    written: usize,
    deadline: Instant,
}

const HC_MAX_REQ_BYTES: usize = 16 * 1024;

const HC_MAX_CONNS: usize = 1024;
const HC_CONN_TIMEOUT: Duration = Duration::from_secs(2);

fn format_hc_response(entry: &HealthCheckEntry) -> Vec<u8> {
    let status = if entry.local_endpoints > 0 {
        "200 OK"
    } else {
        "503 Service Unavailable"
    };
    let body = format!(
        "{{\"service\":{{\"namespace\":\"{}\",\"name\":\"{}\"}},\"localEndpoints\":{}}}\n",
        entry.namespace, entry.name, entry.local_endpoints
    );
    format!(
        "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
        body.len()
    )
    .into_bytes()
}

fn run_hc_event_loop(wake_r: i32, rx: mpsc::Receiver<HcCmd>) {
    let mut listeners: HashMap<u16, (TcpListener, HealthCheckEntry)> = HashMap::new();
    let mut clients: Vec<HcClient> = Vec::new();
    let mut pollfds: Vec<PollFd> = Vec::new();
    let mut listener_ports: Vec<u16> = Vec::new();
    let mut stop = false;

    while !stop {
        pollfds.clear();
        listener_ports.clear();
        pollfds.push(PollFd {
            fd: wake_r,
            events: POLLIN,
            revents: 0,
        });
        for (&port, (l, _)) in &listeners {
            pollfds.push(PollFd {
                fd: l.as_raw_fd(),
                events: POLLIN,
                revents: 0,
            });
            listener_ports.push(port);
        }
        let client_start = pollfds.len();
        for c in &clients {
            pollfds.push(PollFd {
                fd: c.stream.as_raw_fd(),
                events: if c.req_done { POLLOUT } else { POLLIN },
                revents: 0,
            });
        }

        let timeout_ms = if clients.is_empty() { -1 } else { 200 };
        let rc = unsafe { poll(pollfds.as_mut_ptr(), pollfds.len() as Nfds, timeout_ms) };
        if rc < 0 {
            continue;
        }

        // 1. Handle control commands woken via wake pipe.
        if (pollfds[0].revents & POLLIN) != 0 {
            let mut drain = [0u8; 64];
            loop {
                let mut p = PollFd {
                    fd: wake_r,
                    events: POLLIN,
                    revents: 0,
                };
                if unsafe { poll(&mut p, 1, 0) } <= 0 {
                    break;
                }
                let n = unsafe { read(wake_r, drain.as_mut_ptr().cast(), drain.len()) };
                if n <= 0 {
                    break;
                }
            }
            while let Ok(cmd) = rx.try_recv() {
                match cmd {
                    HcCmd::Stop => {
                        stop = true;
                        break;
                    }
                    HcCmd::Sync(desired, ack) => {
                        let mut want: HashMap<u16, HealthCheckEntry> =
                            HashMap::with_capacity(desired.len());
                        for entry in desired {
                            want.insert(entry.port, entry);
                        }
                        listeners.retain(|port, (_, cur)| {
                            want.get(port).is_some_and(|e| {
                                e.namespace == cur.namespace && e.name == cur.name
                            })
                        });
                        for (port, entry) in want {
                            if let Some((_, cur)) = listeners.get_mut(&port) {
                                cur.local_endpoints = entry.local_endpoints;
                                continue;
                            }
                            let listener = TcpListener::bind(("::", port))
                                .or_else(|_| TcpListener::bind(("0.0.0.0", port)));
                            let listener = match listener {
                                Ok(l) => l,
                                Err(e) => {
                                    crate::obs::log_json(
                                        "warn",
                                        "healthcheck_bind_failed",
                                        &[
                                            ("port", port.to_string()),
                                            (
                                                "service",
                                                format!("{}/{}", entry.namespace, entry.name),
                                            ),
                                            ("error", e.to_string()),
                                        ],
                                    );
                                    continue;
                                }
                            };
                            if listener.set_nonblocking(true).is_ok() {
                                listeners.insert(port, (listener, entry));
                            }
                        }
                        let _ = ack.try_send(());
                    }
                }
            }
            if stop {
                break;
            }
        }

        // 2. Drive active non-blocking client connections in reverse so `swap_remove`
        //    preserves `pollfds[client_start + ci]` alignment for every remaining client.
        let now = Instant::now();
        for ci in (0..clients.len()).rev() {
            let rev = pollfds.get(client_start + ci).map_or(0, |p| p.revents);
            let mut remove = false;
            if (rev & (POLLERR | POLLNVAL)) != 0 || now >= clients[ci].deadline {
                remove = true;
            } else if !clients[ci].req_done && (rev & (POLLIN | POLLHUP)) != 0 {
                let mut scratch = [0u8; 1024];
                loop {
                    match clients[ci].stream.read(&mut scratch) {
                        Ok(0) => {
                            clients[ci].req_done = true;
                            break;
                        }
                        Ok(n) => {
                            let c = &mut clients[ci];
                            for &b in &scratch[..n] {
                                c.tail = [c.tail[1], c.tail[2], c.tail[3], b];
                                if c.tail == *b"\r\n\r\n" {
                                    c.req_done = true;
                                }
                            }
                            c.req_bytes = c.req_bytes.saturating_add(n);
                            if c.req_bytes >= HC_MAX_REQ_BYTES {
                                c.req_done = true;
                                break;
                            }
                        }
                        Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
                        Err(_) => {
                            remove = true;
                            break;
                        }
                    }
                }
            }
            if !remove && clients[ci].req_done {
                // Attempt immediate non-blocking write without waiting an extra poll cycle.
                let c = &mut clients[ci];
                match c.stream.write(&c.resp[c.written..]) {
                    Ok(0) => remove = true,
                    Ok(n) => {
                        c.written += n;
                        if c.written >= c.resp.len() {
                            remove = true;
                        }
                    }
                    Err(e) if e.kind() == io::ErrorKind::WouldBlock => {}
                    Err(_) => remove = true,
                }
            }
            if remove {
                clients.swap_remove(ci);
            }
        }

        // 3. Accept newly arrived connections across all ready listeners.
        for (li, &port) in listener_ports.iter().enumerate() {
            if (pollfds[1 + li].revents & POLLIN) == 0 {
                continue;
            }
            let Some((listener, entry)) = listeners.get(&port) else {
                continue;
            };
            loop {
                match listener.accept() {
                    Ok((stream, _)) => {
                        if clients.len() >= HC_MAX_CONNS {
                            drop(stream);
                            continue;
                        }
                        if stream.set_nonblocking(true).is_ok() {
                            clients.push(HcClient {
                                stream,
                                req_done: false,
                                req_bytes: 0,
                                tail: [0; 4],
                                resp: format_hc_response(entry),
                                written: 0,
                                deadline: Instant::now() + HC_CONN_TIMEOUT,
                            });
                        }
                    }
                    Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
                    Err(_) => break,
                }
            }
        }
    }

    drop(clients);
    drop(listeners);
    unsafe {
        close(wake_r);
    }
}

/// Single-thread non-blocking `poll(2)` KEP-3836 HTTP `healthCheckNodePort` server manager
/// (dual-stack `[::]` with IPv4 fallback). Scales to thousands of `Local` LB Services in 1 OS thread.
pub struct HealthCheckManager {
    cmd_tx: Option<Sender<HcCmd>>,
    wake_w: i32,
    worker: Option<JoinHandle<()>>,
}

impl HealthCheckManager {
    pub fn new() -> Self {
        let mut fds = [-1i32; 2];
        if unsafe { pipe(fds.as_mut_ptr()) } != 0 {
            return Self {
                cmd_tx: None,
                wake_w: -1,
                worker: None,
            };
        }
        let (wake_r, wake_w) = (fds[0], fds[1]);
        let (tx, rx) = mpsc::channel();
        match thread::Builder::new()
            .name("xproxy-hc-poll".into())
            .spawn(move || run_hc_event_loop(wake_r, rx))
        {
            Ok(handle) => Self {
                cmd_tx: Some(tx),
                wake_w,
                worker: Some(handle),
            },
            Err(_) => {
                unsafe {
                    close(wake_r);
                    close(wake_w);
                }
                Self {
                    cmd_tx: None,
                    wake_w: -1,
                    worker: None,
                }
            }
        }
    }

    fn wake(&self) {
        if self.wake_w >= 0 {
            let b = [1u8; 1];
            unsafe {
                write(self.wake_w, b.as_ptr().cast(), 1);
            }
        }
    }

    pub fn sync(&mut self, desired: &[HealthCheckEntry]) {
        let Some(tx) = &self.cmd_tx else {
            return;
        };
        let (ack_tx, ack_rx) = mpsc::sync_channel(1);
        if tx.send(HcCmd::Sync(desired.to_vec(), ack_tx)).is_ok() {
            self.wake();
            let _ = ack_rx.recv_timeout(Duration::from_secs(5));
        }
    }
}

impl Drop for HealthCheckManager {
    fn drop(&mut self) {
        if let Some(tx) = self.cmd_tx.take() {
            let _ = tx.send(HcCmd::Stop);
            self.wake();
        }
        if let Some(h) = self.worker.take() {
            let _ = h.join();
        }
        if self.wake_w >= 0 {
            unsafe {
                close(self.wake_w);
            }
            self.wake_w = -1;
        }
    }
}

/// KEP-1669 endpoint classification matching upstream `pkg/proxy/endpoints.go`:
/// returns `(ready_active, serving_terminating)`.
fn classify_endpoint_conditions(cond: Option<&K8sEndpointConditions>) -> (bool, bool) {
    let ready = cond.and_then(|c| c.ready).unwrap_or(true);
    let terminating = cond.and_then(|c| c.terminating).unwrap_or(false);
    let serving = cond.and_then(|c| c.serving).unwrap_or(ready);
    (ready, serving && terminating)
}

/// Parses an IPv6 CIDR (e.g. `2001:db8::/32`) into inclusive `(start, end)` octets.
fn parse_ipv6_cidr(s: &str) -> Option<([u8; 16], [u8; 16])> {
    let (ip_s, pfx_s) = s.trim().split_once('/')?;
    let ip: std::net::Ipv6Addr = ip_s.parse().ok()?;
    let prefix: u32 = pfx_s.parse().ok()?;
    if prefix > 128 {
        return None;
    }
    let raw = u128::from(ip);
    let mask: u128 = if prefix == 0 {
        0
    } else {
        u128::MAX << (128 - prefix)
    };
    let start = raw & mask;
    let end = start | !mask;
    Some((start.to_be_bytes(), end.to_be_bytes()))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TopologyMode {
    None,
    PreferSameZone,
    PreferSameNode,
}

/// Upstream `pkg/proxy/topology.go` (`topologyModeFromHints`) for KEP-2433 / KEP-4444 / KEP-3015:
/// considers only ready endpoints; prefers node hints, then zone hints, else falls back to cluster.
fn topology_mode_from_hints<'a, I>(endpoints: I, node_name: &str, node_zone: &str) -> TopologyMode
where
    I: IntoIterator<Item = (bool, Option<&'a K8sEndpointHints>)>,
{
    let mut has_ready = false;
    let mut all_have_node_hints = true;
    let mut has_for_node = false;
    let mut all_have_zone_hints = true;
    let mut has_for_zone = false;

    for (ep_ready, hints) in endpoints {
        if !ep_ready {
            continue;
        }
        has_ready = true;
        let node_hints = hints.map(|h| h.for_nodes.as_slice()).unwrap_or(&[]);
        if node_hints.is_empty() {
            all_have_node_hints = false;
        } else if !node_name.is_empty() && node_hints.iter().any(|h| h.name == node_name) {
            has_for_node = true;
        }
        let zone_hints = hints.map(|h| h.for_zones.as_slice()).unwrap_or(&[]);
        if zone_hints.is_empty() {
            all_have_zone_hints = false;
        } else if !node_zone.is_empty() && zone_hints.iter().any(|h| h.name == node_zone) {
            has_for_zone = true;
        }
    }

    if !has_ready {
        return TopologyMode::None;
    }
    if all_have_node_hints && has_for_node {
        return TopologyMode::PreferSameNode;
    }
    if all_have_zone_hints && has_for_zone {
        return TopologyMode::PreferSameZone;
    }
    TopologyMode::None
}

fn available_for_topology(
    hints: Option<&K8sEndpointHints>,
    mode: TopologyMode,
    node_name: &str,
    node_zone: &str,
) -> bool {
    match mode {
        TopologyMode::None => true,
        TopologyMode::PreferSameNode => hints
            .map(|h| h.for_nodes.iter().any(|n| n.name == node_name))
            .unwrap_or(false),
        TopologyMode::PreferSameZone => hints
            .map(|h| h.for_zones.iter().any(|z| z.name == node_zone))
            .unwrap_or(false),
    }
}

/// KEP-1669 + KEP-2433/4444/3015 endpoint selection matching upstream `CategorizeEndpoints`.
fn select_endpoints_with_topology<T: Copy + Ord>(
    candidates: &[(T, bool, bool, bool, Option<&K8sEndpointHints>)],
    policy: TrafficPolicy,
    node_name: &str,
    node_zone: &str,
) -> Vec<T> {
    let topo_mode = match policy {
        TrafficPolicy::Cluster => topology_mode_from_hints(
            candidates.iter().map(|c| (c.1, c.4)),
            node_name,
            node_zone,
        ),
        TrafficPolicy::Local => TopologyMode::None,
    };
    let mut ready = Vec::new();
    let mut terminating = Vec::new();
    for &(target, ep_ready, ep_serving_term, is_local, hints) in candidates {
        if policy == TrafficPolicy::Local && !is_local {
            continue;
        }
        if ep_ready {
            if available_for_topology(hints, topo_mode, node_name, node_zone) {
                ready.push(target);
            }
        } else if ep_serving_term {
            terminating.push(target);
        }
    }
    let mut chosen = if ready.is_empty() { terminating } else { ready };
    chosen.sort_unstable();
    chosen.dedup();
    chosen
}

fn parse_proto_opt(s: &str) -> Option<Proto> {
    match s {
        "TCP" | "tcp" => Some(Proto::Tcp),
        "UDP" | "udp" => Some(Proto::Udp),
        "SCTP" | "sctp" => Some(Proto::Sctp),
        _ => None,
    }
}

fn parse_ipv4_cidr(s: &str) -> Option<Cidr> {
    let (ip_str, prefix_str) = s.split_once('/')?;
    let ip: Ipv4Addr = ip_str.parse().ok()?;
    let prefix: u32 = prefix_str.parse().ok()?;
    if prefix > 32 {
        return None;
    }
    let mask = if prefix == 0 {
        0
    } else {
        u32::MAX.checked_shl(32 - prefix).unwrap_or(0)
    };
    let size = if prefix == 0 {
        u32::MAX
    } else {
        1u32.checked_shl(32 - prefix).unwrap_or(u32::MAX)
    };
    Some(Cidr {
        base: u32::from(ip) & mask,
        size,
    })
}

// --- HTTP/1.1 + rustls streaming transport ---

enum ApiStream {
    Plain(TcpStream),
    Tls(Box<StreamOwned<ClientConnection, TcpStream>>),
}

impl Read for ApiStream {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        match self {
            ApiStream::Plain(s) => s.read(buf),
            ApiStream::Tls(s) => s.read(buf),
        }
    }
}

impl Write for ApiStream {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        match self {
            ApiStream::Plain(s) => s.write(buf),
            ApiStream::Tls(s) => s.write(buf),
        }
    }
    fn flush(&mut self) -> io::Result<()> {
        match self {
            ApiStream::Plain(s) => s.flush(),
            ApiStream::Tls(s) => s.flush(),
        }
    }
}

struct ParsedUrl {
    https: bool,
    host: String,
    port: u16,
}

fn parse_api_url(url: &str) -> io::Result<ParsedUrl> {
    let (https, rest) = if let Some(r) = url.strip_prefix("https://") {
        (true, r)
    } else if let Some(r) = url.strip_prefix("http://") {
        (false, r)
    } else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("api-server must start with http:// or https://: {url}"),
        ));
    };
    let host_port = rest.trim_end_matches('/');
    let (host, port) = match host_port.rsplit_once(':') {
        Some((h, p)) => (
            h.trim_matches(|c| c == '[' || c == ']').to_string(),
            p.parse::<u16>().map_err(|e| {
                io::Error::new(io::ErrorKind::InvalidInput, format!("bad port: {e}"))
            })?,
        ),
        None => (
            host_port.trim_matches(|c| c == '[' || c == ']').to_string(),
            if https { 443 } else { 80 },
        ),
    };
    Ok(ParsedUrl { https, host, port })
}

fn build_tls_config(cfg: &K8sClientConfig) -> io::Result<Arc<ClientConfig>> {
    let pem_bytes = if let Some(pem) = &cfg.ca_cert_pem {
        pem.clone()
    } else {
        let path = cfg
            .ca_cert_path
            .as_deref()
            .unwrap_or("/var/run/secrets/kubernetes.io/serviceaccount/ca.crt");
        fs::read(path)?
    };
    let mut rd = io::Cursor::new(&pem_bytes);
    let mut roots = RootCertStore::empty();
    let mut loaded = 0usize;
    for cert in rustls_pemfile::certs(&mut rd) {
        let cert = cert?;
        roots
            .add(cert)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("ca cert: {e}")))?;
        loaded += 1;
    }
    if loaded == 0 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "no PEM certificates found in Kubernetes CA config",
        ));
    }
    let builder = ClientConfig::builder().with_root_certificates(roots);
    let client_cert_bytes = match (&cfg.client_cert_pem, &cfg.client_cert_path) {
        (Some(pem), _) => Some(pem.clone()),
        (None, Some(path)) => Some(fs::read(path)?),
        (None, None) => None,
    };
    let client_key_bytes = match (&cfg.client_key_pem, &cfg.client_key_path) {
        (Some(pem), _) => Some(pem.clone()),
        (None, Some(path)) => Some(fs::read(path)?),
        (None, None) => None,
    };
    let tls = if let (Some(cert_pem), Some(key_pem)) = (client_cert_bytes, client_key_bytes) {
        let mut crd = io::Cursor::new(&cert_pem);
        let certs: Vec<_> = rustls_pemfile::certs(&mut crd).collect::<Result<_, _>>()?;
        let mut krd = io::Cursor::new(&key_pem);
        let key = rustls_pemfile::private_key(&mut krd)?.ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "no private key found in Kubernetes client-key config",
            )
        })?;
        builder
            .with_client_auth_cert(certs, key)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("client mTLS: {e}")))?
    } else {
        builder.with_no_client_auth()
    };
    Ok(Arc::new(tls))
}

fn decode_base64(input: &str) -> io::Result<Vec<u8>> {
    let mut out = Vec::with_capacity(input.len() * 3 / 4);
    let mut buf = 0u32;
    let mut bits = 0u32;
    for b in input.bytes() {
        if b.is_ascii_whitespace() || b == b'=' {
            continue;
        }
        let val = match b {
            b'A'..=b'Z' => (b - b'A') as u32,
            b'a'..=b'z' => (b - b'a' + 26) as u32,
            b'0'..=b'9' => (b - b'0' + 52) as u32,
            b'+' => 62,
            b'/' => 63,
            _ => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid base64 byte in kubeconfig",
                ));
            }
        };
        buf = (buf << 6) | val;
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push(((buf >> bits) & 0xff) as u8);
        }
    }
    Ok(out)
}

/// Parses a standard Kubernetes YAML kubeconfig resolving `current-context` (falling back to the
/// first cluster/user when absent), supporting `server`, `certificate-authority(-data)`,
/// `client-certificate(-data)`, `client-key(-data)`, and `token`/`tokenFile`.
pub fn parse_kubeconfig(content: &str) -> io::Result<K8sClientConfig> {
    #[derive(Default)]
    struct KcCluster {
        name: String,
        server: Option<String>,
        ca_path: Option<String>,
        ca_pem: Option<Vec<u8>>,
    }
    #[derive(Default)]
    struct KcContext {
        name: String,
        cluster: Option<String>,
        user: Option<String>,
    }
    #[derive(Default)]
    struct KcUser {
        name: String,
        token_file: Option<String>,
        token: Option<String>,
        cert_path: Option<String>,
        cert_pem: Option<Vec<u8>>,
        key_path: Option<String>,
        key_pem: Option<Vec<u8>>,
        exec_cmd: Option<String>,
        exec_args: Vec<String>,
        exec_env: Vec<(String, String)>,
        exec_env_pending_name: Option<String>,
        exec_indent: Option<usize>,
        in_exec_args: bool,
        in_exec_env: bool,
    }
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Sec {
        Top,
        Clusters,
        Contexts,
        Users,
    }

    let mut sec = Sec::Top;
    let mut sec_item_indent: Option<usize> = None;
    let mut current_ctx: Option<String> = None;
    let mut clusters: Vec<KcCluster> = Vec::new();
    let mut contexts: Vec<KcContext> = Vec::new();
    let mut users: Vec<KcUser> = Vec::new();

    for raw in content.lines() {
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let indent = raw.len() - raw.trim_start().len();
        if indent == 0 && !trimmed.starts_with('-') {
            sec_item_indent = None;
            match trimmed {
                "clusters:" => {
                    sec = Sec::Clusters;
                    continue;
                }
                "contexts:" => {
                    sec = Sec::Contexts;
                    continue;
                }
                "users:" => {
                    sec = Sec::Users;
                    continue;
                }
                _ => sec = Sec::Top,
            }
        }
        let is_item = trimmed.starts_with("- ") || trimmed == "-";
        if is_item && sec != Sec::Top {
            let top_indent = *sec_item_indent.get_or_insert(indent);
            if indent == top_indent {
                match sec {
                    Sec::Clusters => clusters.push(KcCluster::default()),
                    Sec::Contexts => contexts.push(KcContext::default()),
                    Sec::Users => users.push(KcUser::default()),
                    Sec::Top => {}
                }
            } else if sec == Sec::Users {
                if let Some(u) = users.last_mut() {
                    if u.in_exec_args {
                        let arg = trimmed
                            .strip_prefix("- ")
                            .unwrap_or("")
                            .trim()
                            .trim_matches('"')
                            .trim_matches('\'');
                        if !arg.is_empty() {
                            u.exec_args.push(arg.to_string());
                        }
                    } else if u.in_exec_env {
                        let item = trimmed.strip_prefix("- ").unwrap_or("").trim();
                        if let Some((k, v)) = item.split_once(':') {
                            if k.trim() == "name" {
                                u.exec_env_pending_name = Some(
                                    v.trim().trim_matches('"').trim_matches('\'').to_string(),
                                );
                            }
                        }
                    }
                }
                continue;
            } else {
                continue;
            }
        }
        if let Some(top_indent) = sec_item_indent {
            if sec == Sec::Users {
                if let Some(u) = users.last_mut() {
                    if let Some(ei) = u.exec_indent {
                        if indent <= ei {
                            u.exec_indent = None;
                            u.in_exec_args = false;
                            u.in_exec_env = false;
                            u.exec_env_pending_name = None;
                        }
                    }
                    if trimmed == "exec:" {
                        u.exec_indent = Some(indent);
                        u.in_exec_args = false;
                        u.in_exec_env = false;
                        continue;
                    }
                    if u.exec_indent.is_some() {
                        if trimmed == "args:" {
                            u.in_exec_args = true;
                            u.in_exec_env = false;
                            continue;
                        }
                        if trimmed == "env:" {
                            u.in_exec_args = false;
                            u.in_exec_env = true;
                            continue;
                        }
                        if let Some((k, v)) = trimmed.split_once(':') {
                            let key = k.trim();
                            let val = v.trim().trim_matches('"').trim_matches('\'');
                            if key == "command" && !val.is_empty() {
                                u.exec_cmd = Some(val.to_string());
                                u.in_exec_args = false;
                                u.in_exec_env = false;
                                continue;
                            }
                            if u.in_exec_env && key == "value" {
                                if let Some(en) = u.exec_env_pending_name.take() {
                                    u.exec_env.push((en, val.to_string()));
                                }
                                continue;
                            }
                            if !u.in_exec_env {
                                u.in_exec_args = false;
                            }
                        }
                        continue;
                    }
                }
            }
            if sec != Sec::Top && indent > top_indent + 4 {
                continue;
            }
        }
        let body = trimmed.strip_prefix("- ").unwrap_or(trimmed).trim();
        let Some((k, v)) = body.split_once(':') else {
            continue;
        };
        let key = k.trim();
        let val = v.trim().trim_matches('"').trim_matches('\'');
        if val.is_empty() {
            continue;
        }
        match sec {
            Sec::Top => {
                if key == "current-context" {
                    current_ctx = Some(val.to_string());
                }
            }
            Sec::Clusters => {
                if let Some(c) = clusters.last_mut() {
                    match key {
                        "name" => c.name = val.to_string(),
                        "server" => c.server = Some(val.to_string()),
                        "certificate-authority" => c.ca_path = Some(val.to_string()),
                        "certificate-authority-data" => c.ca_pem = Some(decode_base64(val)?),
                        _ => {}
                    }
                }
            }
            Sec::Contexts => {
                if let Some(cx) = contexts.last_mut() {
                    match key {
                        "name" => cx.name = val.to_string(),
                        "cluster" => cx.cluster = Some(val.to_string()),
                        "user" => cx.user = Some(val.to_string()),
                        _ => {}
                    }
                }
            }
            Sec::Users => {
                if let Some(u) = users.last_mut() {
                    match key {
                        "name" => u.name = val.to_string(),
                        "tokenFile" => u.token_file = Some(val.to_string()),
                        "token" => u.token = Some(val.to_string()),
                        "client-certificate" => u.cert_path = Some(val.to_string()),
                        "client-certificate-data" => u.cert_pem = Some(decode_base64(val)?),
                        "client-key" => u.key_path = Some(val.to_string()),
                        "client-key-data" => u.key_pem = Some(decode_base64(val)?),
                        _ => {}
                    }
                }
            }
        }
    }

    let selected_ctx = current_ctx
        .as_deref()
        .and_then(|name| contexts.iter().find(|c| c.name == name))
        .or_else(|| contexts.first());

    let cluster = selected_ctx
        .and_then(|cx| cx.cluster.as_deref())
        .and_then(|cn| clusters.iter().find(|c| c.name == cn))
        .or_else(|| clusters.first());
    let user = selected_ctx
        .and_then(|cx| cx.user.as_deref())
        .and_then(|un| users.iter().find(|u| u.name == un))
        .or_else(|| users.first());

    let api_server = cluster
        .and_then(|c| c.server.clone())
        .ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "kubeconfig missing 'server:' entry",
            )
        })?;
    let exec_auth = user.and_then(|u| {
        u.exec_cmd
            .clone()
            .map(|cmd| (cmd, u.exec_args.clone(), u.exec_env.clone()))
    });
    let (exec_tok, exec_cert, exec_key) = if let Some((ref cmd, ref args, ref env)) = exec_auth {
        exec_kubeconfig_credential(cmd, args, env).unwrap_or((None, None, None))
    } else {
        (None, None, None)
    };
    Ok(K8sClientConfig {
        api_server,
        ca_cert_path: cluster.and_then(|c| c.ca_path.clone()),
        ca_cert_pem: cluster.and_then(|c| c.ca_pem.clone()),
        client_cert_path: user.and_then(|u| u.cert_path.clone()),
        client_cert_pem: user.and_then(|u| u.cert_pem.clone()).or(exec_cert),
        client_key_path: user.and_then(|u| u.key_path.clone()),
        client_key_pem: user.and_then(|u| u.key_pem.clone()).or(exec_key),
        token_file: user.and_then(|u| u.token_file.clone()),
        bearer_token: user.and_then(|u| u.token.clone()).or(exec_tok),
        exec_auth,
        use_protobuf: false,
    })
}

pub fn load_kubeconfig(path: &str) -> io::Result<K8sClientConfig> {
    let content = fs::read_to_string(path)?;
    parse_kubeconfig(&content)
}

fn connect_api(
    parsed: &ParsedUrl,
    tls_cfg: Option<&Arc<ClientConfig>>,
    read_timeout: Option<Duration>,
) -> io::Result<ApiStream> {
    let tcp = TcpStream::connect((parsed.host.as_str(), parsed.port))?;
    tcp.set_nodelay(true)?;
    tcp.set_read_timeout(read_timeout)?;
    if parsed.https {
        let cfg = tls_cfg.ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidInput, "TLS config required for https://")
        })?;
        let server_name = if let Ok(ip) = parsed.host.parse::<IpAddr>() {
            ServerName::IpAddress(ip.into())
        } else {
            ServerName::try_from(parsed.host.clone()).map_err(|e| {
                io::Error::new(io::ErrorKind::InvalidInput, format!("server name: {e}"))
            })?
        };
        let conn = ClientConnection::new(Arc::clone(cfg), server_name)
            .map_err(|e| io::Error::new(io::ErrorKind::Other, format!("tls conn: {e}")))?;
        Ok(ApiStream::Tls(Box::new(StreamOwned::new(conn, tcp))))
    } else {
        Ok(ApiStream::Plain(tcp))
    }
}

fn read_bearer_token(cfg: &K8sClientConfig) -> Option<String> {
    if let Some((ref cmd, ref args, ref env)) = cfg.exec_auth {
        if let Ok((Some(tok), _, _)) = exec_kubeconfig_credential(cmd, args, env) {
            return Some(tok);
        }
    }
    if let Some(tok) = &cfg.bearer_token {
        if !tok.is_empty() {
            return Some(tok.clone());
        }
    }
    if let Some(path) = &cfg.token_file {
        if let Ok(s) = fs::read_to_string(path) {
            let t = s.trim();
            if !t.is_empty() {
                return Some(t.to_string());
            }
        }
    }
    None
}

struct HttpHead {
    status: u16,
    chunked: bool,
    content_length: Option<usize>,
    is_protobuf: bool,
}

fn send_http_get(
    stream: &mut ApiStream,
    host_header: &str,
    path: &str,
    token: Option<&str>,
    use_protobuf: bool,
) -> io::Result<()> {
    let accept = if use_protobuf {
        "application/vnd.kubernetes.protobuf, application/json"
    } else {
        "application/json"
    };
    let mut req = format!(
        "GET {path} HTTP/1.1\r\nHost: {host_header}\r\nAccept: {accept}\r\nConnection: close\r\n"
    );
    if let Some(tok) = token {
        req.push_str(&format!("Authorization: Bearer {tok}\r\n"));
    }
    req.push_str("\r\n");
    stream.write_all(req.as_bytes())?;
    stream.flush()
}
fn read_http_head<R: BufRead>(reader: &mut R) -> io::Result<HttpHead> {
    let mut status_line = String::new();
    let n = reader.read_line(&mut status_line)?;
    if n == 0 {
        return Err(io::Error::new(
            io::ErrorKind::UnexpectedEof,
            "EOF reading HTTP status line",
        ));
    }
    let status: u16 = status_line
        .split_whitespace()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("malformed HTTP status line: {status_line:?}"),
            )
        })?;

    let mut chunked = false;
    let mut content_length = None;
    let mut is_protobuf = false;
    loop {
        let mut line = String::new();
        reader.read_line(&mut line)?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':') {
            if k.eq_ignore_ascii_case("transfer-encoding")
                && v.to_ascii_lowercase().contains("chunked")
            {
                chunked = true;
            } else if k.eq_ignore_ascii_case("content-length") {
                content_length = v.trim().parse().ok();
            } else if k.eq_ignore_ascii_case("content-type")
                && v.to_ascii_lowercase().contains("application/vnd.kubernetes.protobuf")
            {
                is_protobuf = true;
            }
        }
    }
    Ok(HttpHead {
        status,
        chunked,
        content_length,
        is_protobuf,
    })
}

/// Decodes HTTP/1.1 `Transfer-Encoding: chunked` on the fly for streaming Watch & List reads.
pub struct ChunkedReader<R: BufRead> {
    inner: R,
    remaining: usize,
    done: bool,
}

impl<R: BufRead> ChunkedReader<R> {
    pub fn new(inner: R) -> Self {
        Self {
            inner,
            remaining: 0,
            done: false,
        }
    }
}

impl<R: BufRead> Read for ChunkedReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if self.done || buf.is_empty() {
            return Ok(0);
        }
        while self.remaining == 0 {
            let mut size_line = String::new();
            let n = self.inner.read_line(&mut size_line)?;
            if n == 0 {
                self.done = true;
                return Ok(0);
            }
            let hex = size_line
                .trim()
                .split(';')
                .next()
                .unwrap_or("")
                .trim();
            if hex.is_empty() {
                continue;
            }
            let chunk_len = usize::from_str_radix(hex, 16).map_err(|e| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("invalid chunk size '{hex}': {e}"),
                )
            })?;
            if chunk_len == 0 {
                // Consume trailing CRLF / trailers
                let mut trailer = String::new();
                let _ = self.inner.read_line(&mut trailer);
                self.done = true;
                return Ok(0);
            }
            self.remaining = chunk_len;
        }
        let to_read = buf.len().min(self.remaining);
        let n = self.inner.read(&mut buf[..to_read])?;
        if n == 0 {
            self.done = true;
            return Ok(0);
        }
        self.remaining -= n;
        if self.remaining == 0 {
            let mut crlf = [0u8; 2];
            let _ = self.inner.read_exact(&mut crlf);
        }
        Ok(n)
    }
}

fn http_get_body(
    parsed: &ParsedUrl,
    tls_cfg: Option<&Arc<ClientConfig>>,
    cfg: &K8sClientConfig,
    path: &str,
) -> io::Result<Vec<u8>> {
    let mut stream = connect_api(parsed, tls_cfg, Some(Duration::from_secs(30)))?;
    let host_hdr = format!("{}:{}", parsed.host, parsed.port);
    let tok = read_bearer_token(cfg);
    send_http_get(&mut stream, &host_hdr, path, tok.as_deref(), cfg.use_protobuf)?;
    let mut reader = BufReader::new(stream);
    let head = read_http_head(&mut reader)?;
    let mut body = Vec::new();
    if head.chunked {
        let mut cr = ChunkedReader::new(reader);
        cr.read_to_end(&mut body)?;
    } else if let Some(len) = head.content_length {
        body.resize(len, 0);
        reader.read_exact(&mut body)?;
    } else {
        reader.read_to_end(&mut body)?;
    }
    if head.status != 200 {
        return Err(io::Error::new(
            io::ErrorKind::Other,
            format!(
                "GET {path} returned HTTP {}: {}",
                head.status,
                String::from_utf8_lossy(&body)
            ),
        ));
    }
    Ok(body)
}

#[derive(Deserialize)]
struct K8sNode {
    metadata: ObjectMeta,
    #[serde(default)]
    spec: K8sNodeSpec,
    #[serde(default)]
    status: K8sNodeStatus,
}

#[derive(Default, Deserialize)]
struct K8sNodeSpec {
    #[serde(default, rename = "podCIDR")]
    pod_cidr: Option<String>,
    #[serde(default = "Vec::new", rename = "podCIDRs", deserialize_with = "de_null_vec")]
    pod_cidrs: Vec<String>,
}

#[derive(Default, Deserialize)]
struct K8sNodeStatus {
    #[serde(default = "Vec::new", deserialize_with = "de_null_vec")]
    addresses: Vec<K8sNodeAddress>,
}

#[derive(Deserialize)]
struct K8sNodeAddress {
    #[serde(rename = "type")]
    addr_type: String,
    address: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NodeInfo {
    pub zone: String,
    pub excluded_from_lb: bool,
    pub pod_cidrs_v4: Vec<Cidr>,
    pub pod_cidrs_v6: Vec<([u8; 16], [u8; 16])>,
    pub node_ips_v4: Vec<u32>,
    pub node_ips_v6: Vec<[u8; 16]>,
}

pub fn parse_ipv4_cidr_opt(s: &str) -> Option<Cidr> {
    let (ip_s, pfx_s) = s.trim().split_once('/')?;
    let ip: Ipv4Addr = ip_s.parse().ok()?;
    let pfx: u32 = pfx_s.parse().ok()?;
    if pfx > 32 {
        return None;
    }
    let mask = if pfx == 0 { 0 } else { !0u32 << (32 - pfx) };
    let base = u32::from(ip) & mask;
    let size = if pfx == 0 {
        u32::MAX
    } else {
        1u32.checked_shl(32 - pfx).unwrap_or(u32::MAX)
    };
    Some(Cidr { base, size })
}

pub fn parse_ipv6_cidr_range(s: &str) -> Option<([u8; 16], [u8; 16])> {
    parse_ipv6_cidr(s)
}

/// Best-effort lookup of local Node labels (`topology.kubernetes.io/zone`,
/// KEP-3836 `node.kubernetes.io/exclude-from-external-load-balancers`), `spec.podCIDRs`,
/// and `status.addresses` (`InternalIP`/`ExternalIP`).
pub fn fetch_node_info(cfg: &K8sClientConfig, node_name: &str) -> Option<NodeInfo> {
    if node_name.is_empty() {
        return None;
    }
    let parsed = parse_api_url(&cfg.api_server).ok()?;
    let tls_cfg = if parsed.https {
        build_tls_config(cfg).ok()
    } else {
        None
    };
    let path = format!("/api/v1/nodes/{node_name}");
    let mut json_cfg = cfg.clone();
    json_cfg.use_protobuf = false;
    let body = http_get_body(&parsed, tls_cfg.as_ref(), &json_cfg, &path).ok()?;
    let node: K8sNode = serde_json::from_slice(&body).ok()?;
    let zone = node
        .metadata
        .labels
        .get("topology.kubernetes.io/zone")
        .filter(|z| !z.is_empty())
        .cloned()
        .unwrap_or_default();
    let excluded_from_lb = node
        .metadata
        .labels
        .contains_key("node.kubernetes.io/exclude-from-external-load-balancers");
    let mut pod_cidrs_v4 = Vec::new();
    let mut pod_cidrs_v6 = Vec::new();
    let raw_cidrs: Vec<&str> = if !node.spec.pod_cidrs.is_empty() {
        node.spec.pod_cidrs.iter().map(|s| s.as_str()).collect()
    } else {
        node.spec.pod_cidr.as_deref().into_iter().collect()
    };
    for c in raw_cidrs {
        if let Some(v4) = parse_ipv4_cidr_opt(c) {
            pod_cidrs_v4.push(v4);
        } else if let Some(v6) = parse_ipv6_cidr(c) {
            pod_cidrs_v6.push(v6);
        }
    }
    let mut node_ips_v4 = Vec::new();
    let mut node_ips_v6 = Vec::new();
    for addr in &node.status.addresses {
        if addr.addr_type != "InternalIP" && addr.addr_type != "ExternalIP" {
            continue;
        }
        if let Ok(ip4) = addr.address.parse::<Ipv4Addr>() {
            let v = u32::from(ip4);
            if !node_ips_v4.contains(&v) {
                node_ips_v4.push(v);
            }
        } else if let Ok(ip6) = addr.address.parse::<std::net::Ipv6Addr>() {
            let oct = ip6.octets();
            if !node_ips_v6.contains(&oct) {
                node_ips_v6.push(oct);
            }
        }
    }
    Some(NodeInfo {
        zone,
        excluded_from_lb,
        pod_cidrs_v4,
        pod_cidrs_v6,
        node_ips_v4,
        node_ips_v6,
    })
}

const LIST_PAGE_LIMIT: usize = 500;

fn percent_encode_query(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        match b {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_' | b'.' | b'~' => {
                out.push(b as char);
            }
            _ => {
                let hi = b >> 4;
                let lo = b & 0x0f;
                let hex = |n: u8| (if n < 10 { b'0' + n } else { b'A' + (n - 10) }) as char;
                out.push('%');
                out.push(hex(hi));
                out.push(hex(lo));
            }
        }
    }
    out
}

trait K8sResource: serde::de::DeserializeOwned + Send + 'static {
    fn decode_list_pb(data: &[u8]) -> io::Result<(Vec<Self>, String, Option<String>)>
    where
        Self: Sized;
    fn decode_obj_pb(data: &[u8]) -> io::Result<(Self, String)>
    where
        Self: Sized;
}

impl K8sResource for K8sService {
    fn decode_list_pb(data: &[u8]) -> io::Result<(Vec<Self>, String, Option<String>)> {
        crate::k8s_proto::decode_service_list_pb(data)
    }
    fn decode_obj_pb(data: &[u8]) -> io::Result<(Self, String)> {
        crate::k8s_proto::decode_service_pb(data)
    }
}

impl K8sResource for K8sEndpointSlice {
    fn decode_list_pb(data: &[u8]) -> io::Result<(Vec<Self>, String, Option<String>)> {
        crate::k8s_proto::decode_endpoint_slice_list_pb(data)
    }
    fn decode_obj_pb(data: &[u8]) -> io::Result<(Self, String)> {
        crate::k8s_proto::decode_endpoint_slice_pb(data)
    }
}

impl K8sResource for serde_json::Value {
    fn decode_list_pb(_data: &[u8]) -> io::Result<(Vec<Self>, String, Option<String>)> {
        Err(io::Error::new(io::ErrorKind::Unsupported, "json only"))
    }
    fn decode_obj_pb(_data: &[u8]) -> io::Result<(Self, String)> {
        Err(io::Error::new(io::ErrorKind::Unsupported, "json only"))
    }
}

fn list_paginated_with<T, F>(resource_path: &str, mut fetch: F) -> io::Result<(Vec<T>, String)>
where
    T: K8sResource,
    F: FnMut(&str) -> io::Result<Vec<u8>>,
{
    let mut all_items: Vec<T> = Vec::new();
    let mut cont: Option<String> = None;
    let mut rv = String::new();
    loop {
        let path = match &cont {
            Some(token) => format!(
                "{resource_path}?limit={LIST_PAGE_LIMIT}&continue={}",
                percent_encode_query(token)
            ),
            None => format!("{resource_path}?limit={LIST_PAGE_LIMIT}"),
        };
        let body = fetch(&path)?;
        let (items, page_rv, page_cont) = if body.starts_with(crate::k8s_proto::K8S_PROTO_MAGIC) {
            T::decode_list_pb(&body)?
        } else {
            let page: K8sList<T> = serde_json::from_slice(&body).map_err(|e| {
                io::Error::new(io::ErrorKind::InvalidData, format!("list JSON decode: {e}"))
            })?;
            (
                page.items,
                page.metadata.resource_version.unwrap_or_default(),
                page.metadata.cont,
            )
        };
        if !page_rv.is_empty() {
            rv = page_rv;
        }
        all_items.extend(items);
        match page_cont.filter(|c| !c.is_empty()) {
            Some(next) => cont = Some(next),
            None => return Ok((all_items, rv)),
        }
    }
}

fn run_reflector<T, FReset, FEvent>(
    resource_path: &'static str,
    cfg: K8sClientConfig,
    tx: Sender<WatchMsg>,
    obs: Arc<crate::obs::ProxyObservability>,
    make_reset: FReset,
    make_event: FEvent,
) where
    T: K8sResource,
    FReset: Fn(Vec<T>) -> WatchMsg + Send + 'static,
    FEvent: Fn(String, T) -> WatchMsg + Send + 'static,
{
    let parsed = match parse_api_url(&cfg.api_server) {
        Ok(p) => p,
        Err(e) => {
            obs.record_watch_error(resource_path);
            crate::obs::log_json(
                "error",
                "k8s_watch_invalid_url",
                &[("resource", resource_path.into()), ("error", e.to_string())],
            );
            return;
        }
    };
    let tls_cfg = if parsed.https {
        match build_tls_config(&cfg) {
            Ok(c) => Some(c),
            Err(e) => {
                obs.record_watch_error(resource_path);
                crate::obs::log_json(
                    "error",
                    "k8s_watch_tls_error",
                    &[("resource", resource_path.into()), ("error", e.to_string())],
                );
                return;
            }
        }
    } else {
        None
    };

    let mut rv = String::new();
    let mut backoff_ms = 200u64;
    let mut connected_once = false;

    loop {
        if rv.is_empty() {
            match list_paginated_with::<T, _>(resource_path, |path| {
                http_get_body(&parsed, tls_cfg.as_ref(), &cfg, path)
            }) {
                Ok((items, list_rv)) => {
                    rv = list_rv;
                    if tx.send(make_reset(items)).is_err() {
                        return;
                    }
                    backoff_ms = 200;
                }
                Err(e) => {
                    obs.record_watch_error(resource_path);
                    crate::obs::log_json(
                        "warn",
                        "k8s_list_error",
                        &[("resource", resource_path.into()), ("error", e.to_string())],
                    );
                    thread::sleep(Duration::from_millis(backoff_ms));
                    backoff_ms = (backoff_ms * 2).min(5_000);
                    continue;
                }
            }
        }

        if connected_once {
            obs.record_watch_reconnect(resource_path);
        }
        connected_once = true;

        let watch_path = format!(
            "{resource_path}?watch=true&allowWatchBookmarks=true&timeoutSeconds=300&resourceVersion={rv}"
        );
        let host_hdr = format!("{}:{}", parsed.host, parsed.port);
        let tok = read_bearer_token(&cfg);

        let stream_res = connect_api(&parsed, tls_cfg.as_ref(), Some(Duration::from_secs(330)))
            .and_then(|mut s| {
                send_http_get(&mut s, &host_hdr, &watch_path, tok.as_deref(), cfg.use_protobuf)?;
                Ok(s)
            });

        let stream = match stream_res {
            Ok(s) => s,
            Err(e) => {
                obs.record_watch_error(resource_path);
                crate::obs::log_json(
                    "warn",
                    "k8s_watch_connect_error",
                    &[("resource", resource_path.into()), ("error", e.to_string())],
                );
                thread::sleep(Duration::from_millis(backoff_ms));
                backoff_ms = (backoff_ms * 2).min(5_000);
                continue;
            }
        };

        let mut reader = BufReader::new(stream);
        let head = match read_http_head(&mut reader) {
            Ok(h) => h,
            Err(e) => {
                obs.record_watch_error(resource_path);
                crate::obs::log_json(
                    "warn",
                    "k8s_watch_header_error",
                    &[("resource", resource_path.into()), ("error", e.to_string())],
                );
                thread::sleep(Duration::from_millis(backoff_ms));
                backoff_ms = (backoff_ms * 2).min(5_000);
                continue;
            }
        };

        if head.status == 410 {
            obs.record_watch_error(resource_path);
            crate::obs::log_json(
                "warn",
                "k8s_watch_gone_relist",
                &[("resource", resource_path.into())],
            );
            rv.clear();
            continue;
        }
        if head.status != 200 {
            obs.record_watch_error(resource_path);
            crate::obs::log_json(
                "warn",
                "k8s_watch_http_status",
                &[
                    ("resource", resource_path.into()),
                    ("status", head.status.to_string()),
                ],
            );
            thread::sleep(Duration::from_millis(backoff_ms));
            backoff_ms = (backoff_ms * 2).min(5_000);
            continue;
        }
        let mut line_reader: Box<dyn BufRead> = if head.chunked {
            Box::new(BufReader::new(ChunkedReader::new(reader)))
        } else {
            Box::new(reader)
        };

        if head.is_protobuf {
            loop {
                match crate::k8s_proto::read_pb_watch_frame(&mut line_reader) {
                    Ok(None) => break,
                    Ok(Some((ev_type, obj_raw))) => {
                        if ev_type == "ERROR" {
                            obs.record_watch_error(resource_path);
                            crate::obs::log_json(
                                "warn",
                                "k8s_watch_pb_error_event",
                                &[("resource", resource_path.into())],
                            );
                            rv.clear();
                            break;
                        }
                        match T::decode_obj_pb(&obj_raw) {
                            Ok((obj, new_rv)) => {
                                if !new_rv.is_empty() {
                                    rv = new_rv;
                                }
                                if ev_type == "BOOKMARK" {
                                    continue;
                                }
                                if tx.send(make_event(ev_type, obj)).is_err() {
                                    return;
                                }
                            }
                            Err(e) => {
                                obs.record_watch_error(resource_path);
                                crate::obs::log_json(
                                    "warn",
                                    "k8s_watch_pb_decode_error",
                                    &[("resource", resource_path.into()), ("error", e.to_string())],
                                );
                            }
                        }
                    }
                    Err(e) => {
                        obs.record_watch_error(resource_path);
                        crate::obs::log_json(
                            "warn",
                            "k8s_watch_pb_stream_error",
                            &[("resource", resource_path.into()), ("error", e.to_string())],
                        );
                        break;
                    }
                }
            }
            continue;
        }

        loop {
            let mut line = String::new();
            match line_reader.read_line(&mut line) {
                Ok(0) => break, // clean server watch timeout/EOF -> resume from rv
                Ok(_) => {
                    let trimmed = line.trim();
                    if trimmed.is_empty() {
                        continue;
                    }
                    let ev: WatchEvent = match serde_json::from_str(trimmed) {
                        Ok(v) => v,
                        Err(e) => {
                            obs.record_watch_error(resource_path);
                            crate::obs::log_json(
                                "warn",
                                "k8s_watch_event_json_error",
                                &[("resource", resource_path.into()), ("error", e.to_string())],
                            );
                            continue;
                        }
                    };
                    if ev.event_type == "ERROR" {
                        let code = ev.object.get("code").and_then(|c| c.as_u64()).unwrap_or(0);
                        obs.record_watch_error(resource_path);
                        crate::obs::log_json(
                            "warn",
                            "k8s_watch_error_event",
                            &[
                                ("resource", resource_path.into()),
                                ("code", code.to_string()),
                            ],
                        );
                        rv.clear();
                        break;
                    }
                    if let Some(new_rv) = ev
                        .object
                        .get("metadata")
                        .and_then(|m| m.get("resourceVersion"))
                        .and_then(|v| v.as_str())
                    {
                        rv = new_rv.to_string();
                    }
                    if ev.event_type == "BOOKMARK" {
                        continue;
                    }
                    match serde_json::from_value::<T>(ev.object) {
                        Ok(obj) => {
                            if tx.send(make_event(ev.event_type, obj)).is_err() {
                                return;
                            }
                        }
                        Err(e) => {
                            obs.record_watch_error(resource_path);
                            crate::obs::log_json(
                                "warn",
                                "k8s_watch_object_decode_error",
                                &[("resource", resource_path.into()), ("error", e.to_string())],
                            );
                        }
                    }
                }
                Err(e) => {
                    obs.record_watch_error(resource_path);
                    crate::obs::log_json(
                        "warn",
                        "k8s_watch_stream_error",
                        &[("resource", resource_path.into()), ("error", e.to_string())],
                    );
                    break;
                }
            }
        }
    }
}

/// Spawns both the `Service` and `EndpointSlice` List+Watch threads feeding `tx`.
pub fn spawn_watch_threads(
    cfg: K8sClientConfig,
    tx: Sender<WatchMsg>,
    obs: Arc<crate::obs::ProxyObservability>,
) -> io::Result<()> {
    let parsed = parse_api_url(&cfg.api_server)?;
    if parsed.https {
        let _ = build_tls_config(&cfg)?;
    }
    let cfg_svc = cfg.clone();
    let tx_svc = tx.clone();
    let obs_svc = Arc::clone(&obs);
    thread::Builder::new()
        .name("k8s-svc-watch".into())
        .spawn(move || {
            run_reflector::<K8sService, _, _>(
                "/api/v1/services",
                cfg_svc,
                tx_svc,
                obs_svc,
                WatchMsg::ServicesReset,
                WatchMsg::ServiceEvent,
            );
        })?;

    thread::Builder::new()
        .name("k8s-eps-watch".into())
        .spawn(move || {
            run_reflector::<K8sEndpointSlice, _, _>(
                "/apis/discovery.k8s.io/v1/endpointslices",
                cfg,
                tx,
                obs,
                WatchMsg::SlicesReset,
                WatchMsg::SliceEvent,
            );
        })?;
    Ok(())
}

/// Executes a Kubernetes `client.authentication.k8s.io/v1` kubeconfig `exec` auth plugin
/// (GKE `gke-gcloud-auth-plugin`, EKS `aws eks get-token`, AKS `kubelogin`) and extracts
/// `status.token` or mTLS `clientCertificateData` / `clientKeyData`.
pub fn exec_kubeconfig_credential(
    command: &str,
    args: &[String],
    env_vars: &[(String, String)],
) -> io::Result<(Option<String>, Option<Vec<u8>>, Option<Vec<u8>>)> {
    let mut cmd = std::process::Command::new(command);
    cmd.args(args);
    for (k, v) in env_vars {
        cmd.env(k, v);
    }
    let out = cmd.output()?;
    if !out.status.success() {
        return Err(io::Error::other(format!(
            "kubeconfig exec plugin `{command}` failed: {}",
            String::from_utf8_lossy(&out.stderr)
        )));
    }
    let v: serde_json::Value = serde_json::from_slice(&out.stdout)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("exec json: {e}")))?;
    let status = v.get("status").unwrap_or(&serde_json::Value::Null);
    let token = status
        .get("token")
        .and_then(|t| t.as_str())
        .filter(|s| !s.is_empty())
        .map(ToString::to_string);
    let cert = status
        .get("clientCertificateData")
        .and_then(|c| c.as_str())
        .filter(|s| !s.is_empty())
        .map(|s| s.as_bytes().to_vec());
    let key = status
        .get("clientKeyData")
        .and_then(|k| k.as_str())
        .filter(|s| !s.is_empty())
        .map(|s| s.as_bytes().to_vec());
    Ok((token, cert, key))
}

/// Pod, NetworkPolicy (`networking.k8s.io/v1`), and ClusterNetworkPolicy
/// (`policy.networking.k8s.io/v1beta1`) store compiling into `proxy_core::PolicySnapshot`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MatchOperator {
    In,
    NotIn,
    Exists,
    DoesNotExist,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LabelRequirement {
    pub key: String,
    pub op: MatchOperator,
    pub values: Vec<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LabelSelector {
    pub match_labels: BTreeMap<String, String>,
    pub match_expressions: Vec<LabelRequirement>,
}

impl LabelSelector {
    #[cfg(test)]
    pub fn from_labels(match_labels: BTreeMap<String, String>) -> Self {
        Self {
            match_labels,
            match_expressions: Vec::new(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.match_labels.is_empty() && self.match_expressions.is_empty()
    }

    pub fn matches(&self, labels: &BTreeMap<String, String>) -> bool {
        if !self.match_labels.iter().all(|(k, v)| labels.get(k) == Some(v)) {
            return false;
        }
        for req in &self.match_expressions {
            let val = labels.get(&req.key);
            let ok = match req.op {
                MatchOperator::In => val.is_some_and(|v| req.values.iter().any(|x| x == v)),
                MatchOperator::NotIn => val.is_none_or(|v| !req.values.iter().any(|x| x == v)),
                MatchOperator::Exists => val.is_some(),
                MatchOperator::DoesNotExist => val.is_none(),
            };
            if !ok {
                return false;
            }
        }
        true
    }
}

fn parse_label_selector(sel: &serde_json::Value) -> Option<LabelSelector> {
    let mut match_labels = BTreeMap::new();
    if let Some(obj) = sel["matchLabels"].as_object() {
        for (k, val) in obj {
            match_labels.insert(k.clone(), val.as_str()?.to_string());
        }
    }
    let mut match_expressions = Vec::new();
    if let Some(arr) = sel["matchExpressions"].as_array() {
        for item in arr {
            let key = item["key"].as_str()?.to_string();
            let op = match item["operator"].as_str()? {
                "In" => MatchOperator::In,
                "NotIn" => MatchOperator::NotIn,
                "Exists" => MatchOperator::Exists,
                "DoesNotExist" => MatchOperator::DoesNotExist,
                _ => return None,
            };
            let values = item["values"]
                .as_array()
                .map(|a| a.iter().filter_map(|v| v.as_str().map(str::to_string)).collect())
                .unwrap_or_default();
            match_expressions.push(LabelRequirement { key, op, values });
        }
    }
    Some(LabelSelector {
        match_labels,
        match_expressions,
    })
}

fn parse_cidr_range_v4(s: &str) -> Option<(u32, u32)> {
    let (ip_s, pfx_s) = s.split_once('/')?;
    let ip = u32::from(ip_s.parse::<std::net::Ipv4Addr>().ok()?);
    let pfx: u32 = pfx_s.parse().ok()?;
    if pfx > 32 {
        return None;
    }
    let mask = if pfx == 0 { 0u32 } else { !0u32 << (32 - pfx) };
    let lo = ip & mask;
    let hi = lo | !mask;
    Some((lo, hi))
}

fn parse_cidr_range_v6(s: &str) -> Option<(u128, u128)> {
    let (ip_s, pfx_s) = s.split_once('/')?;
    let ip = u128::from(ip_s.parse::<std::net::Ipv6Addr>().ok()?);
    let pfx: u32 = pfx_s.parse().ok()?;
    if pfx > 128 {
        return None;
    }
    let mask = if pfx == 0 { 0u128 } else { !0u128 << (128 - pfx) };
    let lo = ip & mask;
    let hi = lo | !mask;
    Some((lo, hi))
}

fn subtract_intervals_v4(lo: u32, hi: u32, excepts: &[(u32, u32)]) -> Vec<(u32, u32)> {
    let mut cur = vec![(lo, hi)];
    for &(elo, ehi) in excepts {
        let mut next = Vec::with_capacity(cur.len());
        for (alo, ahi) in cur {
            if ahi < elo || ehi < alo {
                next.push((alo, ahi));
            } else {
                if alo < elo {
                    next.push((alo, elo - 1));
                }
                if ehi < ahi {
                    next.push((ehi + 1, ahi));
                }
            }
        }
        cur = next;
    }
    cur
}

fn subtract_intervals_v6(lo: u128, hi: u128, excepts: &[(u128, u128)]) -> Vec<(u128, u128)> {
    let mut cur = vec![(lo, hi)];
    for &(elo, ehi) in excepts {
        let mut next = Vec::with_capacity(cur.len());
        for (alo, ahi) in cur {
            if ahi < elo || ehi < alo {
                next.push((alo, ahi));
            } else {
                if alo < elo {
                    next.push((alo, elo - 1));
                }
                if ehi < ahi {
                    next.push((ehi + 1, ahi));
                }
            }
        }
        cur = next;
    }
    cur
}

#[derive(Clone, Debug, Default)]
pub struct PolicyPod {
    pub namespace: String,
    pub labels: BTreeMap<String, String>,
    pub ip_v4: Option<u32>,
    pub ip_v6: Option<u128>,
    /// Container named ports `(name, proto) -> containerPort` for named-port policy resolution.
    pub named_ports: BTreeMap<(String, u8), u16>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PolicyPortMatch {
    Any,
    Range { proto: Proto, start: u16, end: u16 },
    /// `proto: Some(p)` for NetworkPolicy (explicit/default TCP); `proto: None` for CNP `namedPort` (protocol-agnostic).
    Named { proto: Option<Proto>, name: String },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PolicyPeer {
    Pods {
        /// `None` => same namespace as the NetworkPolicy (or all namespaces for CNP);
        /// `Some(sel)` => match namespace labels via `namespace_matches`.
        ns_selector: Option<LabelSelector>,
        pod_selector: LabelSelector,
    },
    IpBlockV4 {
        lo: u32,
        hi: u32,
        except: Vec<(u32, u32)>,
    },
    IpBlockV6 {
        lo: u128,
        hi: u128,
        except: Vec<(u128, u128)>,
    },
    AnyIp,
}

#[derive(Clone, Debug)]
pub struct K8sNetworkPolicySpec {
    pub namespace: String,
    pub pod_selector: LabelSelector,
    pub isolate_ingress: bool,
    pub isolate_egress: bool,
    pub allow_ingress: Vec<(PolicyPeer, PolicyPortMatch)>,
    pub allow_egress: Vec<(PolicyPeer, PolicyPortMatch)>,
}

#[derive(Clone, Debug)]
pub struct K8sClusterNetworkPolicySpec {
    pub tier: proxy_core::PolicyTier,
    pub priority: u16,
    pub subject_ns_selector: Option<LabelSelector>,
    pub subject_selector: LabelSelector,
    pub direction: proxy_core::PolicyDirection,
    pub peer: PolicyPeer,
    pub port: PolicyPortMatch,
    pub action: proxy_core::PolicyAction,
}

#[derive(Clone, Debug, Default)]
pub struct PolicyStore {
    pub namespaces: BTreeMap<String, BTreeMap<String, String>>,
    pub pods: BTreeMap<String, PolicyPod>,
    pub network_policies: BTreeMap<String, K8sNetworkPolicySpec>,
    pub cluster_policies: BTreeMap<String, K8sClusterNetworkPolicySpec>,
}

fn push_policy_rule_v4(
    rules: &mut Vec<proxy_core::PolicyRule>,
    range_rules: &mut Vec<proxy_core::PolicyRangeRule>,
    tier: proxy_core::PolicyTier,
    direction: proxy_core::PolicyDirection,
    priority: u16,
    action: proxy_core::PolicyAction,
    dst_lo: u32,
    dst_hi: u32,
    src_lo: u32,
    src_hi: u32,
    port: &PolicyPortMatch,
    dst_pod: Option<&PolicyPod>,
) {
    match port {
        PolicyPortMatch::Any => {
            range_rules.push(proxy_core::PolicyRangeRule {
                tier,
                direction,
                priority,
                range: proxy_core::PolicyRangeKey {
                    dst_lo,
                    dst_hi,
                    src_lo,
                    src_hi,
                    proto_lo: 0,
                    proto_hi: 255,
                    port_lo: 0,
                    port_hi: 65535,
                },
                action,
            });
        }
        PolicyPortMatch::Range { proto, start, end } => {
            if dst_lo == dst_hi && src_lo == src_hi && start == end {
                rules.push(proxy_core::PolicyRule {
                    tier,
                    direction,
                    priority,
                    key: proxy_core::PolicyKey {
                        dst_ip: dst_lo,
                        src_ip: src_lo,
                        proto: *proto,
                        dst_port: *start,
                    },
                    action,
                });
            } else {
                let p = proxy_core::proto_to_u8(*proto);
                range_rules.push(proxy_core::PolicyRangeRule {
                    tier,
                    direction,
                    priority,
                    range: proxy_core::PolicyRangeKey {
                        dst_lo,
                        dst_hi,
                        src_lo,
                        src_hi,
                        proto_lo: p,
                        proto_hi: p,
                        port_lo: *start,
                        port_hi: *end,
                    },
                    action,
                });
            }
        }
        PolicyPortMatch::Named { proto, name } => {
            if let Some(pod) = dst_pod {
                let matched: Vec<(Proto, u16)> = match proto {
                    Some(p) => pod
                        .named_ports
                        .get(&(name.clone(), proxy_core::proto_to_u8(*p)))
                        .map(|&port| vec![(*p, port)])
                        .unwrap_or_default(),
                    None => [Proto::Tcp, Proto::Udp, Proto::Sctp]
                        .into_iter()
                        .filter_map(|p| {
                            pod.named_ports
                                .get(&(name.clone(), proxy_core::proto_to_u8(p)))
                                .map(|&port| (p, port))
                        })
                        .collect(),
                };
                for (p, resolved) in matched {
                    if dst_lo == dst_hi && src_lo == src_hi {
                        rules.push(proxy_core::PolicyRule {
                            tier,
                            direction,
                            priority,
                            key: proxy_core::PolicyKey {
                                dst_ip: dst_lo,
                                src_ip: src_lo,
                                proto: p,
                                dst_port: resolved,
                            },
                            action,
                        });
                    } else {
                        let pn = proxy_core::proto_to_u8(p);
                        range_rules.push(proxy_core::PolicyRangeRule {
                            tier,
                            direction,
                            priority,
                            range: proxy_core::PolicyRangeKey {
                                dst_lo,
                                dst_hi,
                                src_lo,
                                src_hi,
                                proto_lo: pn,
                                proto_hi: pn,
                                port_lo: resolved,
                                port_hi: resolved,
                            },
                            action,
                        });
                    }
                }
            } else if action == proxy_core::PolicyAction::Deny {
                range_rules.push(proxy_core::PolicyRangeRule {
                    tier,
                    direction,
                    priority,
                    range: proxy_core::PolicyRangeKey {
                        dst_lo,
                        dst_hi,
                        src_lo,
                        src_hi,
                        proto_lo: 0,
                        proto_hi: 255,
                        port_lo: 0,
                        port_hi: 65535,
                    },
                    action,
                });
            }
        }
    }
}

fn push_policy_rule_v6(
    rules: &mut Vec<proxy_core::PolicyRule128>,
    range_rules: &mut Vec<proxy_core::PolicyRangeRule128>,
    tier: proxy_core::PolicyTier,
    direction: proxy_core::PolicyDirection,
    priority: u16,
    action: proxy_core::PolicyAction,
    dst_lo: u128,
    dst_hi: u128,
    src_lo: u128,
    src_hi: u128,
    port: &PolicyPortMatch,
    dst_pod: Option<&PolicyPod>,
) {
    match port {
        PolicyPortMatch::Any => {
            range_rules.push(proxy_core::PolicyRangeRule128 {
                tier,
                direction,
                priority,
                range: proxy_core::PolicyRangeKey128 {
                    dst_lo,
                    dst_hi,
                    src_lo,
                    src_hi,
                    proto_lo: 0,
                    proto_hi: 255,
                    port_lo: 0,
                    port_hi: 65535,
                },
                action,
            });
        }
        PolicyPortMatch::Range { proto, start, end } => {
            if dst_lo == dst_hi && src_lo == src_hi && start == end {
                rules.push(proxy_core::PolicyRule128 {
                    tier,
                    direction,
                    priority,
                    key: proxy_core::PolicyKey128 {
                        dst_ip: dst_lo,
                        src_ip: src_lo,
                        proto: *proto,
                        dst_port: *start,
                    },
                    action,
                });
            } else {
                let p = proxy_core::proto_to_u8(*proto);
                range_rules.push(proxy_core::PolicyRangeRule128 {
                    tier,
                    direction,
                    priority,
                    range: proxy_core::PolicyRangeKey128 {
                        dst_lo,
                        dst_hi,
                        src_lo,
                        src_hi,
                        proto_lo: p,
                        proto_hi: p,
                        port_lo: *start,
                        port_hi: *end,
                    },
                    action,
                });
            }
        }
        PolicyPortMatch::Named { proto, name } => {
            if let Some(pod) = dst_pod {
                let matched: Vec<(Proto, u16)> = match proto {
                    Some(p) => pod
                        .named_ports
                        .get(&(name.clone(), proxy_core::proto_to_u8(*p)))
                        .map(|&port| vec![(*p, port)])
                        .unwrap_or_default(),
                    None => [Proto::Tcp, Proto::Udp, Proto::Sctp]
                        .into_iter()
                        .filter_map(|p| {
                            pod.named_ports
                                .get(&(name.clone(), proxy_core::proto_to_u8(p)))
                                .map(|&port| (p, port))
                        })
                        .collect(),
                };
                for (p, resolved) in matched {
                    if dst_lo == dst_hi && src_lo == src_hi {
                        rules.push(proxy_core::PolicyRule128 {
                            tier,
                            direction,
                            priority,
                            key: proxy_core::PolicyKey128 {
                                dst_ip: dst_lo,
                                src_ip: src_lo,
                                proto: p,
                                dst_port: resolved,
                            },
                            action,
                        });
                    } else {
                        let pn = proxy_core::proto_to_u8(p);
                        range_rules.push(proxy_core::PolicyRangeRule128 {
                            tier,
                            direction,
                            priority,
                            range: proxy_core::PolicyRangeKey128 {
                                dst_lo,
                                dst_hi,
                                src_lo,
                                src_hi,
                                proto_lo: pn,
                                proto_hi: pn,
                                port_lo: resolved,
                                port_hi: resolved,
                            },
                            action,
                        });
                    }
                }
            } else if action == proxy_core::PolicyAction::Deny {
                range_rules.push(proxy_core::PolicyRangeRule128 {
                    tier,
                    direction,
                    priority,
                    range: proxy_core::PolicyRangeKey128 {
                        dst_lo,
                        dst_hi,
                        src_lo,
                        src_hi,
                        proto_lo: 0,
                        proto_hi: 255,
                        port_lo: 0,
                        port_hi: 65535,
                    },
                    action,
                });
            }
        }
    }
}

impl PolicyStore {
    fn emit_peer_v4(
        &self,
        rules: &mut Vec<proxy_core::PolicyRule>,
        range_rules: &mut Vec<proxy_core::PolicyRangeRule>,
        tier: proxy_core::PolicyTier,
        direction: proxy_core::PolicyDirection,
        priority: u16,
        action: proxy_core::PolicyAction,
        default_ns: Option<&str>,
        subjects: &[(&PolicyPod, u32)],
        peer: &PolicyPeer,
        port: &PolicyPortMatch,
    ) {
        match peer {
            PolicyPeer::Pods { ns_selector, pod_selector } => {
                let peers: Vec<(&PolicyPod, u32)> = self
                    .pods
                    .values()
                    .filter(|p| {
                        let ns_ok = match ns_selector {
                            None => default_ns.is_none_or(|dns| p.namespace == dns),
                            Some(nsel) => self.namespace_matches(&p.namespace, nsel),
                        };
                        ns_ok && pod_selector.matches(&p.labels)
                    })
                    .filter_map(|p| p.ip_v4.map(|ip| (p, ip)))
                    .collect();
                for &(subj_pod, subj_ip) in subjects {
                    for &(peer_pod, peer_ip) in &peers {
                        let (dst_ip, src_ip, dst_pod) = match direction {
                            proxy_core::PolicyDirection::Ingress => (subj_ip, peer_ip, Some(subj_pod)),
                            proxy_core::PolicyDirection::Egress => (peer_ip, subj_ip, Some(peer_pod)),
                        };
                        push_policy_rule_v4(
                            rules, range_rules, tier, direction, priority, action,
                            dst_ip, dst_ip, src_ip, src_ip, port, dst_pod,
                        );
                    }
                }
            }
            PolicyPeer::IpBlockV4 { lo, hi, except } => {
                let intervals = subtract_intervals_v4(*lo, *hi, except);
                for &(subj_pod, subj_ip) in subjects {
                    for &(plo, phi) in &intervals {
                        let (dst_lo, dst_hi, src_lo, src_hi, dst_pod) = match direction {
                            proxy_core::PolicyDirection::Ingress => (subj_ip, subj_ip, plo, phi, Some(subj_pod)),
                            proxy_core::PolicyDirection::Egress => (plo, phi, subj_ip, subj_ip, None),
                        };
                        push_policy_rule_v4(
                            rules, range_rules, tier, direction, priority, action,
                            dst_lo, dst_hi, src_lo, src_hi, port, dst_pod,
                        );
                    }
                }
            }
            PolicyPeer::IpBlockV6 { .. } => {}
            PolicyPeer::AnyIp => {
                if direction == proxy_core::PolicyDirection::Egress
                    && matches!(port, PolicyPortMatch::Named { .. })
                    && action != proxy_core::PolicyAction::Deny
                {
                    for &(_, subj_ip) in subjects {
                        for dst_pod in self.pods.values() {
                            if let Some(dst_ip) = dst_pod.ip_v4 {
                                push_policy_rule_v4(
                                    rules, range_rules, tier, direction, priority, action,
                                    dst_ip, dst_ip, subj_ip, subj_ip, port, Some(dst_pod),
                                );
                            }
                        }
                    }
                } else {
                    for &(subj_pod, subj_ip) in subjects {
                        let (dst_lo, dst_hi, src_lo, src_hi, dst_pod) = match direction {
                            proxy_core::PolicyDirection::Ingress => (subj_ip, subj_ip, 0, u32::MAX, Some(subj_pod)),
                            proxy_core::PolicyDirection::Egress => (0, u32::MAX, subj_ip, subj_ip, None),
                        };
                        push_policy_rule_v4(
                            rules, range_rules, tier, direction, priority, action,
                            dst_lo, dst_hi, src_lo, src_hi, port, dst_pod,
                        );
                    }
                }
            }
        }
    }

    fn emit_peer_v6(
        &self,
        rules: &mut Vec<proxy_core::PolicyRule128>,
        range_rules: &mut Vec<proxy_core::PolicyRangeRule128>,
        tier: proxy_core::PolicyTier,
        direction: proxy_core::PolicyDirection,
        priority: u16,
        action: proxy_core::PolicyAction,
        default_ns: Option<&str>,
        subjects: &[(&PolicyPod, u128)],
        peer: &PolicyPeer,
        port: &PolicyPortMatch,
    ) {
        match peer {
            PolicyPeer::Pods { ns_selector, pod_selector } => {
                let peers: Vec<(&PolicyPod, u128)> = self
                    .pods
                    .values()
                    .filter(|p| {
                        let ns_ok = match ns_selector {
                            None => default_ns.is_none_or(|dns| p.namespace == dns),
                            Some(nsel) => self.namespace_matches(&p.namespace, nsel),
                        };
                        ns_ok && pod_selector.matches(&p.labels)
                    })
                    .filter_map(|p| p.ip_v6.map(|ip| (p, ip)))
                    .collect();
                for &(subj_pod, subj_ip) in subjects {
                    for &(peer_pod, peer_ip) in &peers {
                        let (dst_ip, src_ip, dst_pod) = match direction {
                            proxy_core::PolicyDirection::Ingress => (subj_ip, peer_ip, Some(subj_pod)),
                            proxy_core::PolicyDirection::Egress => (peer_ip, subj_ip, Some(peer_pod)),
                        };
                        push_policy_rule_v6(
                            rules, range_rules, tier, direction, priority, action,
                            dst_ip, dst_ip, src_ip, src_ip, port, dst_pod,
                        );
                    }
                }
            }
            PolicyPeer::IpBlockV6 { lo, hi, except } => {
                let intervals = subtract_intervals_v6(*lo, *hi, except);
                for &(subj_pod, subj_ip) in subjects {
                    for &(plo, phi) in &intervals {
                        let (dst_lo, dst_hi, src_lo, src_hi, dst_pod) = match direction {
                            proxy_core::PolicyDirection::Ingress => (subj_ip, subj_ip, plo, phi, Some(subj_pod)),
                            proxy_core::PolicyDirection::Egress => (plo, phi, subj_ip, subj_ip, None),
                        };
                        push_policy_rule_v6(
                            rules, range_rules, tier, direction, priority, action,
                            dst_lo, dst_hi, src_lo, src_hi, port, dst_pod,
                        );
                    }
                }
            }
            PolicyPeer::IpBlockV4 { .. } => {}
            PolicyPeer::AnyIp => {
                if direction == proxy_core::PolicyDirection::Egress
                    && matches!(port, PolicyPortMatch::Named { .. })
                    && action != proxy_core::PolicyAction::Deny
                {
                    for &(_, subj_ip) in subjects {
                        for dst_pod in self.pods.values() {
                            if let Some(dst_ip) = dst_pod.ip_v6 {
                                push_policy_rule_v6(
                                    rules, range_rules, tier, direction, priority, action,
                                    dst_ip, dst_ip, subj_ip, subj_ip, port, Some(dst_pod),
                                );
                            }
                        }
                    }
                } else {
                    for &(subj_pod, subj_ip) in subjects {
                        let (dst_lo, dst_hi, src_lo, src_hi, dst_pod) = match direction {
                            proxy_core::PolicyDirection::Ingress => (subj_ip, subj_ip, 0, u128::MAX, Some(subj_pod)),
                            proxy_core::PolicyDirection::Egress => (0, u128::MAX, subj_ip, subj_ip, None),
                        };
                        push_policy_rule_v6(
                            rules, range_rules, tier, direction, priority, action,
                            dst_lo, dst_hi, src_lo, src_hi, port, dst_pod,
                        );
                    }
                }
            }
        }
    }

    pub fn compile_snapshot(&self) -> proxy_core::PolicySnapshot {
        let mut rules = Vec::new();
        let mut range_rules = Vec::new();
        let mut isolated_egress = Vec::new();
        let mut isolated_ingress = Vec::new();

        for np in self.network_policies.values() {
            let selected: Vec<(&PolicyPod, u32)> = self
                .pods
                .values()
                .filter(|p| p.namespace == np.namespace && np.pod_selector.matches(&p.labels))
                .filter_map(|p| p.ip_v4.map(|ip| (p, ip)))
                .collect();
            if np.isolate_ingress {
                isolated_ingress.extend(selected.iter().map(|&(_, ip)| ip));
            }
            if np.isolate_egress {
                isolated_egress.extend(selected.iter().map(|&(_, ip)| ip));
            }
            for (peer, port) in &np.allow_ingress {
                self.emit_peer_v4(
                    &mut rules, &mut range_rules,
                    proxy_core::PolicyTier::NetworkPolicy, proxy_core::PolicyDirection::Ingress,
                    0, proxy_core::PolicyAction::Accept, Some(&np.namespace),
                    &selected, peer, port,
                );
            }
            for (peer, port) in &np.allow_egress {
                self.emit_peer_v4(
                    &mut rules, &mut range_rules,
                    proxy_core::PolicyTier::NetworkPolicy, proxy_core::PolicyDirection::Egress,
                    0, proxy_core::PolicyAction::Accept, Some(&np.namespace),
                    &selected, peer, port,
                );
            }
        }

        for cnp in self.cluster_policies.values() {
            let subjects: Vec<(&PolicyPod, u32)> = self
                .pods
                .values()
                .filter(|p| {
                    let ns_ok = cnp
                        .subject_ns_selector
                        .as_ref()
                        .is_none_or(|nsel| self.namespace_matches(&p.namespace, nsel));
                    ns_ok && cnp.subject_selector.matches(&p.labels)
                })
                .filter_map(|p| p.ip_v4.map(|ip| (p, ip)))
                .collect();
            self.emit_peer_v4(
                &mut rules, &mut range_rules,
                cnp.tier, cnp.direction, cnp.priority, cnp.action, None,
                &subjects, &cnp.peer, &cnp.port,
            );
        }

        proxy_core::PolicySnapshot {
            rules,
            range_rules,
            isolated_egress,
            isolated_ingress,
        }
    }

    /// Compiles IPv6 pods, NetworkPolicies, and ClusterNetworkPolicies into `PolicySnapshot128`.
    pub fn compile_snapshot_v6(&self) -> proxy_core::PolicySnapshot128 {
        let mut rules = Vec::new();
        let mut range_rules = Vec::new();
        let mut isolated_egress = Vec::new();
        let mut isolated_ingress = Vec::new();

        for np in self.network_policies.values() {
            let selected: Vec<(&PolicyPod, u128)> = self
                .pods
                .values()
                .filter(|p| p.namespace == np.namespace && np.pod_selector.matches(&p.labels))
                .filter_map(|p| p.ip_v6.map(|ip| (p, ip)))
                .collect();
            if np.isolate_ingress {
                isolated_ingress.extend(selected.iter().map(|&(_, ip)| ip));
            }
            if np.isolate_egress {
                isolated_egress.extend(selected.iter().map(|&(_, ip)| ip));
            }
            for (peer, port) in &np.allow_ingress {
                self.emit_peer_v6(
                    &mut rules, &mut range_rules,
                    proxy_core::PolicyTier::NetworkPolicy, proxy_core::PolicyDirection::Ingress,
                    0, proxy_core::PolicyAction::Accept, Some(&np.namespace),
                    &selected, peer, port,
                );
            }
            for (peer, port) in &np.allow_egress {
                self.emit_peer_v6(
                    &mut rules, &mut range_rules,
                    proxy_core::PolicyTier::NetworkPolicy, proxy_core::PolicyDirection::Egress,
                    0, proxy_core::PolicyAction::Accept, Some(&np.namespace),
                    &selected, peer, port,
                );
            }
        }

        for cnp in self.cluster_policies.values() {
            let subjects: Vec<(&PolicyPod, u128)> = self
                .pods
                .values()
                .filter(|p| {
                    let ns_ok = cnp
                        .subject_ns_selector
                        .as_ref()
                        .is_none_or(|nsel| self.namespace_matches(&p.namespace, nsel));
                    ns_ok && cnp.subject_selector.matches(&p.labels)
                })
                .filter_map(|p| p.ip_v6.map(|ip| (p, ip)))
                .collect();
            self.emit_peer_v6(
                &mut rules, &mut range_rules,
                cnp.tier, cnp.direction, cnp.priority, cnp.action, None,
                &subjects, &cnp.peer, &cnp.port,
            );
        }

        proxy_core::PolicySnapshot128 {
            rules,
            range_rules,
            isolated_egress,
            isolated_ingress,
        }
    }

    /// Ingests a Kubernetes `v1.Namespace` JSON object (`ADDED`/`MODIFIED`/`DELETED`) for
    /// `namespaceSelector` evaluation in `NetworkPolicy` and `ClusterNetworkPolicy`.
    pub fn apply_namespace_json(&mut self, event: &str, v: &serde_json::Value) {
        let Some(name) = v["metadata"]["name"].as_str() else {
            return;
        };
        if event == "DELETED" {
            self.namespaces.remove(name);
            return;
        }
        let mut labels = BTreeMap::new();
        if let Some(obj) = v["metadata"]["labels"].as_object() {
            for (k, val) in obj {
                if let Some(s) = val.as_str() {
                    labels.insert(k.clone(), s.to_string());
                }
            }
        }
        self.namespaces.insert(name.to_string(), labels);
    }

    /// Returns true if namespace `ns` has labels matching `ns_selector`.
    pub fn namespace_matches(&self, ns: &str, ns_selector: &LabelSelector) -> bool {
        if ns_selector.is_empty() {
            return true;
        }
        self.namespaces
            .get(ns)
            .is_some_and(|labels| ns_selector.matches(labels))
    }

    /// Ingests a Kubernetes `v1.Pod` JSON object (`ADDED`/`MODIFIED`/`DELETED`).
    pub fn apply_pod_json(&mut self, event: &str, v: &serde_json::Value) {
        let ns = v["metadata"]["namespace"].as_str().unwrap_or("default");
        let Some(name) = v["metadata"]["name"].as_str() else {
            return;
        };
        let key = format!("{ns}/{name}");
        if event == "DELETED" || v["spec"]["hostNetwork"].as_bool() == Some(true) {
            self.pods.remove(&key);
            return;
        }
        let mut labels = BTreeMap::new();
        if let Some(obj) = v["metadata"]["labels"].as_object() {
            for (k, val) in obj {
                if let Some(s) = val.as_str() {
                    labels.insert(k.clone(), s.to_string());
                }
            }
        }
        let mut ip_v4 = v["status"]["podIP"]
            .as_str()
            .and_then(|s| s.parse::<std::net::Ipv4Addr>().ok())
            .map(u32::from);
        let mut ip_v6 = v["status"]["podIP"]
            .as_str()
            .and_then(|s| s.parse::<std::net::Ipv6Addr>().ok())
            .map(u128::from);
        if let Some(ips) = v["status"]["podIPs"].as_array() {
            for item in ips {
                if let Some(s) = item["ip"].as_str() {
                    if ip_v4.is_none() {
                        ip_v4 = s.parse::<std::net::Ipv4Addr>().ok().map(u32::from);
                    }
                    if ip_v6.is_none() {
                        ip_v6 = s.parse::<std::net::Ipv6Addr>().ok().map(u128::from);
                    }
                }
            }
        }
        let mut named_ports = BTreeMap::new();
        for field in ["containers", "initContainers"] {
            if let Some(containers) = v["spec"][field].as_array() {
                for c in containers {
                    if let Some(ports) = c["ports"].as_array() {
                        for p in ports {
                            if let (Some(pname), Some(cport)) =
                                (p["name"].as_str(), p["containerPort"].as_u64())
                            {
                                let proto = match p["protocol"].as_str().unwrap_or("TCP") {
                                    "UDP" => Proto::Udp,
                                    "SCTP" => Proto::Sctp,
                                    _ => Proto::Tcp,
                                };
                                named_ports.insert((pname.to_string(), proxy_core::proto_to_u8(proto)), cport as u16);
                            }
                        }
                    }
                }
            }
        }
        self.pods.insert(
            key,
            PolicyPod {
                namespace: ns.to_string(),
                labels,
                ip_v4,
                ip_v6,
                named_ports,
            },
        );
    }

    /// Ingests a Kubernetes `networking.k8s.io/v1.NetworkPolicy` JSON object.
    pub fn apply_network_policy_json(&mut self, event: &str, v: &serde_json::Value) {
        let ns = v["metadata"]["namespace"].as_str().unwrap_or("default");
        let Some(name) = v["metadata"]["name"].as_str() else {
            return;
        };
        let key = format!("{ns}/{name}");
        if event == "DELETED" {
            self.network_policies.remove(&key);
            return;
        }
        let parse_peer = |peer: &serde_json::Value| -> Option<PolicyPeer> {
            if let Some(ib) = peer.get("ipBlock") {
                let cidr = ib["cidr"].as_str()?;
                if let Some((lo, hi)) = parse_cidr_range_v4(cidr) {
                    let mut except = Vec::new();
                    if let Some(arr) = ib["except"].as_array() {
                        for x in arr {
                            except.push(parse_cidr_range_v4(x.as_str()?)?);
                        }
                    }
                    return Some(PolicyPeer::IpBlockV4 { lo, hi, except });
                }
                if let Some((lo, hi)) = parse_cidr_range_v6(cidr) {
                    let mut except = Vec::new();
                    if let Some(arr) = ib["except"].as_array() {
                        for x in arr {
                            except.push(parse_cidr_range_v6(x.as_str()?)?);
                        }
                    }
                    return Some(PolicyPeer::IpBlockV6 { lo, hi, except });
                }
                return None;
            }
            let has_pod = peer.get("podSelector").is_some();
            let has_ns = peer.get("namespaceSelector").is_some();
            if !has_pod && !has_ns {
                return None;
            }
            let ns_selector = if has_ns {
                Some(parse_label_selector(&peer["namespaceSelector"])?)
            } else {
                None
            };
            let pod_selector = if has_pod {
                parse_label_selector(&peer["podSelector"])?
            } else {
                LabelSelector::default()
            };
            Some(PolicyPeer::Pods {
                ns_selector,
                pod_selector,
            })
        };
        let parse_ports = |arr: &serde_json::Value| -> Vec<PolicyPortMatch> {
            let Some(a) = arr.as_array() else {
                return vec![PolicyPortMatch::Any];
            };
            if a.is_empty() {
                return vec![PolicyPortMatch::Any];
            }
            a.iter()
                .filter_map(|p| {
                    let proto = match p["protocol"].as_str().unwrap_or("TCP") {
                        "UDP" => Proto::Udp,
                        "SCTP" => Proto::Sctp,
                        _ => Proto::Tcp,
                    };
                    if let Some(start) = p["port"].as_u64() {
                        let start = start as u16;
                        let end = p["endPort"].as_u64().map(|e| e as u16).unwrap_or(start).max(start);
                        Some(PolicyPortMatch::Range { proto, start, end })
                    } else if let Some(pname) = p["port"].as_str() {
                        Some(PolicyPortMatch::Named {
                            proto: Some(proto),
                            name: pname.to_string(),
                        })
                    } else if p.get("port").is_none() {
                        Some(PolicyPortMatch::Range { proto, start: 0, end: 65535 })
                    } else {
                        None
                    }
                })
                .collect()
        };
        let Some(pod_selector) = parse_label_selector(&v["spec"]["podSelector"]) else {
            return;
        };
        let ptypes: Vec<&str> = v["spec"]["policyTypes"]
            .as_array()
            .map(|a| a.iter().filter_map(|x| x.as_str()).collect())
            .unwrap_or_default();
        let isolate_ingress = ptypes.is_empty() || ptypes.contains(&"Ingress");
        let isolate_egress = ptypes.contains(&"Egress")
            || (ptypes.is_empty() && v["spec"].get("egress").is_some());
        let mut allow_ingress = Vec::new();
        if let Some(rules) = v["spec"]["ingress"].as_array() {
            for r in rules {
                let ports = parse_ports(&r["ports"]);
                let peers_arr = r["from"].as_array();
                if peers_arr.is_none_or(|a| a.is_empty()) {
                    for port in &ports {
                        allow_ingress.push((PolicyPeer::AnyIp, port.clone()));
                    }
                } else if let Some(peers) = peers_arr {
                    for peer in peers {
                        if let Some(psel) = parse_peer(peer) {
                            for port in &ports {
                                allow_ingress.push((psel.clone(), port.clone()));
                            }
                        }
                    }
                }
            }
        }
        let mut allow_egress = Vec::new();
        if let Some(rules) = v["spec"]["egress"].as_array() {
            for r in rules {
                let ports = parse_ports(&r["ports"]);
                let peers_arr = r["to"].as_array();
                if peers_arr.is_none_or(|a| a.is_empty()) {
                    for port in &ports {
                        allow_egress.push((PolicyPeer::AnyIp, port.clone()));
                    }
                } else if let Some(peers) = peers_arr {
                    for peer in peers {
                        if let Some(psel) = parse_peer(peer) {
                            for port in &ports {
                                allow_egress.push((psel.clone(), port.clone()));
                            }
                        }
                    }
                }
            }
        }
        self.network_policies.insert(
            key,
            K8sNetworkPolicySpec {
                namespace: ns.to_string(),
                pod_selector,
                isolate_ingress,
                isolate_egress,
                allow_ingress,
                allow_egress,
            },
        );
    }

    /// Ingests a `policy.networking.k8s.io/v1beta1.ClusterNetworkPolicy` JSON object.
    /// Supports `pods`, `namespaces`, `networks` (IPv4/IPv6 CIDRs), `matchExpressions`,
    /// `portNumber`, `portRange`, `namedPort`, omitted `ports` (wildcard), and fails CLOSED
    /// on unrecognized `Deny` peer/port fields instead of leaving traffic unblocked.
    pub fn apply_cluster_network_policy_json(&mut self, event: &str, v: &serde_json::Value) {
        let Some(name) = v["metadata"]["name"].as_str() else {
            return;
        };
        if event == "DELETED" {
            self.cluster_policies.retain(|k, _| !k.starts_with(&format!("{name}/")));
            return;
        }
        self.cluster_policies.retain(|k, _| !k.starts_with(&format!("{name}/")));
        let tier = match v["spec"]["tier"].as_str().unwrap_or("Admin") {
            "Baseline" => proxy_core::PolicyTier::Baseline,
            _ => proxy_core::PolicyTier::Admin,
        };
        let priority = v["spec"]["priority"].as_u64().unwrap_or(0) as u16;
        let parse_cnp_subject = |ent: &serde_json::Value| -> Option<(Option<LabelSelector>, LabelSelector)> {
            if let Some(pods) = ent.get("pods") {
                let ns_sel = if pods.get("namespaceSelector").is_some() {
                    Some(parse_label_selector(&pods["namespaceSelector"])?)
                } else {
                    None
                };
                let pod_sel = parse_label_selector(&pods["podSelector"])?;
                Some((ns_sel, pod_sel))
            } else if let Some(nss) = ent.get("namespaces") {
                let ns_sel = parse_label_selector(nss)?;
                Some((Some(ns_sel), LabelSelector::default()))
            } else {
                None
            }
        };
        let parse_cnp_peers = |ent: &serde_json::Value| -> Option<Vec<PolicyPeer>> {
            if let Some(pods) = ent.get("pods") {
                let ns_sel = if pods.get("namespaceSelector").is_some() {
                    Some(parse_label_selector(&pods["namespaceSelector"])?)
                } else {
                    None
                };
                let pod_sel = parse_label_selector(&pods["podSelector"])?;
                Some(vec![PolicyPeer::Pods {
                    ns_selector: ns_sel,
                    pod_selector: pod_sel,
                }])
            } else if let Some(nss) = ent.get("namespaces") {
                let ns_sel = parse_label_selector(nss)?;
                Some(vec![PolicyPeer::Pods {
                    ns_selector: Some(ns_sel),
                    pod_selector: LabelSelector::default(),
                }])
            } else if let Some(nets) = ent["networks"].as_array() {
                let mut out = Vec::with_capacity(nets.len());
                for n in nets {
                    let cidr = n.as_str()?;
                    if let Some((lo, hi)) = parse_cidr_range_v4(cidr) {
                        out.push(PolicyPeer::IpBlockV4 { lo, hi, except: vec![] });
                    } else if let Some((lo, hi)) = parse_cidr_range_v6(cidr) {
                        out.push(PolicyPeer::IpBlockV6 { lo, hi, except: vec![] });
                    } else {
                        return None;
                    }
                }
                Some(out)
            } else {
                None
            }
        };
        let (subject_ns_selector, subject_selector, subject_unrecognized) =
            match parse_cnp_subject(&v["spec"]["subject"]) {
                Some((ns, pod)) => (ns, pod, false),
                None => (None, LabelSelector::default(), true),
            };
        let mut idx = 0usize;
        for (dir_key, direction) in [
            ("ingress", proxy_core::PolicyDirection::Ingress),
            ("egress", proxy_core::PolicyDirection::Egress),
        ] {
            if let Some(rules) = v["spec"][dir_key].as_array() {
                for r in rules {
                    let action = match r["action"].as_str().unwrap_or("Pass") {
                        "Accept" => proxy_core::PolicyAction::Accept,
                        "Deny" => proxy_core::PolicyAction::Deny,
                        _ => proxy_core::PolicyAction::Pass,
                    };
                    if subject_unrecognized && action != proxy_core::PolicyAction::Deny {
                        continue;
                    }
                    let peer_key = if dir_key == "ingress" { "from" } else { "to" };
                    let raw_peers = r[peer_key].as_array().cloned().unwrap_or_default();
                    let ports: Vec<PolicyPortMatch> = match r["ports"].as_array() {
                        None => vec![PolicyPortMatch::Any],
                        Some(a) if a.is_empty() => vec![PolicyPortMatch::Any],
                        Some(a) => {
                            let mut parsed = Vec::with_capacity(a.len());
                            for p in a {
                                if let Some(pn) = p.get("portNumber") {
                                    if let Some(port) = pn["port"].as_u64() {
                                        let proto = match pn["protocol"].as_str().unwrap_or("TCP") {
                                            "UDP" => Proto::Udp,
                                            "SCTP" => Proto::Sctp,
                                            _ => Proto::Tcp,
                                        };
                                        parsed.push(PolicyPortMatch::Range {
                                            proto,
                                            start: port as u16,
                                            end: port as u16,
                                        });
                                        continue;
                                    }
                                } else if let Some(pr) = p.get("portRange") {
                                    if let (Some(s), Some(e)) = (pr["start"].as_u64(), pr["end"].as_u64()) {
                                        let proto = match pr["protocol"].as_str().unwrap_or("TCP") {
                                            "UDP" => Proto::Udp,
                                            "SCTP" => Proto::Sctp,
                                            _ => Proto::Tcp,
                                        };
                                        let start = s as u16;
                                        let end = (e as u16).max(start);
                                        parsed.push(PolicyPortMatch::Range { proto, start, end });
                                        continue;
                                    }
                                } else if let Some(np) = p["namedPort"].as_str() {
                                    parsed.push(PolicyPortMatch::Named {
                                        proto: None,
                                        name: np.to_string(),
                                    });
                                    continue;
                                }
                                if action == proxy_core::PolicyAction::Deny {
                                    parsed.push(PolicyPortMatch::Any);
                                }
                            }
                            parsed
                        }
                    };
                    let resolved_peers: Vec<PolicyPeer> = if raw_peers.is_empty() {
                        if action == proxy_core::PolicyAction::Deny {
                            vec![PolicyPeer::AnyIp]
                        } else {
                            Vec::new()
                        }
                    } else {
                        let mut out = Vec::new();
                        for peer in &raw_peers {
                            match parse_cnp_peers(peer) {
                                Some(ps) => out.extend(ps),
                                None if action == proxy_core::PolicyAction::Deny => {
                                    out.push(PolicyPeer::AnyIp);
                                }
                                None => {}
                            }
                        }
                        out
                    };
                    for peer in &resolved_peers {
                        for port in &ports {
                            self.cluster_policies.insert(
                                format!("{name}/{idx}"),
                                K8sClusterNetworkPolicySpec {
                                    tier,
                                    priority,
                                    subject_ns_selector: subject_ns_selector.clone(),
                                    subject_selector: subject_selector.clone(),
                                    direction,
                                    peer: peer.clone(),
                                    port: port.clone(),
                                    action,
                                },
                            );
                            idx += 1;
                        }
                    }
                }
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PolicyKind {
    Namespaces,
    Pods,
    NetworkPolicies,
    ClusterNetworkPolicies,
}

enum PolicyWatchMsg {
    Reset(PolicyKind, Vec<serde_json::Value>),
    Event(PolicyKind, String, serde_json::Value),
}

fn run_policy_reflector(
    kind: PolicyKind,
    resource_path: &'static str,
    cfg: K8sClientConfig,
    tx: Sender<PolicyWatchMsg>,
) {
    let Ok(parsed) = parse_api_url(&cfg.api_server) else {
        return;
    };
    let tls_cfg = if parsed.https {
        match build_tls_config(&cfg) {
            Ok(c) => Some(c),
            Err(_) => return,
        }
    } else {
        None
    };
    let mut rv = String::new();
    let mut backoff_ms = 200u64;
    while !crate::obs::is_shutting_down() {
        if rv.is_empty() {
            match list_paginated_with::<serde_json::Value, _>(resource_path, |path| {
                http_get_body(&parsed, tls_cfg.as_ref(), &cfg, path)
            }) {
                Ok((items, list_rv)) => {
                    rv = list_rv;
                    if tx.send(PolicyWatchMsg::Reset(kind, items)).is_err() {
                        return;
                    }
                    backoff_ms = 200;
                }
                Err(e) => {
                    let wait_ms = if kind == PolicyKind::ClusterNetworkPolicies
                        && e.to_string().contains("404")
                    {
                        if tx.send(PolicyWatchMsg::Reset(kind, Vec::new())).is_err() {
                            return;
                        }
                        30_000
                    } else {
                        backoff_ms
                    };
                    thread::sleep(Duration::from_millis(wait_ms));
                    backoff_ms = (backoff_ms * 2).min(5_000);
                    continue;
                }
            }
        }
        let watch_path = format!(
            "{resource_path}?watch=true&allowWatchBookmarks=true&timeoutSeconds=300&resourceVersion={rv}"
        );
        let host_hdr = format!("{}:{}", parsed.host, parsed.port);
        let tok = read_bearer_token(&cfg);
        let stream = match connect_api(&parsed, tls_cfg.as_ref(), Some(Duration::from_secs(330)))
            .and_then(|mut s| {
                send_http_get(&mut s, &host_hdr, &watch_path, tok.as_deref(), false)?;
                Ok(s)
            }) {
            Ok(s) => s,
            Err(_) => {
                thread::sleep(Duration::from_millis(backoff_ms));
                backoff_ms = (backoff_ms * 2).min(5_000);
                continue;
            }
        };
        let mut reader = BufReader::new(stream);
        let head = match read_http_head(&mut reader) {
            Ok(h) if h.status == 200 => h,
            Ok(h) if h.status == 410 => {
                rv.clear();
                continue;
            }
            _ => {
                thread::sleep(Duration::from_millis(backoff_ms));
                backoff_ms = (backoff_ms * 2).min(5_000);
                continue;
            }
        };
        let mut body: Box<dyn BufRead> = if head.chunked {
            Box::new(BufReader::new(ChunkedReader::new(reader)))
        } else {
            Box::new(reader)
        };
        let mut line = String::new();
        loop {
            if crate::obs::is_shutting_down() {
                return;
            }
            line.clear();
            match body.read_line(&mut line) {
                Ok(0) | Err(_) => break,
                Ok(_) => {
                    let t = line.trim();
                    if t.is_empty() {
                        continue;
                    }
                    let Ok(ev) = serde_json::from_str::<WatchEvent>(t) else {
                        continue;
                    };
                    if ev.event_type == "ERROR" {
                        if ev.object["code"].as_u64() == Some(410) {
                            rv.clear();
                        }
                        break;
                    }
                    if let Some(new_rv) = ev.object["metadata"]["resourceVersion"].as_str() {
                        if !new_rv.is_empty() {
                            rv = new_rv.to_string();
                        }
                    }
                    if ev.event_type == "BOOKMARK" {
                        continue;
                    }
                    if tx
                        .send(PolicyWatchMsg::Event(kind, ev.event_type, ev.object))
                        .is_err()
                    {
                        return;
                    }
                }
            }
        }
    }
}

/// Spawns 4 streaming List+Watch reflectors (`/api/v1/namespaces`, `/api/v1/pods`,
/// `/apis/networking.k8s.io/v1/networkpolicies`, and best-effort
/// `/apis/policy.networking.k8s.io/v1beta1/clusternetworkpolicies`) feeding a persistent
/// `PolicyStore` and reconciling incremental diffs into `table ip x-policy`.
pub fn spawn_policy_reconciler(cfg: K8sClientConfig) -> io::Result<()> {
    let mut sock = crate::netlink::NftSocket::open()?;
    let mut cur_tbl: Option<proxy_core::PolicyTable> = None;
    let mut cur_tbl_v6: Option<proxy_core::PolicyTable128> = None;
    let mut json_cfg = cfg;
    json_cfg.use_protobuf = false;
    let (tx, rx) = mpsc::channel::<PolicyWatchMsg>();
    for (tname, kind, path) in [
        ("xproxy-pol-ns", PolicyKind::Namespaces, "/api/v1/namespaces"),
        ("xproxy-pol-pod", PolicyKind::Pods, "/api/v1/pods"),
        (
            "xproxy-pol-np",
            PolicyKind::NetworkPolicies,
            "/apis/networking.k8s.io/v1/networkpolicies",
        ),
        (
            "xproxy-pol-cnp",
            PolicyKind::ClusterNetworkPolicies,
            "/apis/policy.networking.k8s.io/v1beta1/clusternetworkpolicies",
        ),
    ] {
        let c = json_cfg.clone();
        let t = tx.clone();
        thread::Builder::new()
            .name(tname.into())
            .spawn(move || run_policy_reflector(kind, path, c, t))?;
    }
    drop(tx);
    thread::Builder::new()
        .name("xproxy-policy".into())
        .spawn(move || {
            let mut store = PolicyStore::default();
            let (mut ns_ok, mut pod_ok, mut np_ok, mut cnp_ok) = (false, false, false, false);
            let apply_msg = |store: &mut PolicyStore,
                             ns_ok: &mut bool,
                             pod_ok: &mut bool,
                             np_ok: &mut bool,
                             cnp_ok: &mut bool,
                             msg: PolicyWatchMsg| {
                match msg {
                    PolicyWatchMsg::Reset(PolicyKind::Namespaces, items) => {
                        store.namespaces.clear();
                        for v in &items {
                            store.apply_namespace_json("ADDED", v);
                        }
                        *ns_ok = true;
                    }
                    PolicyWatchMsg::Reset(PolicyKind::Pods, items) => {
                        store.pods.clear();
                        for v in &items {
                            store.apply_pod_json("ADDED", v);
                        }
                        *pod_ok = true;
                    }
                    PolicyWatchMsg::Reset(PolicyKind::NetworkPolicies, items) => {
                        store.network_policies.clear();
                        for v in &items {
                            store.apply_network_policy_json("ADDED", v);
                        }
                        *np_ok = true;
                    }
                    PolicyWatchMsg::Reset(PolicyKind::ClusterNetworkPolicies, items) => {
                        store.cluster_policies.clear();
                        for v in &items {
                            store.apply_cluster_network_policy_json("ADDED", v);
                        }
                        *cnp_ok = true;
                    }
                    PolicyWatchMsg::Event(PolicyKind::Namespaces, ev, v) => {
                        store.apply_namespace_json(&ev, &v);
                    }
                    PolicyWatchMsg::Event(PolicyKind::Pods, ev, v) => {
                        store.apply_pod_json(&ev, &v);
                    }
                    PolicyWatchMsg::Event(PolicyKind::NetworkPolicies, ev, v) => {
                        store.apply_network_policy_json(&ev, &v);
                    }
                    PolicyWatchMsg::Event(PolicyKind::ClusterNetworkPolicies, ev, v) => {
                        store.apply_cluster_network_policy_json(&ev, &v);
                    }
                }
            };
            while !crate::obs::is_shutting_down() {
                match rx.recv_timeout(Duration::from_millis(500)) {
                    Ok(first) => {
                        apply_msg(
                            &mut store,
                            &mut ns_ok,
                            &mut pod_ok,
                            &mut np_ok,
                            &mut cnp_ok,
                            first,
                        );
                        while let Ok(more) = rx.try_recv() {
                            apply_msg(
                                &mut store,
                                &mut ns_ok,
                                &mut pod_ok,
                                &mut np_ok,
                                &mut cnp_ok,
                                more,
                            );
                        }
                        if ns_ok && pod_ok && np_ok && cnp_ok {
                            let next_tbl = proxy_core::compile_policy(&store.compile_snapshot());
                            match cur_tbl.as_ref() {
                                None => {
                                    if crate::netlink::apply_policy_table_v4(&mut sock, &next_tbl)
                                        .is_ok()
                                    {
                                        cur_tbl = Some(next_tbl);
                                    }
                                }
                                Some(prev) => {
                                    let ops = proxy_core::plan_policy_diff(prev, &next_tbl);
                                    if !ops.is_empty() {
                                        let ok = crate::netlink::apply_policy_ops_v4(&mut sock, &ops)
                                            .is_ok()
                                            || crate::netlink::apply_policy_table_v4(
                                                &mut sock, &next_tbl,
                                            )
                                            .is_ok();
                                        if ok {
                                            cur_tbl = Some(next_tbl);
                                        }
                                    }
                                }
                            }
                            let next_v6 = proxy_core::compile_policy_v6(&store.compile_snapshot_v6());
                            match cur_tbl_v6.as_ref() {
                                None => {
                                    if crate::netlink::apply_policy_table_v6(&mut sock, &next_v6)
                                        .is_ok()
                                    {
                                        cur_tbl_v6 = Some(next_v6);
                                    }
                                }
                                Some(prev6) => {
                                    let ops6 = proxy_core::plan_policy_diff_v6(prev6, &next_v6);
                                    if !ops6.is_empty() {
                                        let ok = crate::netlink::apply_policy_ops_v6(&mut sock, &ops6)
                                            .is_ok()
                                            || crate::netlink::apply_policy_table_v6(
                                                &mut sock, &next_v6,
                                            )
                                            .is_ok();
                                        if ok {
                                            cur_tbl_v6 = Some(next_v6);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    Err(mpsc::RecvTimeoutError::Timeout) => continue,
                    Err(mpsc::RecvTimeoutError::Disconnected) => break,
                }
            }
        })
        .map(|_| ())
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn chunked_reader_handles_split_and_multi_line_chunks() {
        let wire = b"9\r\n{\"a\":1}\n{\r\na\r\n\"b\":2}\n{\"c\r\n5\r\n\":3}\n\r\n0\r\n\r\n";
        let mut rd = BufReader::new(ChunkedReader::new(BufReader::new(&wire[..])));
        let mut lines = Vec::new();
        loop {
            let mut s = String::new();
            if rd.read_line(&mut s).unwrap() == 0 {
                break;
            }
            lines.push(s.trim().to_string());
        }
        assert_eq!(lines, vec!["{\"a\":1}", "{\"b\":2}", "{\"c\":3}"]);
    }

    #[test]
    fn k8s_store_compiles_udp_affinity_and_locality() {
        let mut store = K8sStore::new(
            "node-a".into(),
            parse_ipv4_cidr("10.244.0.0/16").unwrap(),
            parse_ipv4_cidr("10.96.0.0/12").unwrap(),
        );
        let svc: K8sService = serde_json::from_str(
            r#"{
                "metadata": {"name": "dns", "namespace": "default"},
                "spec": {
                    "clusterIP": "10.96.0.53",
                    "sessionAffinity": "ClientIP",
                    "sessionAffinityConfig": {"clientIP": {"timeoutSeconds": 600}},
                    "ports": [{"name": "dns-udp", "protocol": "UDP", "port": 53}]
                }
            }"#,
        )
        .unwrap();
        let slice: K8sEndpointSlice = serde_json::from_str(
            r#"{
                "metadata": {
                    "name": "dns-abc",
                    "namespace": "default",
                    "labels": {"kubernetes.io/service-name": "dns"}
                },
                "addressType": "IPv4",
                "ports": [{"name": "dns-udp", "protocol": "UDP", "port": 5353}],
                "endpoints": [
                    {"addresses": ["10.244.0.10"], "nodeName": "node-a", "conditions": {"ready": true}},
                    {"addresses": ["10.244.0.11"], "nodeName": "node-b", "conditions": {"ready": false}}
                ]
            }"#,
        )
        .unwrap();

        store.apply_msg(WatchMsg::ServicesReset(vec![svc]));
        store.apply_msg(WatchMsg::SlicesReset(vec![slice]));
        assert!(store.is_ready());

        let snap = store.to_snapshot();
        assert_eq!(snap.services.len(), 1);
        let s = &snap.services[0];
        assert_eq!(s.key.proto, Proto::Udp);
        assert_eq!(s.key.port, 53);
        assert_eq!(s.session_affinity, SessionAffinity::ClientIp(600));
        assert_eq!(s.endpoints.len(), 2);
        assert!(s.endpoints[0].ready && s.endpoints[0].is_local);
        assert!(!s.endpoints[1].ready && !s.endpoints[1].is_local);
    }

    #[test]
    fn kep1669_serving_terminating_fallback_dual_stack_and_nodeport() {
        let mut store = K8sStore::new(
            "node-a".into(),
            parse_ipv4_cidr("10.244.0.0/16").unwrap(),
            parse_ipv4_cidr("10.96.0.0/12").unwrap(),
        );
        let svc: K8sService = serde_json::from_str(
            r#"{
                "metadata": {"name": "web", "namespace": "default"},
                "spec": {
                    "clusterIP": "fd00:10:96::10",
                    "clusterIPs": ["fd00:10:96::10", "10.96.0.10"],
                    "externalTrafficPolicy": "Local",
                    "internalTrafficPolicy": "Cluster",
                    "ports": [{"name": "http", "protocol": "TCP", "port": 80, "nodePort": 30080}]
                },
                "status": {
                    "loadBalancer": {
                        "ingress": [
                            {"ip": "203.0.113.10", "ipMode": "VIP"},
                            {"ip": "2001:db8::10", "ipMode": "VIP"}
                        ]
                    }
                }
            }"#,
        )
        .unwrap();
        // Local pod is terminating+serving; another local pod is terminating+not-serving;
        // remote pod on node-b is ready.
        let slice_v4: K8sEndpointSlice = serde_json::from_str(
            r#"{
                "metadata": {
                    "name": "web-v4",
                    "namespace": "default",
                    "labels": {"kubernetes.io/service-name": "web"}
                },
                "addressType": "IPv4",
                "ports": [{"name": "http", "protocol": "TCP", "port": 8080}],
                "endpoints": [
                    {"addresses": ["10.244.0.1"], "nodeName": "node-a", "conditions": {"ready": false, "serving": true, "terminating": true}},
                    {"addresses": ["10.244.0.2"], "nodeName": "node-a", "conditions": {"ready": false, "serving": false, "terminating": true}},
                    {"addresses": ["10.244.0.3"], "nodeName": "node-a", "conditions": {"ready": false, "terminating": true}},
                    {"addresses": ["10.244.1.1"], "nodeName": "node-b", "conditions": {"ready": true, "serving": true, "terminating": false}}
                ]
            }"#,
        )
        .unwrap();
        let slice_v6: K8sEndpointSlice = serde_json::from_str(
            r#"{
                "metadata": {
                    "name": "web-v6",
                    "namespace": "default",
                    "labels": {"kubernetes.io/service-name": "web"}
                },
                "addressType": "IPv6",
                "ports": [{"name": "http", "protocol": "TCP", "port": 8080}],
                "endpoints": [
                    {"addresses": ["fd00:244::1"], "nodeName": "node-a", "conditions": {"ready": false, "serving": true, "terminating": true}},
                    {"addresses": ["fd00:244::2"], "nodeName": "node-a", "conditions": {"ready": false, "serving": false, "terminating": true}},
                    {"addresses": ["fd00:244::3"], "nodeName": "node-a", "conditions": {"ready": false, "terminating": true}},
                    {"addresses": ["fd00:244:1::1"], "nodeName": "node-b", "conditions": {"ready": true, "serving": true, "terminating": false}}
                ]
            }"#,
        )
        .unwrap();

        store.apply_msg(WatchMsg::ServicesReset(vec![svc]));
        store.apply_msg(WatchMsg::SlicesReset(vec![slice_v4, slice_v6]));

        // IPv4 (even with IPv6-primary clusterIP!): Cluster path picks ONLY ready remote pod;
        // Local path falls back ONLY to local serving+terminating pod (10.244.0.1), never .2 or .3.
        let snap = store.to_snapshot();
        assert_eq!(snap.services.len(), 2); // ClusterIP + VIP LB ingress
        let eps = &snap.services[0].endpoints;
        let cluster_sel = proxy_core::select_endpoints_slice(eps, TrafficPolicy::Cluster);
        assert_eq!(
            cluster_sel.iter().map(|e| e.ip).collect::<Vec<_>>(),
            vec![u32::from("10.244.1.1".parse::<Ipv4Addr>().unwrap())]
        );
        let local_sel = proxy_core::select_endpoints_slice(eps, TrafficPolicy::Local);
        assert_eq!(
            local_sel.iter().map(|e| e.ip).collect::<Vec<_>>(),
            vec![u32::from("10.244.0.1".parse::<Ipv4Addr>().unwrap())]
        );

        // IPv4 NodePort (externalTrafficPolicy: Local) falls back to local serving+terminating only.
        let nps = store.to_nodeports();
        assert_eq!(nps.len(), 1);
        assert_eq!(
            nps[0].endpoints,
            vec![(u32::from("10.244.0.1".parse::<Ipv4Addr>().unwrap()), 8080)]
        );

        // IPv6: ClusterIP (internalTrafficPolicy: Cluster) picks remote ready pod;
        // LB VIP (externalTrafficPolicy: Local) falls back to local serving+terminating pod.
        let v6s = store.to_v6_services();
        assert_eq!(v6s.len(), 2);
        let cip_v6 = "fd00:10:96::10".parse::<std::net::Ipv6Addr>().unwrap().octets();
        let lb_v6 = "2001:db8::10".parse::<std::net::Ipv6Addr>().unwrap().octets();
        let ep_local_v6 = "fd00:244::1".parse::<std::net::Ipv6Addr>().unwrap().octets();
        let ep_remote_v6 = "fd00:244:1::1".parse::<std::net::Ipv6Addr>().unwrap().octets();
        let cip_entry = v6s.iter().find(|e| e.vip == cip_v6).unwrap();
        let lb_entry = v6s.iter().find(|e| e.vip == lb_v6).unwrap();
        assert_eq!(cip_entry.endpoints, vec![(ep_remote_v6, 8080)]);
        assert_eq!(lb_entry.endpoints, vec![(ep_remote_v6, 8080)]);
        assert_eq!(lb_entry.endpoints_ext, vec![(ep_local_v6, 8080)]);
    }

    #[test]
    fn kep1860_ip_mode_proxy_skipped_vip_and_default_programmed_dual_stack() {
        let mut store = K8sStore::new(
            "node-a".into(),
            parse_ipv4_cidr("10.244.0.0/16").unwrap(),
            parse_ipv4_cidr("10.96.0.0/12").unwrap(),
        );
        let svc: K8sService = serde_json::from_str(
            r#"{
                "metadata": {"name": "lb", "namespace": "default"},
                "spec": {
                    "clusterIP": "10.96.0.20",
                    "clusterIPs": ["10.96.0.20", "fd00:10:96::20"],
                    "ports": [{"protocol": "TCP", "port": 443}]
                },
                "status": {
                    "loadBalancer": {
                        "ingress": [
                            {"ip": "198.51.100.1"},
                            {"ip": "198.51.100.2", "ipMode": "VIP"},
                            {"ip": "198.51.100.3", "ipMode": "Proxy"},
                            {"ip": "2001:db8::1"},
                            {"ip": "2001:db8::2", "ipMode": "VIP"},
                            {"ip": "2001:db8::3", "ipMode": "Proxy"}
                        ]
                    }
                }
            }"#,
        )
        .unwrap();
        store.apply_msg(WatchMsg::ServicesReset(vec![svc]));
        store.apply_msg(WatchMsg::SlicesReset(vec![]));

        let v4_vips: Vec<u32> = store.to_snapshot().services.iter().map(|s| s.key.vip).collect();
        assert!(v4_vips.contains(&u32::from("10.96.0.20".parse::<Ipv4Addr>().unwrap())));
        assert!(v4_vips.contains(&u32::from("198.51.100.1".parse::<Ipv4Addr>().unwrap())));
        assert!(v4_vips.contains(&u32::from("198.51.100.2".parse::<Ipv4Addr>().unwrap())));
        assert!(!v4_vips.contains(&u32::from("198.51.100.3".parse::<Ipv4Addr>().unwrap())));
        assert_eq!(v4_vips.len(), 3);

        let v6_vips: Vec<[u8; 16]> = store.to_v6_services().iter().map(|s| s.vip).collect();
        assert!(v6_vips.contains(&"fd00:10:96::20".parse::<std::net::Ipv6Addr>().unwrap().octets()));
        assert!(v6_vips.contains(&"2001:db8::1".parse::<std::net::Ipv6Addr>().unwrap().octets()));
        assert!(v6_vips.contains(&"2001:db8::2".parse::<std::net::Ipv6Addr>().unwrap().octets()));
        assert!(!v6_vips.contains(&"2001:db8::3".parse::<std::net::Ipv6Addr>().unwrap().octets()));
        assert_eq!(v6_vips.len(), 3);
    }

    #[test]
    fn kep2433_4444_3015_topology_cascade_and_fallbacks_dual_stack() {
        let svc: K8sService = serde_json::from_str(
            r#"{
                "metadata": {"name": "app", "namespace": "default"},
                "spec": {
                    "clusterIP": "10.96.0.30",
                    "clusterIPs": ["10.96.0.30", "fd00:10:96::30"],
                    "externalTrafficPolicy": "Cluster",
                    "internalTrafficPolicy": "Cluster",
                    "ports": [{"name": "http", "protocol": "TCP", "port": 80, "nodePort": 30090}]
                }
            }"#,
        )
        .unwrap();
        // Ready endpoints all have both forNodes and forZones (KEP-3015 PreferSameNode).
        let slice_v4: K8sEndpointSlice = serde_json::from_str(
            r#"{
                "metadata": {
                    "name": "app-v4",
                    "namespace": "default",
                    "labels": {"kubernetes.io/service-name": "app"}
                },
                "addressType": "IPv4",
                "ports": [{"name": "http", "protocol": "TCP", "port": 8080}],
                "endpoints": [
                    {"addresses": ["10.244.0.1"], "nodeName": "node-a", "conditions": {"ready": true}, "hints": {"forNodes": [{"name": "node-a"}], "forZones": [{"name": "zone-a"}]}},
                    {"addresses": ["10.244.0.2"], "nodeName": "node-b", "conditions": {"ready": true}, "hints": {"forNodes": [{"name": "node-b"}], "forZones": [{"name": "zone-a"}]}},
                    {"addresses": ["10.244.1.1"], "nodeName": "node-c", "conditions": {"ready": true}, "hints": {"forNodes": [{"name": "node-c"}], "forZones": [{"name": "zone-b"}]}}
                ]
            }"#,
        )
        .unwrap();
        let slice_v6: K8sEndpointSlice = serde_json::from_str(
            r#"{
                "metadata": {
                    "name": "app-v6",
                    "namespace": "default",
                    "labels": {"kubernetes.io/service-name": "app"}
                },
                "addressType": "IPv6",
                "ports": [{"name": "http", "protocol": "TCP", "port": 8080}],
                "endpoints": [
                    {"addresses": ["fd00:244::1"], "nodeName": "node-a", "conditions": {"ready": true}, "hints": {"forNodes": [{"name": "node-a"}], "forZones": [{"name": "zone-a"}]}},
                    {"addresses": ["fd00:244::2"], "nodeName": "node-b", "conditions": {"ready": true}, "hints": {"forNodes": [{"name": "node-b"}], "forZones": [{"name": "zone-a"}]}},
                    {"addresses": ["fd00:244:1::1"], "nodeName": "node-c", "conditions": {"ready": true}, "hints": {"forNodes": [{"name": "node-c"}], "forZones": [{"name": "zone-b"}]}}
                ]
            }"#,
        )
        .unwrap();

        let ip4 = |s: &str| u32::from(s.parse::<Ipv4Addr>().unwrap());
        let ip6 = |s: &str| s.parse::<std::net::Ipv6Addr>().unwrap().octets();

        // Tier 1 (PreferSameNode): node-a in zone-a selects ONLY node-a's endpoint.
        let mut s_node_a = K8sStore::new(
            "node-a".into(),
            parse_ipv4_cidr("10.244.0.0/16").unwrap(),
            parse_ipv4_cidr("10.96.0.0/12").unwrap(),
        )
        .with_node_zone("zone-a".into());
        s_node_a.apply_msg(WatchMsg::ServicesReset(vec![svc.clone()]));
        s_node_a.apply_msg(WatchMsg::SlicesReset(vec![slice_v4.clone(), slice_v6.clone()]));
        assert_eq!(
            s_node_a.to_snapshot().services[0].endpoints.iter().map(|e| e.ip).collect::<Vec<_>>(),
            vec![ip4("10.244.0.1")]
        );
        assert_eq!(s_node_a.to_nodeports()[0].endpoints, vec![(ip4("10.244.0.1"), 8080)]);
        assert_eq!(s_node_a.to_v6_services()[0].endpoints, vec![(ip6("fd00:244::1"), 8080)]);

        // Tier 2 (PreferSameNode -> PreferSameZone fallback): node-x in zone-a has no node hint,
        // so falls back to zone-a (.1 and .2), excluding zone-b (.1.1).
        let mut s_zone_a = K8sStore::new(
            "node-x".into(),
            parse_ipv4_cidr("10.244.0.0/16").unwrap(),
            parse_ipv4_cidr("10.96.0.0/12").unwrap(),
        )
        .with_node_zone("zone-a".into());
        s_zone_a.apply_msg(WatchMsg::ServicesReset(vec![svc.clone()]));
        s_zone_a.apply_msg(WatchMsg::SlicesReset(vec![slice_v4.clone(), slice_v6.clone()]));
        assert_eq!(
            s_zone_a.to_snapshot().services[0].endpoints.iter().map(|e| e.ip).collect::<Vec<_>>(),
            vec![ip4("10.244.0.1"), ip4("10.244.0.2")]
        );
        assert_eq!(
            s_zone_a.to_nodeports()[0].endpoints,
            vec![(ip4("10.244.0.1"), 8080), (ip4("10.244.0.2"), 8080)]
        );
        assert_eq!(
            s_zone_a.to_v6_services()[0].endpoints,
            vec![(ip6("fd00:244::1"), 8080), (ip6("fd00:244::2"), 8080)]
        );

        // Tier 3 (Cluster fallback): node-z in zone-c has neither node nor zone hints -> all 3 endpoints.
        let mut s_zone_c = K8sStore::new(
            "node-z".into(),
            parse_ipv4_cidr("10.244.0.0/16").unwrap(),
            parse_ipv4_cidr("10.96.0.0/12").unwrap(),
        )
        .with_node_zone("zone-c".into());
        s_zone_c.apply_msg(WatchMsg::ServicesReset(vec![svc.clone()]));
        s_zone_c.apply_msg(WatchMsg::SlicesReset(vec![slice_v4, slice_v6]));
        assert_eq!(s_zone_c.to_snapshot().services[0].endpoints.len(), 3);
        assert_eq!(s_zone_c.to_v6_services()[0].endpoints.len(), 3);

        // Partial hints safeguard (KEP-2433): if ANY ready endpoint lacks hints, ignore hints completely.
        let partial_v4: K8sEndpointSlice = serde_json::from_str(
            r#"{
                "metadata": {
                    "name": "app-v4-partial",
                    "namespace": "default",
                    "labels": {"kubernetes.io/service-name": "app"}
                },
                "addressType": "IPv4",
                "ports": [{"name": "http", "protocol": "TCP", "port": 8080}],
                "endpoints": [
                    {"addresses": ["10.244.0.1"], "nodeName": "node-a", "conditions": {"ready": true}, "hints": {"forZones": [{"name": "zone-a"}]}},
                    {"addresses": ["10.244.1.1"], "nodeName": "node-c", "conditions": {"ready": true}}
                ]
            }"#,
        )
        .unwrap();
        let mut s_partial = K8sStore::new(
            "node-a".into(),
            parse_ipv4_cidr("10.244.0.0/16").unwrap(),
            parse_ipv4_cidr("10.96.0.0/12").unwrap(),
        )
        .with_node_zone("zone-a".into());
        s_partial.apply_msg(WatchMsg::ServicesReset(vec![svc]));
        s_partial.apply_msg(WatchMsg::SlicesReset(vec![partial_v4]));
        assert_eq!(
            s_partial.to_snapshot().services[0].endpoints.iter().map(|e| e.ip).collect::<Vec<_>>(),
            vec![ip4("10.244.0.1"), ip4("10.244.1.1")]
        );
    }

    #[test]
    fn kep2447_service_proxy_name_and_headless_filtering_dual_stack() {
        let svcs: Vec<K8sService> = serde_json::from_str(
            r#"[
                {
                    "metadata": {"name": "default-svc", "namespace": "default"},
                    "spec": {"clusterIP": "10.96.0.41", "clusterIPs": ["10.96.0.41", "fd00:10:96::41"], "ports": [{"protocol": "TCP", "port": 80, "nodePort": 30041}]}
                },
                {
                    "metadata": {"name": "custom-svc", "namespace": "default", "labels": {"service.kubernetes.io/service-proxy-name": "my-proxy"}},
                    "spec": {"clusterIP": "10.96.0.42", "clusterIPs": ["10.96.0.42", "fd00:10:96::42"], "ports": [{"protocol": "TCP", "port": 80, "nodePort": 30042}]}
                },
                {
                    "metadata": {"name": "headless-svc", "namespace": "default", "labels": {"service.kubernetes.io/headless": ""}},
                    "spec": {"clusterIP": "10.96.0.43", "clusterIPs": ["10.96.0.43", "fd00:10:96::43"], "ports": [{"protocol": "TCP", "port": 80, "nodePort": 30043}]}
                }
            ]"#,
        )
        .unwrap();

        // Default proxy name ("") proxies ONLY default-svc.
        let mut default_store = K8sStore::new(
            "node-a".into(),
            parse_ipv4_cidr("10.244.0.0/16").unwrap(),
            parse_ipv4_cidr("10.96.0.0/12").unwrap(),
        );
        default_store.apply_msg(WatchMsg::ServicesReset(svcs.clone()));
        default_store.apply_msg(WatchMsg::SlicesReset(vec![]));
        assert_eq!(default_store.to_snapshot().services.len(), 1);
        assert_eq!(default_store.to_v6_services().len(), 1);
        assert_eq!(default_store.to_nodeports().len(), 1);
        assert_eq!(default_store.to_nodeports()[0].node_port, 30041);

        // Custom proxy name ("my-proxy") proxies ONLY custom-svc.
        let mut custom_store = K8sStore::new(
            "node-a".into(),
            parse_ipv4_cidr("10.244.0.0/16").unwrap(),
            parse_ipv4_cidr("10.96.0.0/12").unwrap(),
        )
        .with_service_proxy_name("my-proxy".into());
        custom_store.apply_msg(WatchMsg::ServicesReset(svcs));
        custom_store.apply_msg(WatchMsg::SlicesReset(vec![]));
        assert_eq!(custom_store.to_snapshot().services.len(), 1);
        assert_eq!(custom_store.to_v6_services().len(), 1);
        assert_eq!(custom_store.to_nodeports().len(), 1);
        assert_eq!(custom_store.to_nodeports()[0].node_port, 30042);
    }

    #[test]
    fn kep3836_health_check_node_port_dual_stack_and_http_server() {
        // Pick a free ephemeral port for live HTTP probe verification.
        let probe_port = TcpListener::bind(("127.0.0.1", 0))
            .unwrap()
            .local_addr()
            .unwrap()
            .port();
        let svc: K8sService = serde_json::from_str(&format!(
            r#"{{
                "metadata": {{"name": "hc-svc", "namespace": "default"}},
                "spec": {{
                    "clusterIP": "10.96.0.50",
                    "externalTrafficPolicy": "Local",
                    "healthCheckNodePort": {probe_port},
                    "ports": [{{"protocol": "TCP", "port": 80}}]
                }}
            }}"#
        ))
        .unwrap();
        // Only a terminating+serving local endpoint -> healthCheckNodePort MUST report 0 (503).
        let term_slice: K8sEndpointSlice = serde_json::from_str(
            r#"{
                "metadata": {"name": "hc-v4", "namespace": "default", "labels": {"kubernetes.io/service-name": "hc-svc"}},
                "addressType": "IPv4",
                "ports": [{"protocol": "TCP", "port": 8080}],
                "endpoints": [
                    {"addresses": ["10.244.0.1"], "nodeName": "node-a", "conditions": {"ready": false, "serving": true, "terminating": true}}
                ]
            }"#,
        )
        .unwrap();

        let mut store = K8sStore::new(
            "node-a".into(),
            parse_ipv4_cidr("10.244.0.0/16").unwrap(),
            parse_ipv4_cidr("10.96.0.0/12").unwrap(),
        );
        store.apply_msg(WatchMsg::ServicesReset(vec![svc]));
        store.apply_msg(WatchMsg::SlicesReset(vec![term_slice]));

        let hcs = store.to_health_checks();
        assert_eq!(hcs.len(), 1);
        assert_eq!(hcs[0].local_endpoints, 0);

        let mut mgr = HealthCheckManager::new();
        mgr.sync(&hcs);
        let http_get = |port: u16| -> String {
            let mut s = TcpStream::connect(("127.0.0.1", port)).unwrap();
            s.write_all(b"GET / HTTP/1.1\r\nHost: localhost\r\n\r\n").unwrap();
            let mut out = String::new();
            s.read_to_string(&mut out).unwrap();
            out
        };
        let r503 = http_get(probe_port);
        assert!(r503.starts_with("HTTP/1.1 503 Service Unavailable"), "got: {r503}");
        assert!(r503.contains("\"localEndpoints\":0"), "got: {r503}");

        // Add a ready IPv6 local endpoint -> dual-stack count becomes 1 -> HTTP 200 OK.
        let ready_v6: K8sEndpointSlice = serde_json::from_str(
            r#"{
                "metadata": {"name": "hc-v6", "namespace": "default", "labels": {"kubernetes.io/service-name": "hc-svc"}},
                "addressType": "IPv6",
                "ports": [{"protocol": "TCP", "port": 8080}],
                "endpoints": [
                    {"addresses": ["fd00:244::1"], "nodeName": "node-a", "conditions": {"ready": true}}
                ]
            }"#,
        )
        .unwrap();
        store.apply_msg(WatchMsg::SliceEvent("ADDED".into(), ready_v6));
        mgr.sync(&store.to_health_checks());
        let r200 = http_get(probe_port);
        assert!(r200.starts_with("HTTP/1.1 200 OK"), "got: {r200}");
        assert!(r200.contains("\"localEndpoints\":1"), "got: {r200}");
    }

    #[test]
    fn health_check_poll_loop_serves_many_ports_and_isolates_slow_clients() {
        // Pick 16 disjoint non-ephemeral ports directly (no temporary bind/drop guards that
        // parallel tests calling Command::new() could briefly inherit across fork/exec).
        let base = 20_000u16 + ((std::process::id() as u16) % 500) * 20;
        let ports: Vec<u16> = (base..base + 16).collect();

        let entries: Vec<HealthCheckEntry> = ports
            .iter()
            .enumerate()
            .map(|(i, &port)| HealthCheckEntry {
                port,
                namespace: "default".into(),
                name: format!("lb-{i}"),
                local_endpoints: i % 2,
            })
            .collect();

        let mut mgr = HealthCheckManager::new();
        mgr.sync(&entries);

        // Open a stalled slowloris client on port 0 that never sends HTTP request bytes.
        let _stalled = TcpStream::connect(("127.0.0.1", ports[0])).unwrap();

        // Every other port must still respond immediately without blocking!
        for (i, &port) in ports.iter().enumerate().skip(1) {
            let mut s = TcpStream::connect(("127.0.0.1", port)).unwrap();
            s.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
            if i == 1 {
                let big_hdr = format!(
                    "GET /healthz HTTP/1.1\r\nHost: localhost\r\nX-Pad: {}\r\n",
                    "a".repeat(1024)
                );
                s.write_all(big_hdr.as_bytes()).unwrap();
                s.write_all(b"\r\n").unwrap();
            } else {
                s.write_all(b"GET /healthz HTTP/1.1\r\nHost: localhost\r\n\r\n")
                    .unwrap();
            }
            let mut resp = String::new();
            s.read_to_string(&mut resp).unwrap();
            if i % 2 == 1 {
                assert!(resp.starts_with("HTTP/1.1 200 OK"), "port {port}: {resp}");
                assert!(resp.contains("\"localEndpoints\":1"));
            } else {
                assert!(
                    resp.starts_with("HTTP/1.1 503 Service Unavailable"),
                    "port {port}: {resp}"
                );
                assert!(resp.contains("\"localEndpoints\":0"));
            }
        }

        // Removing all entries closes all listeners cleanly.
        mgr.sync(&[]);
        let closed = (0..50).any(|_| {
            if TcpStream::connect(("127.0.0.1", ports[1])).is_err() {
                true
            } else {
                std::thread::sleep(std::time::Duration::from_millis(10));
                false
            }
        });
        assert!(closed, "port {} listener did not close after sync(&[])", ports[1]);
    }

    #[test]
    fn kep3866_dual_stack_masq_no_ep_drop_and_nodeports() {
        let svcs: Vec<K8sService> = serde_json::from_str(
            r#"[
                {
                    "metadata": {"name": "cluster-lb", "namespace": "default"},
                    "spec": {
                        "clusterIP": "10.96.0.60",
                        "clusterIPs": ["10.96.0.60", "fd00:10:96::60"],
                        "externalTrafficPolicy": "Cluster",
                        "internalTrafficPolicy": "Cluster",
                        "ports": [{"protocol": "TCP", "port": 80, "nodePort": 30060}]
                    },
                    "status": {"loadBalancer": {"ingress": [{"ip": "198.51.100.60"}, {"ip": "2001:db8::60"}]}}
                },
                {
                    "metadata": {"name": "local-lb", "namespace": "default"},
                    "spec": {
                        "clusterIP": "10.96.0.61",
                        "clusterIPs": ["10.96.0.61", "fd00:10:96::61"],
                        "externalTrafficPolicy": "Local",
                        "internalTrafficPolicy": "Local",
                        "ports": [{"protocol": "TCP", "port": 80, "nodePort": 30061}]
                    },
                    "status": {"loadBalancer": {"ingress": [{"ip": "198.51.100.61"}, {"ip": "2001:db8::61"}]}}
                }
            ]"#,
        )
        .unwrap();
        let mut store = K8sStore::new(
            "node-a".into(),
            parse_ipv4_cidr("10.244.0.0/16").unwrap(),
            parse_ipv4_cidr("10.96.0.0/12").unwrap(),
        );
        store.apply_msg(WatchMsg::ServicesReset(svcs));
        store.apply_msg(WatchMsg::SlicesReset(vec![]));

        let ip4 = |s: &str| u32::from(s.parse::<Ipv4Addr>().unwrap());
        let ip6 = |s: &str| s.parse::<std::net::Ipv6Addr>().unwrap().octets();

        // IPv4 masq VIPs: includes Cluster LB VIP (.60) + both ClusterIPs, excludes Local LB VIP (.61).
        let masq4 = store.to_ext_masq_vips_v4();
        assert!(masq4.contains(&(ip4("198.51.100.60"), Proto::Tcp, 80)));
        assert!(masq4.contains(&(ip4("10.96.0.60"), Proto::Tcp, 80)));
        assert!(masq4.contains(&(ip4("10.96.0.61"), Proto::Tcp, 80)));
        assert!(!masq4.contains(&(ip4("198.51.100.61"), Proto::Tcp, 80)));

        // IPv6 entries: Cluster LB VIP sets masq_external=true, drop_on_no_ep=false;
        // Local LB VIP & Local ClusterIP set masq_external=false, drop_on_no_ep=true.
        let v6s = store.to_v6_services();
        let c_lb = v6s.iter().find(|e| e.vip == ip6("2001:db8::60")).unwrap();
        assert!(c_lb.masq_external && !c_lb.drop_on_no_ep);
        let l_lb = v6s.iter().find(|e| e.vip == ip6("2001:db8::61")).unwrap();
        assert!(!l_lb.masq_external && l_lb.drop_on_no_ep);
        let l_cip = v6s.iter().find(|e| e.vip == ip6("fd00:10:96::61")).unwrap();
        assert!(!l_cip.masq_external && l_cip.drop_on_no_ep);

        // IPv6 NodePorts preserve external_policy (Cluster vs Local).
        let np6 = store.to_nodeports_v6();
        assert_eq!(np6.len(), 2);
        assert_eq!(np6.iter().find(|n| n.node_port == 30060).unwrap().external_policy, TrafficPolicy::Cluster);
        assert_eq!(np6.iter().find(|n| n.node_port == 30061).unwrap().external_policy, TrafficPolicy::Local);
    }

    #[test]
    fn ipv6_load_balancer_source_ranges_parsed_only_for_external_vips() {
        let svc: K8sService = serde_json::from_str(
            r#"{
                "metadata": {"name": "fw-v6", "namespace": "default"},
                "spec": {
                    "clusterIP": "fd00:10:96::70",
                    "clusterIPs": ["fd00:10:96::70"],
                    "loadBalancerSourceRanges": ["2001:db8:1::/48", "10.0.0.0/8"],
                    "ports": [{"protocol": "TCP", "port": 80}]
                },
                "status": {"loadBalancer": {"ingress": [{"ip": "2001:db8::70"}]}}
            }"#,
        )
        .unwrap();
        let mut store = K8sStore::new(
            "node-a".into(),
            parse_ipv4_cidr("10.244.0.0/16").unwrap(),
            parse_ipv4_cidr("10.96.0.0/12").unwrap(),
        );
        store.apply_msg(WatchMsg::ServicesReset(vec![svc]));
        store.apply_msg(WatchMsg::SlicesReset(vec![]));

        let v6s = store.to_v6_services();
        let cip = v6s.iter().find(|e| e.vip == "fd00:10:96::70".parse::<std::net::Ipv6Addr>().unwrap().octets()).unwrap();
        let lb = v6s.iter().find(|e| e.vip == "2001:db8::70".parse::<std::net::Ipv6Addr>().unwrap().octets()).unwrap();
        assert!(cip.source_ranges.is_empty());
        assert_eq!(lb.source_ranges.len(), 1);
        assert_eq!(
            lb.source_ranges[0],
            (
                "2001:db8:1::".parse::<std::net::Ipv6Addr>().unwrap().octets(),
                "2001:db8:1:ffff:ffff:ffff:ffff:ffff".parse::<std::net::Ipv6Addr>().unwrap().octets(),
            )
        );
    }

    #[test]
    fn parse_kubeconfig_supports_ca_file_ca_data_token_and_token_file() {
        let kc_sa = r#"
apiVersion: v1
kind: Config
clusters:
- cluster:
    certificate-authority: /var/run/secrets/kubernetes.io/serviceaccount/ca.crt
    server: https://xproxy-multi-control-plane:6443
  name: default
users:
- name: default
  user:
    tokenFile: /var/run/secrets/kubernetes.io/serviceaccount/token
"#;
        let cfg = parse_kubeconfig(kc_sa).unwrap();
        assert_eq!(cfg.api_server, "https://xproxy-multi-control-plane:6443");
        assert_eq!(
            cfg.ca_cert_path.as_deref(),
            Some("/var/run/secrets/kubernetes.io/serviceaccount/ca.crt")
        );
        assert!(cfg.ca_cert_pem.is_none());
        assert_eq!(
            cfg.token_file.as_deref(),
            Some("/var/run/secrets/kubernetes.io/serviceaccount/token")
        );

        let kc_inline = r#"
clusters:
- cluster:
    certificate-authority-data: LS0tLS1CRUdJTiBDRVJUSUZJQ0FURS0tLS0tCg==
    server: "https://10.0.0.1:6443"
users:
- user:
    token: "secret-tok"
"#;
        let cfg2 = parse_kubeconfig(kc_inline).unwrap();
        assert_eq!(cfg2.api_server, "https://10.0.0.1:6443");
        assert_eq!(
            String::from_utf8(cfg2.ca_cert_pem.unwrap()).unwrap(),
            "-----BEGIN CERTIFICATE-----\n"
        );
        assert_eq!(cfg2.bearer_token.as_deref(), Some("secret-tok"));
    }

    #[test]
    fn parse_kubeconfig_resolves_current_context_and_client_mtls() {
        let multi = r#"
apiVersion: v1
kind: Config
current-context: prod
clusters:
- name: dev
  cluster:
    server: https://dev.internal:6443
    certificate-authority: /etc/dev/ca.crt
- name: prod
  cluster:
    server: https://prod.internal:6443
    certificate-authority-data: LS0tLS1CRUdJTiBDRVJUSUZJQ0FURS0tLS0tCg==
contexts:
- name: dev
  context:
    cluster: dev
    user: dev-user
- name: prod
  context:
    cluster: prod
    user: prod-mtls
users:
- name: dev-user
  user:
    exec:
      command: gke-gcloud-auth-plugin
      args:
      - --use-application-default
      env:
      - name: FOO
        value: bar
    token: dev-tok
- name: prod-mtls
  user:
    client-certificate-data: Q0VSVF9QRU0=
    client-key-data: S0VZX1BFTQ==
"#;
        let cfg = parse_kubeconfig(multi).unwrap();
        assert_eq!(cfg.api_server, "https://prod.internal:6443");
        assert_eq!(
            String::from_utf8(cfg.ca_cert_pem.unwrap()).unwrap(),
            "-----BEGIN CERTIFICATE-----\n"
        );
        assert_eq!(
            String::from_utf8(cfg.client_cert_pem.unwrap()).unwrap(),
            "CERT_PEM"
        );
        assert_eq!(
            String::from_utf8(cfg.client_key_pem.unwrap()).unwrap(),
            "KEY_PEM"
        );
        assert!(cfg.bearer_token.is_none());
    }

    #[test]
    fn list_paginated_follows_continue_tokens_and_preserves_rv() {
        let mut seen_paths = Vec::new();
        let (items, rv) = list_paginated_with::<serde_json::Value, _>("/api/v1/services", |path| {
            seen_paths.push(path.to_string());
            if path.contains("continue=ab%2Bcd%2Fef%3D%3D") {
                Ok(br#"{"metadata":{"resourceVersion":"42"},"items":[{"id":3}]}"#.to_vec())
            } else {
                Ok(
                    br#"{"metadata":{"resourceVersion":"42","continue":"ab+cd/ef=="},"items":[{"id":1},{"id":2}]}"#
                        .to_vec(),
                )
            }
        })
        .unwrap();
        assert_eq!(
            seen_paths,
            vec![
                "/api/v1/services?limit=500",
                "/api/v1/services?limit=500&continue=ab%2Bcd%2Fef%3D%3D",
            ]
        );
        assert_eq!(items.len(), 3);
        assert_eq!(rv, "42");
    }

    #[test]
    fn parser_stress_malformed_kubeconfig_chunked_and_trigger_time() {
        // Malformed kubeconfigs must return Err, never panic.
        for bad in [
            "",
            "current-context: missing\nclusters:\n- name: a\n",
            "clusters:\n- cluster:\n    server: https://127.0.0.1:6443\n    certificate-authority-data: !!!notbase64!!!\n",
            "::::\n\t\t- - -\n\0\x01\x02",
        ] {
            let _ = parse_kubeconfig(bad);
        }

        // Malformed HTTP chunked streams must return Err/EOF cleanly, never panic.
        for bad_chunk in [
            b"ZZZZ\r\nhello\r\n" as &[u8],
            b"FFFFFFFFFFFFFFFF\r\nhi",
            b"5\r\nhi",
            b"\r\n\r\n",
            b"0\r\n",
        ] {
            let mut r = ChunkedReader::new(BufReader::new(io::Cursor::new(bad_chunk)));
            let mut out = Vec::new();
            let _ = r.read_to_end(&mut out);
        }

        // EndpointSlice trigger-time annotation feeds K8sStore::take_trigger_times().
        let mut store = K8sStore::new(
            "node-a".into(),
            Cidr { base: 0x0a_f4_00_00, size: 65536 },
            Cidr { base: 0x0a_60_00_00, size: 1 << 20 },
        );
        let sl: K8sEndpointSlice = serde_json::from_str(
            r#"{
              "metadata":{
                "name":"s1-abc",
                "namespace":"default",
                "labels":{"kubernetes.io/service-name":"s1"},
                "annotations":{"endpoints.kubernetes.io/last-change-trigger-time":"2026-12-11T00:00:00.250Z"}
              },
              "addressType":"IPv4",
              "ports":[{"port":80,"protocol":"TCP"}],
              "endpoints":[]
            }"#,
        )
        .unwrap();
        store.apply_msg(WatchMsg::SliceEvent("MODIFIED".into(), sl));
        assert_eq!(store.take_trigger_times(), vec![1_796_947_200_250]);
        assert!(store.take_trigger_times().is_empty());
    }

    #[test]
    fn exec_kubeconfig_credential_parses_token_and_mtls() {
        let payload = r#"{"apiVersion":"client.authentication.k8s.io/v1","kind":"ExecCredential","status":{"token":"gke-tok-123","clientCertificateData":"CERT","clientKeyData":"KEY"}}"#;
        let (tok, cert, key) = exec_kubeconfig_credential(
            "sh",
            &["-c".into(), format!("printf '%s' '{payload}'")],
            &[],
        )
        .unwrap();
        assert_eq!(tok.as_deref(), Some("gke-tok-123"));
        assert_eq!(cert.as_deref(), Some(b"CERT".as_slice()));
        assert_eq!(key.as_deref(), Some(b"KEY".as_slice()));
    }


    #[test]
    fn parse_kubeconfig_exec_auth_refreshes_token() {
        let kc = r#"
apiVersion: v1
kind: Config
current-context: gke
clusters:
- name: gke
  cluster:
    server: https://10.0.0.1:443
contexts:
- name: gke
  context:
    cluster: gke
    user: gke-user
users:
- name: gke-user
  user:
    exec:
      command: sh
      args:
      - -c
      - 'printf "{\"status\":{\"token\":\"%s\"}}" "$TEST_TOK"'
      env:
      - name: TEST_TOK
        value: fresh-exec-tok
"#;
        let cfg = parse_kubeconfig(kc).unwrap();
        assert_eq!(cfg.bearer_token.as_deref(), Some("fresh-exec-tok"));
        assert_eq!(read_bearer_token(&cfg).as_deref(), Some("fresh-exec-tok"));
    }
    #[test]
    fn policy_store_compiles_network_policy_and_cluster_network_policy() {
        let mut ps = PolicyStore::default();
        ps.pods.insert(
            "default/web".into(),
            PolicyPod {
                namespace: "default".into(),
                labels: BTreeMap::from([("app".into(), "web".into())]),
                ip_v4: Some(0x0a_f4_00_01),
                ip_v6: None,
                named_ports: BTreeMap::new(),
            },
        );
        ps.pods.insert(
            "default/client".into(),
            PolicyPod {
                namespace: "default".into(),
                labels: BTreeMap::from([("app".into(), "client".into())]),
                ip_v4: Some(0x0a_f4_00_02),
                ip_v6: None,
                named_ports: BTreeMap::new(),
            },
        );
        ps.network_policies.insert(
            "default/allow-http".into(),
            K8sNetworkPolicySpec {
                namespace: "default".into(),
                pod_selector: LabelSelector::from_labels(BTreeMap::from([("app".into(), "web".into())])),
                isolate_ingress: true,
                isolate_egress: false,
                allow_ingress: vec![(
                    PolicyPeer::Pods {
                        ns_selector: None,
                        pod_selector: LabelSelector::from_labels(BTreeMap::from([("app".into(), "client".into())])),
                    },
                    PolicyPortMatch::Range { proto: Proto::Tcp, start: 80, end: 80 },
                )],
                allow_egress: vec![],
            },
        );
        ps.cluster_policies.insert(
            "admin-block-ssh".into(),
            K8sClusterNetworkPolicySpec {
                tier: proxy_core::PolicyTier::Admin,
                priority: 10,
                subject_ns_selector: None,
                subject_selector: LabelSelector::from_labels(BTreeMap::from([("app".into(), "web".into())])),
                direction: proxy_core::PolicyDirection::Ingress,
                peer: PolicyPeer::Pods {
                    ns_selector: None,
                    pod_selector: LabelSelector::from_labels(BTreeMap::from([("app".into(), "client".into())])),
                },
                port: PolicyPortMatch::Range { proto: Proto::Tcp, start: 22, end: 22 },
                action: proxy_core::PolicyAction::Deny,
            },
        );
        let snap = ps.compile_snapshot();
        let tbl = proxy_core::compile_policy(&snap);
        let k80 = proxy_core::PolicyKey {
            dst_ip: 0x0a_f4_00_01,
            src_ip: 0x0a_f4_00_02,
            proto: Proto::Tcp,
            dst_port: 80,
        };
        let k22 = proxy_core::PolicyKey {
            dst_ip: 0x0a_f4_00_01,
            src_ip: 0x0a_f4_00_02,
            proto: Proto::Tcp,
            dst_port: 22,
        };
        assert_eq!(proxy_core::eval_policy_nft(&tbl, &k80), proxy_core::PolicyAction::Accept);
        assert_eq!(proxy_core::eval_policy_nft(&tbl, &k22), proxy_core::PolicyAction::Deny);
    }

    #[test]
    fn policy_store_ingests_pod_np_and_cnp_json() {
        let mut ps = PolicyStore::default();
        ps.apply_pod_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "web", "namespace": "default", "labels": {"app": "web"}},
                "status": {"podIP": "10.244.0.10"}
            }),
        );
        ps.apply_pod_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "cli", "namespace": "default", "labels": {"app": "cli"}},
                "status": {"podIP": "10.244.0.11"}
            }),
        );
        ps.apply_network_policy_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "allow-80", "namespace": "default"},
                "spec": {
                    "podSelector": {"matchLabels": {"app": "web"}},
                    "policyTypes": ["Ingress"],
                    "ingress": [{"from": [{"podSelector": {"matchLabels": {"app": "cli"}}}], "ports": [{"protocol": "TCP", "port": 80}]}]
                }
            }),
        );
        ps.apply_cluster_network_policy_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "deny-22"},
                "spec": {
                    "tier": "Admin",
                    "priority": 5,
                    "subject": {"pods": {"podSelector": {"matchLabels": {"app": "web"}}}},
                    "ingress": [{"action": "Deny", "from": [{"pods": {"podSelector": {"matchLabels": {"app": "cli"}}}}], "ports": [{"portNumber": {"protocol": "TCP", "port": 22}}]}]
                }
            }),
        );
        let tbl = proxy_core::compile_policy(&ps.compile_snapshot());
        let k80 = proxy_core::PolicyKey { dst_ip: 0x0a_f4_00_0a, src_ip: 0x0a_f4_00_0b, proto: Proto::Tcp, dst_port: 80 };
        let k22 = proxy_core::PolicyKey { dst_ip: 0x0a_f4_00_0a, src_ip: 0x0a_f4_00_0b, proto: Proto::Tcp, dst_port: 22 };
        assert_eq!(proxy_core::eval_policy_nft(&tbl, &k80), proxy_core::PolicyAction::Accept);
        assert_eq!(proxy_core::eval_policy_nft(&tbl, &k22), proxy_core::PolicyAction::Deny);
    }

    #[test]
    fn policy_store_indexes_namespaces() {
        let mut ps = PolicyStore::default();
        ps.apply_namespace_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "prod", "labels": {"env": "prod", "tier": "frontend"}}
            }),
        );
        assert!(ps.namespace_matches("prod", &LabelSelector::from_labels(BTreeMap::from([("env".into(), "prod".into())]))));
        assert!(!ps.namespace_matches("prod", &LabelSelector::from_labels(BTreeMap::from([("env".into(), "staging".into())]))));
        assert!(!ps.namespace_matches("missing", &LabelSelector::from_labels(BTreeMap::from([("env".into(), "prod".into())]))));
        ps.apply_namespace_json("DELETED", &serde_json::json!({"metadata": {"name": "prod"}}));
        assert!(!ps.namespace_matches("prod", &LabelSelector::from_labels(BTreeMap::from([("env".into(), "prod".into())]))));
    }

    #[test]
    fn policy_store_enforces_match_expressions_ipblock_named_ports_endport_and_fail_closed_deny() {
        let mut ps = PolicyStore::default();
        ps.apply_namespace_json("ADDED", &serde_json::json!({"metadata": {"name": "prod", "labels": {"env": "prod", "team": "core"}}}));
        ps.apply_namespace_json("ADDED", &serde_json::json!({"metadata": {"name": "dev", "labels": {"env": "dev"}}}));
        ps.apply_pod_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "api", "namespace": "prod", "labels": {"app": "api", "tier": "backend"}},
                "spec": {"containers": [{"name": "api", "ports": [{"name": "http", "containerPort": 8080, "protocol": "TCP"}]}]},
                "status": {"podIPs": [{"ip": "10.244.1.1"}, {"ip": "fd00:1::1"}]}
            }),
        );
        ps.apply_pod_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "fe", "namespace": "prod", "labels": {"app": "fe", "tier": "frontend"}},
                "status": {"podIPs": [{"ip": "10.244.1.2"}, {"ip": "fd00:1::2"}]}
            }),
        );
        ps.apply_pod_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "devcli", "namespace": "dev", "labels": {"app": "fe"}},
                "status": {"podIPs": [{"ip": "10.244.2.2"}, {"ip": "fd00:2::2"}]}
            }),
        );
        ps.apply_network_policy_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "prod-api", "namespace": "prod"},
                "spec": {
                    "podSelector": {"matchExpressions": [
                        {"key": "app", "operator": "In", "values": ["api", "svc"]},
                        {"key": "tier", "operator": "Exists"}
                    ]},
                    "policyTypes": ["Ingress"],
                    "ingress": [
                        {
                            "from": [{"namespaceSelector": {"matchExpressions": [{"key": "env", "operator": "In", "values": ["prod"]}]}, "podSelector": {"matchLabels": {"app": "fe"}}}],
                            "ports": [
                                {"protocol": "TCP", "port": "http"},
                                {"protocol": "TCP", "port": 9000, "endPort": 9002}
                            ]
                        },
                        {
                            "from": [{"ipBlock": {"cidr": "192.168.0.0/16", "except": ["192.168.1.0/24"]}}],
                            "ports": []
                        }
                    ]
                }
            }),
        );
        ps.apply_cluster_network_policy_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "deny-cidr"},
                "spec": {
                    "tier": "Admin",
                    "priority": 5,
                    "subject": {"namespaces": {"matchLabels": {"env": "prod"}}},
                    "ingress": [
                        {"action": "Deny", "from": [{"networks": ["192.168.2.0/24"]}]}
                    ]
                }
            }),
        );
        let tbl = proxy_core::compile_policy(&ps.compile_snapshot());
        let api = 0x0a_f4_01_01;
        let fe = 0x0a_f4_01_02;
        let dev = 0x0a_f4_02_02;
        assert_eq!(proxy_core::eval_policy_nft(&tbl, &proxy_core::PolicyKey { dst_ip: api, src_ip: fe, proto: Proto::Tcp, dst_port: 8080 }), proxy_core::PolicyAction::Accept);
        assert_eq!(proxy_core::eval_policy_nft(&tbl, &proxy_core::PolicyKey { dst_ip: api, src_ip: dev, proto: Proto::Tcp, dst_port: 8080 }), proxy_core::PolicyAction::Deny);
        assert_eq!(proxy_core::eval_policy_nft(&tbl, &proxy_core::PolicyKey { dst_ip: api, src_ip: fe, proto: Proto::Tcp, dst_port: 9001 }), proxy_core::PolicyAction::Accept);
        assert_eq!(proxy_core::eval_policy_nft(&tbl, &proxy_core::PolicyKey { dst_ip: api, src_ip: fe, proto: Proto::Tcp, dst_port: 9003 }), proxy_core::PolicyAction::Deny);
        assert_eq!(proxy_core::eval_policy_nft(&tbl, &proxy_core::PolicyKey { dst_ip: api, src_ip: u32::from_be_bytes([192, 168, 0, 5]), proto: Proto::Udp, dst_port: 5353 }), proxy_core::PolicyAction::Accept);
        assert_eq!(proxy_core::eval_policy_nft(&tbl, &proxy_core::PolicyKey { dst_ip: api, src_ip: u32::from_be_bytes([192, 168, 1, 5]), proto: Proto::Tcp, dst_port: 80 }), proxy_core::PolicyAction::Deny);
        assert_eq!(proxy_core::eval_policy_nft(&tbl, &proxy_core::PolicyKey { dst_ip: api, src_ip: u32::from_be_bytes([192, 168, 2, 5]), proto: Proto::Tcp, dst_port: 80 }), proxy_core::PolicyAction::Deny);

        ps.apply_cluster_network_policy_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "deny-future-peer"},
                "spec": {
                    "tier": "Admin",
                    "priority": 1,
                    "subject": {"pods": {"podSelector": {"matchLabels": {"app": "api"}}}},
                    "ingress": [{"action": "Deny", "from": [{"futureUnknownPeer": {"foo": "bar"}}]}]
                }
            }),
        );
        let tbl2 = proxy_core::compile_policy(&ps.compile_snapshot());
        assert_eq!(proxy_core::eval_policy_nft(&tbl2, &proxy_core::PolicyKey { dst_ip: api, src_ip: fe, proto: Proto::Tcp, dst_port: 8080 }), proxy_core::PolicyAction::Deny);
    }

    #[test]
    fn policy_store_ignores_host_network_enforces_udp_cnp_named_port_and_rejects_bad_except() {
        let mut ps = PolicyStore::default();
        ps.apply_pod_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "host-pod", "namespace": "kube-system", "labels": {"app": "dns"}},
                "spec": {"hostNetwork": true},
                "status": {"podIP": "10.0.16.59"}
            }),
        );
        assert!(!ps.pods.contains_key("kube-system/host-pod"));
        ps.apply_pod_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "coredns", "namespace": "kube-system", "labels": {"app": "dns"}},
                "spec": {"initContainers": [{"name": "dns-sidecar", "ports": [{"name": "dns", "containerPort": 53, "protocol": "UDP"}]}]},
                "status": {"podIP": "10.244.0.53"}
            }),
        );
        ps.apply_pod_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "app", "namespace": "default", "labels": {"app": "app"}},
                "status": {"podIP": "10.244.0.10"}
            }),
        );
        ps.apply_cluster_network_policy_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "deny-dns"},
                "spec": {
                    "tier": "Admin",
                    "priority": 1,
                    "subject": {"pods": {"podSelector": {"matchLabels": {"app": "dns"}}}},
                    "ingress": [{"action": "Deny", "from": [{"pods": {"podSelector": {"matchLabels": {"app": "app"}}}}], "ports": [{"namedPort": "dns"}]}]
                }
            }),
        );
        ps.apply_network_policy_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "bad-except", "namespace": "default"},
                "spec": {
                    "podSelector": {"matchLabels": {"app": "app"}},
                    "policyTypes": ["Ingress"],
                    "ingress": [{"from": [{"ipBlock": {"cidr": "10.0.0.0/8", "except": ["not-a-cidr"]}}]}]
                }
            }),
        );
        let tbl = proxy_core::compile_policy(&ps.compile_snapshot());
        let dns = u32::from_be_bytes([10, 244, 0, 53]);
        let app = u32::from_be_bytes([10, 244, 0, 10]);
        assert_eq!(proxy_core::eval_policy_nft(&tbl, &proxy_core::PolicyKey { dst_ip: dns, src_ip: app, proto: Proto::Udp, dst_port: 53 }), proxy_core::PolicyAction::Deny);
        assert_eq!(proxy_core::eval_policy_nft(&tbl, &proxy_core::PolicyKey { dst_ip: app, src_ip: u32::from_be_bytes([10, 1, 2, 3]), proto: Proto::Tcp, dst_port: 80 }), proxy_core::PolicyAction::Deny);
    }

    #[test]
    fn policy_store_compiles_dual_stack_ipv6_policies() {
        let mut ps = PolicyStore::default();
        ps.apply_namespace_json(
            "ADDED",
            &serde_json::json!({"metadata": {"name": "prod", "labels": {"env": "prod"}}}),
        );
        ps.apply_pod_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "web", "namespace": "prod", "labels": {"app": "web"}},
                "status": {"podIP": "10.244.0.10", "podIPs": [{"ip": "10.244.0.10"}, {"ip": "fd00:10::1"}]}
            }),
        );
        ps.apply_pod_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "cli", "namespace": "prod", "labels": {"app": "cli"}},
                "status": {"podIP": "10.244.0.11", "podIPs": [{"ip": "10.244.0.11"}, {"ip": "fd00:10::2"}]}
            }),
        );
        ps.apply_network_policy_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "allow-80", "namespace": "prod"},
                "spec": {
                    "podSelector": {"matchLabels": {"app": "web"}},
                    "policyTypes": ["Ingress"],
                    "ingress": [{"from": [{"namespaceSelector": {"matchLabels": {"env": "prod"}}, "podSelector": {"matchLabels": {"app": "cli"}}}], "ports": [{"protocol": "TCP", "port": 80}]}]
                }
            }),
        );
        ps.apply_cluster_network_policy_json(
            "ADDED",
            &serde_json::json!({
                "metadata": {"name": "deny-22"},
                "spec": {
                    "tier": "Admin",
                    "priority": 1,
                    "subject": {"namespaces": {"matchLabels": {"env": "prod"}}},
                    "ingress": [{"action": "Deny", "from": [{"namespaces": {"matchLabels": {"env": "prod"}}}], "ports": [{"portNumber": {"protocol": "TCP", "port": 22}}]}]
                }
            }),
        );
        let tbl6 = proxy_core::compile_policy_v6(&ps.compile_snapshot_v6());
        let pod1: u128 = "fd00:10::1".parse::<std::net::Ipv6Addr>().unwrap().into();
        let pod2: u128 = "fd00:10::2".parse::<std::net::Ipv6Addr>().unwrap().into();
        let k80 = proxy_core::PolicyKey128 { dst_ip: pod1, src_ip: pod2, proto: Proto::Tcp, dst_port: 80 };
        let k22 = proxy_core::PolicyKey128 { dst_ip: pod1, src_ip: pod2, proto: Proto::Tcp, dst_port: 22 };
        let k99 = proxy_core::PolicyKey128 { dst_ip: pod1, src_ip: pod2, proto: Proto::Tcp, dst_port: 99 };
        assert_eq!(proxy_core::eval_policy_nft_v6(&tbl6, &k80), proxy_core::PolicyAction::Accept);
        assert_eq!(proxy_core::eval_policy_nft_v6(&tbl6, &k22), proxy_core::PolicyAction::Deny);
        assert_eq!(proxy_core::eval_policy_nft_v6(&tbl6, &k99), proxy_core::PolicyAction::Deny);
    }
}
