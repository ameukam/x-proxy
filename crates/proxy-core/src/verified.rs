use alloc::vec::Vec;

pub type IpAddr = u32;
pub type Port = u16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Proto {
    Tcp,
    Udp,
    Sctp,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrafficPolicy {
    Cluster,
    Local,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SessionAffinity {
    None,
    ClientIp(u32),
}

/// Half-open IP range `[base, base + size)` for total, overflow-free matching.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cidr {
    pub base: IpAddr,
    pub size: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Endpoint {
    pub ip: IpAddr,
    pub port: Port,
    pub ready: bool,
    pub terminating: bool,
    pub is_local: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Target {
    pub ep_ip: IpAddr,
    pub ep_port: Port,
    pub ep_is_local: bool,
}

pub fn cidr_contains(c: &Cidr, ip: IpAddr) -> bool {
    if ip >= c.base {
        (ip - c.base) < c.size
    } else {
        false
    }
}

pub fn is_external_src(pod_cidrs: &[Cidr], src_ip: IpAddr) -> bool {
    let mut i: usize = 0;
    let mut matched = false;
    while i < pod_cidrs.len() && !matched {
        if cidr_contains(&pod_cidrs[i], src_ip) {
            matched = true;
        }
        i += 1;
    }
    !matched
}

pub fn source_allowed(ranges: &[Cidr], src_ip: IpAddr) -> bool {
    if ranges.is_empty() {
        true
    } else {
        let mut i: usize = 0;
        let mut allowed = false;
        while i < ranges.len() && !allowed {
            if cidr_contains(&ranges[i], src_ip) {
                allowed = true;
            }
            i += 1;
        }
        allowed
    }
}

pub fn needs_masq(src_ip: IpAddr, is_ext: bool, ep_ip: IpAddr, ep_is_local: bool) -> bool {
    if src_ip == ep_ip {
        true
    } else {
        is_ext && !ep_is_local
    }
}

pub fn active_policy(
    ext_policy: TrafficPolicy,
    int_policy: TrafficPolicy,
    is_external: bool,
) -> TrafficPolicy {
    if is_external {
        ext_policy
    } else {
        int_policy
    }
}

pub fn affinity_timeout_of(aff: SessionAffinity) -> Option<u32> {
    match aff {
        SessionAffinity::None => None,
        SessionAffinity::ClientIp(t) => {
            if t > 0 {
                Some(t)
            } else {
                None
            }
        }
    }
}

pub fn to_target(ep: Endpoint) -> Target {
    Target {
        ep_ip: ep.ip,
        ep_port: ep.port,
        ep_is_local: ep.is_local,
    }
}

/// Checked ring slot selection (`rng % count`) avoiding division-by-zero panics.
pub fn select_ring_slot(rng: u32, count: u32) -> Option<u32> {
    if count > 0 {
        Some(rng % count)
    } else {
        None
    }
}

/// Pure Kubernetes endpoint selection (locality filter, ready preferred over terminating).
/// Written without closures or early loop returns for direct Charon + Aeneas extraction.
pub fn select_endpoints_slice(endpoints: &[Endpoint], policy: TrafficPolicy) -> Vec<Endpoint> {
    let mut ready: Vec<Endpoint> = Vec::new();
    let mut terminating: Vec<Endpoint> = Vec::new();
    let mut i: usize = 0;
    while i < endpoints.len() {
        let ep = endpoints[i];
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
        i += 1;
    }
    if ready.is_empty() {
        terminating
    } else {
        ready
    }
}

/// Inclusive 128-bit IPv6 range `[start, end]` split into big-endian `(hi, lo)` `u64` words
/// for total, overflow-free matching and direct Aeneas Lean 4 extraction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CidrV6 {
    pub start_hi: u64,
    pub start_lo: u64,
    pub end_hi: u64,
    pub end_lo: u64,
}

pub fn ipv6_le(a_hi: u64, a_lo: u64, b_hi: u64, b_lo: u64) -> bool {
    if a_hi < b_hi {
        true
    } else if a_hi == b_hi {
        a_lo <= b_lo
    } else {
        false
    }
}

pub fn cidr_v6_contains(c: &CidrV6, ip_hi: u64, ip_lo: u64) -> bool {
    ipv6_le(c.start_hi, c.start_lo, ip_hi, ip_lo) && ipv6_le(ip_hi, ip_lo, c.end_hi, c.end_lo)
}

pub fn is_external_src_v6(pod_cidrs: &[CidrV6], src_hi: u64, src_lo: u64) -> bool {
    let mut i: usize = 0;
    let mut matched = false;
    while i < pod_cidrs.len() && !matched {
        if cidr_v6_contains(&pod_cidrs[i], src_hi, src_lo) {
            matched = true;
        }
        i += 1;
    }
    !matched
}

pub fn needs_masq_v6(
    src_hi: u64,
    src_lo: u64,
    is_ext: bool,
    ep_hi: u64,
    ep_lo: u64,
    ep_is_local: bool,
) -> bool {
    if src_hi == ep_hi && src_lo == ep_lo {
        true
    } else {
        is_ext && !ep_is_local
    }
}
