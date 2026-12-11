//! Zero-dependency Kubernetes `application/vnd.kubernetes.protobuf` wire decoder
//! for `ServiceList`, `EndpointSliceList`, and length-prefixed `WatchEvent` streams.
//!
//! Wire format (`k8s.io/apimachinery/pkg/runtime/serializer/protobuf`):
//! - 4-byte magic prefix: `b"k8s\0"`
//! - `runtime.Unknown`: field 1 = `TypeMeta`, field 2 = `raw` (inner protobuf message)
//! - Watch stream framing: 4-byte big-endian `u32` frame length + framed `k8s\0` `Unknown`
//!   wrapping `metav1.WatchEvent` (field 1 = `type`, field 2 = `RawExtension { field 1 = raw }`).

use std::collections::BTreeMap;
use std::io::{self, Read};

use crate::k8s::{
    K8sClientIpConfig, K8sEndpoint, K8sEndpointConditions, K8sEndpointHints, K8sEndpointPort,
    K8sEndpointSlice, K8sHintName, K8sLoadBalancerIngress, K8sLoadBalancerStatus,
    K8sService, K8sServicePort, K8sServiceSpec, K8sServiceStatus, K8sSessionAffinityConfig,
    ObjectMeta,
};

pub const K8S_PROTO_MAGIC: &[u8; 4] = b"k8s\0";

struct PbReader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> PbReader<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn is_eof(&self) -> bool {
        self.pos >= self.buf.len()
    }

    fn read_varint(&mut self) -> io::Result<u64> {
        let mut val = 0u64;
        let mut shift = 0u32;
        while self.pos < self.buf.len() {
            let b = self.buf[self.pos];
            self.pos += 1;
            if shift >= 64 {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "varint overflow"));
            }
            val |= u64::from(b & 0x7f) << shift;
            if (b & 0x80) == 0 {
                return Ok(val);
            }
            shift += 7;
        }
        Err(io::Error::new(io::ErrorKind::UnexpectedEof, "truncated varint"))
    }

    fn read_tag(&mut self) -> io::Result<(u32, u8)> {
        let v = self.read_varint()?;
        Ok(((v >> 3) as u32, (v & 7) as u8))
    }

    fn read_bytes(&mut self) -> io::Result<&'a [u8]> {
        let len = self.read_varint()? as usize;
        let end = self
            .pos
            .checked_add(len)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "length overflow"))?;
        if end > self.buf.len() {
            return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "truncated bytes"));
        }
        let slice = &self.buf[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn read_string(&mut self) -> io::Result<String> {
        let b = self.read_bytes()?;
        String::from_utf8(b.to_vec())
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("utf8: {e}")))
    }

    fn skip_field(&mut self, wire_type: u8) -> io::Result<()> {
        match wire_type {
            0 => {
                let _ = self.read_varint()?;
                Ok(())
            }
            1 => {
                if self.pos + 8 > self.buf.len() {
                    return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "truncated fixed64"));
                }
                self.pos += 8;
                Ok(())
            }
            2 => {
                let _ = self.read_bytes()?;
                Ok(())
            }
            5 => {
                if self.pos + 4 > self.buf.len() {
                    return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "truncated fixed32"));
                }
                self.pos += 4;
                Ok(())
            }
            _ => Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("unsupported protobuf wire type {wire_type}"),
            )),
        }
    }
}

/// Strips the `k8s\0` magic prefix and extracts `Unknown.raw` (field 2).
pub fn unwrap_k8s_unknown(data: &[u8]) -> io::Result<&[u8]> {
    let body = data
        .strip_prefix(K8S_PROTO_MAGIC)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing k8s\\0 protobuf magic"))?;
    let mut r = PbReader::new(body);
    let mut raw: Option<&[u8]> = None;
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        if field == 2 && wt == 2 {
            raw = Some(r.read_bytes()?);
        } else {
            r.skip_field(wt)?;
        }
    }
    raw.ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Unknown missing raw field"))
}

fn decode_map_entry(data: &[u8]) -> io::Result<(String, String)> {
    let mut r = PbReader::new(data);
    let mut k = String::new();
    let mut v = String::new();
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        match (field, wt) {
            (1, 2) => k = r.read_string()?,
            (2, 2) => v = r.read_string()?,
            _ => r.skip_field(wt)?,
        }
    }
    Ok((k, v))
}

fn decode_list_meta(data: &[u8]) -> io::Result<(String, Option<String>)> {
    let mut r = PbReader::new(data);
    let mut rv = String::new();
    let mut cont = None;
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        match (field, wt) {
            (2, 2) => rv = r.read_string()?,
            (3, 2) => {
                let s = r.read_string()?;
                if !s.is_empty() {
                    cont = Some(s);
                }
            }
            _ => r.skip_field(wt)?,
        }
    }
    Ok((rv, cont))
}

fn decode_object_meta(data: &[u8]) -> io::Result<(ObjectMeta, String)> {
    let mut r = PbReader::new(data);
    let mut name = String::new();
    let mut namespace = String::new();
    let mut rv = String::new();
    let mut labels = BTreeMap::new();
    let mut annotations = BTreeMap::new();
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        match (field, wt) {
            (1, 2) => name = r.read_string()?,
            (3, 2) => namespace = r.read_string()?,
            (6, 2) => rv = r.read_string()?,
            (11, 2) => {
                let (k, v) = decode_map_entry(r.read_bytes()?)?;
                labels.insert(k, v);
            }
            (12, 2) => {
                let (k, v) = decode_map_entry(r.read_bytes()?)?;
                annotations.insert(k, v);
            }
            _ => r.skip_field(wt)?,
        }
    }
    Ok((
        ObjectMeta {
            name,
            namespace,
            labels,
            annotations,
        },
        rv,
    ))
}

fn decode_service_port(data: &[u8]) -> io::Result<K8sServicePort> {
    let mut r = PbReader::new(data);
    let mut name = String::new();
    let mut protocol = "TCP".to_string();
    let mut port = 0u16;
    let mut node_port = None;
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        match (field, wt) {
            (1, 2) => name = r.read_string()?,
            (2, 2) => {
                let s = r.read_string()?;
                if !s.is_empty() {
                    protocol = s;
                }
            }
            (3, 0) => port = r.read_varint()? as u16,
            (5, 0) => {
                let np = r.read_varint()? as u16;
                if np > 0 {
                    node_port = Some(np);
                }
            }
            _ => r.skip_field(wt)?,
        }
    }
    Ok(K8sServicePort {
        name,
        protocol,
        port,
        node_port,
    })
}

fn decode_session_affinity_config(data: &[u8]) -> io::Result<K8sSessionAffinityConfig> {
    let mut r = PbReader::new(data);
    let mut client_ip = None;
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        if field == 1 && wt == 2 {
            let mut cr = PbReader::new(r.read_bytes()?);
            let mut timeout_seconds = None;
            while !cr.is_eof() {
                let (cf, cwt) = cr.read_tag()?;
                if cf == 1 && cwt == 0 {
                    timeout_seconds = Some(cr.read_varint()? as u32);
                } else {
                    cr.skip_field(cwt)?;
                }
            }
            client_ip = Some(K8sClientIpConfig { timeout_seconds });
        } else {
            r.skip_field(wt)?;
        }
    }
    Ok(K8sSessionAffinityConfig { client_ip })
}

fn decode_service_spec(data: &[u8]) -> io::Result<K8sServiceSpec> {
    let mut r = PbReader::new(data);
    let mut spec = K8sServiceSpec {
        cluster_ip: None,
        cluster_ips: Vec::new(),
        external_ips: Vec::new(),
        ports: Vec::new(),
        external_traffic_policy: None,
        internal_traffic_policy: None,
        session_affinity: None,
        session_affinity_config: None,
        load_balancer_source_ranges: Vec::new(),
        health_check_node_port: None,
    };
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        match (field, wt) {
            (1, 2) => spec.ports.push(decode_service_port(r.read_bytes()?)?),
            (3, 2) => spec.cluster_ip = Some(r.read_string()?),
            (5, 2) => spec.external_ips.push(r.read_string()?),
            (7, 2) => spec.session_affinity = Some(r.read_string()?),
            (9, 2) => spec.load_balancer_source_ranges.push(r.read_string()?),
            (11, 2) => spec.external_traffic_policy = Some(r.read_string()?),
            (12, 0) => {
                let p = r.read_varint()? as u16;
                if p > 0 {
                    spec.health_check_node_port = Some(p);
                }
            }
            (14, 2) => {
                spec.session_affinity_config =
                    Some(decode_session_affinity_config(r.read_bytes()?)?);
            }
            (18, 2) => spec.cluster_ips.push(r.read_string()?),
            (22, 2) => spec.internal_traffic_policy = Some(r.read_string()?),
            _ => r.skip_field(wt)?,
        }
    }
    Ok(spec)
}

fn decode_service_status(data: &[u8]) -> io::Result<K8sServiceStatus> {
    let mut r = PbReader::new(data);
    let mut load_balancer = None;
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        if field == 1 && wt == 2 {
            let mut lbr = PbReader::new(r.read_bytes()?);
            let mut ingress = Vec::new();
            while !lbr.is_eof() {
                let (lf, lwt) = lbr.read_tag()?;
                if lf == 1 && lwt == 2 {
                    let mut ir = PbReader::new(lbr.read_bytes()?);
                    let mut ip = None;
                    let mut ip_mode = None;
                    while !ir.is_eof() {
                        let (ifield, iwt) = ir.read_tag()?;
                        match (ifield, iwt) {
                            (1, 2) => ip = Some(ir.read_string()?),
                            (3, 2) => ip_mode = Some(ir.read_string()?),
                            _ => ir.skip_field(iwt)?,
                        }
                    }
                    ingress.push(K8sLoadBalancerIngress { ip, ip_mode });
                } else {
                    lbr.skip_field(lwt)?;
                }
            }
            load_balancer = Some(K8sLoadBalancerStatus { ingress });
        } else {
            r.skip_field(wt)?;
        }
    }
    Ok(K8sServiceStatus { load_balancer })
}

pub fn decode_service_pb(data: &[u8]) -> io::Result<(K8sService, String)> {
    let mut r = PbReader::new(data);
    let mut metadata = ObjectMeta {
        name: String::new(),
        namespace: String::new(),
        labels: BTreeMap::new(),
        annotations: BTreeMap::new(),
    };
    let mut rv = String::new();
    let mut spec = K8sServiceSpec {
        cluster_ip: None,
        cluster_ips: Vec::new(),
        external_ips: Vec::new(),
        ports: Vec::new(),
        external_traffic_policy: None,
        internal_traffic_policy: None,
        session_affinity: None,
        session_affinity_config: None,
        load_balancer_source_ranges: Vec::new(),
        health_check_node_port: None,
    };
    let mut status = None;
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        match (field, wt) {
            (1, 2) => {
                let (m, mrv) = decode_object_meta(r.read_bytes()?)?;
                metadata = m;
                rv = mrv;
            }
            (2, 2) => spec = decode_service_spec(r.read_bytes()?)?,
            (3, 2) => status = Some(decode_service_status(r.read_bytes()?)?),
            _ => r.skip_field(wt)?,
        }
    }
    Ok((
        K8sService {
            metadata,
            spec,
            status,
        },
        rv,
    ))
}

pub fn decode_service_list_pb(data: &[u8]) -> io::Result<(Vec<K8sService>, String, Option<String>)> {
    let raw = unwrap_k8s_unknown(data)?;
    let mut r = PbReader::new(raw);
    let mut rv = String::new();
    let mut cont = None;
    let mut items = Vec::new();
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        match (field, wt) {
            (1, 2) => {
                let (lrv, lcont) = decode_list_meta(r.read_bytes()?)?;
                rv = lrv;
                cont = lcont;
            }
            (2, 2) => {
                let (svc, _) = decode_service_pb(r.read_bytes()?)?;
                items.push(svc);
            }
            _ => r.skip_field(wt)?,
        }
    }
    Ok((items, rv, cont))
}

fn decode_endpoint_conditions(data: &[u8]) -> io::Result<K8sEndpointConditions> {
    let mut r = PbReader::new(data);
    let mut ready = None;
    let mut serving = None;
    let mut terminating = None;
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        match (field, wt) {
            (1, 0) => ready = Some(r.read_varint()? != 0),
            (2, 0) => serving = Some(r.read_varint()? != 0),
            (3, 0) => terminating = Some(r.read_varint()? != 0),
            _ => r.skip_field(wt)?,
        }
    }
    Ok(K8sEndpointConditions {
        ready,
        serving,
        terminating,
    })
}

fn decode_endpoint_hints(data: &[u8]) -> io::Result<K8sEndpointHints> {
    let mut r = PbReader::new(data);
    let mut for_zones = Vec::new();
    let mut for_nodes = Vec::new();
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        match (field, wt) {
            (1, 2) => {
                let mut zr = PbReader::new(r.read_bytes()?);
                let mut name = String::new();
                while !zr.is_eof() {
                    let (zf, zwt) = zr.read_tag()?;
                    if zf == 1 && zwt == 2 {
                        name = zr.read_string()?;
                    } else {
                        zr.skip_field(zwt)?;
                    }
                }
                for_zones.push(K8sHintName { name });
            }
            (2, 2) => {
                let mut nr = PbReader::new(r.read_bytes()?);
                let mut name = String::new();
                while !nr.is_eof() {
                    let (nf, nwt) = nr.read_tag()?;
                    if nf == 1 && nwt == 2 {
                        name = nr.read_string()?;
                    } else {
                        nr.skip_field(nwt)?;
                    }
                }
                for_nodes.push(K8sHintName { name });
            }
            _ => r.skip_field(wt)?,
        }
    }
    Ok(K8sEndpointHints {
        for_zones,
        for_nodes,
    })
}

fn decode_endpoint(data: &[u8]) -> io::Result<K8sEndpoint> {
    let mut r = PbReader::new(data);
    let mut addresses = Vec::new();
    let mut conditions = None;
    let mut node_name = None;
    let mut hints = None;
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        match (field, wt) {
            (1, 2) => addresses.push(r.read_string()?),
            (2, 2) => conditions = Some(decode_endpoint_conditions(r.read_bytes()?)?),
            (6, 2) => node_name = Some(r.read_string()?),
            (8, 2) => hints = Some(decode_endpoint_hints(r.read_bytes()?)?),
            _ => r.skip_field(wt)?,
        }
    }
    Ok(K8sEndpoint {
        addresses,
        conditions,
        node_name,
        hints,
    })
}

fn decode_endpoint_port(data: &[u8]) -> io::Result<K8sEndpointPort> {
    let mut r = PbReader::new(data);
    let mut name = None;
    let mut protocol = None;
    let mut port = None;
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        match (field, wt) {
            (1, 2) => name = Some(r.read_string()?),
            (2, 2) => protocol = Some(r.read_string()?),
            (3, 0) => port = Some(r.read_varint()? as u16),
            _ => r.skip_field(wt)?,
        }
    }
    Ok(K8sEndpointPort {
        name,
        protocol,
        port,
    })
}

pub fn decode_endpoint_slice_pb(data: &[u8]) -> io::Result<(K8sEndpointSlice, String)> {
    let mut r = PbReader::new(data);
    let mut metadata = ObjectMeta {
        name: String::new(),
        namespace: String::new(),
        labels: BTreeMap::new(),
        annotations: BTreeMap::new(),
    };
    let mut rv = String::new();
    let mut address_type = String::new();
    let mut endpoints = Vec::new();
    let mut ports = Vec::new();
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        match (field, wt) {
            (1, 2) => {
                let (m, mrv) = decode_object_meta(r.read_bytes()?)?;
                metadata = m;
                rv = mrv;
            }
            (2, 2) => endpoints.push(decode_endpoint(r.read_bytes()?)?),
            (3, 2) => ports.push(decode_endpoint_port(r.read_bytes()?)?),
            (4, 2) => address_type = r.read_string()?,
            _ => r.skip_field(wt)?,
        }
    }
    Ok((
        K8sEndpointSlice {
            metadata,
            address_type,
            endpoints,
            ports,
        },
        rv,
    ))
}

pub fn decode_endpoint_slice_list_pb(
    data: &[u8],
) -> io::Result<(Vec<K8sEndpointSlice>, String, Option<String>)> {
    let raw = unwrap_k8s_unknown(data)?;
    let mut r = PbReader::new(raw);
    let mut rv = String::new();
    let mut cont = None;
    let mut items = Vec::new();
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        match (field, wt) {
            (1, 2) => {
                let (lrv, lcont) = decode_list_meta(r.read_bytes()?)?;
                rv = lrv;
                cont = lcont;
            }
            (2, 2) => {
                let (sl, _) = decode_endpoint_slice_pb(r.read_bytes()?)?;
                items.push(sl);
            }
            _ => r.skip_field(wt)?,
        }
    }
    Ok((items, rv, cont))
}

/// Reads one 4-byte big-endian length-prefixed protobuf watch frame from `reader`.
/// Returns `Ok(None)` on clean EOF.
pub fn read_pb_watch_frame<R: Read>(reader: &mut R) -> io::Result<Option<(String, Vec<u8>)>> {
    let mut len_buf = [0u8; 4];
    match reader.read_exact(&mut len_buf) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Ok(None),
        Err(e) => return Err(e),
    }
    let frame_len = u32::from_be_bytes(len_buf) as usize;
    if frame_len == 0 || frame_len > 64 * 1024 * 1024 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("invalid protobuf watch frame length {frame_len}"),
        ));
    }
    let mut frame = vec![0u8; frame_len];
    reader.read_exact(&mut frame)?;
    // WatchEvent is wrapped in k8s\0 + Unknown, or directly WatchEvent bytes.
    let ev_bytes = if frame.starts_with(K8S_PROTO_MAGIC) {
        unwrap_k8s_unknown(&frame)?
    } else {
        &frame
    };
    let mut r = PbReader::new(ev_bytes);
    let mut ev_type = String::new();
    let mut obj_raw = Vec::new();
    while !r.is_eof() {
        let (field, wt) = r.read_tag()?;
        match (field, wt) {
            (1, 2) => ev_type = r.read_string()?,
            (2, 2) => {
                // RawExtension: field 1 = raw bytes (which itself is k8s\0 + Unknown).
                let mut rr = PbReader::new(r.read_bytes()?);
                while !rr.is_eof() {
                    let (rf, rwt) = rr.read_tag()?;
                    if rf == 1 && rwt == 2 {
                        let inner = rr.read_bytes()?;
                        obj_raw = if inner.starts_with(K8S_PROTO_MAGIC) {
                            unwrap_k8s_unknown(inner)?.to_vec()
                        } else {
                            inner.to_vec()
                        };
                    } else {
                        rr.skip_field(rwt)?;
                    }
                }
            }
            _ => r.skip_field(wt)?,
        }
    }
    Ok(Some((ev_type, obj_raw)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn enc_varint(mut v: u64, out: &mut Vec<u8>) {
        loop {
            let mut b = (v & 0x7f) as u8;
            v >>= 7;
            if v != 0 {
                b |= 0x80;
            }
            out.push(b);
            if v == 0 {
                break;
            }
        }
    }

    fn enc_bytes(field: u32, data: &[u8], out: &mut Vec<u8>) {
        enc_varint(((field as u64) << 3) | 2, out);
        enc_varint(data.len() as u64, out);
        out.extend_from_slice(data);
    }

    fn enc_u64(field: u32, v: u64, out: &mut Vec<u8>) {
        enc_varint((field as u64) << 3, out);
        enc_varint(v, out);
    }

    fn wrap_unknown(raw: &[u8]) -> Vec<u8> {
        let mut out = K8S_PROTO_MAGIC.to_vec();
        enc_bytes(2, raw, &mut out);
        out
    }

    #[test]
    fn decodes_k8s_protobuf_service_list_and_watch_event() {
        let mut meta = Vec::new();
        enc_bytes(1, b"demo", &mut meta);
        enc_bytes(3, b"default", &mut meta);
        enc_bytes(6, b"99", &mut meta);

        let mut port = Vec::new();
        enc_bytes(1, b"http", &mut port);
        enc_bytes(2, b"TCP", &mut port);
        enc_u64(3, 80, &mut port);
        enc_u64(5, 30080, &mut port);

        let mut spec = Vec::new();
        enc_bytes(1, &port, &mut spec);
        enc_bytes(3, b"10.96.0.10", &mut spec);
        enc_bytes(18, b"10.96.0.10", &mut spec);
        enc_bytes(18, b"fd00:10:96::10", &mut spec);
        enc_bytes(11, b"Local", &mut spec);
        enc_bytes(22, b"Cluster", &mut spec);

        let mut svc = Vec::new();
        enc_bytes(1, &meta, &mut svc);
        enc_bytes(2, &spec, &mut svc);
        // Include LoadBalancerIngress with ipMode (field 3) AND binary PortStatus (field 4, port=8080).
        let mut port_status = Vec::new();
        enc_u64(1, 8080, &mut port_status);
        let mut lb_ing = Vec::new();
        enc_bytes(1, b"203.0.113.5", &mut lb_ing);
        enc_bytes(3, b"Proxy", &mut lb_ing);
        enc_bytes(4, &port_status, &mut lb_ing);
        let mut lb_status = Vec::new();
        enc_bytes(1, &lb_ing, &mut lb_status);
        let mut svc_status = Vec::new();
        enc_bytes(1, &lb_status, &mut svc_status);
        enc_bytes(3, &svc_status, &mut svc);
        let mut lm = Vec::new();
        enc_bytes(2, b"100", &mut lm);
        let mut svc_list = Vec::new();
        enc_bytes(1, &lm, &mut svc_list);
        enc_bytes(2, &svc, &mut svc_list);

        let wrapped = wrap_unknown(&svc_list);
        let (items, rv, cont) = decode_service_list_pb(&wrapped).unwrap();
        assert_eq!(rv, "100");
        assert!(cont.is_none());
        assert_eq!(items.len(), 1);
        assert_eq!(items[0].metadata.name, "demo");
        assert_eq!(items[0].spec.ports[0].node_port, Some(30080));
        assert_eq!(items[0].spec.cluster_ips, vec!["10.96.0.10", "fd00:10:96::10"]);
        let ing = &items[0].status.as_ref().unwrap().load_balancer.as_ref().unwrap().ingress[0];
        assert_eq!(ing.ip.as_deref(), Some("203.0.113.5"));
        assert_eq!(ing.ip_mode.as_deref(), Some("Proxy"));
        // Length-prefixed WatchEvent frame
        let svc_unknown = wrap_unknown(&svc);
        let mut raw_ext = Vec::new();
        enc_bytes(1, &svc_unknown, &mut raw_ext);
        let mut we = Vec::new();
        enc_bytes(1, b"MODIFIED", &mut we);
        enc_bytes(2, &raw_ext, &mut we);
        let mut stream = Vec::new();
        stream.extend_from_slice(&(we.len() as u32).to_be_bytes());
        stream.extend_from_slice(&we);

        let mut cur = io::Cursor::new(stream);
        let (ev_type, obj_bytes) = read_pb_watch_frame(&mut cur).unwrap().unwrap();
        assert_eq!(ev_type, "MODIFIED");
        let (decoded_svc, decoded_rv) = decode_service_pb(&obj_bytes).unwrap();
        assert_eq!(decoded_rv, "99");
        assert_eq!(decoded_svc.metadata.name, "demo");
        assert!(read_pb_watch_frame(&mut cur).unwrap().is_none());
    }
}
