//! Pure-Rust zero-dependency Linux `NETLINK_NETFILTER` (`NFNL_SUBSYS_NFTABLES`) backend.
//!
//! Sends atomic `NFNL_MSG_BATCH_BEGIN .. NFNL_MSG_BATCH_END` transactions directly over
//! `AF_NETLINK` without spawning `nft` or dumping the ruleset (`ListAll`).

#[cfg(target_os = "linux")]
use std::collections::{HashMap, HashSet};
use std::io;
use crate::k8s::{DetectLocalMode, NodePortEntry};
use proxy_core::{ConntrackFlush128, NetlinkOp128, NftTable128};
#[cfg(target_os = "linux")]
use proxy_core::{plan_conntrack_flushes_against_live, Proto, ServiceKey, TrafficPolicy};
use proxy_core::{AffinityKey, Cidr, ConntrackFlush, NetlinkOp, NftTable};
#[cfg(target_os = "linux")]
pub const TABLE_NAME: &str = "x-proxy";

#[cfg(target_os = "linux")]
mod linux {
    use super::*;

    const AF_NETLINK: i32 = 16;
    const SOCK_RAW: i32 = 3;
    const NETLINK_NETFILTER: i32 = 12;
    const SOL_SOCKET: i32 = 1;
    const SO_SNDBUF: i32 = 7;
    const SO_RCVBUF: i32 = 8;
    const SOL_NETLINK: i32 = 270;
    const NETLINK_EXT_ACK: i32 = 11;

    const NFPROTO_IPV4: u8 = 2;
    const NFPROTO_IPV6: u8 = 10;
    const NFNETLINK_V0: u8 = 0;
    const NFNL_SUBSYS_CTNETLINK: u16 = 1;
    const NFNL_SUBSYS_NFTABLES: u16 = 10;

    const NLMSG_ERROR: u16 = 2;
    const NLMSG_DONE: u16 = 3;
    const NFNL_MSG_BATCH_BEGIN: u16 = 0x0010;
    const NFNL_MSG_BATCH_END: u16 = 0x0011;

    const IPCTNL_MSG_CT_GET: u16 = 1;
    const IPCTNL_MSG_CT_DELETE: u16 = 2;
    const CTA_TUPLE_ORIG: u16 = 1;
    const CTA_TUPLE_REPLY: u16 = 2;
    const CTA_ID: u16 = 12;
    const CTA_TUPLE_IP: u16 = 1;
    const CTA_TUPLE_PROTO: u16 = 2;
    const CTA_IP_V4_SRC: u16 = 1;
    const CTA_IP_V6_SRC: u16 = 3;
    const CTA_IP_V6_DST: u16 = 4;
    const CTA_IP_V4_DST: u16 = 2;
    const CTA_PROTO_NUM: u16 = 1;
    const CTA_PROTO_SRC_PORT: u16 = 2;
    const CTA_PROTO_DST_PORT: u16 = 3;

    const NFT_MSG_NEWTABLE: u16 = 0;
    const NFT_MSG_GETTABLE: u16 = 1;
    const NFT_MSG_DELTABLE: u16 = 2;
    const NFTA_TABLE_HANDLE: u16 = 4;
    const DEFAULT_AFFINITY_MAX_SIZE: u32 = 262_144;
    const NFT_MSG_NEWCHAIN: u16 = 3;
    const NFT_MSG_DELCHAIN: u16 = 5;
    const NFT_MSG_NEWRULE: u16 = 6;
    const NFT_MSG_NEWSET: u16 = 9;
    const NFT_MSG_NEWSETELEM: u16 = 12;
    const NFT_MSG_GETSETELEM: u16 = 13;
    const NFT_MSG_DELSETELEM: u16 = 14;
    const NFT_MSG_GETGEN: u16 = 16;

    const NLM_F_REQUEST: u16 = 0x01;
    const NLM_F_ACK: u16 = 0x04;
    const NLM_F_DUMP: u16 = 0x300;
    const NLM_F_CREATE: u16 = 0x400;
    const NLM_F_APPEND: u16 = 0x800;
    const NLA_F_NESTED: u16 = 0x8000;
    const NFTA_LIST_ELEM: u16 = 1;

    // Registers
    const NFT_REG_VERDICT: u32 = 0;
    const NFT_REG_1: u32 = 1;
    const NFT_REG_2: u32 = 2;
    const NFT_REG32_01: u32 = 9;
    const NFT_REG32_02: u32 = 10;
    const NFT_REG32_03: u32 = 11;
    const NFT_REG32_05: u32 = 13;

    // Verdicts & policies
    const NF_DROP: u32 = 0;
    const NF_ACCEPT: u32 = 1;
    const NFT_JUMP: i32 = -3;
    const NFT_GOTO: i32 = -4;

    // Hooks & priorities
    const NF_INET_PRE_ROUTING: u32 = 0;
    const NF_INET_LOCAL_IN: u32 = 1;
    const NF_INET_FORWARD: u32 = 2;
    const NF_INET_LOCAL_OUT: u32 = 3;
    const NF_INET_POST_ROUTING: u32 = 4;
    const NF_IP_PRI_NAT_DST: i32 = -100;
    const NF_IP_PRI_FILTER: i32 = 0;
    const NF_IP_PRI_NAT_SRC: i32 = 100;

    // Attributes
    const NFTA_GEN_ID: u16 = 1;
    const NFTA_TABLE_NAME: u16 = 1;

    const NFTA_HOOK_HOOKNUM: u16 = 1;
    const NFTA_HOOK_PRIORITY: u16 = 2;

    const NFTA_CHAIN_TABLE: u16 = 1;
    const NFTA_CHAIN_NAME: u16 = 3;
    const NFTA_CHAIN_HOOK: u16 = 4;
    const NFTA_CHAIN_POLICY: u16 = 5;
    const NFTA_CHAIN_TYPE: u16 = 7;

    const NFTA_RULE_TABLE: u16 = 1;
    const NFTA_RULE_CHAIN: u16 = 2;
    const NFTA_RULE_EXPRESSIONS: u16 = 4;

    const NFTA_EXPR_NAME: u16 = 1;
    const NFTA_EXPR_DATA: u16 = 2;

    const NFT_SET_INTERVAL: u32 = 0x4;
    const NFT_SET_MAP: u32 = 0x8;
    const NFT_SET_TIMEOUT: u32 = 0x10;
    const NFT_SET_EVAL: u32 = 0x20;
    const NFT_SET_CONCAT: u32 = 0x80;
    const NFT_DATA_VERDICT: u32 = 0xffff_ff00;

    const NFTA_SET_TABLE: u16 = 1;
    const NFTA_SET_NAME: u16 = 2;
    const NFTA_SET_FLAGS: u16 = 3;
    const NFTA_SET_KEY_TYPE: u16 = 4;
    const NFTA_SET_KEY_LEN: u16 = 5;
    const NFTA_SET_DATA_TYPE: u16 = 6;
    const NFTA_SET_DATA_LEN: u16 = 7;
    const NFTA_SET_DESC: u16 = 9;
    const NFTA_SET_ID: u16 = 10;
    const NFTA_SET_DESC_SIZE: u16 = 1;
    const NFTA_SET_DESC_CONCAT: u16 = 2;
    const NFTA_SET_FIELD_LEN: u16 = 1;

    const NFTA_SET_ELEM_KEY: u16 = 1;
    const NFTA_SET_ELEM_DATA: u16 = 2;
    const NFTA_SET_ELEM_FLAGS: u16 = 3;
    const NFTA_SET_ELEM_KEY_END: u16 = 10;
    const NFT_SET_ELEM_INTERVAL_END: u32 = 1;

    const NFTA_SET_ELEM_LIST_TABLE: u16 = 1;
    const NFTA_SET_ELEM_LIST_SET: u16 = 2;
    const NFTA_SET_ELEM_LIST_ELEMENTS: u16 = 3;

    const NFTA_LOOKUP_FLAGS: u16 = 5;
    const NFT_LOOKUP_F_INV: u32 = 1;
    const NFT_CMP_EQ: u32 = 0;
    const NFT_META_IIFNAME: u32 = 6;
    const NFT_RETURN: i32 = -5;
    const NF_IP_PRI_FIREWALL: i32 = -110;
    const NFTA_FIB_DREG: u16 = 1;
    const NFTA_FIB_RESULT: u16 = 2;
    const NFTA_FIB_FLAGS: u16 = 3;
    const NFT_FIB_RESULT_ADDRTYPE: u32 = 3;
    const NFTA_FIB_F_DADDR: u32 = 2;
    const RTN_LOCAL: u32 = 2;
    const KEY_FW_ALLOW: u32 =
        (TYPE_IPV4 << 18) | (TYPE_INET_PROTO << 12) | (TYPE_INET_SVC << 6) | TYPE_IPV4;
    const KEY_V6_FW_ALLOW: u32 =
        (TYPE_IPV6 << 18) | (TYPE_INET_PROTO << 12) | (TYPE_INET_SVC << 6) | TYPE_IPV6;
    const KEY_NP_PROTO_PORT: u32 = (TYPE_INET_PROTO << 6) | TYPE_INET_SVC;
    const KEY_NP_RING: u32 = (TYPE_INET_PROTO << 12) | (TYPE_INET_SVC << 6) | TYPE_MARK;
    const NFTA_DATA_VALUE: u16 = 1;
    const NFTA_DATA_VERDICT: u16 = 2;
    const NFTA_VERDICT_CODE: u16 = 1;
    const NFTA_VERDICT_CHAIN: u16 = 2;

    const NFTA_PAYLOAD_DREG: u16 = 1;
    const NFTA_PAYLOAD_BASE: u16 = 2;
    const NFTA_PAYLOAD_OFFSET: u16 = 3;
    const NFTA_PAYLOAD_LEN: u16 = 4;
    const NFT_PAYLOAD_NETWORK_HEADER: u32 = 1;
    const NFT_PAYLOAD_TRANSPORT_HEADER: u32 = 2;

    const NFTA_META_DREG: u16 = 1;
    const NFTA_META_KEY: u16 = 2;
    const NFTA_META_SREG: u16 = 3;
    const NFT_META_MARK: u32 = 3;
    const NFT_META_L4PROTO: u32 = 16;
    const MASQ_MARK_BIT: u32 = 0x0000_4000;

    const NFTA_NG_DREG: u16 = 1;
    const NFTA_NG_MODULUS: u16 = 2;
    const NFTA_NG_TYPE: u16 = 3;
    const NFT_NG_RANDOM: u32 = 1;

    const NFTA_LOOKUP_SET: u16 = 1;
    const NFTA_LOOKUP_SREG: u16 = 2;
    const NFTA_LOOKUP_DREG: u16 = 3;

    const NFTA_NAT_TYPE: u16 = 1;
    const NFTA_NAT_FAMILY: u16 = 2;
    const NFTA_NAT_REG_ADDR_MIN: u16 = 3;
    const NFTA_NAT_REG_PROTO_MIN: u16 = 5;
    const NFT_NAT_DNAT: u32 = 1;

    const NFTA_IMMEDIATE_DREG: u16 = 1;
    const NFTA_IMMEDIATE_DATA: u16 = 2;

    const NFTA_CT_DREG: u16 = 1;
    const NFTA_CT_KEY: u16 = 2;
    const NFTA_CT_DIRECTION: u16 = 3;
    const NFT_CT_STATE: u32 = 0;
    const NFT_CT_STATUS: u32 = 2;
    const NFT_CT_PROTO_SRC: u32 = 11;
    const NFT_CT_PROTO_DST: u32 = 12;
    const NFT_CT_SRC_IP: u32 = 19;
    const NFT_CT_DST_IP: u32 = 20;

    const NFTA_BITWISE_SREG: u16 = 1;
    const NFTA_BITWISE_DREG: u16 = 2;
    const NFTA_BITWISE_LEN: u16 = 3;
    const NFTA_BITWISE_MASK: u16 = 4;
    const NFTA_BITWISE_XOR: u16 = 5;

    const NFTA_CMP_SREG: u16 = 1;
    const NFTA_CMP_OP: u16 = 2;
    const NFTA_CMP_DATA: u16 = 3;
    const NFT_CMP_NEQ: u32 = 1;

    const NFTA_DYNSET_SET_NAME: u16 = 1;
    const NFTA_DYNSET_OP: u16 = 3;
    const NFTA_DYNSET_SREG_KEY: u16 = 4;
    const NFTA_DYNSET_SREG_DATA: u16 = 5;
    const NFTA_DYNSET_TIMEOUT: u16 = 6;
    const NFT_DYNSET_OP_UPDATE: u32 = 1;

    const NFTA_REJECT_TYPE: u16 = 1;
    const NFTA_REJECT_ICMP_CODE: u16 = 2;
    const NFT_REJECT_ICMP_UNREACH: u32 = 0;

    // nft key/data type display hints (6 bits per type)
    const TYPE_IPV4: u32 = 7;
    const TYPE_INET_PROTO: u32 = 12;
    const TYPE_INET_SVC: u32 = 13;
    const TYPE_MARK: u32 = 19;

    const KEY_VIP_PROTO_PORT: u32 = (TYPE_IPV4 << 12) | (TYPE_INET_PROTO << 6) | TYPE_INET_SVC;
    const KEY_EP_RING: u32 =
        (TYPE_IPV4 << 18) | (TYPE_INET_PROTO << 12) | (TYPE_INET_SVC << 6) | TYPE_MARK;
    const KEY_IP_IP_PROTO_PORT: u32 =
        (TYPE_IPV4 << 18) | (TYPE_IPV4 << 12) | (TYPE_INET_PROTO << 6) | TYPE_INET_SVC;
    const DATA_EP_TARGET: u32 = (TYPE_IPV4 << 6) | TYPE_INET_SVC;

    // Max nested attribute payload before starting a fresh NFT_MSG_NEWSETELEM/DELSETELEM (< 65535 u16 limit).
    const ELEM_CHUNK_MAX_BYTES: usize = 44 * 1024;
    // Flush and commit a netlink batch chunk at 4 MiB (comfortably under 8 MiB SO_SNDBUFFORCE)
    // so >65k-service tables stream across multiple NFNL_MSG_BATCH transactions without EMSGSIZE/ENOMEM.
    const SEND_BATCH_FLUSH_BYTES: usize = 4 * 1024 * 1024;

    #[repr(C)]
    struct SockAddrNl {
        nl_family: u16,
        nl_pad: u16,
        nl_pid: u32,
        nl_groups: u32,
    }

    unsafe extern "C" {
        fn socket(domain: i32, ty: i32, protocol: i32) -> i32;
        fn bind(fd: i32, addr: *const SockAddrNl, addrlen: u32) -> i32;
        fn setsockopt(
            fd: i32,
            level: i32,
            optname: i32,
            optval: *const std::ffi::c_void,
            optlen: u32,
        ) -> i32;
        fn send(fd: i32, buf: *const u8, len: usize, flags: i32) -> isize;
        fn recv(fd: i32, buf: *mut u8, len: usize, flags: i32) -> isize;
        fn close(fd: i32) -> i32;
    }

    /// Persistent `NETLINK_NETFILTER` socket with 4 MiB buffers and sequential sequence numbers.
    pub struct NftSocket {
        fd: i32,
        seq: u32,
        affinity_max_size: u32,
        detect_local: DetectLocalMode,
        pod_cidrs_v6: Vec<([u8; 16], [u8; 16])>,
        nodeport_addrs_v4: Vec<Cidr>,
        nodeport_addrs_v6: Vec<([u8; 16], [u8; 16])>,
    }

    impl Drop for NftSocket {
        fn drop(&mut self) {
            unsafe {
                close(self.fd);
            }
        }
    }

    impl NftSocket {
        pub fn open() -> io::Result<Self> {
            let fd = unsafe { socket(AF_NETLINK, SOCK_RAW, NETLINK_NETFILTER) };
            if fd < 0 {
                return Err(io::Error::last_os_error());
            }
            let buf_sz: i32 = 4 * 1024 * 1024;
            let one: i32 = 1;
            unsafe {
                setsockopt(
                    fd,
                    SOL_SOCKET,
                    SO_SNDBUF,
                    (&buf_sz as *const i32).cast(),
                    4,
                );
                setsockopt(
                    fd,
                    SOL_SOCKET,
                    SO_RCVBUF,
                    (&buf_sz as *const i32).cast(),
                    4,
                );
                setsockopt(
                    fd,
                    SOL_NETLINK,
                    NETLINK_EXT_ACK,
                    (&one as *const i32).cast(),
                    4,
                );
                let force_sz: i32 = 8 * 1024 * 1024;
                let _ = setsockopt(fd, SOL_SOCKET, 32, (&force_sz as *const i32).cast(), 4); // SO_SNDBUFFORCE
                let _ = setsockopt(fd, SOL_SOCKET, 33, (&force_sz as *const i32).cast(), 4); // SO_RCVBUFFORCE
            }
            let sa = SockAddrNl {
                nl_family: AF_NETLINK as u16,
                nl_pad: 0,
                nl_pid: 0,
                nl_groups: 0,
            };
            if unsafe { bind(fd, &sa, std::mem::size_of::<SockAddrNl>() as u32) } < 0 {
                let err = io::Error::last_os_error();
                unsafe { close(fd) };
                return Err(err);
            }
            Ok(Self {
                fd,
                seq: 1,
                affinity_max_size: DEFAULT_AFFINITY_MAX_SIZE,
                detect_local: DetectLocalMode::ClusterCidr,
                pod_cidrs_v6: Vec::new(),
                nodeport_addrs_v4: Vec::new(),
                nodeport_addrs_v6: Vec::new(),
            })
        }

        pub fn set_affinity_max_size(&mut self, max_size: u32) {
            self.affinity_max_size = max_size.max(1024);
        }

        pub fn affinity_max_size(&self) -> u32 {
            self.affinity_max_size
        }

        pub fn set_detect_local(&mut self, mode: DetectLocalMode) {
            self.detect_local = mode;
        }

        pub fn set_pod_cidrs_v6(&mut self, cidrs: Vec<([u8; 16], [u8; 16])>) {
            self.pod_cidrs_v6 = cidrs;
        }

        pub fn set_nodeport_addrs(&mut self, v4: Vec<Cidr>, v6: Vec<([u8; 16], [u8; 16])>) {
            self.nodeport_addrs_v4 = v4;
            self.nodeport_addrs_v6 = v6;
        }

        fn next_seq(&mut self) -> u32 {
            let s = self.seq;
            self.seq = self.seq.wrapping_add(1);
            if self.seq == 0 {
                self.seq = 1;
            }
            s
        }

        pub fn query_gen_id(&mut self) -> io::Result<u32> {
            let seq = self.next_seq();
            let mut req = [0u8; 20];
            req[0..4].copy_from_slice(&20u32.to_ne_bytes());
            req[4..6]
                .copy_from_slice(&((NFNL_SUBSYS_NFTABLES << 8) | NFT_MSG_GETGEN).to_ne_bytes());
            req[6..8].copy_from_slice(&NLM_F_REQUEST.to_ne_bytes());
            req[8..12].copy_from_slice(&seq.to_ne_bytes());
            if unsafe { send(self.fd, req.as_ptr(), req.len(), 0) } < 0 {
                return Err(io::Error::last_os_error());
            }
            let mut resp = [0u8; 4096];
            let n = unsafe { recv(self.fd, resp.as_mut_ptr(), resp.len(), 0) };
            if n < 20 {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "short NFT_MSG_GETGEN reply",
                ));
            }
            let mut off = 20usize;
            let total = n as usize;
            while off + 4 <= total {
                let attr_len = u16::from_ne_bytes([resp[off], resp[off + 1]]) as usize;
                let attr_type = u16::from_ne_bytes([resp[off + 2], resp[off + 3]]) & 0x3fff;
                if attr_len < 4 || off + attr_len > total {
                    break;
                }
                if attr_type == NFTA_GEN_ID && attr_len >= 8 {
                    return Ok(u32::from_be_bytes([
                        resp[off + 4],
                        resp[off + 5],
                        resp[off + 6],
                        resp[off + 7],
                    ]));
                }
                off += (attr_len + 3) & !3;
            }
            Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "NFTA_GEN_ID missing",
            ))
        }

        /// Queries the kernel handle of `table` in `family` via `NFT_MSG_GETTABLE`.
        /// Returns `Ok(None)` when the table does not exist (`ENOENT`).
        fn query_table_handle(&mut self, family: u8, table: &str) -> io::Result<Option<u64>> {
            let mut b = NlBatch::new();
            b.start_nft_msg(NFT_MSG_GETTABLE, NLM_F_REQUEST, self, family);
            b.put_str(NFTA_TABLE_NAME, table);
            b.finish_msg();
            if unsafe { send(self.fd, b.buf.as_ptr(), b.buf.len(), 0) } < 0 {
                return Err(io::Error::last_os_error());
            }
            let mut resp = [0u8; 4096];
            let n = unsafe { recv(self.fd, resp.as_mut_ptr(), resp.len(), 0) };
            if n < 20 {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "short NFT_MSG_GETTABLE reply",
                ));
            }
            let msg_type = u16::from_ne_bytes([resp[4], resp[5]]);
            if msg_type == NLMSG_ERROR {
                let err = i32::from_ne_bytes([resp[16], resp[17], resp[18], resp[19]]);
                if -err == 2 {
                    return Ok(None);
                }
                return Err(io::Error::from_raw_os_error(-err));
            }
            let total = n as usize;
            let mut off = 20usize;
            while off + 4 <= total {
                let attr_len = u16::from_ne_bytes([resp[off], resp[off + 1]]) as usize;
                let attr_type = u16::from_ne_bytes([resp[off + 2], resp[off + 3]]) & 0x3fff;
                if attr_len < 4 || off + attr_len > total {
                    break;
                }
                if attr_type == NFTA_TABLE_HANDLE && attr_len >= 12 {
                    return Ok(Some(u64::from_be_bytes([
                        resp[off + 4],
                        resp[off + 5],
                        resp[off + 6],
                        resp[off + 7],
                        resp[off + 8],
                        resp[off + 9],
                        resp[off + 10],
                        resp[off + 11],
                    ])));
                }
                off += (attr_len + 3) & !3;
            }
            Ok(Some(0))
        }

        /// Returns `(ipv4_table_handle, ipv6_table_handle)` for `x-proxy` tables.
        pub fn query_table_handles(&mut self) -> io::Result<(Option<u64>, Option<u64>)> {
            let v4 = self.query_table_handle(NFPROTO_IPV4, TABLE_NAME)?;
            let v6 = self.query_table_handle(NFPROTO_IPV6, TABLE_NAME)?;
            Ok((v4, v6))
        }

        /// Sends a complete `NFNL_MSG_BATCH_BEGIN .. NFNL_MSG_BATCH_END` buffer and validates
        /// the kernel's `NLMSG_ERROR` ACK (or immediate error abort) before returning.
        pub fn commit_batch(&mut self, batch: &NlBatch) -> io::Result<()> {
            let Some(final_seq) = batch.last_nft_seq else {
                return Ok(());
            };
            let sent = unsafe { send(self.fd, batch.buf.as_ptr(), batch.buf.len(), 0) };
            if sent < 0 {
                return Err(io::Error::last_os_error());
            }
            if sent as usize != batch.buf.len() {
                return Err(io::Error::new(
                    io::ErrorKind::WriteZero,
                    "short netlink batch send",
                ));
            }

            let mut recv_buf = [0u8; 65536];
            loop {
                let n = unsafe { recv(self.fd, recv_buf.as_mut_ptr(), recv_buf.len(), 0) };
                if n < 0 {
                    return Err(io::Error::last_os_error());
                }
                let mut off = 0usize;
                let total = n as usize;
                while off + 16 <= total {
                    let nl_len = u32::from_ne_bytes([
                        recv_buf[off],
                        recv_buf[off + 1],
                        recv_buf[off + 2],
                        recv_buf[off + 3],
                    ]) as usize;
                    let nl_type = u16::from_ne_bytes([recv_buf[off + 4], recv_buf[off + 5]]);
                    let nl_seq = u32::from_ne_bytes([
                        recv_buf[off + 8],
                        recv_buf[off + 9],
                        recv_buf[off + 10],
                        recv_buf[off + 11],
                    ]);
                    if nl_len < 16 || off + nl_len > total {
                        break;
                    }
                    if nl_type == NLMSG_ERROR && nl_len >= 20 {
                        let err_code = i32::from_ne_bytes([
                            recv_buf[off + 16],
                            recv_buf[off + 17],
                            recv_buf[off + 18],
                            recv_buf[off + 19],
                        ]);
                        if err_code != 0 {
                            let errno = -err_code;
                            let ext_msg = parse_extack_msg(&recv_buf[off..off + nl_len]);
                            let os_err = io::Error::from_raw_os_error(errno);
                            return Err(io::Error::new(
                                os_err.kind(),
                                format!(
                                    "netlink batch seq={nl_seq} failed: errno={errno} ({os_err}) {ext_msg}"
                                ),
                            ));
                        }
                        if nl_seq == final_seq {
                            return Ok(());
                        }
                    }
                    off += (nl_len + 3) & !3;
                }
            }
        }
    }

    fn parse_extack_msg(msg: &[u8]) -> String {
        if msg.len() < 36 {
            return String::new();
        }
        let mut off = 36usize;
        while off + 4 <= msg.len() {
            let alen = u16::from_ne_bytes([msg[off], msg[off + 1]]) as usize;
            let atype = u16::from_ne_bytes([msg[off + 2], msg[off + 3]]) & 0x3fff;
            if alen < 4 || off + alen > msg.len() {
                break;
            }
            if atype == 1 {
                let s = &msg[off + 4..off + alen];
                let end = s.iter().position(|&b| b == 0).unwrap_or(s.len());
                return String::from_utf8_lossy(&s[..end]).into_owned();
            }
            off += (alen + 3) & !3;
        }
        String::new()
    }

    /// Low-level netlink message and NLA TLV builder.
    pub struct NlBatch {
        buf: Vec<u8>,
        cur_msg_start: usize,
        last_nft_start: Option<usize>,
        last_nft_seq: Option<u32>,
        flush_err: Option<io::Error>,
    }

    impl NlBatch {
        pub fn new() -> Self {
            Self {
                buf: Vec::with_capacity(64 * 1024),
                cur_msg_start: 0,
                last_nft_start: None,
                last_nft_seq: None,
                flush_err: None,
            }
        }

        /// Commits the current `NFNL_MSG_BATCH` chunk if it reaches `SEND_BATCH_FLUSH_BYTES`
        /// and opens a fresh batch so >65k-service tables stream cleanly within `SO_SNDBUFFORCE`.
        fn maybe_flush(&mut self, sock: &mut NftSocket) {
            if self.flush_err.is_some() || self.buf.len() < SEND_BATCH_FLUSH_BYTES {
                return;
            }
            self.end_batch(sock);
            if let Err(e) = sock.commit_batch(self) {
                self.flush_err = Some(e);
                return;
            }
            self.buf.clear();
            self.cur_msg_start = 0;
            self.last_nft_start = None;
            self.last_nft_seq = None;
            self.begin_batch(sock);
        }

        /// Commits any remaining buffered messages and propagates any earlier chunk flush error.
        fn commit(&mut self, sock: &mut NftSocket) -> io::Result<()> {
            if let Some(e) = self.flush_err.take() {
                return Err(e);
            }
            if self.last_nft_seq.is_none() {
                return Ok(());
            }
            self.end_batch(sock);
            sock.commit_batch(self)
        }
        pub fn begin_batch(&mut self, sock: &mut NftSocket) {
            self.start_msg(
                NFNL_MSG_BATCH_BEGIN,
                NLM_F_REQUEST,
                sock.next_seq(),
                0,
                NFNL_SUBSYS_NFTABLES,
            );
            self.finish_msg();
        }

        pub fn end_batch(&mut self, sock: &mut NftSocket) {
            // Flag the final NFT_MSG_* with NLM_F_ACK so the kernel emits an ACK on full commit
            // (Linux nfnetlink_rcv_batch never ACKs NFNL_MSG_BATCH_END itself).
            if let Some(pos) = self.last_nft_start {
                let flags = u16::from_ne_bytes([self.buf[pos + 6], self.buf[pos + 7]]) | NLM_F_ACK;
                self.buf[pos + 6..pos + 8].copy_from_slice(&flags.to_ne_bytes());
            }
            self.start_msg(
                NFNL_MSG_BATCH_END,
                NLM_F_REQUEST,
                sock.next_seq(),
                0,
                NFNL_SUBSYS_NFTABLES,
            );
            self.finish_msg();
        }

        fn start_nft_msg(&mut self, msg_id: u16, flags: u16, sock: &mut NftSocket, family: u8) {
            let nl_type = (NFNL_SUBSYS_NFTABLES << 8) | msg_id;
            let seq = sock.next_seq();
            self.last_nft_start = Some(self.buf.len());
            self.last_nft_seq = Some(seq);
            self.start_msg(nl_type, flags, seq, family, 0);
        }
        fn start_msg(&mut self, nl_type: u16, flags: u16, seq: u32, family: u8, res_id: u16) {
            self.cur_msg_start = self.buf.len();
            // nlmsghdr (16 bytes)
            self.buf.extend_from_slice(&0u32.to_ne_bytes()); // patched on finish_msg
            self.buf.extend_from_slice(&nl_type.to_ne_bytes());
            self.buf.extend_from_slice(&flags.to_ne_bytes());
            self.buf.extend_from_slice(&seq.to_ne_bytes());
            self.buf.extend_from_slice(&0u32.to_ne_bytes()); // pid
            // nfgenmsg (4 bytes)
            self.buf.push(family);
            self.buf.push(NFNETLINK_V0);
            self.buf.extend_from_slice(&res_id.to_be_bytes());
        }

        fn finish_msg(&mut self) {
            while self.buf.len() % 4 != 0 {
                self.buf.push(0);
            }
            let len = (self.buf.len() - self.cur_msg_start) as u32;
            self.buf[self.cur_msg_start..self.cur_msg_start + 4]
                .copy_from_slice(&len.to_ne_bytes());
        }

        fn put_attr(&mut self, attr_type: u16, payload: &[u8]) {
            let len = (4 + payload.len()) as u16;
            self.buf.extend_from_slice(&len.to_ne_bytes());
            self.buf.extend_from_slice(&attr_type.to_ne_bytes());
            self.buf.extend_from_slice(payload);
            while self.buf.len() % 4 != 0 {
                self.buf.push(0);
            }
        }

        fn put_str(&mut self, attr_type: u16, s: &str) {
            let len = (4 + s.len() + 1) as u16;
            self.buf.extend_from_slice(&len.to_ne_bytes());
            self.buf.extend_from_slice(&attr_type.to_ne_bytes());
            self.buf.extend_from_slice(s.as_bytes());
            self.buf.push(0);
            while self.buf.len() % 4 != 0 {
                self.buf.push(0);
            }
        }

        fn put_u32_be(&mut self, attr_type: u16, v: u32) {
            self.put_attr(attr_type, &v.to_be_bytes());
        }

        fn put_i32_be(&mut self, attr_type: u16, v: i32) {
            self.put_attr(attr_type, &v.to_be_bytes());
        }

        fn put_u64_be(&mut self, attr_type: u16, v: u64) {
            self.put_attr(attr_type, &v.to_be_bytes());
        }

        fn put_u8(&mut self, attr_type: u16, v: u8) {
            self.put_attr(attr_type, &[v]);
        }

        fn nest_start(&mut self, attr_type: u16) -> usize {
            let pos = self.buf.len();
            self.buf.extend_from_slice(&0u16.to_ne_bytes());
            self.buf
                .extend_from_slice(&(attr_type | NLA_F_NESTED).to_ne_bytes());
            pos
        }

        fn nest_end(&mut self, pos: usize) {
            let len = self.buf.len() - pos;
            debug_assert!(len <= u16::MAX as usize, "nested attr overflow: {len}");
            let len16 = len as u16;
            self.buf[pos..pos + 2].copy_from_slice(&len16.to_ne_bytes());
            while self.buf.len() % 4 != 0 {
                self.buf.push(0);
            }
        }

        // --- High-level nftables builders ---

        pub fn add_table(&mut self, sock: &mut NftSocket, table: &str) {
            self.start_nft_msg(
                NFT_MSG_NEWTABLE,
                NLM_F_REQUEST | NLM_F_CREATE,
                sock,
                NFPROTO_IPV4,
            );
            self.put_str(NFTA_TABLE_NAME, table);
            self.finish_msg();
        }

        pub fn del_table(&mut self, sock: &mut NftSocket, table: &str) {
            self.start_nft_msg(NFT_MSG_DELTABLE, NLM_F_REQUEST, sock, NFPROTO_IPV4);
            self.put_str(NFTA_TABLE_NAME, table);
            self.finish_msg();
        }

        #[allow(clippy::too_many_arguments)]
        pub fn add_set(
            &mut self,
            sock: &mut NftSocket,
            table: &str,
            name: &str,
            set_id: u32,
            flags: u32,
            key_type: u32,
            key_len: u32,
            data_type: Option<u32>,
            data_len: Option<u32>,
            size: Option<u32>,
        ) {
            self.start_nft_msg(
                NFT_MSG_NEWSET,
                NLM_F_REQUEST | NLM_F_CREATE,
                sock,
                NFPROTO_IPV4,
            );
            self.put_str(NFTA_SET_TABLE, table);
            self.put_str(NFTA_SET_NAME, name);
            self.put_u32_be(NFTA_SET_ID, set_id);
            if flags != 0 {
                self.put_u32_be(NFTA_SET_FLAGS, flags);
            }
            self.put_u32_be(NFTA_SET_KEY_TYPE, key_type);
            self.put_u32_be(NFTA_SET_KEY_LEN, key_len);
            if let Some(dt) = data_type {
                self.put_u32_be(NFTA_SET_DATA_TYPE, dt);
            }
            if let Some(dl) = data_len {
                self.put_u32_be(NFTA_SET_DATA_LEN, dl);
            }
            if let Some(sz) = size {
                let d = self.nest_start(NFTA_SET_DESC);
                self.put_u32_be(NFTA_SET_DESC_SIZE, sz);
                self.nest_end(d);
            }
            self.finish_msg();
        }

        pub fn add_regular_chain(&mut self, sock: &mut NftSocket, table: &str, name: &str) {
            self.start_nft_msg(
                NFT_MSG_NEWCHAIN,
                NLM_F_REQUEST | NLM_F_CREATE,
                sock,
                NFPROTO_IPV4,
            );
            self.put_str(NFTA_CHAIN_TABLE, table);
            self.put_str(NFTA_CHAIN_NAME, name);
            self.finish_msg();
        }

        pub fn del_chain(&mut self, sock: &mut NftSocket, table: &str, name: &str) {
            self.start_nft_msg(NFT_MSG_DELCHAIN, NLM_F_REQUEST, sock, NFPROTO_IPV4);
            self.put_str(NFTA_CHAIN_TABLE, table);
            self.put_str(NFTA_CHAIN_NAME, name);
            self.finish_msg();
        }

        pub fn add_base_chain(
            &mut self,
            sock: &mut NftSocket,
            table: &str,
            name: &str,
            chain_type: &str,
            hooknum: u32,
            priority: i32,
            policy: u32,
        ) {
            self.start_nft_msg(
                NFT_MSG_NEWCHAIN,
                NLM_F_REQUEST | NLM_F_CREATE,
                sock,
                NFPROTO_IPV4,
            );
            self.put_str(NFTA_CHAIN_TABLE, table);
            self.put_str(NFTA_CHAIN_NAME, name);
            self.put_str(NFTA_CHAIN_TYPE, chain_type);
            let h = self.nest_start(NFTA_CHAIN_HOOK);
            self.put_u32_be(NFTA_HOOK_HOOKNUM, hooknum);
            self.put_i32_be(NFTA_HOOK_PRIORITY, priority);
            self.nest_end(h);
            self.put_u32_be(NFTA_CHAIN_POLICY, policy);
            self.finish_msg();
        }

        fn put_expr<F: FnOnce(&mut Self)>(&mut self, name: &str, f: F) {
            let elem = self.nest_start(NFTA_LIST_ELEM);
            self.put_str(NFTA_EXPR_NAME, name);
            let data = self.nest_start(NFTA_EXPR_DATA);
            f(self);
            self.nest_end(data);
            self.nest_end(elem);
        }

        fn expr_payload(&mut self, dreg: u32, base: u32, offset: u32, len: u32) {
            self.put_expr("payload", |b| {
                b.put_u32_be(NFTA_PAYLOAD_DREG, dreg);
                b.put_u32_be(NFTA_PAYLOAD_BASE, base);
                b.put_u32_be(NFTA_PAYLOAD_OFFSET, offset);
                b.put_u32_be(NFTA_PAYLOAD_LEN, len);
            });
        }

        fn expr_meta(&mut self, dreg: u32, key: u32) {
            self.put_expr("meta", |b| {
                b.put_u32_be(NFTA_META_DREG, dreg);
                b.put_u32_be(NFTA_META_KEY, key);
            });
        }
        fn expr_meta_set(&mut self, sreg: u32, key: u32) {
            self.put_expr("meta", |b| {
                b.put_u32_be(NFTA_META_SREG, sreg);
                b.put_u32_be(NFTA_META_KEY, key);
            });
        }

        fn expr_bitwise_mask_xor(&mut self, reg: u32, mask_ne: u32, xor_ne: u32) {
            self.put_expr("bitwise", |b| {
                b.put_u32_be(NFTA_BITWISE_SREG, reg);
                b.put_u32_be(NFTA_BITWISE_DREG, reg);
                b.put_u32_be(NFTA_BITWISE_LEN, 4);
                let m = b.nest_start(NFTA_BITWISE_MASK);
                b.put_attr(NFTA_DATA_VALUE, &mask_ne.to_ne_bytes());
                b.nest_end(m);
                let x = b.nest_start(NFTA_BITWISE_XOR);
                b.put_attr(NFTA_DATA_VALUE, &xor_ne.to_ne_bytes());
                b.nest_end(x);
            });
        }

        /// `meta mark set meta mark | 0x4000` (KEP-3866 masquerade mark).
        fn expr_mark_for_masq(&mut self) {
            self.expr_meta(NFT_REG_1, NFT_META_MARK);
            self.expr_bitwise_mask_xor(NFT_REG_1, !MASQ_MARK_BIT, MASQ_MARK_BIT);
            self.expr_meta_set(NFT_REG_1, NFT_META_MARK);
        }

        fn expr_v4_daddr_not_loopback(&mut self) {
            self.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 1);
            self.put_expr("cmp", |b| {
                b.put_u32_be(NFTA_CMP_SREG, NFT_REG_1);
                b.put_u32_be(NFTA_CMP_OP, NFT_CMP_NEQ);
                let d = b.nest_start(NFTA_CMP_DATA);
                b.put_attr(NFTA_DATA_VALUE, &[127u8]);
                b.nest_end(d);
            });
        }

        fn expr_v6_daddr_not_loopback(&mut self) {
            self.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
            self.put_expr("cmp", |b| {
                b.put_u32_be(NFTA_CMP_SREG, NFT_REG_1);
                b.put_u32_be(NFTA_CMP_OP, NFT_CMP_NEQ);
                let d = b.nest_start(NFTA_CMP_DATA);
                b.put_attr(
                    NFTA_DATA_VALUE,
                    &[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1u8],
                );
                b.nest_end(d);
            });
        }

        fn expr_numgen_random(&mut self, dreg: u32, modulus: u32) {
            self.put_expr("numgen", |b| {
                b.put_u32_be(NFTA_NG_DREG, dreg);
                b.put_u32_be(NFTA_NG_MODULUS, modulus);
                b.put_u32_be(NFTA_NG_TYPE, NFT_NG_RANDOM);
            });
        }

        fn expr_lookup(&mut self, set: &str, sreg: u32, dreg: Option<u32>) {
            self.put_expr("lookup", |b| {
                b.put_str(NFTA_LOOKUP_SET, set);
                b.put_u32_be(NFTA_LOOKUP_SREG, sreg);
                if let Some(d) = dreg {
                    b.put_u32_be(NFTA_LOOKUP_DREG, d);
                }
            });
        }

        fn expr_nat_dnat(&mut self, reg_addr: u32, reg_proto: u32) {
            self.put_expr("nat", |b| {
                b.put_u32_be(NFTA_NAT_TYPE, NFT_NAT_DNAT);
                b.put_u32_be(NFTA_NAT_FAMILY, NFPROTO_IPV4 as u32);
                b.put_u32_be(NFTA_NAT_REG_ADDR_MIN, reg_addr);
                b.put_u32_be(NFTA_NAT_REG_PROTO_MIN, reg_proto);
            });
        }

        fn expr_immediate_verdict(&mut self, code: i32, chain: Option<&str>) {
            self.put_expr("immediate", |b| {
                b.put_u32_be(NFTA_IMMEDIATE_DREG, NFT_REG_VERDICT);
                let data = b.nest_start(NFTA_IMMEDIATE_DATA);
                let v = b.nest_start(NFTA_DATA_VERDICT);
                b.put_i32_be(NFTA_VERDICT_CODE, code);
                if let Some(c) = chain {
                    b.put_str(NFTA_VERDICT_CHAIN, c);
                }
                b.nest_end(v);
                b.nest_end(data);
            });
        }

        fn expr_ct(&mut self, dreg: u32, key: u32, dir: Option<u8>) {
            self.put_expr("ct", |b| {
                b.put_u32_be(NFTA_CT_DREG, dreg);
                b.put_u32_be(NFTA_CT_KEY, key);
                if let Some(d) = dir {
                    b.put_u8(NFTA_CT_DIRECTION, d);
                }
            });
        }

        fn expr_bitwise_mask(&mut self, reg: u32, mask_ne: u32) {
            self.put_expr("bitwise", |b| {
                b.put_u32_be(NFTA_BITWISE_SREG, reg);
                b.put_u32_be(NFTA_BITWISE_DREG, reg);
                b.put_u32_be(NFTA_BITWISE_LEN, 4);
                let m = b.nest_start(NFTA_BITWISE_MASK);
                b.put_attr(NFTA_DATA_VALUE, &mask_ne.to_ne_bytes());
                b.nest_end(m);
                let x = b.nest_start(NFTA_BITWISE_XOR);
                b.put_attr(NFTA_DATA_VALUE, &0u32.to_ne_bytes());
                b.nest_end(x);
            });
        }

        fn expr_meta_iifname_match(&mut self, name: &str, prefix: bool, invert: bool) {
            self.expr_meta(NFT_REG_1, NFT_META_IIFNAME);
            let mut bytes = name.as_bytes().to_vec();
            if !prefix {
                bytes.push(0);
            }
            if bytes.len() > 16 {
                bytes.truncate(16);
            }
            self.put_expr("cmp", |b| {
                b.put_u32_be(NFTA_CMP_SREG, NFT_REG_1);
                b.put_u32_be(NFTA_CMP_OP, if invert { NFT_CMP_NEQ } else { NFT_CMP_EQ });
                let d = b.nest_start(NFTA_CMP_DATA);
                b.put_attr(NFTA_DATA_VALUE, &bytes);
                b.nest_end(d);
            });
        }

        fn expr_cmp_neq_zero(&mut self, reg: u32) {
            self.put_expr("cmp", |b| {
                b.put_u32_be(NFTA_CMP_SREG, reg);
                b.put_u32_be(NFTA_CMP_OP, NFT_CMP_NEQ);
                let d = b.nest_start(NFTA_CMP_DATA);
                b.put_attr(NFTA_DATA_VALUE, &0u32.to_ne_bytes());
                b.nest_end(d);
            });
        }

        fn expr_dynset_update(&mut self, set: &str, sreg_key: u32, sreg_data: u32, timeout_ms: u64) {
            self.put_expr("dynset", |b| {
                b.put_str(NFTA_DYNSET_SET_NAME, set);
                b.put_u32_be(NFTA_DYNSET_OP, NFT_DYNSET_OP_UPDATE);
                b.put_u32_be(NFTA_DYNSET_SREG_KEY, sreg_key);
                b.put_u32_be(NFTA_DYNSET_SREG_DATA, sreg_data);
                b.put_u64_be(NFTA_DYNSET_TIMEOUT, timeout_ms);
            });
        }

        fn expr_masq(&mut self) {
            self.put_expr("masq", |_| {});
        }

        fn expr_reject_icmp_port_unreach(&mut self) {
            self.put_expr("reject", |b| {
                b.put_u32_be(NFTA_REJECT_TYPE, NFT_REJECT_ICMP_UNREACH);
                b.put_u8(NFTA_REJECT_ICMP_CODE, 3); // ICMP_PORT_UNREACH
            });
        }

        fn add_rule<F: FnOnce(&mut Self)>(&mut self, sock: &mut NftSocket, table: &str, chain: &str, f: F) {
            self.start_nft_msg(
                NFT_MSG_NEWRULE,
                NLM_F_REQUEST | NLM_F_CREATE | NLM_F_APPEND,
                sock,
                NFPROTO_IPV4,
            );
            self.put_str(NFTA_RULE_TABLE, table);
            self.put_str(NFTA_RULE_CHAIN, chain);
            let exprs = self.nest_start(NFTA_RULE_EXPRESSIONS);
            f(self);
            self.nest_end(exprs);
            self.finish_msg();
        }

        fn expr_lookup_inv(&mut self, set: &str, sreg: u32) {
            self.put_expr("lookup", |b| {
                b.put_str(NFTA_LOOKUP_SET, set);
                b.put_u32_be(NFTA_LOOKUP_SREG, sreg);
                b.put_u32_be(NFTA_LOOKUP_FLAGS, NFT_LOOKUP_F_INV);
            });
        }

        fn expr_fib_daddr_local(&mut self) {
            self.put_expr("fib", |b| {
                b.put_u32_be(NFTA_FIB_DREG, NFT_REG_1);
                b.put_u32_be(NFTA_FIB_RESULT, NFT_FIB_RESULT_ADDRTYPE);
                b.put_u32_be(NFTA_FIB_FLAGS, NFTA_FIB_F_DADDR);
            });
            self.put_expr("cmp", |b| {
                b.put_u32_be(NFTA_CMP_SREG, NFT_REG_1);
                b.put_u32_be(NFTA_CMP_OP, NFT_CMP_EQ);
                let d = b.nest_start(NFTA_CMP_DATA);
                b.put_attr(NFTA_DATA_VALUE, &RTN_LOCAL.to_ne_bytes());
                b.nest_end(d);
            });
        }

        fn add_concat_interval_set(
            &mut self,
            sock: &mut NftSocket,
            table: &str,
            name: &str,
            set_id: u32,
            key_type: u32,
            key_len: u32,
            field_lens: &[u32],
        ) {
            self.start_nft_msg(
                NFT_MSG_NEWSET,
                NLM_F_REQUEST | NLM_F_CREATE,
                sock,
                NFPROTO_IPV4,
            );
            self.put_str(NFTA_SET_TABLE, table);
            self.put_str(NFTA_SET_NAME, name);
            self.put_u32_be(NFTA_SET_ID, set_id);
            self.put_u32_be(NFTA_SET_FLAGS, NFT_SET_INTERVAL | NFT_SET_CONCAT);
            self.put_u32_be(NFTA_SET_KEY_TYPE, key_type);
            self.put_u32_be(NFTA_SET_KEY_LEN, key_len);
            let d = self.nest_start(NFTA_SET_DESC);
            let c = self.nest_start(NFTA_SET_DESC_CONCAT);
            for &fl in field_lens {
                let elem = self.nest_start(NFTA_LIST_ELEM);
                self.put_u32_be(NFTA_SET_FIELD_LEN, fl);
                self.nest_end(elem);
            }
            self.nest_end(c);
            self.nest_end(d);
            self.finish_msg();
        }

        fn add_v4_cidr_intervals(
            &mut self,
            sock: &mut NftSocket,
            table: &str,
            set_name: &str,
            cidrs: &[Cidr],
        ) {
            if cidrs.is_empty() {
                return;
            }
            let mut raw: Vec<(u32, u64)> = cidrs
                .iter()
                .filter(|c| c.size > 0)
                .map(|c| (c.base, (c.base as u64) + (c.size as u64)))
                .collect();
            raw.sort_unstable();
            let mut ranges: Vec<(u32, u64)> = Vec::with_capacity(raw.len());
            for (st, en) in raw {
                if let Some(last) = ranges.last_mut() {
                    if (st as u64) <= last.1 {
                        if en > last.1 {
                            last.1 = en;
                        }
                        continue;
                    }
                }
                ranges.push((st, en));
            }
            if ranges.is_empty() {
                return;
            }
            self.start_nft_msg(
                NFT_MSG_NEWSETELEM,
                NLM_F_REQUEST | NLM_F_CREATE,
                sock,
                NFPROTO_IPV4,
            );
            self.put_str(NFTA_SET_ELEM_LIST_TABLE, table);
            self.put_str(NFTA_SET_ELEM_LIST_SET, set_name);
            let list = self.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
            if ranges[0].0 > 0 {
                let e = self.nest_start(NFTA_LIST_ELEM);
                let k = self.nest_start(NFTA_SET_ELEM_KEY);
                self.put_attr(NFTA_DATA_VALUE, &0u32.to_be_bytes());
                self.nest_end(k);
                self.put_u32_be(NFTA_SET_ELEM_FLAGS, NFT_SET_ELEM_INTERVAL_END);
                self.nest_end(e);
            }
            for (start, end_excl) in ranges {
                let e1 = self.nest_start(NFTA_LIST_ELEM);
                let k1 = self.nest_start(NFTA_SET_ELEM_KEY);
                self.put_attr(NFTA_DATA_VALUE, &start.to_be_bytes());
                self.nest_end(k1);
                self.nest_end(e1);
                if end_excl <= u32::MAX as u64 {
                    let e2 = self.nest_start(NFTA_LIST_ELEM);
                    let k2 = self.nest_start(NFTA_SET_ELEM_KEY);
                    self.put_attr(NFTA_DATA_VALUE, &(end_excl as u32).to_be_bytes());
                    self.nest_end(k2);
                    self.put_u32_be(NFTA_SET_ELEM_FLAGS, NFT_SET_ELEM_INTERVAL_END);
                    self.nest_end(e2);
                }
            }
            self.nest_end(list);
            self.finish_msg();
        }

        fn put_fw_allow_elems(
            &mut self,
            sock: &mut NftSocket,
            table: &str,
            msg_id: u16,
            flags: u16,
            elems: &[([u8; 16], [u8; 16])],
        ) {
            if elems.is_empty() {
                return;
            }
            let mut idx = 0;
            while idx < elems.len() {
                self.start_nft_msg(msg_id, flags, sock, NFPROTO_IPV4);
                self.put_str(NFTA_SET_ELEM_LIST_TABLE, table);
                self.put_str(NFTA_SET_ELEM_LIST_SET, "firewall_allow");
                let list = self.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                let list_start = self.buf.len();
                while idx < elems.len() && (self.buf.len() - list_start) < ELEM_CHUNK_MAX_BYTES {
                    let (start, end) = &elems[idx];
                    let e = self.nest_start(NFTA_LIST_ELEM);
                    let k = self.nest_start(NFTA_SET_ELEM_KEY);
                    self.put_attr(NFTA_DATA_VALUE, start);
                    self.nest_end(k);
                    let ke = self.nest_start(NFTA_SET_ELEM_KEY_END);
                    self.put_attr(NFTA_DATA_VALUE, end);
                    self.nest_end(ke);
                    self.nest_end(e);
                    idx += 1;
                }
                self.nest_end(list);
                self.finish_msg();
                self.maybe_flush(sock);
            }
        }

        pub fn add_lb_chain_and_rule(&mut self, sock: &mut NftSocket, table: &str, k: u32) {
            let chain = format!("lb-{k}");
            self.add_regular_chain(sock, table, &chain);
            self.add_rule(sock, table, &chain, |b| {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                b.expr_meta(NFT_REG32_01, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_02, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_numgen_random(NFT_REG32_03, k);
                b.expr_lookup("ep_ring", NFT_REG_1, Some(NFT_REG_1));
                b.expr_nat_dnat(NFT_REG_1, NFT_REG32_01);
            });
            let chain_ext = format!("lb-ext-{k}");
            self.add_regular_chain(sock, table, &chain_ext);
            self.add_rule(sock, table, &chain_ext, |b| {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                b.expr_meta(NFT_REG32_01, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_02, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_numgen_random(NFT_REG32_03, k);
                b.expr_lookup("ep_ring_ext", NFT_REG_1, Some(NFT_REG_1));
                b.expr_nat_dnat(NFT_REG_1, NFT_REG32_01);
            });
        }

        fn add_np_lb_chain_and_rule(&mut self, sock: &mut NftSocket, table: &str, k: u32) {
            let chain = format!("np-lb-{k}");
            self.add_regular_chain(sock, table, &chain);
            self.add_rule(sock, table, &chain, |b| {
                b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_numgen_random(NFT_REG32_02, k);
                b.expr_lookup("nodeport_ep_ring", NFT_REG_1, Some(NFT_REG_1));
                b.expr_nat_dnat(NFT_REG_1, NFT_REG32_01);
            });
        }

        fn add_aff_record_chain(&mut self, sock: &mut NftSocket, table: &str, timeout_secs: u32) {
            let chain = format!("aff-record-{timeout_secs}");
            self.add_regular_chain(sock, table, &chain);
            let timeout_ms = (timeout_secs as u64).saturating_mul(1_000);
            self.add_rule(sock, table, &chain, |b| {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 12, 4);
                b.expr_ct(NFT_REG32_01, NFT_CT_DST_IP, Some(0));
                b.expr_meta(NFT_REG32_02, NFT_META_L4PROTO);
                b.expr_ct(NFT_REG32_03, NFT_CT_PROTO_DST, Some(0));
                b.expr_ct(NFT_REG_2, NFT_CT_SRC_IP, Some(1));
                b.expr_ct(NFT_REG32_05, NFT_CT_PROTO_SRC, Some(1));
                b.expr_dynset_update("affinity", NFT_REG_1, NFT_REG_2, timeout_ms);
            });
        }

        fn add_elems_jump(&mut self, sock: &mut NftSocket, table: &str, set: &str, elems: &[([u8; 12], String)]) {
            if elems.is_empty() {
                return;
            }
            let mut idx = 0;
            while idx < elems.len() {
                self.start_nft_msg(
                    NFT_MSG_NEWSETELEM,
                    NLM_F_REQUEST | NLM_F_CREATE,
                    sock,
                    NFPROTO_IPV4,
                );
                self.put_str(NFTA_SET_ELEM_LIST_TABLE, table);
                self.put_str(NFTA_SET_ELEM_LIST_SET, set);
                let list = self.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                let list_start = self.buf.len();
                while idx < elems.len() && (self.buf.len() - list_start) < ELEM_CHUNK_MAX_BYTES {
                    let elem = self.nest_start(NFTA_LIST_ELEM);
                    let k = self.nest_start(NFTA_SET_ELEM_KEY);
                    self.put_attr(NFTA_DATA_VALUE, &elems[idx].0);
                    self.nest_end(k);
                    let d = self.nest_start(NFTA_SET_ELEM_DATA);
                    let v = self.nest_start(NFTA_DATA_VERDICT);
                    self.put_i32_be(NFTA_VERDICT_CODE, NFT_JUMP);
                    self.put_str(NFTA_VERDICT_CHAIN, &elems[idx].1);
                    self.nest_end(v);
                    self.nest_end(d);
                    self.nest_end(elem);
                    idx += 1;
                }
                self.nest_end(list);
                self.finish_msg();
                self.maybe_flush(sock);
            }
        }
        pub fn add_all_static_rules(&mut self, sock: &mut NftSocket, table: &str, attach_hooks: bool) {
            // services_int (pod-originated traffic: ip saddr @pod_cidrs):
            self.add_rule(sock, table, "services_int", |b| {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 12, 4);
                b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                b.expr_meta(NFT_REG32_02, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_03, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("affinity", NFT_REG_1, Some(NFT_REG_1));
                b.expr_nat_dnat(NFT_REG_1, NFT_REG32_01);
            });
            self.add_rule(sock, table, "services_int", |b| {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                b.expr_meta(NFT_REG32_01, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_02, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("single_ep", NFT_REG_1, Some(NFT_REG_1));
                b.expr_nat_dnat(NFT_REG_1, NFT_REG32_01);
            });
            self.add_rule(sock, table, "services_int", |b| {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                b.expr_meta(NFT_REG32_01, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_02, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("service_dispatch", NFT_REG_1, Some(NFT_REG_VERDICT));
            });
            // Pod -> NodePort (local non-loopback interface IPs; hairpin handled by @hairpin_connections)
            let filter_np_addrs = !sock.nodeport_addrs_v4.is_empty();
            self.add_rule(sock, table, "services_int", |b| {
                b.expr_fib_daddr_local();
                b.expr_v4_daddr_not_loopback();
                if filter_np_addrs {
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                    b.expr_lookup("nodeport_addrs", NFT_REG_1, None);
                }
                b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("nodeport_single_ep", NFT_REG_1, Some(NFT_REG_1));
                b.expr_nat_dnat(NFT_REG_1, NFT_REG32_01);
            });
            self.add_rule(sock, table, "services_int", |b| {
                b.expr_fib_daddr_local();
                b.expr_v4_daddr_not_loopback();
                if filter_np_addrs {
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                    b.expr_lookup("nodeport_addrs", NFT_REG_1, None);
                }
                b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("nodeport_dispatch", NFT_REG_1, Some(NFT_REG_VERDICT));
            });

            // services_ext (external/host traffic: ip saddr != @pod_cidrs, incl. NodePort):
            // KEP-3866: mark Cluster-policy VIPs for postrouting masquerade (preserves source IP for Local)
            self.add_rule(sock, table, "services_ext", |b| {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                b.expr_meta(NFT_REG32_01, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_02, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("masq_vips", NFT_REG_1, None);
                b.expr_mark_for_masq();
            });
            // NodePort masquerade mark MUST run before @affinity so pinned NodePort hits still SNAT
            self.add_rule(sock, table, "services_ext", |b| {
                b.expr_fib_daddr_local();
                b.expr_v4_daddr_not_loopback();
                if filter_np_addrs {
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                    b.expr_lookup("nodeport_addrs", NFT_REG_1, None);
                }
                b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("nodeport_masq", NFT_REG_1, None);
                b.expr_mark_for_masq();
            });
            self.add_rule(sock, table, "services_ext", |b| {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 12, 4);
                b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                b.expr_meta(NFT_REG32_02, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_03, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("affinity", NFT_REG_1, Some(NFT_REG_1));
                b.expr_nat_dnat(NFT_REG_1, NFT_REG32_01);
            });
            self.add_rule(sock, table, "services_ext", |b| {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                b.expr_meta(NFT_REG32_01, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_02, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("single_ep_ext", NFT_REG_1, Some(NFT_REG_1));
                b.expr_nat_dnat(NFT_REG_1, NFT_REG32_01);
            });
            self.add_rule(sock, table, "services_ext", |b| {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                b.expr_meta(NFT_REG32_01, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_02, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("service_dispatch_ext", NFT_REG_1, Some(NFT_REG_VERDICT));
            });
            self.add_rule(sock, table, "services_ext", |b| {
                b.expr_fib_daddr_local();
                b.expr_v4_daddr_not_loopback();
                if filter_np_addrs {
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                    b.expr_lookup("nodeport_addrs", NFT_REG_1, None);
                }
                b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("nodeport_single_ep", NFT_REG_1, Some(NFT_REG_1));
                b.expr_nat_dnat(NFT_REG_1, NFT_REG32_01);
            });
            self.add_rule(sock, table, "services_ext", |b| {
                b.expr_fib_daddr_local();
                b.expr_v4_daddr_not_loopback();
                if filter_np_addrs {
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                    b.expr_lookup("nodeport_addrs", NFT_REG_1, None);
                }
                b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("nodeport_dispatch", NFT_REG_1, Some(NFT_REG_VERDICT));
            });
            let detect_local = sock.detect_local.clone();
            // services dispatcher: internal vs external based on KEP-2450 DetectLocalMode
            match &detect_local {
                DetectLocalMode::ClusterCidr | DetectLocalMode::NodeCidr => {
                    self.add_rule(sock, table, "services", |b| {
                        b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 12, 4);
                        b.expr_lookup("pod_cidrs", NFT_REG_1, None);
                        b.expr_immediate_verdict(NFT_JUMP, Some("services_int"));
                    });
                    self.add_rule(sock, table, "services", |b| {
                        b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 12, 4);
                        b.expr_lookup_inv("pod_cidrs", NFT_REG_1);
                        b.expr_immediate_verdict(NFT_JUMP, Some("services_ext"));
                    });
                }
                DetectLocalMode::InterfaceNamePrefix(pfx) => {
                    self.add_rule(sock, table, "services", |b| {
                        b.expr_meta_iifname_match(pfx, true, false);
                        b.expr_immediate_verdict(NFT_JUMP, Some("services_int"));
                    });
                    self.add_rule(sock, table, "services", |b| {
                        b.expr_meta_iifname_match(pfx, true, true);
                        b.expr_immediate_verdict(NFT_JUMP, Some("services_ext"));
                    });
                }
                DetectLocalMode::BridgeInterface(br) => {
                    self.add_rule(sock, table, "services", |b| {
                        b.expr_meta_iifname_match(br, false, false);
                        b.expr_immediate_verdict(NFT_JUMP, Some("services_int"));
                    });
                    self.add_rule(sock, table, "services", |b| {
                        b.expr_meta_iifname_match(br, false, true);
                        b.expr_immediate_verdict(NFT_JUMP, Some("services_ext"));
                    });
                }
            }

            if !attach_hooks {
                return;
            }

            // Pre-DNAT LoadBalancerSourceRanges firewall (priority -110 = dstnat - 10)
            for ch in ["filter_prerouting_fw", "filter_output_fw"] {
                match &detect_local {
                    DetectLocalMode::ClusterCidr | DetectLocalMode::NodeCidr => {
                        self.add_rule(sock, table, ch, |b| {
                            b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 12, 4);
                            b.expr_lookup("pod_cidrs", NFT_REG_1, None);
                            b.expr_immediate_verdict(NFT_RETURN, None);
                        });
                    }
                    DetectLocalMode::InterfaceNamePrefix(pfx) if ch == "filter_prerouting_fw" => {
                        self.add_rule(sock, table, ch, |b| {
                            b.expr_meta_iifname_match(pfx, true, false);
                            b.expr_immediate_verdict(NFT_RETURN, None);
                        });
                    }
                    DetectLocalMode::BridgeInterface(br) if ch == "filter_prerouting_fw" => {
                        self.add_rule(sock, table, ch, |b| {
                            b.expr_meta_iifname_match(br, false, false);
                            b.expr_immediate_verdict(NFT_RETURN, None);
                        });
                    }
                    _ => {}
                }
                self.add_rule(sock, table, ch, |b| {
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                    b.expr_meta(NFT_REG32_01, NFT_META_L4PROTO);
                    b.expr_payload(NFT_REG32_02, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                    b.expr_lookup("firewall_vips", NFT_REG_1, None);
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                    b.expr_meta(NFT_REG32_01, NFT_META_L4PROTO);
                    b.expr_payload(NFT_REG32_02, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                    b.expr_payload(NFT_REG32_03, NFT_PAYLOAD_NETWORK_HEADER, 12, 4);
                    b.expr_lookup_inv("firewall_allow", NFT_REG_1);
                    b.expr_immediate_verdict(NF_DROP as i32, None);
                });
            }

            // nat_prerouting -> jump services; nat_output -> jump services (CIDR) or services_ext (iifname modes)
            self.add_rule(sock, table, "nat_prerouting", |b| {
                b.expr_immediate_verdict(NFT_JUMP, Some("services"));
            });
            let out_nat_target = match detect_local {
                DetectLocalMode::ClusterCidr | DetectLocalMode::NodeCidr => "services",
                DetectLocalMode::InterfaceNamePrefix(_) | DetectLocalMode::BridgeInterface(_) => "services_ext",
            };
            self.add_rule(sock, table, "nat_output", |b| {
                b.expr_immediate_verdict(NFT_JUMP, Some(out_nat_target));
            });
            // nat_postrouting rule 1: O(1) vmap dispatch to shared per-timeoutSeconds aff-record-<T> chain
            // Uses NFT_JUMP so execution returns to nat_postrouting for hairpin masquerade.
            self.add_rule(sock, table, "nat_postrouting", |b| {
                b.expr_ct(NFT_REG_1, NFT_CT_STATE, None);
                b.expr_bitwise_mask(NFT_REG_1, 0x0000_0008);
                b.expr_cmp_neq_zero(NFT_REG_1);
                b.expr_ct(NFT_REG_1, NFT_CT_STATUS, None);
                b.expr_bitwise_mask(NFT_REG_1, 0x0000_0020);
                b.expr_cmp_neq_zero(NFT_REG_1);
                b.expr_ct(NFT_REG_1, NFT_CT_DST_IP, Some(0));
                b.expr_meta(NFT_REG32_01, NFT_META_L4PROTO);
                b.expr_ct(NFT_REG32_02, NFT_CT_PROTO_DST, Some(0));
                b.expr_lookup("affinity_dispatch", NFT_REG_1, Some(NFT_REG_VERDICT));
            });
            // nat_postrouting rule 1b: NodePort SessionAffinity recorder via @nodeport_affinity_dispatch
            self.add_rule(sock, table, "nat_postrouting", |b| {
                b.expr_ct(NFT_REG_1, NFT_CT_STATE, None);
                b.expr_bitwise_mask(NFT_REG_1, 0x0000_0008);
                b.expr_cmp_neq_zero(NFT_REG_1);
                b.expr_ct(NFT_REG_1, NFT_CT_STATUS, None);
                b.expr_bitwise_mask(NFT_REG_1, 0x0000_0020);
                b.expr_cmp_neq_zero(NFT_REG_1);
                b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
                b.expr_ct(NFT_REG32_01, NFT_CT_PROTO_DST, Some(0));
                b.expr_lookup("nodeport_affinity_dispatch", NFT_REG_1, Some(NFT_REG_VERDICT));
            });

            // nat_postrouting rule 2: hairpin masquerade via single global @hairpin_connections
            self.add_rule(sock, table, "nat_postrouting", |b| {
                b.expr_ct(NFT_REG_1, NFT_CT_STATUS, None);
                b.expr_bitwise_mask(NFT_REG_1, 0x0000_0020);
                b.expr_cmp_neq_zero(NFT_REG_1);
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 12, 4);
                b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                b.expr_meta(NFT_REG32_02, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_03, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("hairpin_connections", NFT_REG_1, None);
                b.expr_masq();
            });
            // nat_postrouting rule 3: KEP-3866 external/NodePort Cluster-policy masquerade via mark bit 0x4000
            self.add_rule(sock, table, "nat_postrouting", |b| {
                b.expr_ct(NFT_REG_1, NFT_CT_STATUS, None);
                b.expr_bitwise_mask(NFT_REG_1, 0x0000_0020);
                b.expr_cmp_neq_zero(NFT_REG_1);
                b.expr_meta(NFT_REG_1, NFT_META_MARK);
                b.expr_bitwise_mask(NFT_REG_1, MASQ_MARK_BIT);
                b.expr_cmp_neq_zero(NFT_REG_1);
                b.expr_masq();
            });

            // filter_endpoints_int (pod traffic)
            self.add_rule(sock, table, "filter_endpoints_int", |b| {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                b.expr_meta(NFT_REG32_01, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_02, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("no_ep_drop", NFT_REG_1, None);
                b.expr_immediate_verdict(NF_DROP as i32, None);
            });
            self.add_rule(sock, table, "filter_endpoints_int", |b| {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                b.expr_meta(NFT_REG32_01, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_02, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("no_ep_reject", NFT_REG_1, None);
                b.expr_reject_icmp_port_unreach();
            });
            self.add_rule(sock, table, "filter_endpoints_int", |b| {
                b.expr_fib_daddr_local();
                b.expr_v4_daddr_not_loopback();
                if filter_np_addrs {
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                    b.expr_lookup("nodeport_addrs", NFT_REG_1, None);
                }
                b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("nodeport_no_ep_drop", NFT_REG_1, None);
                b.expr_immediate_verdict(NF_DROP as i32, None);
            });
            self.add_rule(sock, table, "filter_endpoints_int", |b| {
                b.expr_fib_daddr_local();
                b.expr_v4_daddr_not_loopback();
                if filter_np_addrs {
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                    b.expr_lookup("nodeport_addrs", NFT_REG_1, None);
                }
                b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("nodeport_no_ep_reject", NFT_REG_1, None);
                b.expr_reject_icmp_port_unreach();
            });

            // filter_endpoints_ext (external/host traffic + NodePort)
            self.add_rule(sock, table, "filter_endpoints_ext", |b| {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                b.expr_meta(NFT_REG32_01, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_02, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("no_ep_drop_ext", NFT_REG_1, None);
                b.expr_immediate_verdict(NF_DROP as i32, None);
            });
            self.add_rule(sock, table, "filter_endpoints_ext", |b| {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                b.expr_meta(NFT_REG32_01, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_02, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("no_ep_reject_ext", NFT_REG_1, None);
                b.expr_reject_icmp_port_unreach();
            });
            self.add_rule(sock, table, "filter_endpoints_ext", |b| {
                b.expr_fib_daddr_local();
                b.expr_v4_daddr_not_loopback();
                if filter_np_addrs {
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                    b.expr_lookup("nodeport_addrs", NFT_REG_1, None);
                }
                b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("nodeport_no_ep_drop", NFT_REG_1, None);
                b.expr_immediate_verdict(NF_DROP as i32, None);
            });
            self.add_rule(sock, table, "filter_endpoints_ext", |b| {
                b.expr_fib_daddr_local();
                b.expr_v4_daddr_not_loopback();
                if filter_np_addrs {
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                    b.expr_lookup("nodeport_addrs", NFT_REG_1, None);
                }
                b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("nodeport_no_ep_reject", NFT_REG_1, None);
                b.expr_reject_icmp_port_unreach();
            });

            // filter_endpoints dispatcher: internal vs external
            match &detect_local {
                DetectLocalMode::ClusterCidr | DetectLocalMode::NodeCidr => {
                    self.add_rule(sock, table, "filter_endpoints", |b| {
                        b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 12, 4);
                        b.expr_lookup("pod_cidrs", NFT_REG_1, None);
                        b.expr_immediate_verdict(NFT_JUMP, Some("filter_endpoints_int"));
                    });
                    self.add_rule(sock, table, "filter_endpoints", |b| {
                        b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 12, 4);
                        b.expr_lookup_inv("pod_cidrs", NFT_REG_1);
                        b.expr_immediate_verdict(NFT_JUMP, Some("filter_endpoints_ext"));
                    });
                }
                DetectLocalMode::InterfaceNamePrefix(pfx) => {
                    self.add_rule(sock, table, "filter_endpoints", |b| {
                        b.expr_meta_iifname_match(pfx, true, false);
                        b.expr_immediate_verdict(NFT_JUMP, Some("filter_endpoints_int"));
                    });
                    self.add_rule(sock, table, "filter_endpoints", |b| {
                        b.expr_meta_iifname_match(pfx, true, true);
                        b.expr_immediate_verdict(NFT_JUMP, Some("filter_endpoints_ext"));
                    });
                }
                DetectLocalMode::BridgeInterface(br) => {
                    self.add_rule(sock, table, "filter_endpoints", |b| {
                        b.expr_meta_iifname_match(br, false, false);
                        b.expr_immediate_verdict(NFT_JUMP, Some("filter_endpoints_int"));
                    });
                    self.add_rule(sock, table, "filter_endpoints", |b| {
                        b.expr_meta_iifname_match(br, false, true);
                        b.expr_immediate_verdict(NFT_JUMP, Some("filter_endpoints_ext"));
                    });
                }
            }

            let out_flt_target = match detect_local {
                DetectLocalMode::ClusterCidr | DetectLocalMode::NodeCidr => "filter_endpoints",
                DetectLocalMode::InterfaceNamePrefix(_) | DetectLocalMode::BridgeInterface(_) => {
                    "filter_endpoints_ext"
                }
            };
            for (ch, target) in [
                ("filter_forward", "filter_endpoints"),
                ("filter_input", "filter_endpoints"),
                ("filter_output", out_flt_target),
            ] {
                self.add_rule(sock, table, ch, |b| {
                    b.expr_ct(NFT_REG_1, NFT_CT_STATE, None);
                    b.expr_bitwise_mask(NFT_REG_1, 0x0000_0008);
                    b.expr_cmp_neq_zero(NFT_REG_1);
                    b.expr_immediate_verdict(NFT_JUMP, Some(target));
                });
            }
        }

        fn put_elem_value(&mut self, key: &[u8], data: Option<&[u8]>) {
            let elem = self.nest_start(NFTA_LIST_ELEM);
            let k = self.nest_start(NFTA_SET_ELEM_KEY);
            self.put_attr(NFTA_DATA_VALUE, key);
            self.nest_end(k);
            if let Some(val) = data {
                let d = self.nest_start(NFTA_SET_ELEM_DATA);
                self.put_attr(NFTA_DATA_VALUE, val);
                self.nest_end(d);
            }
            self.nest_end(elem);
        }

        fn put_elem_verdict_goto(&mut self, key: &[u8], target_chain: &str) {
            let elem = self.nest_start(NFTA_LIST_ELEM);
            let k = self.nest_start(NFTA_SET_ELEM_KEY);
            self.put_attr(NFTA_DATA_VALUE, key);
            self.nest_end(k);
            let d = self.nest_start(NFTA_SET_ELEM_DATA);
            let v = self.nest_start(NFTA_DATA_VERDICT);
            self.put_i32_be(NFTA_VERDICT_CODE, NFT_GOTO);
            self.put_str(NFTA_VERDICT_CHAIN, target_chain);
            self.nest_end(v);
            self.nest_end(d);
            self.nest_end(elem);
        }

        pub fn add_elems_kv(
            &mut self,
            sock: &mut NftSocket,
            table: &str,
            set: &str,
            elems: &[(&[u8], Option<&[u8]>)],
        ) {
            if elems.is_empty() {
                return;
            }
            let mut idx = 0;
            while idx < elems.len() {
                self.start_nft_msg(
                    NFT_MSG_NEWSETELEM,
                    NLM_F_REQUEST | NLM_F_CREATE,
                    sock,
                    NFPROTO_IPV4,
                );
                self.put_str(NFTA_SET_ELEM_LIST_TABLE, table);
                self.put_str(NFTA_SET_ELEM_LIST_SET, set);
                let list = self.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                let list_start = self.buf.len();
                while idx < elems.len() && (self.buf.len() - list_start) < ELEM_CHUNK_MAX_BYTES {
                    let (k, v) = elems[idx];
                    self.put_elem_value(k, v);
                    idx += 1;
                }
                self.nest_end(list);
                self.finish_msg();
                self.maybe_flush(sock);
            }
        }

        pub fn del_elems_k(&mut self, sock: &mut NftSocket, table: &str, set: &str, keys: &[&[u8]]) {
            if keys.is_empty() {
                return;
            }
            let mut idx = 0;
            while idx < keys.len() {
                self.start_nft_msg(NFT_MSG_DELSETELEM, NLM_F_REQUEST, sock, NFPROTO_IPV4);
                self.put_str(NFTA_SET_ELEM_LIST_TABLE, table);
                self.put_str(NFTA_SET_ELEM_LIST_SET, set);
                let list = self.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                let list_start = self.buf.len();
                while idx < keys.len() && (self.buf.len() - list_start) < ELEM_CHUNK_MAX_BYTES {
                    self.put_elem_value(keys[idx], None);
                    idx += 1;
                }
                self.nest_end(list);
                self.finish_msg();
                self.maybe_flush(sock);
            }
        }

        pub fn add_elems_goto(
            &mut self,
            sock: &mut NftSocket,
            table: &str,
            set: &str,
            elems: &[([u8; 12], String)],
        ) {
            if elems.is_empty() {
                return;
            }
            let mut idx = 0;
            while idx < elems.len() {
                self.start_nft_msg(
                    NFT_MSG_NEWSETELEM,
                    NLM_F_REQUEST | NLM_F_CREATE,
                    sock,
                    NFPROTO_IPV4,
                );
                self.put_str(NFTA_SET_ELEM_LIST_TABLE, table);
                self.put_str(NFTA_SET_ELEM_LIST_SET, set);
                let list = self.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                let list_start = self.buf.len();
                while idx < elems.len() && (self.buf.len() - list_start) < ELEM_CHUNK_MAX_BYTES {
                    self.put_elem_verdict_goto(&elems[idx].0, &elems[idx].1);
                    idx += 1;
                }
                self.nest_end(list);
                self.finish_msg();
                self.maybe_flush(sock);
            }
        }
    }

    #[inline]
    fn proto_num(p: Proto) -> u8 {
        match p {
            Proto::Tcp => 6,
            Proto::Udp => 17,
            Proto::Sctp => 132,
        }
    }

    #[inline]
    fn enc_vip_key(vip: u32, proto: Proto, port: u16) -> [u8; 12] {
        let mut out = [0u8; 12];
        out[0..4].copy_from_slice(&vip.to_be_bytes());
        out[4] = proto_num(proto);
        out[8..10].copy_from_slice(&port.to_be_bytes());
        out
    }

    #[inline]
    fn enc_ring_key(vip: u32, proto: Proto, port: u16, slot: u32) -> [u8; 16] {
        let mut out = [0u8; 16];
        out[0..4].copy_from_slice(&vip.to_be_bytes());
        out[4] = proto_num(proto);
        out[8..10].copy_from_slice(&port.to_be_bytes());
        // Linux nft_ng_random_eval writes host-endian u32 into register
        out[12..16].copy_from_slice(&slot.to_ne_bytes());
        out
    }

    #[inline]
    fn enc_ip_ip_key(ip1: u32, ip2: u32, proto: Proto, port: u16) -> [u8; 16] {
        let mut out = [0u8; 16];
        out[0..4].copy_from_slice(&ip1.to_be_bytes());
        out[4..8].copy_from_slice(&ip2.to_be_bytes());
        out[8] = proto_num(proto);
        out[12..14].copy_from_slice(&port.to_be_bytes());
        out
    }

    #[inline]
    fn enc_target_val(ip: u32, port: u16) -> [u8; 8] {
        let mut out = [0u8; 8];
        out[0..4].copy_from_slice(&ip.to_be_bytes());
        out[4..6].copy_from_slice(&port.to_be_bytes());
        out
    }

    /// O(1) userspace mirror of live kernel `x-proxy` set/map membership and endpoint hairpin refcounts.
    /// Eliminates O(N log N) re-indexing on incremental syncs and keeps `@hairpin_connections` exact.
    pub struct KernelMirror {
        ring: HashMap<(u32, u8, u16, bool, u32), (u32, u16)>,
        single: HashMap<(u32, u8, u16, bool), (u32, u16)>,
        dispatch: HashSet<(u32, u8, u16, bool)>,
        hairpin_refs: HashMap<(u32, u8, u16), usize>,
        lb_chains: HashSet<u32>,
        np_lb_chains: HashSet<u32>,
        affinity_enabled: HashSet<(u32, u8, u16)>,
        nodeport_affinity: HashSet<(u8, u16)>,
        affinity_chains: HashSet<u32>,
        firewall_ranges: HashMap<(u32, u8, u16), Vec<([u8; 16], [u8; 16])>>,
    }

    impl KernelMirror {
        pub fn from_table(tbl: &NftTable) -> Self {
            let mut ring = HashMap::with_capacity(tbl.ep_ring_map.len());
            let mut single = HashMap::with_capacity(tbl.single_ep_map.len());
            let mut dispatch = HashSet::with_capacity(tbl.dispatch_vmap.len());
            let mut hairpin_refs: HashMap<(u32, u8, u16), usize> = HashMap::new();
            let mut affinity_enabled = HashSet::with_capacity(tbl.affinity_timeout_map.len());
            let lb_chains: HashSet<u32> = tbl.lb_chains.iter().copied().collect();

            for (pk, t) in &tbl.single_ep_map {
                let p = proto_num(pk.key.proto);
                single.insert((pk.key.vip, p, pk.key.port, pk.is_external), (t.ep_ip, t.ep_port));
                if !pk.is_external {
                    *hairpin_refs.entry((t.ep_ip, p, t.ep_port)).or_insert(0) += 1;
                }
            }
            for (rk, t) in &tbl.ep_ring_map {
                let p = proto_num(rk.path.key.proto);
                ring.insert(
                    (rk.path.key.vip, p, rk.path.key.port, rk.path.is_external, rk.slot),
                    (t.ep_ip, t.ep_port),
                );
                if !rk.path.is_external {
                    *hairpin_refs.entry((t.ep_ip, p, t.ep_port)).or_insert(0) += 1;
                }
            }
            for (pk, _) in &tbl.dispatch_vmap {
                dispatch.insert((pk.key.vip, proto_num(pk.key.proto), pk.key.port, pk.is_external));
            }
            let mut affinity_chains = HashSet::new();
            for (pk, t_secs) in tbl.affinity_timeout_map.iter().filter(|(pk, _)| !pk.is_external) {
                affinity_enabled.insert((pk.key.vip, proto_num(pk.key.proto), pk.key.port));
                affinity_chains.insert(*t_secs);
            }
            Self {
                ring,
                single,
                dispatch,
                hairpin_refs,
                lb_chains,
                np_lb_chains: HashSet::new(),
                affinity_enabled,
                nodeport_affinity: HashSet::new(),
                affinity_chains,
                firewall_ranges: tbl
                    .firewall_ranges
                    .iter()
                    .map(|(sk, ranges)| {
                        let elems = ranges
                            .iter()
                            .filter(|c| c.size > 0)
                            .map(|c| {
                                let end_ip = c.base.saturating_add(c.size.saturating_sub(1));
                                (
                                    enc_fw_key(sk.vip, sk.proto, sk.port, c.base),
                                    enc_fw_key(sk.vip, sk.proto, sk.port, end_ip),
                                )
                            })
                            .collect();
                        ((sk.vip, proto_num(sk.proto), sk.port), elems)
                    })
                    .collect(),
            }
        }

        pub fn has_affinity(&self) -> bool {
            !self.affinity_enabled.is_empty() || !self.nodeport_affinity.is_empty()
        }
    }

    /// Commits a full `proxy_core::NftTable` atomically over direct `NETLINK_NETFILTER`
    /// and returns an O(1) `KernelMirror` for subsequent incremental syncs.
    pub fn apply_full_table(
        sock: &mut NftSocket,
        tbl: &NftTable,
        attach_hooks: bool,
    ) -> io::Result<KernelMirror> {
        // Phase 1: atomic table recreate + schema (9 O(1) sets/maps + base/lb chains + rules)
        let mut b = NlBatch::new();
        b.begin_batch(sock);
        b.add_table(sock, TABLE_NAME);
        b.del_table(sock, TABLE_NAME);
        b.add_table(sock, TABLE_NAME);

        // 9 O(1) global sets & maps
        b.add_set(
            sock,
            TABLE_NAME,
            "single_ep",
            1,
            NFT_SET_MAP,
            KEY_VIP_PROTO_PORT,
            12,
            Some(DATA_EP_TARGET),
            Some(8),
            None,
        );
        b.add_set(
            sock,
            TABLE_NAME,
            "ep_ring",
            2,
            NFT_SET_MAP,
            KEY_EP_RING,
            16,
            Some(DATA_EP_TARGET),
            Some(8),
            None,
        );
        b.add_set(
            sock,
            TABLE_NAME,
            "affinity_dispatch",
            3,
            NFT_SET_MAP,
            KEY_VIP_PROTO_PORT,
            12,
            Some(NFT_DATA_VERDICT),
            None,
            None,
        );
        b.add_set(
            sock,
            TABLE_NAME,
            "affinity",
            4,
            NFT_SET_MAP | NFT_SET_TIMEOUT | NFT_SET_EVAL,
            KEY_IP_IP_PROTO_PORT,
            16,
            Some(DATA_EP_TARGET),
            Some(8),
            Some(sock.affinity_max_size),
        );
        b.add_set(
            sock,
            TABLE_NAME,
            "no_ep_reject",
            5,
            0,
            KEY_VIP_PROTO_PORT,
            12,
            None,
            None,
            None,
        );
        b.add_set(
            sock,
            TABLE_NAME,
            "no_ep_drop",
            6,
            0,
            KEY_VIP_PROTO_PORT,
            12,
            None,
            None,
            None,
        );
        b.add_set(
            sock,
            TABLE_NAME,
            "hairpin_connections",
            7,
            0,
            KEY_IP_IP_PROTO_PORT,
            16,
            None,
            None,
            None,
        );
        b.add_set(
            sock,
            TABLE_NAME,
            "cluster_ips",
            8,
            0,
            TYPE_IPV4,
            4,
            None,
            None,
            None,
        );
        b.add_set(
            sock,
            TABLE_NAME,
            "service_dispatch",
            9,
            NFT_SET_MAP,
            KEY_VIP_PROTO_PORT,
            12,
            Some(NFT_DATA_VERDICT),
            None,
            None,
        );
        // External-path sets (for externalTrafficPolicy: Local vs Cluster)
        b.add_set(sock, TABLE_NAME, "pod_cidrs", 10, NFT_SET_INTERVAL, TYPE_IPV4, 4, None, None, None);
        b.add_set(sock, TABLE_NAME, "single_ep_ext", 11, NFT_SET_MAP, KEY_VIP_PROTO_PORT, 12, Some(DATA_EP_TARGET), Some(8), None);
        b.add_set(sock, TABLE_NAME, "ep_ring_ext", 12, NFT_SET_MAP, KEY_EP_RING, 16, Some(DATA_EP_TARGET), Some(8), None);
        b.add_set(sock, TABLE_NAME, "service_dispatch_ext", 13, NFT_SET_MAP, KEY_VIP_PROTO_PORT, 12, Some(NFT_DATA_VERDICT), None, None);
        b.add_set(sock, TABLE_NAME, "no_ep_reject_ext", 14, 0, KEY_VIP_PROTO_PORT, 12, None, None, None);
        b.add_set(sock, TABLE_NAME, "no_ep_drop_ext", 15, 0, KEY_VIP_PROTO_PORT, 12, None, None, None);
        // LoadBalancerSourceRanges pre-DNAT firewall sets
        b.add_set(sock, TABLE_NAME, "firewall_vips", 16, 0, KEY_VIP_PROTO_PORT, 12, None, None, None);
        b.add_concat_interval_set(sock, TABLE_NAME, "firewall_allow", 17, KEY_FW_ALLOW, 16, &[4, 4, 4, 4]);
        // NodePort global O(1) maps/sets
        b.add_set(sock, TABLE_NAME, "nodeport_single_ep", 18, NFT_SET_MAP, KEY_NP_PROTO_PORT, 8, Some(DATA_EP_TARGET), Some(8), None);
        b.add_set(sock, TABLE_NAME, "nodeport_ep_ring", 19, NFT_SET_MAP, KEY_NP_RING, 12, Some(DATA_EP_TARGET), Some(8), None);
        b.add_set(sock, TABLE_NAME, "nodeport_dispatch", 20, NFT_SET_MAP, KEY_NP_PROTO_PORT, 8, Some(NFT_DATA_VERDICT), None, None);
        b.add_set(sock, TABLE_NAME, "nodeport_no_ep_drop", 21, 0, KEY_NP_PROTO_PORT, 8, None, None, None);
        b.add_set(sock, TABLE_NAME, "nodeport_no_ep_reject", 22, 0, KEY_NP_PROTO_PORT, 8, None, None, None);
        b.add_set(sock, TABLE_NAME, "masq_vips", 23, 0, KEY_VIP_PROTO_PORT, 12, None, None, None);
        b.add_set(sock, TABLE_NAME, "nodeport_masq", 24, 0, KEY_NP_PROTO_PORT, 8, None, None, None);
        b.add_set(sock, TABLE_NAME, "nodeport_affinity_dispatch", 25, NFT_SET_MAP, KEY_NP_PROTO_PORT, 8, Some(NFT_DATA_VERDICT), None, None);
        b.add_set(sock, TABLE_NAME, "nodeport_addrs", 26, NFT_SET_INTERVAL, TYPE_IPV4, 4, None, None, None);

        // Chains: lb-<k> + lb-ext-<k> + services_{int,ext} + optional hooks
        for &k in &tbl.lb_chains {
            b.add_lb_chain_and_rule(sock, TABLE_NAME, k);
        }
        b.add_regular_chain(sock, TABLE_NAME, "services_int");
        b.add_regular_chain(sock, TABLE_NAME, "services_ext");
        b.add_regular_chain(sock, TABLE_NAME, "services");

        // Encode all elements directly into binary netlink messages inside the SAME atomic batch!
        let single_buf: Vec<([u8; 12], [u8; 8])> = tbl
            .single_ep_map
            .iter()
            .filter(|(pk, _)| !pk.is_external)
            .map(|(pk, t)| {
                (
                    enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port),
                    enc_target_val(t.ep_ip, t.ep_port),
                )
            })
            .collect();
        let single_refs: Vec<(&[u8], Option<&[u8]>)> = single_buf
            .iter()
            .map(|(k, v)| (k.as_slice(), Some(v.as_slice())))
            .collect();
        b.add_elems_kv(sock, TABLE_NAME, "single_ep", &single_refs);

        let ring_buf: Vec<([u8; 16], [u8; 8])> = tbl
            .ep_ring_map
            .iter()
            .filter(|(rk, _)| !rk.path.is_external)
            .map(|(rk, t)| {
                (
                    enc_ring_key(rk.path.key.vip, rk.path.key.proto, rk.path.key.port, rk.slot),
                    enc_target_val(t.ep_ip, t.ep_port),
                )
            })
            .collect();
        let ring_refs: Vec<(&[u8], Option<&[u8]>)> = ring_buf
            .iter()
            .map(|(k, v)| (k.as_slice(), Some(v.as_slice())))
            .collect();
        b.add_elems_kv(sock, TABLE_NAME, "ep_ring", &ring_refs);

        let mut aff_chains: Vec<u32> = tbl
            .affinity_timeout_map
            .iter()
            .filter(|(pk, _)| !pk.is_external)
            .map(|(_, t)| *t)
            .collect();
        aff_chains.sort_unstable();
        aff_chains.dedup();
        for t_secs in aff_chains {
            b.add_aff_record_chain(sock, TABLE_NAME, t_secs);
        }
        let aff_buf: Vec<([u8; 12], String)> = tbl
            .affinity_timeout_map
            .iter()
            .filter(|(pk, _)| !pk.is_external)
            .map(|(pk, t)| (enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port), format!("aff-record-{t}")))
            .collect();
        b.add_elems_jump(sock, TABLE_NAME, "affinity_dispatch", &aff_buf);
        let norej_buf: Vec<[u8; 12]> = tbl
            .no_ep_reject_set
            .iter()
            .filter(|pk| !pk.is_external)
            .map(|pk| enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port))
            .collect();
        let norej_refs: Vec<(&[u8], Option<&[u8]>)> =
            norej_buf.iter().map(|k| (k.as_slice(), None)).collect();
        b.add_elems_kv(sock, TABLE_NAME, "no_ep_reject", &norej_refs);

        let nodrop_buf: Vec<[u8; 12]> = tbl
            .no_ep_drop_set
            .iter()
            .filter(|pk| !pk.is_external)
            .map(|pk| enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port))
            .collect();
        let nodrop_refs: Vec<(&[u8], Option<&[u8]>)> =
            nodrop_buf.iter().map(|k| (k.as_slice(), None)).collect();
        b.add_elems_kv(sock, TABLE_NAME, "no_ep_drop", &nodrop_refs);

        let mut hp_buf: Vec<[u8; 16]> = Vec::new();
        for (pk, t) in tbl.single_ep_map.iter().filter(|(pk, _)| !pk.is_external) {
            hp_buf.push(enc_ip_ip_key(t.ep_ip, t.ep_ip, pk.key.proto, t.ep_port));
        }
        for (rk, t) in tbl.ep_ring_map.iter().filter(|(rk, _)| !rk.path.is_external) {
            hp_buf.push(enc_ip_ip_key(t.ep_ip, t.ep_ip, rk.path.key.proto, t.ep_port));
        }
        hp_buf.sort_unstable();
        hp_buf.dedup();
        let hp_refs: Vec<(&[u8], Option<&[u8]>)> =
            hp_buf.iter().map(|k| (k.as_slice(), None)).collect();
        b.add_elems_kv(sock, TABLE_NAME, "hairpin_connections", &hp_refs);

        let cip_buf: Vec<[u8; 4]> = tbl
            .cluster_ips_set
            .iter()
            .map(|ip| ip.to_be_bytes())
            .collect();
        let cip_refs: Vec<(&[u8], Option<&[u8]>)> =
            cip_buf.iter().map(|k| (k.as_slice(), None)).collect();
        b.add_elems_kv(sock, TABLE_NAME, "cluster_ips", &cip_refs);

        let disp_buf: Vec<([u8; 12], String)> = tbl
            .dispatch_vmap
            .iter()
            .filter(|(pk, _)| !pk.is_external)
            .map(|(pk, k)| (enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port), format!("lb-{k}")))
            .collect();
        b.add_elems_goto(sock, TABLE_NAME, "service_dispatch", &disp_buf);


        // Populate @pod_cidrs, external-path sets, and LoadBalancerSourceRanges firewall sets
        b.add_v4_cidr_intervals(sock, TABLE_NAME, "pod_cidrs", &tbl.pod_cidrs_set);
        let np_addrs_v4 = sock.nodeport_addrs_v4.clone();
        b.add_v4_cidr_intervals(sock, TABLE_NAME, "nodeport_addrs", &np_addrs_v4);

        let se_ext: Vec<([u8; 12], [u8; 8])> = tbl
            .single_ep_map
            .iter()
            .filter(|(pk, _)| pk.is_external)
            .map(|(pk, t)| (enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port), enc_target_val(t.ep_ip, t.ep_port)))
            .collect();
        let se_ext_refs: Vec<(&[u8], Option<&[u8]>)> = se_ext.iter().map(|(k, v)| (k.as_slice(), Some(v.as_slice()))).collect();
        b.add_elems_kv(sock, TABLE_NAME, "single_ep_ext", &se_ext_refs);

        let rg_ext: Vec<([u8; 16], [u8; 8])> = tbl
            .ep_ring_map
            .iter()
            .filter(|(rk, _)| rk.path.is_external)
            .map(|(rk, t)| (enc_ring_key(rk.path.key.vip, rk.path.key.proto, rk.path.key.port, rk.slot), enc_target_val(t.ep_ip, t.ep_port)))
            .collect();
        let rg_ext_refs: Vec<(&[u8], Option<&[u8]>)> = rg_ext.iter().map(|(k, v)| (k.as_slice(), Some(v.as_slice()))).collect();
        b.add_elems_kv(sock, TABLE_NAME, "ep_ring_ext", &rg_ext_refs);

        let dp_ext: Vec<([u8; 12], String)> = tbl
            .dispatch_vmap
            .iter()
            .filter(|(pk, _)| pk.is_external)
            .map(|(pk, k)| (enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port), format!("lb-ext-{k}")))
            .collect();
        b.add_elems_goto(sock, TABLE_NAME, "service_dispatch_ext", &dp_ext);

        let nr_ext: Vec<[u8; 12]> = tbl
            .no_ep_reject_set
            .iter()
            .filter(|pk| pk.is_external)
            .map(|pk| enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port))
            .collect();
        let nr_ext_refs: Vec<(&[u8], Option<&[u8]>)> = nr_ext.iter().map(|k| (k.as_slice(), None)).collect();
        b.add_elems_kv(sock, TABLE_NAME, "no_ep_reject_ext", &nr_ext_refs);

        let nd_ext: Vec<[u8; 12]> = tbl
            .no_ep_drop_set
            .iter()
            .filter(|pk| pk.is_external)
            .map(|pk| enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port))
            .collect();
        let nd_ext_refs: Vec<(&[u8], Option<&[u8]>)> = nd_ext.iter().map(|k| (k.as_slice(), None)).collect();
        b.add_elems_kv(sock, TABLE_NAME, "no_ep_drop_ext", &nd_ext_refs);

        if !tbl.firewall_ranges.is_empty() {
            let mut fw_vips: Vec<[u8; 12]> = Vec::new();
            let mut fw_allow: Vec<([u8; 16], [u8; 16])> = Vec::new();
            for (sk, ranges) in &tbl.firewall_ranges {
                fw_vips.push(enc_vip_key(sk.vip, sk.proto, sk.port));
                for c in ranges {
                    if c.size == 0 {
                        continue;
                    }
                    let end_ip = c.base.saturating_add(c.size.saturating_sub(1));
                    fw_allow.push((
                        enc_fw_key(sk.vip, sk.proto, sk.port, c.base),
                        enc_fw_key(sk.vip, sk.proto, sk.port, end_ip),
                    ));
                }
            }
            let fw_vip_refs: Vec<(&[u8], Option<&[u8]>)> = fw_vips.iter().map(|k| (k.as_slice(), None)).collect();
            b.add_elems_kv(sock, TABLE_NAME, "firewall_vips", &fw_vip_refs);
            b.put_fw_allow_elems(sock, TABLE_NAME, NFT_MSG_NEWSETELEM, NLM_F_REQUEST | NLM_F_CREATE, &fw_allow);
        }
        // Create base hook chains and attach all static rules in the final batch AFTER all
        // set elements have streamed, so traffic never observes half-populated sets.
        if attach_hooks {
            b.add_base_chain(sock, TABLE_NAME, "filter_prerouting_fw", "filter", NF_INET_PRE_ROUTING, NF_IP_PRI_FIREWALL, NF_ACCEPT);
            b.add_base_chain(sock, TABLE_NAME, "filter_output_fw", "filter", NF_INET_LOCAL_OUT, NF_IP_PRI_FIREWALL, NF_ACCEPT);
            b.add_base_chain(sock, TABLE_NAME, "nat_prerouting", "nat", NF_INET_PRE_ROUTING, NF_IP_PRI_NAT_DST, NF_ACCEPT);
            b.add_base_chain(sock, TABLE_NAME, "nat_output", "nat", NF_INET_LOCAL_OUT, NF_IP_PRI_NAT_DST, NF_ACCEPT);
            b.add_base_chain(sock, TABLE_NAME, "nat_postrouting", "nat", NF_INET_POST_ROUTING, NF_IP_PRI_NAT_SRC, NF_ACCEPT);
            b.add_regular_chain(sock, TABLE_NAME, "filter_endpoints_int");
            b.add_regular_chain(sock, TABLE_NAME, "filter_endpoints_ext");
            b.add_regular_chain(sock, TABLE_NAME, "filter_endpoints");
            b.add_base_chain(sock, TABLE_NAME, "filter_forward", "filter", NF_INET_FORWARD, NF_IP_PRI_FILTER, NF_ACCEPT);
            b.add_base_chain(sock, TABLE_NAME, "filter_output", "filter", NF_INET_LOCAL_OUT, NF_IP_PRI_FILTER, NF_ACCEPT);
            b.add_base_chain(sock, TABLE_NAME, "filter_input", "filter", NF_INET_LOCAL_IN, NF_IP_PRI_FILTER, NF_ACCEPT);
        }
        b.add_all_static_rules(sock, TABLE_NAME, attach_hooks);
        b.commit(sock)?;
        Ok(KernelMirror::from_table(tbl))
    }

    #[inline]
    fn enc_fw_key(vip: u32, proto: Proto, port: u16, src_ip: u32) -> [u8; 16] {
        let mut out = [0u8; 16];
        out[0..4].copy_from_slice(&vip.to_be_bytes());
        out[4] = proto_num(proto);
        out[8..10].copy_from_slice(&port.to_be_bytes());
        out[12..16].copy_from_slice(&src_ip.to_be_bytes());
        out
    }

    #[inline]
    fn enc_np_key(proto: Proto, node_port: u16) -> [u8; 8] {
        let mut out = [0u8; 8];
        out[0] = proto_num(proto);
        out[4..6].copy_from_slice(&node_port.to_be_bytes());
        out
    }

    #[inline]
    fn enc_np_ring_key(proto: Proto, node_port: u16, slot: u32) -> [u8; 12] {
        let mut out = [0u8; 12];
        out[0] = proto_num(proto);
        out[4..6].copy_from_slice(&node_port.to_be_bytes());
        out[8..12].copy_from_slice(&slot.to_ne_bytes());
        out
    }

    /// Syncs NodePort entries (`old_nps` -> `new_nps`) into `@nodeport_*` sets/maps.
    pub fn sync_nodeports_v4(
        sock: &mut NftSocket,
        mirror: &mut KernelMirror,
        old_nps: &[NodePortEntry],
        new_nps: &[NodePortEntry],
    ) -> io::Result<usize> {
        if old_nps.is_empty() && new_nps.is_empty() {
            return Ok(0);
        }
        let mut b = NlBatch::new();
        b.begin_batch(sock);
        let mut ops = 0usize;

        let mut del_np_aff: Vec<(u8, u16)> = Vec::new();
        let mut add_np_aff: Vec<(u8, u16)> = Vec::new();
        let mut new_aff_chains: Vec<u32> = Vec::new();
        let mut new_np_lb: Vec<u32> = Vec::new();
        let mut seen_aff_chains = HashSet::new();
        let mut seen_np_lb = HashSet::new();

        for np in old_nps {
            let k = enc_np_key(np.proto, np.node_port);
            if np.external_policy == TrafficPolicy::Cluster && !np.endpoints.is_empty() {
                b.del_elems_k(sock, TABLE_NAME, "nodeport_masq", &[&k]);
                ops += 1;
            }
            if np.affinity_timeout.is_some() && !np.endpoints.is_empty() {
                b.del_elems_k(sock, TABLE_NAME, "nodeport_affinity_dispatch", &[&k]);
                del_np_aff.push((proto_num(np.proto), np.node_port));
                ops += 1;
            }
            match np.endpoints.as_slice() {
                [] => {
                    let set = if np.external_policy == TrafficPolicy::Local {
                        "nodeport_no_ep_drop"
                    } else {
                        "nodeport_no_ep_reject"
                    };
                    b.del_elems_k(sock, TABLE_NAME, set, &[&k]);
                    ops += 1;
                }
                [_] => {
                    b.del_elems_k(sock, TABLE_NAME, "nodeport_single_ep", &[&k]);
                    ops += 1;
                }
                many => {
                    b.del_elems_k(sock, TABLE_NAME, "nodeport_dispatch", &[&k]);
                    for slot in 0..many.len() {
                        let rk = enc_np_ring_key(np.proto, np.node_port, slot as u32);
                        b.del_elems_k(sock, TABLE_NAME, "nodeport_ep_ring", &[&rk]);
                    }
                    ops += 1 + many.len();
                }
            }
        }

        for np in new_nps {
            let k = enc_np_key(np.proto, np.node_port);
            if np.external_policy == TrafficPolicy::Cluster && !np.endpoints.is_empty() {
                b.add_elems_kv(sock, TABLE_NAME, "nodeport_masq", &[(&k, None)]);
                ops += 1;
            }
            if let Some(t_secs) = np.affinity_timeout.filter(|_| !np.endpoints.is_empty()) {
                let mk = (proto_num(np.proto), np.node_port);
                if mirror.nodeport_affinity.contains(&mk) && !del_np_aff.contains(&mk) {
                    b.del_elems_k(sock, TABLE_NAME, "nodeport_affinity_dispatch", &[&k]);
                }
                if !mirror.affinity_chains.contains(&t_secs) && seen_aff_chains.insert(t_secs) {
                    b.add_aff_record_chain(sock, TABLE_NAME, t_secs);
                    new_aff_chains.push(t_secs);
                }
                b.start_nft_msg(
                    NFT_MSG_NEWSETELEM,
                    NLM_F_REQUEST | NLM_F_CREATE,
                    sock,
                    NFPROTO_IPV4,
                );
                b.put_str(NFTA_SET_ELEM_LIST_TABLE, TABLE_NAME);
                b.put_str(NFTA_SET_ELEM_LIST_SET, "nodeport_affinity_dispatch");
                let list = b.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                let elem = b.nest_start(NFTA_LIST_ELEM);
                let ek = b.nest_start(NFTA_SET_ELEM_KEY);
                b.put_attr(NFTA_DATA_VALUE, &k);
                b.nest_end(ek);
                let ed = b.nest_start(NFTA_SET_ELEM_DATA);
                let v = b.nest_start(NFTA_DATA_VERDICT);
                b.put_u32_be(NFTA_VERDICT_CODE, NFT_JUMP as u32);
                b.put_str(NFTA_VERDICT_CHAIN, &format!("aff-record-{t_secs}"));
                b.nest_end(v);
                b.nest_end(ed);
                b.nest_end(elem);
                b.nest_end(list);
                b.finish_msg();
                add_np_aff.push(mk);
                ops += 1;
            }
            match np.endpoints.as_slice() {
                [] => {
                    let set = if np.external_policy == TrafficPolicy::Local {
                        "nodeport_no_ep_drop"
                    } else {
                        "nodeport_no_ep_reject"
                    };
                    b.add_elems_kv(sock, TABLE_NAME, set, &[(&k, None)]);
                    ops += 1;
                }
                [(ip, port)] => {
                    let v = enc_target_val(*ip, *port);
                    b.add_elems_kv(sock, TABLE_NAME, "nodeport_single_ep", &[(&k, Some(&v))]);
                    ops += 1;
                }
                many => {
                    let n = many.len() as u32;
                    if !mirror.np_lb_chains.contains(&n) && seen_np_lb.insert(n) {
                        b.add_np_lb_chain_and_rule(sock, TABLE_NAME, n);
                        new_np_lb.push(n);
                    }
                    for (slot, (ip, port)) in many.iter().enumerate() {
                        let rk = enc_np_ring_key(np.proto, np.node_port, slot as u32);
                        let v = enc_target_val(*ip, *port);
                        b.add_elems_kv(sock, TABLE_NAME, "nodeport_ep_ring", &[(&rk, Some(&v))]);
                    }
                    b.start_nft_msg(
                        NFT_MSG_NEWSETELEM,
                        NLM_F_REQUEST | NLM_F_CREATE,
                        sock,
                        NFPROTO_IPV4,
                    );
                    b.put_str(NFTA_SET_ELEM_LIST_TABLE, TABLE_NAME);
                    b.put_str(NFTA_SET_ELEM_LIST_SET, "nodeport_dispatch");
                    let list = b.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                    b.put_elem_verdict_goto(&k, &format!("np-lb-{n}"));
                    b.nest_end(list);
                    b.finish_msg();
                    ops += 1 + many.len();
                }
            }
        }

        if ops > 0 {
            b.commit(sock)?;
            for mk in del_np_aff {
                mirror.nodeport_affinity.remove(&mk);
            }
            for mk in add_np_aff {
                mirror.nodeport_affinity.insert(mk);
            }
            for t in new_aff_chains {
                mirror.affinity_chains.insert(t);
            }
            for n in new_np_lb {
                mirror.np_lb_chains.insert(n);
            }
        }
        Ok(ops)
    }

    /// Syncs IPv4 `@masq_vips` (external/host Cluster-policy VIPs marked for postrouting masquerade).
    pub fn sync_masq_vips_v4(
        sock: &mut NftSocket,
        old_vips: &[(u32, Proto, u16)],
        new_vips: &[(u32, Proto, u16)],
    ) -> io::Result<usize> {
        if old_vips.is_empty() && new_vips.is_empty() {
            return Ok(0);
        }
        let old_set: HashSet<(u32, u8, u16)> = old_vips
            .iter()
            .map(|&(v, p, port)| (v, proto_num(p), port))
            .collect();
        let new_set: HashSet<(u32, u8, u16)> = new_vips
            .iter()
            .map(|&(v, p, port)| (v, proto_num(p), port))
            .collect();
        let dels: Vec<[u8; 12]> = old_set
            .difference(&new_set)
            .map(|&(v, p, port)| enc_vip_key(v, proto_from_num(p), port))
            .collect();
        let adds: Vec<[u8; 12]> = new_set
            .difference(&old_set)
            .map(|&(v, p, port)| enc_vip_key(v, proto_from_num(p), port))
            .collect();
        let ops = dels.len() + adds.len();
        if ops == 0 {
            return Ok(0);
        }
        let mut b = NlBatch::new();
        b.begin_batch(sock);
        if !dels.is_empty() {
            let refs: Vec<&[u8]> = dels.iter().map(|k| k.as_slice()).collect();
            b.del_elems_k(sock, TABLE_NAME, "masq_vips", &refs);
        }
        if !adds.is_empty() {
            let refs: Vec<(&[u8], Option<&[u8]>)> = adds.iter().map(|k| (k.as_slice(), None)).collect();
            b.add_elems_kv(sock, TABLE_NAME, "masq_vips", &refs);
        }
        b.commit(sock)?;
        Ok(ops)
    }

    #[inline]
    fn proto_from_num(p: u8) -> Proto {
        match p {
            6 => Proto::Tcp,
            17 => Proto::Udp,
            132 => Proto::Sctp,
            _ => Proto::Tcp,
        }
    }

    /// Commits incremental `proxy_core::NetlinkOp` mutations in ONE O(|ops|) atomic binary netlink batch,
    /// updating both the kernel tables and `@hairpin_connections` via refcounted `KernelMirror`.
    pub fn apply_incremental_ops(
        sock: &mut NftSocket,
        mirror: &mut KernelMirror,
        ops: &[NetlinkOp],
    ) -> io::Result<()> {
        if ops.is_empty() {
            return Ok(());
        }
        enum MirrorUndo {
            LbChain(u32),
            Ring((u32, u8, u16, bool, u32), Option<(u32, u16)>),
            Single((u32, u8, u16, bool), Option<(u32, u16)>),
            Dispatch((u32, u8, u16, bool), bool),
            AffChain(u32),
            AffEnabled((u32, u8, u16), bool),
            Firewall((u32, u8, u16), Option<Vec<([u8; 16], [u8; 16])>>),
            HairpinRef((u32, u8, u16), Option<usize>),
        }

        let mut b = NlBatch::new();
        b.begin_batch(sock);
        let mut undo: Vec<MirrorUndo> = Vec::with_capacity(ops.len());

        let mut hp_before: HashMap<(u32, u8, u16), bool> = HashMap::new();
        let mut hp_saved: HashSet<(u32, u8, u16)> = HashSet::new();
        let mut record_hp = |mirror: &mut KernelMirror,
                             undo: &mut Vec<MirrorUndo>,
                             old_ep: Option<(u32, u16)>,
                             new_ep: Option<(u32, u16)>,
                             p: u8| {
            if let Some((ip, port)) = old_ep {
                let hk = (ip, p, port);
                if hp_saved.insert(hk) {
                    undo.push(MirrorUndo::HairpinRef(hk, mirror.hairpin_refs.get(&hk).copied()));
                }
                hp_before
                    .entry(hk)
                    .or_insert_with(|| mirror.hairpin_refs.contains_key(&hk));
                if let Some(cnt) = mirror.hairpin_refs.get_mut(&hk) {
                    *cnt -= 1;
                    if *cnt == 0 {
                        mirror.hairpin_refs.remove(&hk);
                    }
                }
            }
            if let Some((ip, port)) = new_ep {
                let hk = (ip, p, port);
                if hp_saved.insert(hk) {
                    undo.push(MirrorUndo::HairpinRef(hk, mirror.hairpin_refs.get(&hk).copied()));
                }
                hp_before
                    .entry(hk)
                    .or_insert_with(|| mirror.hairpin_refs.contains_key(&hk));
                *mirror.hairpin_refs.entry(hk).or_insert(0) += 1;
            }
        };

        for op in ops {
            match op {
                NetlinkOp::AddLbChain(k) => {
                    if mirror.lb_chains.insert(*k) {
                        undo.push(MirrorUndo::LbChain(*k));
                        b.add_lb_chain_and_rule(sock, TABLE_NAME, *k);
                    }
                }
                NetlinkOp::DelLbChain(k) => {
                    b.del_chain(sock, TABLE_NAME, &format!("lb-{k}"));
                }
                NetlinkOp::AddRingElem(rk, t) => {
                    let p = proto_num(rk.path.key.proto);
                    let ext = rk.path.is_external;
                    let set = if ext { "ep_ring_ext" } else { "ep_ring" };
                    let mk = (rk.path.key.vip, p, rk.path.key.port, ext, rk.slot);
                    let old_ep = mirror.ring.insert(mk, (t.ep_ip, t.ep_port));
                    undo.push(MirrorUndo::Ring(mk, old_ep));
                    let k = enc_ring_key(rk.path.key.vip, rk.path.key.proto, rk.path.key.port, rk.slot);
                    let v = enc_target_val(t.ep_ip, t.ep_port);
                    if old_ep.is_some() {
                        b.del_elems_k(sock, TABLE_NAME, set, &[&k]);
                    }
                    b.add_elems_kv(sock, TABLE_NAME, set, &[(&k, Some(&v))]);
                    if !ext {
                        record_hp(mirror, &mut undo, old_ep, Some((t.ep_ip, t.ep_port)), p);
                    }
                }
                NetlinkOp::DelRingElem(rk) => {
                    let p = proto_num(rk.path.key.proto);
                    let ext = rk.path.is_external;
                    let set = if ext { "ep_ring_ext" } else { "ep_ring" };
                    let mk = (rk.path.key.vip, p, rk.path.key.port, ext, rk.slot);
                    let old_ep = mirror.ring.remove(&mk);
                    undo.push(MirrorUndo::Ring(mk, old_ep));
                    let k = enc_ring_key(rk.path.key.vip, rk.path.key.proto, rk.path.key.port, rk.slot);
                    b.del_elems_k(sock, TABLE_NAME, set, &[&k]);
                    if !ext {
                        record_hp(mirror, &mut undo, old_ep, None, p);
                    }
                }
                NetlinkOp::AddSingleEp(pk, t) => {
                    let p = proto_num(pk.key.proto);
                    let ext = pk.is_external;
                    let set = if ext { "single_ep_ext" } else { "single_ep" };
                    let mk = (pk.key.vip, p, pk.key.port, ext);
                    let old_ep = mirror.single.insert(mk, (t.ep_ip, t.ep_port));
                    undo.push(MirrorUndo::Single(mk, old_ep));
                    let k = enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port);
                    let v = enc_target_val(t.ep_ip, t.ep_port);
                    if old_ep.is_some() {
                        b.del_elems_k(sock, TABLE_NAME, set, &[&k]);
                    }
                    b.add_elems_kv(sock, TABLE_NAME, set, &[(&k, Some(&v))]);
                    if !ext {
                        record_hp(mirror, &mut undo, old_ep, Some((t.ep_ip, t.ep_port)), p);
                    }
                }
                NetlinkOp::DelSingleEp(pk) => {
                    let p = proto_num(pk.key.proto);
                    let ext = pk.is_external;
                    let set = if ext { "single_ep_ext" } else { "single_ep" };
                    let mk = (pk.key.vip, p, pk.key.port, ext);
                    let old_ep = mirror.single.remove(&mk);
                    undo.push(MirrorUndo::Single(mk, old_ep));
                    let k = enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port);
                    b.del_elems_k(sock, TABLE_NAME, set, &[&k]);
                    if !ext {
                        record_hp(mirror, &mut undo, old_ep, None, p);
                    }
                }
                NetlinkOp::AddDispatch(pk, k_mod) => {
                    let ext = pk.is_external;
                    let set = if ext { "service_dispatch_ext" } else { "service_dispatch" };
                    let chain = if ext { format!("lb-ext-{k_mod}") } else { format!("lb-{k_mod}") };
                    let mk = (pk.key.vip, proto_num(pk.key.proto), pk.key.port, ext);
                    let k = enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port);
                    let existed = !mirror.dispatch.insert(mk);
                    undo.push(MirrorUndo::Dispatch(mk, existed));
                    if existed {
                        b.del_elems_k(sock, TABLE_NAME, set, &[&k]);
                    }
                    b.add_elems_goto(sock, TABLE_NAME, set, &[(k, chain)]);
                }
                NetlinkOp::DelDispatch(pk) => {
                    let ext = pk.is_external;
                    let set = if ext { "service_dispatch_ext" } else { "service_dispatch" };
                    let mk = (pk.key.vip, proto_num(pk.key.proto), pk.key.port, ext);
                    let existed = mirror.dispatch.remove(&mk);
                    undo.push(MirrorUndo::Dispatch(mk, existed));
                    let k = enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port);
                    b.del_elems_k(sock, TABLE_NAME, set, &[&k]);
                }
                NetlinkOp::AddAffinityTimeout(pk, t_secs) if !pk.is_external => {
                    let mk = (pk.key.vip, proto_num(pk.key.proto), pk.key.port);
                    let k = enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port);
                    if mirror.affinity_chains.insert(*t_secs) {
                        undo.push(MirrorUndo::AffChain(*t_secs));
                        b.add_aff_record_chain(sock, TABLE_NAME, *t_secs);
                    }
                    let existed = !mirror.affinity_enabled.insert(mk);
                    undo.push(MirrorUndo::AffEnabled(mk, existed));
                    if existed {
                        b.del_elems_k(sock, TABLE_NAME, "affinity_dispatch", &[&k]);
                    }
                    b.add_elems_jump(sock, TABLE_NAME, "affinity_dispatch", &[(k, format!("aff-record-{t_secs}"))]);
                }
                NetlinkOp::DelAffinityTimeout(pk) if !pk.is_external => {
                    let mk = (pk.key.vip, proto_num(pk.key.proto), pk.key.port);
                    let existed = mirror.affinity_enabled.remove(&mk);
                    undo.push(MirrorUndo::AffEnabled(mk, existed));
                    let k = enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port);
                    b.del_elems_k(sock, TABLE_NAME, "affinity_dispatch", &[&k]);
                }
                NetlinkOp::DelAffinityElem(ak) => {
                    let k = enc_ip_ip_key(ak.src_ip, ak.key.vip, ak.key.proto, ak.key.port);
                    b.del_elems_k(sock, TABLE_NAME, "affinity", &[&k]);
                }
                NetlinkOp::AddNoEpReject(pk) if !pk.is_external => {
                    let k = enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port);
                    b.add_elems_kv(sock, TABLE_NAME, "no_ep_reject", &[(&k, None)]);
                }
                NetlinkOp::DelNoEpReject(pk) if !pk.is_external => {
                    let k = enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port);
                    b.del_elems_k(sock, TABLE_NAME, "no_ep_reject", &[&k]);
                }
                NetlinkOp::AddNoEpDrop(pk) if !pk.is_external => {
                    let k = enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port);
                    b.add_elems_kv(sock, TABLE_NAME, "no_ep_drop", &[(&k, None)]);
                }
                NetlinkOp::DelNoEpDrop(pk) if !pk.is_external => {
                    let k = enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port);
                    b.del_elems_k(sock, TABLE_NAME, "no_ep_drop", &[&k]);
                }
                NetlinkOp::AddClusterIp(ip) => {
                    let k = ip.to_be_bytes();
                    b.add_elems_kv(sock, TABLE_NAME, "cluster_ips", &[(&k, None)]);
                }
                NetlinkOp::DelClusterIp(ip) => {
                    let k = ip.to_be_bytes();
                    b.del_elems_k(sock, TABLE_NAME, "cluster_ips", &[&k]);
                }
                NetlinkOp::AddNoEpReject(pk) if pk.is_external => {
                    let k = enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port);
                    b.add_elems_kv(sock, TABLE_NAME, "no_ep_reject_ext", &[(&k, None)]);
                }
                NetlinkOp::DelNoEpReject(pk) if pk.is_external => {
                    let k = enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port);
                    b.del_elems_k(sock, TABLE_NAME, "no_ep_reject_ext", &[&k]);
                }
                NetlinkOp::AddNoEpDrop(pk) if pk.is_external => {
                    let k = enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port);
                    b.add_elems_kv(sock, TABLE_NAME, "no_ep_drop_ext", &[(&k, None)]);
                }
                NetlinkOp::DelNoEpDrop(pk) if pk.is_external => {
                    let k = enc_vip_key(pk.key.vip, pk.key.proto, pk.key.port);
                    b.del_elems_k(sock, TABLE_NAME, "no_ep_drop_ext", &[&k]);
                }
                NetlinkOp::AddFirewall(sk, ranges) => {
                    let mk = (sk.vip, proto_num(sk.proto), sk.port);
                    let k = enc_vip_key(sk.vip, sk.proto, sk.port);
                    let prev = mirror.firewall_ranges.remove(&mk);
                    if let Some(old_elems) = &prev {
                        b.put_fw_allow_elems(sock, TABLE_NAME, NFT_MSG_DELSETELEM, NLM_F_REQUEST, old_elems);
                    } else {
                        b.add_elems_kv(sock, TABLE_NAME, "firewall_vips", &[(&k, None)]);
                    }
                    undo.push(MirrorUndo::Firewall(mk, prev));
                    let fw_allow: Vec<([u8; 16], [u8; 16])> = ranges
                        .iter()
                        .filter(|c| c.size > 0)
                        .map(|c| {
                            let end_ip = c.base.saturating_add(c.size.saturating_sub(1));
                            (
                                enc_fw_key(sk.vip, sk.proto, sk.port, c.base),
                                enc_fw_key(sk.vip, sk.proto, sk.port, end_ip),
                            )
                        })
                        .collect();
                    b.put_fw_allow_elems(sock, TABLE_NAME, NFT_MSG_NEWSETELEM, NLM_F_REQUEST | NLM_F_CREATE, &fw_allow);
                    mirror.firewall_ranges.insert(mk, fw_allow);
                }
                NetlinkOp::DelFirewall(sk) => {
                    let mk = (sk.vip, proto_num(sk.proto), sk.port);
                    let k = enc_vip_key(sk.vip, sk.proto, sk.port);
                    b.del_elems_k(sock, TABLE_NAME, "firewall_vips", &[&k]);
                    let prev = mirror.firewall_ranges.remove(&mk);
                    if let Some(old_elems) = &prev {
                        b.put_fw_allow_elems(sock, TABLE_NAME, NFT_MSG_DELSETELEM, NLM_F_REQUEST, old_elems);
                    }
                    undo.push(MirrorUndo::Firewall(mk, prev));
                }
                _ => {}
            }
        }

        if !hp_before.is_empty() {
            let mut hp_del: Vec<[u8; 16]> = Vec::new();
            let mut hp_add: Vec<[u8; 16]> = Vec::new();
            for ((ip, p, port), was_present) in hp_before {
                let now_present = mirror.hairpin_refs.contains_key(&(ip, p, port));
                if was_present && !now_present {
                    hp_del.push(enc_ip_ip_key(ip, ip, proto_from_num(p), port));
                } else if !was_present && now_present {
                    hp_add.push(enc_ip_ip_key(ip, ip, proto_from_num(p), port));
                }
            }
            if !hp_del.is_empty() {
                let refs: Vec<&[u8]> = hp_del.iter().map(|k| k.as_slice()).collect();
                b.del_elems_k(sock, TABLE_NAME, "hairpin_connections", &refs);
            }
            if !hp_add.is_empty() {
                let refs: Vec<(&[u8], Option<&[u8]>)> =
                    hp_add.iter().map(|k| (k.as_slice(), None)).collect();
                b.add_elems_kv(sock, TABLE_NAME, "hairpin_connections", &refs);
            }
        }

        if let Err(e) = b.commit(sock) {
            for u in undo.into_iter().rev() {
                match u {
                    MirrorUndo::LbChain(k) => {
                        mirror.lb_chains.remove(&k);
                    }
                    MirrorUndo::Ring(mk, old) => match old {
                        Some(v) => {
                            mirror.ring.insert(mk, v);
                        }
                        None => {
                            mirror.ring.remove(&mk);
                        }
                    },
                    MirrorUndo::Single(mk, old) => match old {
                        Some(v) => {
                            mirror.single.insert(mk, v);
                        }
                        None => {
                            mirror.single.remove(&mk);
                        }
                    },
                    MirrorUndo::Dispatch(mk, existed) => {
                        if existed {
                            mirror.dispatch.insert(mk);
                        } else {
                            mirror.dispatch.remove(&mk);
                        }
                    }
                    MirrorUndo::AffChain(t) => {
                        mirror.affinity_chains.remove(&t);
                    }
                    MirrorUndo::AffEnabled(mk, existed) => {
                        if existed {
                            mirror.affinity_enabled.insert(mk);
                        } else {
                            mirror.affinity_enabled.remove(&mk);
                        }
                    }
                    MirrorUndo::Firewall(mk, old) => match old {
                        Some(v) => {
                            mirror.firewall_ranges.insert(mk, v);
                        }
                        None => {
                            mirror.firewall_ranges.remove(&mk);
                        }
                    },
                    MirrorUndo::HairpinRef(hk, old) => match old {
                        Some(cnt) => {
                            mirror.hairpin_refs.insert(hk, cnt);
                        }
                        None => {
                            mirror.hairpin_refs.remove(&hk);
                        }
                    },
                }
            }
            return Err(e);
        }
        Ok(())
    }

    pub fn delete_table(sock: &mut NftSocket) -> io::Result<()> {
        let mut b = NlBatch::new();
        b.begin_batch(sock);
        b.add_table(sock, TABLE_NAME);
        b.del_table(sock, TABLE_NAME);
        b.end_batch(sock);
        sock.commit_batch(&b)
    }

    /// Atomically removes stale upstream `kube-proxy` IPv4 and IPv6 nftables tables on migration.
    pub fn cleanup_kube_proxy_tables(sock: &mut NftSocket) -> io::Result<()> {
        let mut b = NlBatch::new();
        b.begin_batch(sock);
        b.add_table_fam(sock, NFPROTO_IPV4, "kube-proxy");
        b.del_table_fam(sock, NFPROTO_IPV4, "kube-proxy");
        b.add_table_fam(sock, NFPROTO_IPV6, "kube-proxy");
        b.del_table_fam(sock, NFPROTO_IPV6, "kube-proxy");
        b.end_batch(sock);
        sock.commit_batch(&b)
    }

    // --- Netlink TLV attribute iterator for dump replies ---

    struct NlaIter<'a> {
        buf: &'a [u8],
        off: usize,
    }

    impl<'a> NlaIter<'a> {
        fn new(buf: &'a [u8]) -> Self {
            Self { buf, off: 0 }
        }
    }

    impl<'a> Iterator for NlaIter<'a> {
        type Item = (u16, &'a [u8]);
        fn next(&mut self) -> Option<Self::Item> {
            if self.off + 4 > self.buf.len() {
                return None;
            }
            let len = u16::from_ne_bytes([self.buf[self.off], self.buf[self.off + 1]]) as usize;
            let ty =
                u16::from_ne_bytes([self.buf[self.off + 2], self.buf[self.off + 3]]) & 0x3fff;
            if len < 4 || self.off + len > self.buf.len() {
                self.off = self.buf.len();
                return None;
            }
            let payload = &self.buf[self.off + 4..self.off + len];
            self.off += (len + 3) & !3;
            Some((ty, payload))
        }
    }

    /// Dumps all live entries in `table ip x-proxy` `map affinity` via `NFT_MSG_GETSETELEM | NLM_F_DUMP`.
    pub fn dump_affinity(sock: &mut NftSocket) -> io::Result<Vec<(AffinityKey, u32, u16)>> {
        let mut b = NlBatch::new();
        let seq = sock.next_seq();
        b.start_msg(
            (NFNL_SUBSYS_NFTABLES << 8) | NFT_MSG_GETSETELEM,
            NLM_F_REQUEST | NLM_F_DUMP,
            seq,
            NFPROTO_IPV4,
            0,
        );
        b.put_str(NFTA_SET_ELEM_LIST_TABLE, TABLE_NAME);
        b.put_str(NFTA_SET_ELEM_LIST_SET, "affinity");
        b.finish_msg();

        if unsafe { send(sock.fd, b.buf.as_ptr(), b.buf.len(), 0) } < 0 {
            return Err(io::Error::last_os_error());
        }

        let mut out = Vec::new();
        let mut recv_buf = vec![0u8; 256 * 1024];
        loop {
            let n = unsafe { recv(sock.fd, recv_buf.as_mut_ptr(), recv_buf.len(), 0) };
            if n < 0 {
                return Err(io::Error::last_os_error());
            }
            let mut off = 0usize;
            let total = n as usize;
            while off + 16 <= total {
                let nl_len = u32::from_ne_bytes([
                    recv_buf[off],
                    recv_buf[off + 1],
                    recv_buf[off + 2],
                    recv_buf[off + 3],
                ]) as usize;
                let nl_type = u16::from_ne_bytes([recv_buf[off + 4], recv_buf[off + 5]]);
                if nl_len < 16 || off + nl_len > total {
                    break;
                }
                if nl_type == NLMSG_DONE {
                    return Ok(out);
                }
                if nl_type == NLMSG_ERROR && nl_len >= 20 {
                    let err = i32::from_ne_bytes([
                        recv_buf[off + 16],
                        recv_buf[off + 17],
                        recv_buf[off + 18],
                        recv_buf[off + 19],
                    ]);
                    if err == 0 {
                        return Ok(out);
                    }
                    let errno = -err;
                    // ENOENT means table/set does not exist yet
                    if errno == 2 {
                        return Ok(out);
                    }
                    return Err(io::Error::from_raw_os_error(errno));
                }
                if nl_len >= 20 {
                    let body = &recv_buf[off + 20..off + nl_len];
                    for (ty, payload) in NlaIter::new(body) {
                        if ty == NFTA_SET_ELEM_LIST_ELEMENTS {
                            for (_, elem_buf) in NlaIter::new(payload) {
                                let mut key_bytes: Option<&[u8]> = None;
                                let mut val_bytes: Option<&[u8]> = None;
                                for (ety, epayload) in NlaIter::new(elem_buf) {
                                    if ety == NFTA_SET_ELEM_KEY {
                                        for (dty, dp) in NlaIter::new(epayload) {
                                            if dty == NFTA_DATA_VALUE {
                                                key_bytes = Some(dp);
                                            }
                                        }
                                    } else if ety == NFTA_SET_ELEM_DATA {
                                        for (dty, dp) in NlaIter::new(epayload) {
                                            if dty == NFTA_DATA_VALUE {
                                                val_bytes = Some(dp);
                                            }
                                        }
                                    }
                                }
                                if let (Some(kb), Some(vb)) = (key_bytes, val_bytes) {
                                    if kb.len() >= 14 && vb.len() >= 6 {
                                        let src_ip = u32::from_be_bytes([kb[0], kb[1], kb[2], kb[3]]);
                                        let vip = u32::from_be_bytes([kb[4], kb[5], kb[6], kb[7]]);
                                        let proto = proto_from_num(kb[8]);
                                        let port = u16::from_be_bytes([kb[12], kb[13]]);
                                        let ep_ip = u32::from_be_bytes([vb[0], vb[1], vb[2], vb[3]]);
                                        let ep_port = u16::from_be_bytes([vb[4], vb[5]]);
                                        out.push((
                                            AffinityKey {
                                                key: ServiceKey { vip, proto, port },
                                                src_ip,
                                            },
                                            ep_ip,
                                            ep_port,
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
                off += (nl_len + 3) & !3;
            }
        }
    }

    // --- NFNL_SUBSYS_CTNETLINK: IPv4 UDP/SCTP conntrack dump + FlushAfterDNAT delete ---

    #[derive(Clone, Copy, Debug)]
    struct CtTuple4 {
        src_ip: u32,
        dst_ip: u32,
        proto: u8,
        src_port: u16,
        dst_port: u16,
    }

    #[derive(Clone, Copy, Debug)]
    struct LiveCtEntry {
        orig: CtTuple4,
        reply: CtTuple4,
        id: Option<u32>,
    }

    fn parse_ct_tuple4(buf: &[u8]) -> Option<CtTuple4> {
        let mut src_ip = None;
        let mut dst_ip = None;
        let mut proto = None;
        let mut src_port = None;
        let mut dst_port = None;
        for (ty, payload) in NlaIter::new(buf) {
            match ty {
                CTA_TUPLE_IP => {
                    for (ity, ip_p) in NlaIter::new(payload) {
                        if ip_p.len() == 4 {
                            let v = u32::from_be_bytes([ip_p[0], ip_p[1], ip_p[2], ip_p[3]]);
                            if ity == CTA_IP_V4_SRC {
                                src_ip = Some(v);
                            } else if ity == CTA_IP_V4_DST {
                                dst_ip = Some(v);
                            }
                        }
                    }
                }
                CTA_TUPLE_PROTO => {
                    for (pty, pp) in NlaIter::new(payload) {
                        if pty == CTA_PROTO_NUM && !pp.is_empty() {
                            proto = Some(pp[0]);
                        } else if pty == CTA_PROTO_SRC_PORT && pp.len() == 2 {
                            src_port = Some(u16::from_be_bytes([pp[0], pp[1]]));
                        } else if pty == CTA_PROTO_DST_PORT && pp.len() == 2 {
                            dst_port = Some(u16::from_be_bytes([pp[0], pp[1]]));
                        }
                    }
                }
                _ => {}
            }
        }
        Some(CtTuple4 {
            src_ip: src_ip?,
            dst_ip: dst_ip?,
            proto: proto?,
            src_port: src_port?,
            dst_port: dst_port?,
        })
    }

    /// Dumps all live IPv4 UDP/SCTP DNAT conntrack flows via `NFNL_SUBSYS_CTNETLINK`.
    fn dump_dnat_udp_sctp_conntrack(sock: &mut NftSocket) -> io::Result<Vec<LiveCtEntry>> {
        let mut b = NlBatch::new();
        let seq = sock.next_seq();
        b.start_msg(
            (NFNL_SUBSYS_CTNETLINK << 8) | IPCTNL_MSG_CT_GET,
            NLM_F_REQUEST | NLM_F_DUMP,
            seq,
            NFPROTO_IPV4,
            0,
        );
        b.finish_msg();

        if unsafe { send(sock.fd, b.buf.as_ptr(), b.buf.len(), 0) } < 0 {
            return Err(io::Error::last_os_error());
        }

        let mut out = Vec::new();
        let mut recv_buf = vec![0u8; 256 * 1024];
        loop {
            let n = unsafe { recv(sock.fd, recv_buf.as_mut_ptr(), recv_buf.len(), 0) };
            if n < 0 {
                return Err(io::Error::last_os_error());
            }
            let mut off = 0usize;
            let total = n as usize;
            while off + 16 <= total {
                let nl_len = u32::from_ne_bytes([
                    recv_buf[off],
                    recv_buf[off + 1],
                    recv_buf[off + 2],
                    recv_buf[off + 3],
                ]) as usize;
                let nl_type = u16::from_ne_bytes([recv_buf[off + 4], recv_buf[off + 5]]);
                if nl_len < 16 || off + nl_len > total {
                    break;
                }
                if nl_type == NLMSG_DONE {
                    return Ok(out);
                }
                if nl_type == NLMSG_ERROR && nl_len >= 20 {
                    let err = i32::from_ne_bytes([
                        recv_buf[off + 16],
                        recv_buf[off + 17],
                        recv_buf[off + 18],
                        recv_buf[off + 19],
                    ]);
                    if err == 0 {
                        return Ok(out);
                    }
                    return Err(io::Error::from_raw_os_error(-err));
                }
                if nl_len >= 20 {
                    let body = &recv_buf[off + 20..off + nl_len];
                    let mut orig = None;
                    let mut reply = None;
                    let mut id = None;
                    for (ty, payload) in NlaIter::new(body) {
                        match ty {
                            CTA_TUPLE_ORIG => orig = parse_ct_tuple4(payload),
                            CTA_TUPLE_REPLY => reply = parse_ct_tuple4(payload),
                            CTA_ID if payload.len() == 4 => {
                                id = Some(u32::from_be_bytes([
                                    payload[0], payload[1], payload[2], payload[3],
                                ]));
                            }
                            _ => {}
                        }
                    }
                    if let (Some(o), Some(r)) = (orig, reply) {
                        // Keep UDP (17) and SCTP (132) flows that were DNAT'd (orig dst != reply src)
                        if (o.proto == 17 || o.proto == 132)
                            && (o.dst_ip != r.src_ip || o.dst_port != r.src_port)
                        {
                            out.push(LiveCtEntry {
                                orig: o,
                                reply: r,
                                id,
                            });
                        }
                    }
                }
                off += (nl_len + 3) & !3;
            }
        }
    }

    /// Sends a single `IPCTNL_MSG_CT_DELETE` for an exact 5-tuple + optional `CTA_ID`.
    /// Returns `Ok(true)` if deleted, `Ok(false)` if already expired (`ENOENT`).
    fn delete_ct_entry(sock: &mut NftSocket, entry: &LiveCtEntry) -> io::Result<bool> {
        let mut b = NlBatch::new();
        let seq = sock.next_seq();
        b.start_msg(
            (NFNL_SUBSYS_CTNETLINK << 8) | IPCTNL_MSG_CT_DELETE,
            NLM_F_REQUEST | NLM_F_ACK,
            seq,
            NFPROTO_IPV4,
            0,
        );
        let tup = b.nest_start(CTA_TUPLE_ORIG);
        let ip = b.nest_start(CTA_TUPLE_IP);
        b.put_u32_be(CTA_IP_V4_SRC, entry.orig.src_ip);
        b.put_u32_be(CTA_IP_V4_DST, entry.orig.dst_ip);
        b.nest_end(ip);
        let pr = b.nest_start(CTA_TUPLE_PROTO);
        b.put_u8(CTA_PROTO_NUM, entry.orig.proto);
        b.put_attr(CTA_PROTO_SRC_PORT, &entry.orig.src_port.to_be_bytes());
        b.put_attr(CTA_PROTO_DST_PORT, &entry.orig.dst_port.to_be_bytes());
        b.nest_end(pr);
        b.nest_end(tup);
        if let Some(id) = entry.id {
            b.put_u32_be(CTA_ID, id);
        }
        b.finish_msg();

        if unsafe { send(sock.fd, b.buf.as_ptr(), b.buf.len(), 0) } < 0 {
            return Err(io::Error::last_os_error());
        }

        let mut resp = [0u8; 4096];
        let n = unsafe { recv(sock.fd, resp.as_mut_ptr(), resp.len(), 0) };
        if n < 20 {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "short IPCTNL_MSG_CT_DELETE reply",
            ));
        }
        let err = i32::from_ne_bytes([resp[16], resp[17], resp[18], resp[19]]);
        if err == 0 {
            Ok(true)
        } else if -err == 2 {
            // ENOENT: flow expired between dump and delete
            Ok(false)
        } else {
            Err(io::Error::from_raw_os_error(-err))
        }
    }

    /// Flushes live UDP/SCTP conntrack flows matching `flushes` strictly AFTER DNAT removal (`FlushAfterDNAT`).
    pub fn flush_conntrack_entries(
        sock: &mut NftSocket,
        flushes: &[ConntrackFlush],
    ) -> io::Result<usize> {
        if flushes.is_empty() {
            return Ok(0);
        }
        let targets: HashSet<(u32, u8, u16, u32, u16)> = flushes
            .iter()
            .map(|f| {
                (
                    f.service.vip,
                    proto_num(f.service.proto),
                    f.service.port,
                    f.ep_ip,
                    f.ep_port,
                )
            })
            .collect();
        let live = dump_dnat_udp_sctp_conntrack(sock)?;
        let mut deleted = 0usize;
        for entry in &live {
            let key = (
                entry.orig.dst_ip,
                entry.orig.proto,
                entry.orig.dst_port,
                entry.reply.src_ip,
                entry.reply.src_port,
            );
            if targets.contains(&key) && delete_ct_entry(sock, entry)? {
                deleted += 1;
            }
        }
        Ok(deleted)
    }

    /// Full-sync / drift-recovery UDP/SCTP conntrack sweep against live kernel conntrack table.
    pub fn flush_stale_live_conntrack(
        sock: &mut NftSocket,
        desired: &NftTable,
    ) -> io::Result<usize> {
        let live = dump_dnat_udp_sctp_conntrack(sock)?;
        if live.is_empty() {
            return Ok(0);
        }
        let live_flushes: Vec<ConntrackFlush> = live
            .iter()
            .map(|e| ConntrackFlush {
                service: ServiceKey {
                    vip: e.orig.dst_ip,
                    proto: proto_from_num(e.orig.proto),
                    port: e.orig.dst_port,
                },
                ep_ip: e.reply.src_ip,
                ep_port: e.reply.src_port,
            })
            .collect();
        let stale = plan_conntrack_flushes_against_live(desired, &live_flushes);
        if stale.is_empty() {
            return Ok(0);
        }
        let stale_set: HashSet<(u32, u8, u16, u32, u16)> = stale
            .iter()
            .map(|f| {
                (
                    f.service.vip,
                    proto_num(f.service.proto),
                    f.service.port,
                    f.ep_ip,
                    f.ep_port,
                )
            })
            .collect();
        let mut deleted = 0usize;
        for entry in &live {
            let key = (
                entry.orig.dst_ip,
                entry.orig.proto,
                entry.orig.dst_port,
                entry.reply.src_ip,
                entry.reply.src_port,
            );
            if stale_set.contains(&key) && delete_ct_entry(sock, entry)? {
                deleted += 1;
            }
        }
        Ok(deleted)
    }

    // --- Dual-stack IPv6 (`table ip6 x-proxy`, NFPROTO_IPV6 = 10) ---

    const NFT_REG_3: u32 = 3;
    const NFT_REG32_06: u32 = 14;
    const NFT_REG32_09: u32 = 17;
    const NFT_REG32_10: u32 = 18;
    const NFT_REG32_14: u32 = 22;
    const NFT_CT_SRC_IP6: u32 = 21;
    const NFT_CT_DST_IP6: u32 = 22;
    const TYPE_IPV6: u32 = 8;
    const KEY_V6_VIP_PROTO_PORT: u32 = (TYPE_IPV6 << 12) | (TYPE_INET_PROTO << 6) | TYPE_INET_SVC;
    const KEY_V6_EP_RING: u32 =
        (TYPE_IPV6 << 18) | (TYPE_INET_PROTO << 12) | (TYPE_INET_SVC << 6) | TYPE_MARK;
    const KEY_V6_IP_IP_PROTO_PORT: u32 =
        (TYPE_IPV6 << 18) | (TYPE_IPV6 << 12) | (TYPE_INET_PROTO << 6) | TYPE_INET_SVC;
    const DATA_V6_EP_TARGET: u32 = (TYPE_IPV6 << 6) | TYPE_INET_SVC;

    #[inline]
    fn enc_v6_vip_key(vip: [u8; 16], proto: Proto, port: u16) -> [u8; 24] {
        let mut out = [0u8; 24];
        out[0..16].copy_from_slice(&vip);
        out[16] = proto_num(proto);
        out[20..22].copy_from_slice(&port.to_be_bytes());
        out
    }

    #[inline]
    fn enc_v6_ring_key(vip: [u8; 16], proto: Proto, port: u16, slot: u32) -> [u8; 28] {
        let mut out = [0u8; 28];
        out[0..16].copy_from_slice(&vip);
        out[16] = proto_num(proto);
        out[20..22].copy_from_slice(&port.to_be_bytes());
        out[24..28].copy_from_slice(&slot.to_ne_bytes());
        out
    }

    #[inline]
    fn enc_v6_ip_ip_key(ip1: [u8; 16], ip2: [u8; 16], proto: Proto, port: u16) -> [u8; 40] {
        let mut out = [0u8; 40];
        out[0..16].copy_from_slice(&ip1);
        out[16..32].copy_from_slice(&ip2);
        out[32] = proto_num(proto);
        out[36..38].copy_from_slice(&port.to_be_bytes());
        out
    }

    #[inline]
    fn enc_v6_target_val(ip: [u8; 16], port: u16) -> [u8; 20] {
        let mut out = [0u8; 20];
        out[0..16].copy_from_slice(&ip);
        out[16..18].copy_from_slice(&port.to_be_bytes());
        out
    }

    #[inline]
    fn enc_v6_fw_key(vip: [u8; 16], proto: Proto, port: u16, src_ip: [u8; 16]) -> [u8; 40] {
        let mut out = [0u8; 40];
        out[0..16].copy_from_slice(&vip);
        out[16] = proto_num(proto);
        out[20..22].copy_from_slice(&port.to_be_bytes());
        out[24..40].copy_from_slice(&src_ip);
        out
    }

    pub struct V6Mirror {
        single: HashMap<([u8; 16], u8, u16, bool), ([u8; 16], u16, bool)>,
        ring: HashMap<([u8; 16], u8, u16, bool, u32), ([u8; 16], u16, bool)>,
        dispatch: HashMap<([u8; 16], u8, u16, bool), u32>,
        affinity_timeouts: HashMap<([u8; 16], u8, u16, bool), u32>,
        nodeport_affinity: HashMap<(u8, u16), Vec<([u8; 16], u16)>>,
        affinity_chains: HashSet<u32>,
        no_ep_reject: HashSet<([u8; 16], u8, u16, bool)>,
        no_ep_drop: HashSet<([u8; 16], u8, u16, bool)>,
        masq_refs: HashMap<([u8; 16], u8, u16), usize>,
        cluster_ips: HashSet<[u8; 16]>,
        hairpin_refs: HashMap<([u8; 16], u8, u16), usize>,
        lb_chains: HashSet<u32>,
        np_lb_chains: HashSet<u32>,
        firewall_ranges: HashMap<([u8; 16], u8, u16), Vec<([u8; 40], [u8; 40])>>,
    }

    impl NlBatch {
        fn add_table_fam(&mut self, sock: &mut NftSocket, family: u8, table: &str) {
            self.start_nft_msg(NFT_MSG_NEWTABLE, NLM_F_REQUEST | NLM_F_CREATE, sock, family);
            self.put_str(NFTA_TABLE_NAME, table);
            self.finish_msg();
        }
        fn del_table_fam(&mut self, sock: &mut NftSocket, family: u8, table: &str) {
            self.start_nft_msg(NFT_MSG_DELTABLE, NLM_F_REQUEST, sock, family);
            self.put_str(NFTA_TABLE_NAME, table);
            self.finish_msg();
        }
        #[allow(clippy::too_many_arguments)]
        fn add_set_fam(
            &mut self,
            sock: &mut NftSocket,
            family: u8,
            table: &str,
            name: &str,
            set_id: u32,
            flags: u32,
            key_type: u32,
            key_len: u32,
            data_type: Option<u32>,
            data_len: Option<u32>,
            size: Option<u32>,
        ) {
            self.start_nft_msg(NFT_MSG_NEWSET, NLM_F_REQUEST | NLM_F_CREATE, sock, family);
            self.put_str(NFTA_SET_TABLE, table);
            self.put_str(NFTA_SET_NAME, name);
            self.put_u32_be(NFTA_SET_ID, set_id);
            if flags != 0 {
                self.put_u32_be(NFTA_SET_FLAGS, flags);
            }
            self.put_u32_be(NFTA_SET_KEY_TYPE, key_type);
            self.put_u32_be(NFTA_SET_KEY_LEN, key_len);
            if let Some(dt) = data_type {
                self.put_u32_be(NFTA_SET_DATA_TYPE, dt);
            }
            if let Some(dl) = data_len {
                self.put_u32_be(NFTA_SET_DATA_LEN, dl);
            }
            if let Some(sz) = size {
                let d = self.nest_start(NFTA_SET_DESC);
                self.put_u32_be(NFTA_SET_DESC_SIZE, sz);
                self.nest_end(d);
            }
            self.finish_msg();
        }
        fn add_regular_chain_fam(&mut self, sock: &mut NftSocket, family: u8, table: &str, name: &str) {
            self.start_nft_msg(NFT_MSG_NEWCHAIN, NLM_F_REQUEST | NLM_F_CREATE, sock, family);
            self.put_str(NFTA_CHAIN_TABLE, table);
            self.put_str(NFTA_CHAIN_NAME, name);
            self.finish_msg();
        }
        #[allow(clippy::too_many_arguments)]
        fn add_base_chain_fam(
            &mut self,
            sock: &mut NftSocket,
            family: u8,
            table: &str,
            name: &str,
            chain_type: &str,
            hooknum: u32,
            priority: i32,
            policy: u32,
        ) {
            self.start_nft_msg(NFT_MSG_NEWCHAIN, NLM_F_REQUEST | NLM_F_CREATE, sock, family);
            self.put_str(NFTA_CHAIN_TABLE, table);
            self.put_str(NFTA_CHAIN_NAME, name);
            self.put_str(NFTA_CHAIN_TYPE, chain_type);
            let h = self.nest_start(NFTA_CHAIN_HOOK);
            self.put_u32_be(NFTA_HOOK_HOOKNUM, hooknum);
            self.put_i32_be(NFTA_HOOK_PRIORITY, priority);
            self.nest_end(h);
            self.put_u32_be(NFTA_CHAIN_POLICY, policy);
            self.finish_msg();
        }
        fn add_rule_fam<F: FnOnce(&mut Self)>(
            &mut self,
            sock: &mut NftSocket,
            family: u8,
            table: &str,
            chain: &str,
            f: F,
        ) {
            self.start_nft_msg(
                NFT_MSG_NEWRULE,
                NLM_F_REQUEST | NLM_F_CREATE | NLM_F_APPEND,
                sock,
                family,
            );
            self.put_str(NFTA_RULE_TABLE, table);
            self.put_str(NFTA_RULE_CHAIN, chain);
            let exprs = self.nest_start(NFTA_RULE_EXPRESSIONS);
            f(self);
            self.nest_end(exprs);
            self.finish_msg();
        }
        fn expr_nat_dnat_v6(&mut self, reg_addr: u32, reg_proto: u32) {
            self.put_expr("nat", |b| {
                b.put_u32_be(NFTA_NAT_TYPE, NFT_NAT_DNAT);
                b.put_u32_be(NFTA_NAT_FAMILY, NFPROTO_IPV6 as u32);
                b.put_u32_be(NFTA_NAT_REG_ADDR_MIN, reg_addr);
                b.put_u32_be(NFTA_NAT_REG_PROTO_MIN, reg_proto);
            });
        }
        fn add_lb_chain_v6(&mut self, sock: &mut NftSocket, k: u32) {
            for (ch, ring) in [(format!("lb-{k}"), "ep_ring"), (format!("lb-ext-{k}"), "ep_ring_ext")] {
                self.add_regular_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, &ch);
                self.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, &ch, |b| {
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
                    b.expr_meta(NFT_REG_2, NFT_META_L4PROTO);
                    b.expr_payload(NFT_REG32_05, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                    b.expr_numgen_random(NFT_REG32_06, k);
                    b.expr_lookup(ring, NFT_REG_1, Some(NFT_REG_1));
                    b.expr_nat_dnat_v6(NFT_REG_1, NFT_REG_2);
                });
            }
        }
        fn add_v6_cidr_intervals(
            &mut self,
            sock: &mut NftSocket,
            set_name: &str,
            cidrs: &[([u8; 16], [u8; 16])],
        ) {
            if cidrs.is_empty() {
                return;
            }
            let mut raw: Vec<(u128, u128)> = cidrs
                .iter()
                .map(|(s, e)| (u128::from_be_bytes(*s), u128::from_be_bytes(*e)))
                .collect();
            raw.sort_unstable();
            let mut merged: Vec<(u128, u128)> = Vec::with_capacity(raw.len());
            for (st, en) in raw {
                if let Some(last) = merged.last_mut() {
                    if st <= last.1.saturating_add(1) {
                        if en > last.1 {
                            last.1 = en;
                        }
                        continue;
                    }
                }
                merged.push((st, en));
            }
            self.start_nft_msg(
                NFT_MSG_NEWSETELEM,
                NLM_F_REQUEST | NLM_F_CREATE,
                sock,
                NFPROTO_IPV6,
            );
            self.put_str(NFTA_SET_ELEM_LIST_TABLE, TABLE_NAME);
            self.put_str(NFTA_SET_ELEM_LIST_SET, set_name);
            let list = self.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
            if merged[0].0 > 0 {
                let e = self.nest_start(NFTA_LIST_ELEM);
                let k = self.nest_start(NFTA_SET_ELEM_KEY);
                self.put_attr(NFTA_DATA_VALUE, &[0u8; 16]);
                self.nest_end(k);
                self.put_u32_be(NFTA_SET_ELEM_FLAGS, NFT_SET_ELEM_INTERVAL_END);
                self.nest_end(e);
            }
            for (start, end_incl) in merged {
                let e1 = self.nest_start(NFTA_LIST_ELEM);
                let k1 = self.nest_start(NFTA_SET_ELEM_KEY);
                self.put_attr(NFTA_DATA_VALUE, &start.to_be_bytes());
                self.nest_end(k1);
                self.nest_end(e1);
                if let Some(end_excl) = end_incl.checked_add(1) {
                    let e2 = self.nest_start(NFTA_LIST_ELEM);
                    let k2 = self.nest_start(NFTA_SET_ELEM_KEY);
                    self.put_attr(NFTA_DATA_VALUE, &end_excl.to_be_bytes());
                    self.nest_end(k2);
                    self.put_u32_be(NFTA_SET_ELEM_FLAGS, NFT_SET_ELEM_INTERVAL_END);
                    self.nest_end(e2);
                }
            }
            self.nest_end(list);
            self.finish_msg();
        }
        fn add_aff_record_chain_v6(&mut self, sock: &mut NftSocket, timeout_secs: u32) {
            let ch = format!("aff-record-{timeout_secs}");
            let timeout_ms = (timeout_secs as u64).saturating_mul(1000);
            self.add_regular_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, &ch);
            self.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, &ch, |b| {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 8, 16);
                b.expr_ct(NFT_REG_2, NFT_CT_DST_IP6, Some(0));
                b.expr_meta(NFT_REG_3, NFT_META_L4PROTO);
                b.expr_ct(NFT_REG32_09, NFT_CT_PROTO_DST, Some(0));
                b.expr_ct(NFT_REG32_10, NFT_CT_SRC_IP6, Some(1));
                b.expr_ct(NFT_REG32_14, NFT_CT_PROTO_SRC, Some(1));
                b.expr_dynset_update("affinity", NFT_REG_1, NFT_REG32_10, timeout_ms);
            });
        }
        fn add_np_lb_chain_v6(&mut self, sock: &mut NftSocket, k: u32) {
            let ch = format!("np-lb-{k}");
            self.add_regular_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, &ch);
            self.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, &ch, |b| {
                b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_numgen_random(NFT_REG32_02, k);
                b.expr_lookup("nodeport_ep_ring", NFT_REG_1, Some(NFT_REG_1));
                b.expr_nat_dnat_v6(NFT_REG_1, NFT_REG_2);
            });
        }
        fn add_concat_interval_set_v6(
            &mut self,
            sock: &mut NftSocket,
            name: &str,
            set_id: u32,
            key_type: u32,
            key_len: u32,
            field_lens: &[u32],
        ) {
            self.start_nft_msg(
                NFT_MSG_NEWSET,
                NLM_F_REQUEST | NLM_F_CREATE,
                sock,
                NFPROTO_IPV6,
            );
            self.put_str(NFTA_SET_TABLE, TABLE_NAME);
            self.put_str(NFTA_SET_NAME, name);
            self.put_u32_be(NFTA_SET_ID, set_id);
            self.put_u32_be(NFTA_SET_FLAGS, NFT_SET_INTERVAL | NFT_SET_CONCAT);
            self.put_u32_be(NFTA_SET_KEY_TYPE, key_type);
            self.put_u32_be(NFTA_SET_KEY_LEN, key_len);
            let d = self.nest_start(NFTA_SET_DESC);
            let c = self.nest_start(NFTA_SET_DESC_CONCAT);
            for &fl in field_lens {
                let elem = self.nest_start(NFTA_LIST_ELEM);
                self.put_u32_be(NFTA_SET_FIELD_LEN, fl);
                self.nest_end(elem);
            }
            self.nest_end(c);
            self.nest_end(d);
            self.finish_msg();
        }
        fn put_fw_allow_elems_v6(
            &mut self,
            sock: &mut NftSocket,
            msg_id: u16,
            flags: u16,
            elems: &[([u8; 40], [u8; 40])],
        ) {
            if elems.is_empty() {
                return;
            }
            let mut idx = 0;
            while idx < elems.len() {
                self.start_nft_msg(msg_id, flags, sock, NFPROTO_IPV6);
                self.put_str(NFTA_SET_ELEM_LIST_TABLE, TABLE_NAME);
                self.put_str(NFTA_SET_ELEM_LIST_SET, "firewall_allow");
                let list = self.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                let list_start = self.buf.len();
                while idx < elems.len() && (self.buf.len() - list_start) < ELEM_CHUNK_MAX_BYTES {
                    let (start, end) = &elems[idx];
                    let e = self.nest_start(NFTA_LIST_ELEM);
                    let k = self.nest_start(NFTA_SET_ELEM_KEY);
                    self.put_attr(NFTA_DATA_VALUE, start);
                    self.nest_end(k);
                    let ke = self.nest_start(NFTA_SET_ELEM_KEY_END);
                    self.put_attr(NFTA_DATA_VALUE, end);
                    self.nest_end(ke);
                    self.nest_end(e);
                    idx += 1;
                }
                self.nest_end(list);
                self.finish_msg();
                self.maybe_flush(sock);
            }
        }
        fn add_elems_kv_fam(
            &mut self,
            sock: &mut NftSocket,
            family: u8,
            set: &str,
            elems: &[(&[u8], Option<&[u8]>)],
        ) {
            if elems.is_empty() {
                return;
            }
            let mut idx = 0;
            while idx < elems.len() {
                self.start_nft_msg(NFT_MSG_NEWSETELEM, NLM_F_REQUEST | NLM_F_CREATE, sock, family);
                self.put_str(NFTA_SET_ELEM_LIST_TABLE, TABLE_NAME);
                self.put_str(NFTA_SET_ELEM_LIST_SET, set);
                let list = self.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                let list_start = self.buf.len();
                while idx < elems.len() && (self.buf.len() - list_start) < ELEM_CHUNK_MAX_BYTES {
                    self.put_elem_value(elems[idx].0, elems[idx].1);
                    idx += 1;
                }
                self.nest_end(list);
                self.finish_msg();
                self.maybe_flush(sock);
            }
        }
        fn del_elems_k_fam(&mut self, sock: &mut NftSocket, family: u8, set: &str, keys: &[&[u8]]) {
            if keys.is_empty() {
                return;
            }
            let mut idx = 0;
            while idx < keys.len() {
                self.start_nft_msg(NFT_MSG_DELSETELEM, NLM_F_REQUEST, sock, family);
                self.put_str(NFTA_SET_ELEM_LIST_TABLE, TABLE_NAME);
                self.put_str(NFTA_SET_ELEM_LIST_SET, set);
                let list = self.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                let list_start = self.buf.len();
                while idx < keys.len() && (self.buf.len() - list_start) < ELEM_CHUNK_MAX_BYTES {
                    self.put_elem_value(keys[idx], None);
                    idx += 1;
                }
                self.nest_end(list);
                self.finish_msg();
                self.maybe_flush(sock);
            }
        }
        fn add_elems_goto_v6(&mut self, sock: &mut NftSocket, set: &str, elems: &[([u8; 24], String)]) {
            if elems.is_empty() {
                return;
            }
            let mut idx = 0;
            while idx < elems.len() {
                self.start_nft_msg(
                    NFT_MSG_NEWSETELEM,
                    NLM_F_REQUEST | NLM_F_CREATE,
                    sock,
                    NFPROTO_IPV6,
                );
                self.put_str(NFTA_SET_ELEM_LIST_TABLE, TABLE_NAME);
                self.put_str(NFTA_SET_ELEM_LIST_SET, set);
                let list = self.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                let list_start = self.buf.len();
                while idx < elems.len() && (self.buf.len() - list_start) < ELEM_CHUNK_MAX_BYTES {
                    self.put_elem_verdict_goto(&elems[idx].0, &elems[idx].1);
                    idx += 1;
                }
                self.nest_end(list);
                self.finish_msg();
                self.maybe_flush(sock);
            }
        }
        fn add_elems_jump_v6(&mut self, sock: &mut NftSocket, set: &str, elems: &[([u8; 24], String)]) {
            if elems.is_empty() {
                return;
            }
            let mut idx = 0;
            while idx < elems.len() {
                self.start_nft_msg(
                    NFT_MSG_NEWSETELEM,
                    NLM_F_REQUEST | NLM_F_CREATE,
                    sock,
                    NFPROTO_IPV6,
                );
                self.put_str(NFTA_SET_ELEM_LIST_TABLE, TABLE_NAME);
                self.put_str(NFTA_SET_ELEM_LIST_SET, set);
                let list = self.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                let list_start = self.buf.len();
                while idx < elems.len() && (self.buf.len() - list_start) < ELEM_CHUNK_MAX_BYTES {
                    let elem = self.nest_start(NFTA_LIST_ELEM);
                    let k = self.nest_start(NFTA_SET_ELEM_KEY);
                    self.put_attr(NFTA_DATA_VALUE, &elems[idx].0);
                    self.nest_end(k);
                    let d = self.nest_start(NFTA_SET_ELEM_DATA);
                    let v = self.nest_start(NFTA_DATA_VERDICT);
                    self.put_i32_be(NFTA_VERDICT_CODE, NFT_JUMP);
                    self.put_str(NFTA_VERDICT_CHAIN, &elems[idx].1);
                    self.nest_end(v);
                    self.nest_end(d);
                    self.nest_end(elem);
                    idx += 1;
                }
                self.nest_end(list);
                self.finish_msg();
                self.maybe_flush(sock);
            }
        }
    }

    pub fn apply_full_table_v6(
        sock: &mut NftSocket,
        tbl: &NftTable128,
        attach_hooks: bool,
    ) -> io::Result<V6Mirror> {
        let mut b = NlBatch::new();
        b.begin_batch(sock);
        b.add_table_fam(sock, NFPROTO_IPV6, TABLE_NAME);
        b.del_table_fam(sock, NFPROTO_IPV6, TABLE_NAME);
        b.add_table_fam(sock, NFPROTO_IPV6, TABLE_NAME);

        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "single_ep", 1, NFT_SET_MAP, KEY_V6_VIP_PROTO_PORT, 24, Some(DATA_V6_EP_TARGET), Some(20), None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "ep_ring", 2, NFT_SET_MAP, KEY_V6_EP_RING, 28, Some(DATA_V6_EP_TARGET), Some(20), None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "affinity_dispatch", 3, NFT_SET_MAP, KEY_V6_VIP_PROTO_PORT, 24, Some(NFT_DATA_VERDICT), None, None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "affinity", 4, NFT_SET_MAP | NFT_SET_TIMEOUT | NFT_SET_EVAL, KEY_V6_IP_IP_PROTO_PORT, 40, Some(DATA_V6_EP_TARGET), Some(20), Some(sock.affinity_max_size));
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "no_ep_reject", 5, 0, KEY_V6_VIP_PROTO_PORT, 24, None, None, None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "hairpin_connections", 6, 0, KEY_V6_IP_IP_PROTO_PORT, 40, None, None, None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "cluster_ips", 7, 0, TYPE_IPV6, 16, None, None, None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "service_dispatch", 8, NFT_SET_MAP, KEY_V6_VIP_PROTO_PORT, 24, Some(NFT_DATA_VERDICT), None, None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "no_ep_drop", 9, 0, KEY_V6_VIP_PROTO_PORT, 24, None, None, None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "masq_vips", 10, 0, KEY_V6_VIP_PROTO_PORT, 24, None, None, None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nodeport_single_ep", 11, NFT_SET_MAP, KEY_NP_PROTO_PORT, 8, Some(DATA_V6_EP_TARGET), Some(20), None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "firewall_vips", 17, 0, KEY_V6_VIP_PROTO_PORT, 24, None, None, None);
        b.add_concat_interval_set_v6(sock, "firewall_allow", 18, KEY_V6_FW_ALLOW, 40, &[16, 4, 4, 16]);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nodeport_ep_ring", 12, NFT_SET_MAP, KEY_NP_RING, 12, Some(DATA_V6_EP_TARGET), Some(20), None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nodeport_dispatch", 13, NFT_SET_MAP, KEY_NP_PROTO_PORT, 8, Some(NFT_DATA_VERDICT), None, None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nodeport_no_ep_drop", 14, 0, KEY_NP_PROTO_PORT, 8, None, None, None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nodeport_no_ep_reject", 15, 0, KEY_NP_PROTO_PORT, 8, None, None, None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nodeport_masq", 16, 0, KEY_NP_PROTO_PORT, 8, None, None, None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nodeport_affinity_dispatch", 19, NFT_SET_MAP, KEY_NP_PROTO_PORT, 8, Some(NFT_DATA_VERDICT), None, None);
        // IPv6 KEP-2450 pod CIDRs, external-path maps/sets, and --nodeport-addresses filter
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "pod_cidrs", 20, NFT_SET_INTERVAL, TYPE_IPV6, 16, None, None, None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nodeport_addrs", 21, NFT_SET_INTERVAL, TYPE_IPV6, 16, None, None, None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "single_ep_ext", 22, NFT_SET_MAP, KEY_V6_VIP_PROTO_PORT, 24, Some(DATA_V6_EP_TARGET), Some(20), None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "ep_ring_ext", 23, NFT_SET_MAP, KEY_V6_EP_RING, 28, Some(DATA_V6_EP_TARGET), Some(20), None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "service_dispatch_ext", 24, NFT_SET_MAP, KEY_V6_VIP_PROTO_PORT, 24, Some(NFT_DATA_VERDICT), None, None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "no_ep_reject_ext", 25, 0, KEY_V6_VIP_PROTO_PORT, 24, None, None, None);
        b.add_set_fam(sock, NFPROTO_IPV6, TABLE_NAME, "no_ep_drop_ext", 26, 0, KEY_V6_VIP_PROTO_PORT, 24, None, None, None);

        let mut single_m: HashMap<([u8; 16], u8, u16, bool), ([u8; 16], u16, bool)> = HashMap::new();
        let mut ring_m: HashMap<([u8; 16], u8, u16, bool, u32), ([u8; 16], u16, bool)> = HashMap::new();
        let mut disp_m: HashMap<([u8; 16], u8, u16, bool), u32> = HashMap::new();
        let mut lb_set = HashSet::new();
        let mut aff_map: HashMap<([u8; 16], u8, u16, bool), u32> = HashMap::new();
        let mut aff_chains: HashSet<u32> = HashSet::new();
        let mut norej_set: HashSet<([u8; 16], u8, u16, bool)> = HashSet::new();
        let mut nodrop_set: HashSet<([u8; 16], u8, u16, bool)> = HashSet::new();
        let mut fw_ranges: HashMap<([u8; 16], u8, u16), Vec<([u8; 40], [u8; 40])>> = HashMap::new();
        let mut fw_vips_buf: Vec<[u8; 24]> = Vec::new();
        let mut fw_allow_buf: Vec<([u8; 40], [u8; 40])> = Vec::new();
        let mut masq_counts: HashMap<([u8; 16], u8, u16), usize> = HashMap::new();
        let mut hp_counts: HashMap<([u8; 16], u8, u16), usize> = HashMap::new();
        let mut norej_buf = Vec::new();
        let mut nodrop_buf = Vec::new();
        let mut norej_ext_buf = Vec::new();
        let mut nodrop_ext_buf = Vec::new();
        let mut masq_buf = Vec::new();
        let mut cip_buf = Vec::new();

        let cip_set: HashSet<u128> = tbl.cluster_ips_set.iter().copied().filter(|&v| v != 0).collect();
        for &cip in &cip_set {
            cip_buf.push(cip.to_be_bytes());
        }
        for (sk, ranges) in &tbl.firewall_ranges {
            if ranges.is_empty() {
                continue;
            }
            let vip = sk.vip.to_be_bytes();
            let p = proto_num(sk.proto);
            let elems: Vec<([u8; 40], [u8; 40])> = ranges
                .iter()
                .map(|c| {
                    let st = c.base.to_be_bytes();
                    let en = c.base.saturating_add(c.size.saturating_sub(1)).to_be_bytes();
                    (
                        enc_v6_fw_key(vip, sk.proto, sk.port, st),
                        enc_v6_fw_key(vip, sk.proto, sk.port, en),
                    )
                })
                .collect();
            if !fw_ranges.contains_key(&(vip, p, sk.port)) {
                fw_vips_buf.push(enc_v6_vip_key(vip, sk.proto, sk.port));
            }
            fw_allow_buf.extend(elems.iter().copied());
            fw_ranges.insert((vip, p, sk.port), elems);
        }
        for &(pk, t) in &tbl.affinity_timeout_map {
            let vip = pk.key.vip.to_be_bytes();
            let p = proto_num(pk.key.proto);
            aff_map.insert((vip, p, pk.key.port, pk.is_external), t);
            aff_chains.insert(t);
        }
        for &pk in &tbl.no_ep_drop_set {
            let vip = pk.key.vip.to_be_bytes();
            let p = proto_num(pk.key.proto);
            if nodrop_set.insert((vip, p, pk.key.port, pk.is_external)) {
                let k = enc_v6_vip_key(vip, pk.key.proto, pk.key.port);
                if pk.is_external {
                    nodrop_ext_buf.push(k);
                } else {
                    nodrop_buf.push(k);
                }
            }
        }
        for &pk in &tbl.no_ep_reject_set {
            let vip = pk.key.vip.to_be_bytes();
            let p = proto_num(pk.key.proto);
            if norej_set.insert((vip, p, pk.key.port, pk.is_external)) {
                let k = enc_v6_vip_key(vip, pk.key.proto, pk.key.port);
                if pk.is_external {
                    norej_ext_buf.push(k);
                } else {
                    norej_buf.push(k);
                }
            }
        }
        for &(pk, t) in &tbl.single_ep_map {
            let vip = pk.key.vip.to_be_bytes();
            let p = proto_num(pk.key.proto);
            let ep_ip = t.ep_ip.to_be_bytes();
            single_m.insert(
                (vip, p, pk.key.port, pk.is_external),
                (ep_ip, t.ep_port, t.ep_is_local),
            );
            if !pk.is_external {
                *hp_counts.entry((ep_ip, p, t.ep_port)).or_insert(0) += 1;
            } else if !t.ep_is_local && !cip_set.contains(&pk.key.vip) {
                let cnt = masq_counts.entry((vip, p, pk.key.port)).or_insert(0);
                *cnt += 1;
                if *cnt == 1 {
                    masq_buf.push(enc_v6_vip_key(vip, pk.key.proto, pk.key.port));
                }
            }
        }
        for &k in &tbl.lb_chains {
            lb_set.insert(k);
        }
        for &(pk, k) in &tbl.dispatch_vmap {
            let vip = pk.key.vip.to_be_bytes();
            let p = proto_num(pk.key.proto);
            lb_set.insert(k);
            disp_m.insert((vip, p, pk.key.port, pk.is_external), k);
        }
        for &(rk, t) in &tbl.ep_ring_map {
            let vip = rk.path.key.vip.to_be_bytes();
            let p = proto_num(rk.path.key.proto);
            let ep_ip = t.ep_ip.to_be_bytes();
            ring_m.insert(
                (vip, p, rk.path.key.port, rk.path.is_external, rk.slot),
                (ep_ip, t.ep_port, t.ep_is_local),
            );
            if !rk.path.is_external {
                *hp_counts.entry((ep_ip, p, t.ep_port)).or_insert(0) += 1;
            } else if !t.ep_is_local && !cip_set.contains(&rk.path.key.vip) {
                let cnt = masq_counts.entry((vip, p, rk.path.key.port)).or_insert(0);
                *cnt += 1;
                if *cnt == 1 {
                    masq_buf.push(enc_v6_vip_key(vip, rk.path.key.proto, rk.path.key.port));
                }
            }
        }
        cip_buf.sort_unstable();
        cip_buf.dedup();
        let hp_buf: Vec<[u8; 40]> = hp_counts
            .keys()
            .map(|(ip, p, port)| enc_v6_ip_ip_key(*ip, *ip, proto_from_num(*p), *port))
            .collect();

        for &k in &lb_set {
            b.add_lb_chain_v6(sock, k);
        }
        b.add_regular_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services_int");
        b.add_regular_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services_ext");
        b.add_regular_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services");

        let pod_cidrs_v6 = sock.pod_cidrs_v6.clone();
        b.add_v6_cidr_intervals(sock, "pod_cidrs", &pod_cidrs_v6);
        let np_addrs_v6 = sock.nodeport_addrs_v6.clone();
        b.add_v6_cidr_intervals(sock, "nodeport_addrs", &np_addrs_v6);

        for (is_ext, se_set, rg_set, dp_set) in [
            (false, "single_ep", "ep_ring", "service_dispatch"),
            (true, "single_ep_ext", "ep_ring_ext", "service_dispatch_ext"),
        ] {
            let se_buf: Vec<([u8; 24], [u8; 20])> = single_m
                .iter()
                .filter(|((_, _, _, ext), _)| *ext == is_ext)
                .map(|((vip, p, port, _), (ip, eport, _))| {
                    (enc_v6_vip_key(*vip, proto_from_num(*p), *port), enc_v6_target_val(*ip, *eport))
                })
                .collect();
            let se_refs: Vec<(&[u8], Option<&[u8]>)> =
                se_buf.iter().map(|(k, v)| (k.as_slice(), Some(v.as_slice()))).collect();
            b.add_elems_kv_fam(sock, NFPROTO_IPV6, se_set, &se_refs);

            let rg_buf: Vec<([u8; 28], [u8; 20])> = ring_m
                .iter()
                .filter(|((_, _, _, ext, _), _)| *ext == is_ext)
                .map(|((vip, p, port, _, slot), (ip, eport, _))| {
                    (
                        enc_v6_ring_key(*vip, proto_from_num(*p), *port, *slot),
                        enc_v6_target_val(*ip, *eport),
                    )
                })
                .collect();
            let rg_refs: Vec<(&[u8], Option<&[u8]>)> =
                rg_buf.iter().map(|(k, v)| (k.as_slice(), Some(v.as_slice()))).collect();
            b.add_elems_kv_fam(sock, NFPROTO_IPV6, rg_set, &rg_refs);

            let dp_buf: Vec<([u8; 24], String)> = disp_m
                .iter()
                .filter(|((_, _, _, ext), _)| *ext == is_ext)
                .map(|((vip, p, port, _), k)| {
                    let chain = if is_ext { format!("lb-ext-{k}") } else { format!("lb-{k}") };
                    (enc_v6_vip_key(*vip, proto_from_num(*p), *port), chain)
                })
                .collect();
            b.add_elems_goto_v6(sock, dp_set, &dp_buf);
        }

        for &t in &aff_chains {
            b.add_aff_record_chain_v6(sock, t);
        }
        let mut aff_eff: HashMap<([u8; 16], u8, u16), u32> = HashMap::new();
        for (&(vip, p, port, _), &t) in &aff_map {
            aff_eff.entry((vip, p, port)).or_insert(t);
        }
        let aff_buf: Vec<([u8; 24], String)> = aff_eff
            .iter()
            .map(|((vip, p, port), t)| {
                (
                    enc_v6_vip_key(*vip, proto_from_num(*p), *port),
                    format!("aff-record-{t}"),
                )
            })
            .collect();
        b.add_elems_jump_v6(sock, "affinity_dispatch", &aff_buf);

        let nr_refs: Vec<(&[u8], Option<&[u8]>)> = norej_buf.iter().map(|k| (k.as_slice(), None)).collect();
        b.add_elems_kv_fam(sock, NFPROTO_IPV6, "no_ep_reject", &nr_refs);
        let nr_ext_refs: Vec<(&[u8], Option<&[u8]>)> = norej_ext_buf.iter().map(|k| (k.as_slice(), None)).collect();
        b.add_elems_kv_fam(sock, NFPROTO_IPV6, "no_ep_reject_ext", &nr_ext_refs);
        let fw_vip_refs: Vec<(&[u8], Option<&[u8]>)> = fw_vips_buf.iter().map(|k| (k.as_slice(), None)).collect();
        b.add_elems_kv_fam(sock, NFPROTO_IPV6, "firewall_vips", &fw_vip_refs);
        b.put_fw_allow_elems_v6(sock, NFT_MSG_NEWSETELEM, NLM_F_REQUEST | NLM_F_CREATE, &fw_allow_buf);
        let nd_refs: Vec<(&[u8], Option<&[u8]>)> = nodrop_buf.iter().map(|k| (k.as_slice(), None)).collect();
        b.add_elems_kv_fam(sock, NFPROTO_IPV6, "no_ep_drop", &nd_refs);
        let nd_ext_refs: Vec<(&[u8], Option<&[u8]>)> = nodrop_ext_buf.iter().map(|k| (k.as_slice(), None)).collect();
        b.add_elems_kv_fam(sock, NFPROTO_IPV6, "no_ep_drop_ext", &nd_ext_refs);

        let mq_refs: Vec<(&[u8], Option<&[u8]>)> = masq_buf.iter().map(|k| (k.as_slice(), None)).collect();
        b.add_elems_kv_fam(sock, NFPROTO_IPV6, "masq_vips", &mq_refs);
        let hp_refs: Vec<(&[u8], Option<&[u8]>)> = hp_buf.iter().map(|k| (k.as_slice(), None)).collect();
        b.add_elems_kv_fam(sock, NFPROTO_IPV6, "hairpin_connections", &hp_refs);
        let cip_refs: Vec<(&[u8], Option<&[u8]>)> = cip_buf.iter().map(|k| (k.as_slice(), None)).collect();
        b.add_elems_kv_fam(sock, NFPROTO_IPV6, "cluster_ips", &cip_refs);

        let filter_np_addrs = !sock.nodeport_addrs_v6.is_empty();
        let detect_local = sock.detect_local.clone();

        b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services_int", |b| {
            b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 8, 16);
            b.expr_payload(NFT_REG_2, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
            b.expr_meta(NFT_REG_3, NFT_META_L4PROTO);
            b.expr_payload(NFT_REG32_09, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
            b.expr_lookup("affinity", NFT_REG_1, Some(NFT_REG_1));
            b.expr_nat_dnat_v6(NFT_REG_1, NFT_REG_2);
        });
        b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services_int", |b| {
            b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
            b.expr_meta(NFT_REG_2, NFT_META_L4PROTO);
            b.expr_payload(NFT_REG32_05, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
            b.expr_lookup("single_ep", NFT_REG_1, Some(NFT_REG_1));
            b.expr_nat_dnat_v6(NFT_REG_1, NFT_REG_2);
        });
        b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services_int", |b| {
            b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
            b.expr_meta(NFT_REG_2, NFT_META_L4PROTO);
            b.expr_payload(NFT_REG32_05, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
            b.expr_lookup("service_dispatch", NFT_REG_1, Some(NFT_REG_VERDICT));
        });
        b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services_int", |b| {
            b.expr_fib_daddr_local();
            b.expr_v6_daddr_not_loopback();
            if filter_np_addrs {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
                b.expr_lookup("nodeport_addrs", NFT_REG_1, None);
            }
            b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
            b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
            b.expr_lookup("nodeport_single_ep", NFT_REG_1, Some(NFT_REG_1));
            b.expr_nat_dnat_v6(NFT_REG_1, NFT_REG_2);
        });
        b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services_int", |b| {
            b.expr_fib_daddr_local();
            b.expr_v6_daddr_not_loopback();
            if filter_np_addrs {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
                b.expr_lookup("nodeport_addrs", NFT_REG_1, None);
            }
            b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
            b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
            b.expr_lookup("nodeport_dispatch", NFT_REG_1, Some(NFT_REG_VERDICT));
        });

        b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services_ext", |b| {
            b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
            b.expr_meta(NFT_REG_2, NFT_META_L4PROTO);
            b.expr_payload(NFT_REG32_05, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
            b.expr_lookup("masq_vips", NFT_REG_1, None);
            b.expr_mark_for_masq();
        });
        b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services_ext", |b| {
            b.expr_fib_daddr_local();
            b.expr_v6_daddr_not_loopback();
            if filter_np_addrs {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
                b.expr_lookup("nodeport_addrs", NFT_REG_1, None);
            }
            b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
            b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
            b.expr_lookup("nodeport_masq", NFT_REG_1, None);
            b.expr_mark_for_masq();
        });
        b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services_ext", |b| {
            b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 8, 16);
            b.expr_payload(NFT_REG_2, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
            b.expr_meta(NFT_REG_3, NFT_META_L4PROTO);
            b.expr_payload(NFT_REG32_09, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
            b.expr_lookup("affinity", NFT_REG_1, Some(NFT_REG_1));
            b.expr_nat_dnat_v6(NFT_REG_1, NFT_REG_2);
        });
        b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services_ext", |b| {
            b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
            b.expr_meta(NFT_REG_2, NFT_META_L4PROTO);
            b.expr_payload(NFT_REG32_05, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
            b.expr_lookup("single_ep_ext", NFT_REG_1, Some(NFT_REG_1));
            b.expr_nat_dnat_v6(NFT_REG_1, NFT_REG_2);
        });
        b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services_ext", |b| {
            b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
            b.expr_meta(NFT_REG_2, NFT_META_L4PROTO);
            b.expr_payload(NFT_REG32_05, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
            b.expr_lookup("service_dispatch_ext", NFT_REG_1, Some(NFT_REG_VERDICT));
        });
        b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services_ext", |b| {
            b.expr_fib_daddr_local();
            b.expr_v6_daddr_not_loopback();
            if filter_np_addrs {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
                b.expr_lookup("nodeport_addrs", NFT_REG_1, None);
            }
            b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
            b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
            b.expr_lookup("nodeport_single_ep", NFT_REG_1, Some(NFT_REG_1));
            b.expr_nat_dnat_v6(NFT_REG_1, NFT_REG_2);
        });
        b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services_ext", |b| {
            b.expr_fib_daddr_local();
            b.expr_v6_daddr_not_loopback();
            if filter_np_addrs {
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
                b.expr_lookup("nodeport_addrs", NFT_REG_1, None);
            }
            b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
            b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
            b.expr_lookup("nodeport_dispatch", NFT_REG_1, Some(NFT_REG_VERDICT));
        });

        match &detect_local {
            DetectLocalMode::ClusterCidr | DetectLocalMode::NodeCidr => {
                b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services", |b| {
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 8, 16);
                    b.expr_lookup("pod_cidrs", NFT_REG_1, None);
                    b.expr_immediate_verdict(NFT_JUMP, Some("services_int"));
                });
                b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services", |b| {
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 8, 16);
                    b.expr_lookup_inv("pod_cidrs", NFT_REG_1);
                    b.expr_immediate_verdict(NFT_JUMP, Some("services_ext"));
                });
            }
            DetectLocalMode::InterfaceNamePrefix(pfx) => {
                b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services", |b| {
                    b.expr_meta_iifname_match(pfx, true, false);
                    b.expr_immediate_verdict(NFT_JUMP, Some("services_int"));
                });
                b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services", |b| {
                    b.expr_meta_iifname_match(pfx, true, true);
                    b.expr_immediate_verdict(NFT_JUMP, Some("services_ext"));
                });
            }
            DetectLocalMode::BridgeInterface(br) => {
                b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services", |b| {
                    b.expr_meta_iifname_match(br, false, false);
                    b.expr_immediate_verdict(NFT_JUMP, Some("services_int"));
                });
                b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "services", |b| {
                    b.expr_meta_iifname_match(br, false, true);
                    b.expr_immediate_verdict(NFT_JUMP, Some("services_ext"));
                });
            }
        }

        if attach_hooks {
            b.add_base_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nat_prerouting", "nat", NF_INET_PRE_ROUTING, NF_IP_PRI_NAT_DST, NF_ACCEPT);
            b.add_base_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nat_output", "nat", NF_INET_LOCAL_OUT, NF_IP_PRI_NAT_DST, NF_ACCEPT);
            b.add_base_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nat_postrouting", "nat", NF_INET_POST_ROUTING, NF_IP_PRI_NAT_SRC, NF_ACCEPT);
            b.add_regular_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, "filter_endpoints_int");
            b.add_regular_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, "filter_endpoints_ext");
            b.add_regular_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, "filter_endpoints");
            b.add_base_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, "filter_forward", "filter", NF_INET_FORWARD, NF_IP_PRI_FILTER, NF_ACCEPT);
            b.add_base_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, "filter_output", "filter", NF_INET_LOCAL_OUT, NF_IP_PRI_FILTER, NF_ACCEPT);
            b.add_base_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, "filter_input", "filter", NF_INET_LOCAL_IN, NF_IP_PRI_FILTER, NF_ACCEPT);
            b.add_base_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, "filter_prerouting_fw", "filter", NF_INET_PRE_ROUTING, NF_IP_PRI_FIREWALL, NF_ACCEPT);
            b.add_base_chain_fam(sock, NFPROTO_IPV6, TABLE_NAME, "filter_output_fw", "filter", NF_INET_LOCAL_OUT, NF_IP_PRI_FIREWALL, NF_ACCEPT);
            for ch in ["filter_prerouting_fw", "filter_output_fw"] {
                match &detect_local {
                    DetectLocalMode::ClusterCidr | DetectLocalMode::NodeCidr => {
                        b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, ch, |b| {
                            b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 8, 16);
                            b.expr_lookup("pod_cidrs", NFT_REG_1, None);
                            b.expr_immediate_verdict(NFT_RETURN, None);
                        });
                    }
                    DetectLocalMode::InterfaceNamePrefix(pfx) if ch == "filter_prerouting_fw" => {
                        b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, ch, |b| {
                            b.expr_meta_iifname_match(pfx, true, false);
                            b.expr_immediate_verdict(NFT_RETURN, None);
                        });
                    }
                    DetectLocalMode::BridgeInterface(br) if ch == "filter_prerouting_fw" => {
                        b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, ch, |b| {
                            b.expr_meta_iifname_match(br, false, false);
                            b.expr_immediate_verdict(NFT_RETURN, None);
                        });
                    }
                    _ => {}
                }
                b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, ch, |b| {
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
                    b.expr_meta(NFT_REG_2, NFT_META_L4PROTO);
                    b.expr_payload(NFT_REG32_05, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                    b.expr_lookup("firewall_vips", NFT_REG_1, None);
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
                    b.expr_meta(NFT_REG_2, NFT_META_L4PROTO);
                    b.expr_payload(NFT_REG32_05, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                    b.expr_payload(NFT_REG32_06, NFT_PAYLOAD_NETWORK_HEADER, 8, 16);
                    b.expr_lookup_inv("firewall_allow", NFT_REG_1);
                    b.expr_immediate_verdict(NF_DROP as i32, None);
                });
            }
            b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nat_prerouting", |b| {
                b.expr_immediate_verdict(NFT_JUMP, Some("services"));
            });
            let out_nat_target = match detect_local {
                DetectLocalMode::ClusterCidr | DetectLocalMode::NodeCidr => "services",
                DetectLocalMode::InterfaceNamePrefix(_) | DetectLocalMode::BridgeInterface(_) => "services_ext",
            };
            b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nat_output", |b| {
                b.expr_immediate_verdict(NFT_JUMP, Some(out_nat_target));
            });
            b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nat_postrouting", |b| {
                b.expr_ct(NFT_REG_1, NFT_CT_STATE, None);
                b.expr_bitwise_mask(NFT_REG_1, 0x0000_0008);
                b.expr_cmp_neq_zero(NFT_REG_1);
                b.expr_ct(NFT_REG_1, NFT_CT_STATUS, None);
                b.expr_bitwise_mask(NFT_REG_1, 0x0000_0020);
                b.expr_cmp_neq_zero(NFT_REG_1);
                b.expr_ct(NFT_REG_1, NFT_CT_DST_IP6, Some(0));
                b.expr_meta(NFT_REG_2, NFT_META_L4PROTO);
                b.expr_ct(NFT_REG32_05, NFT_CT_PROTO_DST, Some(0));
                b.expr_lookup("affinity_dispatch", NFT_REG_1, Some(NFT_REG_VERDICT));
            });
            b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nat_postrouting", |b| {
                b.expr_ct(NFT_REG_1, NFT_CT_STATE, None);
                b.expr_bitwise_mask(NFT_REG_1, 0x0000_0008);
                b.expr_cmp_neq_zero(NFT_REG_1);
                b.expr_ct(NFT_REG_1, NFT_CT_STATUS, None);
                b.expr_bitwise_mask(NFT_REG_1, 0x0000_0020);
                b.expr_cmp_neq_zero(NFT_REG_1);
                b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
                b.expr_ct(NFT_REG32_01, NFT_CT_PROTO_DST, Some(0));
                b.expr_lookup("nodeport_affinity_dispatch", NFT_REG_1, Some(NFT_REG_VERDICT));
            });
            b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nat_postrouting", |b| {
                b.expr_ct(NFT_REG_1, NFT_CT_STATUS, None);
                b.expr_bitwise_mask(NFT_REG_1, 0x0000_0020);
                b.expr_cmp_neq_zero(NFT_REG_1);
                b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 8, 16);
                b.expr_payload(NFT_REG_2, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
                b.expr_meta(NFT_REG_3, NFT_META_L4PROTO);
                b.expr_payload(NFT_REG32_09, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                b.expr_lookup("hairpin_connections", NFT_REG_1, None);
                b.expr_masq();
            });
            b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "nat_postrouting", |b| {
                b.expr_ct(NFT_REG_1, NFT_CT_STATUS, None);
                b.expr_bitwise_mask(NFT_REG_1, 0x0000_0020);
                b.expr_cmp_neq_zero(NFT_REG_1);
                b.expr_meta(NFT_REG_1, NFT_META_MARK);
                b.expr_bitwise_mask(NFT_REG_1, MASQ_MARK_BIT);
                b.expr_cmp_neq_zero(NFT_REG_1);
                b.expr_masq();
            });
            for (ch, drop_set, rej_set) in [
                ("filter_endpoints_int", "no_ep_drop", "no_ep_reject"),
                ("filter_endpoints_ext", "no_ep_drop_ext", "no_ep_reject_ext"),
            ] {
                b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, ch, |b| {
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
                    b.expr_meta(NFT_REG_2, NFT_META_L4PROTO);
                    b.expr_payload(NFT_REG32_05, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                    b.expr_lookup(drop_set, NFT_REG_1, None);
                    b.expr_immediate_verdict(NF_DROP as i32, None);
                });
                b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, ch, |b| {
                    b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
                    b.expr_meta(NFT_REG_2, NFT_META_L4PROTO);
                    b.expr_payload(NFT_REG32_05, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                    b.expr_lookup(rej_set, NFT_REG_1, None);
                    b.expr_reject_icmp_port_unreach();
                });
                b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, ch, |b| {
                    b.expr_fib_daddr_local();
                    b.expr_v6_daddr_not_loopback();
                    if filter_np_addrs {
                        b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
                        b.expr_lookup("nodeport_addrs", NFT_REG_1, None);
                    }
                    b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
                    b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                    b.expr_lookup("nodeport_no_ep_drop", NFT_REG_1, None);
                    b.expr_immediate_verdict(NF_DROP as i32, None);
                });
                b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, ch, |b| {
                    b.expr_fib_daddr_local();
                    b.expr_v6_daddr_not_loopback();
                    if filter_np_addrs {
                        b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
                        b.expr_lookup("nodeport_addrs", NFT_REG_1, None);
                    }
                    b.expr_meta(NFT_REG_1, NFT_META_L4PROTO);
                    b.expr_payload(NFT_REG32_01, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                    b.expr_lookup("nodeport_no_ep_reject", NFT_REG_1, None);
                    b.expr_reject_icmp_port_unreach();
                });
            }
            match &detect_local {
                DetectLocalMode::ClusterCidr | DetectLocalMode::NodeCidr => {
                    b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "filter_endpoints", |b| {
                        b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 8, 16);
                        b.expr_lookup("pod_cidrs", NFT_REG_1, None);
                        b.expr_immediate_verdict(NFT_JUMP, Some("filter_endpoints_int"));
                    });
                    b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "filter_endpoints", |b| {
                        b.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 8, 16);
                        b.expr_lookup_inv("pod_cidrs", NFT_REG_1);
                        b.expr_immediate_verdict(NFT_JUMP, Some("filter_endpoints_ext"));
                    });
                }
                DetectLocalMode::InterfaceNamePrefix(pfx) => {
                    b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "filter_endpoints", |b| {
                        b.expr_meta_iifname_match(pfx, true, false);
                        b.expr_immediate_verdict(NFT_JUMP, Some("filter_endpoints_int"));
                    });
                    b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "filter_endpoints", |b| {
                        b.expr_meta_iifname_match(pfx, true, true);
                        b.expr_immediate_verdict(NFT_JUMP, Some("filter_endpoints_ext"));
                    });
                }
                DetectLocalMode::BridgeInterface(br) => {
                    b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "filter_endpoints", |b| {
                        b.expr_meta_iifname_match(br, false, false);
                        b.expr_immediate_verdict(NFT_JUMP, Some("filter_endpoints_int"));
                    });
                    b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, "filter_endpoints", |b| {
                        b.expr_meta_iifname_match(br, false, true);
                        b.expr_immediate_verdict(NFT_JUMP, Some("filter_endpoints_ext"));
                    });
                }
            }
            let out_flt_target = match detect_local {
                DetectLocalMode::ClusterCidr | DetectLocalMode::NodeCidr => "filter_endpoints",
                DetectLocalMode::InterfaceNamePrefix(_) | DetectLocalMode::BridgeInterface(_) => {
                    "filter_endpoints_ext"
                }
            };
            for (ch, target) in [
                ("filter_forward", "filter_endpoints"),
                ("filter_input", "filter_endpoints"),
                ("filter_output", out_flt_target),
            ] {
                b.add_rule_fam(sock, NFPROTO_IPV6, TABLE_NAME, ch, |b| {
                    b.expr_ct(NFT_REG_1, NFT_CT_STATE, None);
                    b.expr_bitwise_mask(NFT_REG_1, 0x0000_0008);
                    b.expr_cmp_neq_zero(NFT_REG_1);
                    b.expr_immediate_verdict(NFT_JUMP, Some(target));
                });
            }
        }

        b.commit(sock)?;
        Ok(V6Mirror {
            single: single_m,
            ring: ring_m,
            dispatch: disp_m,
            affinity_timeouts: aff_map,
            nodeport_affinity: HashMap::new(),
            affinity_chains: aff_chains,
            no_ep_reject: norej_set,
            no_ep_drop: nodrop_set,
            masq_refs: masq_counts,
            cluster_ips: cip_set.into_iter().map(|v| v.to_be_bytes()).collect(),
            hairpin_refs: hp_counts,
            lb_chains: lb_set,
            np_lb_chains: HashSet::new(),
            firewall_ranges: fw_ranges,
        })
    }

    /// Dumps live IPv6 `@affinity` entries (`table ip6 x-proxy`, `map affinity`).
    fn dump_affinity_v6(sock: &mut NftSocket) -> io::Result<Vec<([u8; 40], [u8; 16], u8, u16, [u8; 16], u16)>> {
        let mut b = NlBatch::new();
        let seq = sock.next_seq();
        b.start_msg(
            (NFNL_SUBSYS_NFTABLES << 8) | NFT_MSG_GETSETELEM,
            NLM_F_REQUEST | NLM_F_DUMP,
            seq,
            NFPROTO_IPV6,
            0,
        );
        b.put_str(NFTA_SET_ELEM_LIST_TABLE, TABLE_NAME);
        b.put_str(NFTA_SET_ELEM_LIST_SET, "affinity");
        b.finish_msg();

        if unsafe { send(sock.fd, b.buf.as_ptr(), b.buf.len(), 0) } < 0 {
            return Err(io::Error::last_os_error());
        }

        let mut out = Vec::new();
        let mut recv_buf = vec![0u8; 256 * 1024];
        loop {
            let n = unsafe { recv(sock.fd, recv_buf.as_mut_ptr(), recv_buf.len(), 0) };
            if n < 0 {
                return Err(io::Error::last_os_error());
            }
            let mut off = 0usize;
            let total = n as usize;
            while off + 16 <= total {
                let nl_len = u32::from_ne_bytes([
                    recv_buf[off],
                    recv_buf[off + 1],
                    recv_buf[off + 2],
                    recv_buf[off + 3],
                ]) as usize;
                let nl_type = u16::from_ne_bytes([recv_buf[off + 4], recv_buf[off + 5]]);
                if nl_len < 16 || off + nl_len > total {
                    break;
                }
                if nl_type == NLMSG_DONE {
                    return Ok(out);
                }
                if nl_type == NLMSG_ERROR && nl_len >= 20 {
                    let err = i32::from_ne_bytes([
                        recv_buf[off + 16],
                        recv_buf[off + 17],
                        recv_buf[off + 18],
                        recv_buf[off + 19],
                    ]);
                    if err == 0 || -err == 2 {
                        return Ok(out);
                    }
                    return Err(io::Error::from_raw_os_error(-err));
                }
                if nl_len >= 20 {
                    let body = &recv_buf[off + 20..off + nl_len];
                    for (ty, payload) in NlaIter::new(body) {
                        if ty == NFTA_SET_ELEM_LIST_ELEMENTS {
                            for (_, elem_buf) in NlaIter::new(payload) {
                                let mut key_bytes: Option<&[u8]> = None;
                                let mut val_bytes: Option<&[u8]> = None;
                                for (ety, epayload) in NlaIter::new(elem_buf) {
                                    if ety == NFTA_SET_ELEM_KEY {
                                        for (dty, dp) in NlaIter::new(epayload) {
                                            if dty == NFTA_DATA_VALUE {
                                                key_bytes = Some(dp);
                                            }
                                        }
                                    } else if ety == NFTA_SET_ELEM_DATA {
                                        for (dty, dp) in NlaIter::new(epayload) {
                                            if dty == NFTA_DATA_VALUE {
                                                val_bytes = Some(dp);
                                            }
                                        }
                                    }
                                }
                                if let (Some(kb), Some(vb)) = (key_bytes, val_bytes) {
                                    if kb.len() >= 40 && vb.len() >= 18 {
                                        let mut raw_key = [0u8; 40];
                                        raw_key.copy_from_slice(&kb[..40]);
                                        let mut vip = [0u8; 16];
                                        vip.copy_from_slice(&kb[16..32]);
                                        let proto = kb[32];
                                        let port = u16::from_be_bytes([kb[36], kb[37]]);
                                        let mut ep_ip = [0u8; 16];
                                        ep_ip.copy_from_slice(&vb[..16]);
                                        let ep_port = u16::from_be_bytes([vb[16], vb[17]]);
                                        out.push((raw_key, vip, proto, port, ep_ip, ep_port));
                                    }
                                }
                            }
                        }
                    }
                }
                off += (nl_len + 3) & !3;
            }
        }
    }

    fn is_external_v6(pod_cidrs_v6: &[([u8; 16], [u8; 16])], src_ip: [u8; 16]) -> bool {
        let v6_words = |ip: [u8; 16]| -> (u64, u64) {
            (
                u64::from_be_bytes(ip[0..8].try_into().unwrap()),
                u64::from_be_bytes(ip[8..16].try_into().unwrap()),
            )
        };
        let cidrs: Vec<proxy_core::CidrV6> = pod_cidrs_v6
            .iter()
            .map(|&(s, e)| {
                let (start_hi, start_lo) = v6_words(s);
                let (end_hi, end_lo) = v6_words(e);
                proxy_core::CidrV6 {
                    start_hi,
                    start_lo,
                    end_hi,
                    end_lo,
                }
            })
            .collect();
        let (src_hi, src_lo) = v6_words(src_ip);
        proxy_core::is_external_src_v6(&cidrs, src_hi, src_lo)
    }

    fn v6_target_valid_path(
        mirror: &V6Mirror,
        vip: [u8; 16],
        proto: u8,
        port: u16,
        is_ext: bool,
        ep_ip: [u8; 16],
        ep_port: u16,
    ) -> bool {
        let sk = (vip, proto, port, is_ext);
        if mirror
            .single
            .get(&sk)
            .is_some_and(|&(ip, p, _)| ip == ep_ip && p == ep_port)
        {
            return true;
        }
        if let Some(&k) = mirror.dispatch.get(&sk) {
            for slot in 0..k {
                if mirror
                    .ring
                    .get(&(vip, proto, port, is_ext, slot))
                    .is_some_and(|&(ip, p, _)| ip == ep_ip && p == ep_port)
                {
                    return true;
                }
            }
        }
        false
    }

    fn v6_target_valid(mirror: &V6Mirror, vip: [u8; 16], proto: u8, port: u16, ep_ip: [u8; 16], ep_port: u16) -> bool {
        v6_target_valid_path(mirror, vip, proto, port, false, ep_ip, ep_port)
            || v6_target_valid_path(mirror, vip, proto, port, true, ep_ip, ep_port)
    }

    /// Prunes stale/disabled IPv6 `@affinity` entries strictly after DNAT commit.
    fn prune_affinity_v6(sock: &mut NftSocket, mirror: &V6Mirror) -> io::Result<usize> {
        let live = dump_affinity_v6(sock)?;
        if live.is_empty() {
            return Ok(0);
        }
        let use_cidr_split = matches!(
            sock.detect_local,
            DetectLocalMode::ClusterCidr | DetectLocalMode::NodeCidr
        );
        let mut stale: Vec<[u8; 40]> = Vec::new();
        for (raw_key, vip, proto, port, ep_ip, ep_port) in live {
            let mut src_ip = [0u8; 16];
            src_ip.copy_from_slice(&raw_key[0..16]);
            let (target_ok, aff_ok) = if use_cidr_split {
                let is_ext = is_external_v6(&sock.pod_cidrs_v6, src_ip);
                (
                    v6_target_valid_path(mirror, vip, proto, port, is_ext, ep_ip, ep_port),
                    mirror.affinity_timeouts.contains_key(&(vip, proto, port, is_ext)),
                )
            } else {
                (
                    v6_target_valid(mirror, vip, proto, port, ep_ip, ep_port),
                    mirror.affinity_timeouts.contains_key(&(vip, proto, port, false))
                        || mirror.affinity_timeouts.contains_key(&(vip, proto, port, true)),
                )
            };
            let valid_vip = aff_ok && target_ok;
            let valid_np = mirror
                .nodeport_affinity
                .get(&(proto, port))
                .is_some_and(|eps| eps.contains(&(ep_ip, ep_port)));
            if !valid_vip && !valid_np {
                stale.push(raw_key);
            }
        }
        if stale.is_empty() {
            return Ok(0);
        }
        let mut b = NlBatch::new();
        b.begin_batch(sock);
        let refs: Vec<&[u8]> = stale.iter().map(|k| k.as_slice()).collect();
        b.del_elems_k_fam(sock, NFPROTO_IPV6, "affinity", &refs);
        b.end_batch(sock);
        sock.commit_batch(&b)?;
        Ok(stale.len())
    }

    // --- IPv6 NFNL_SUBSYS_CTNETLINK UDP/SCTP dump + FlushAfterDNAT delete ---

    #[derive(Clone, Copy, Debug)]
    struct CtTuple6 {
        src_ip: [u8; 16],
        dst_ip: [u8; 16],
        proto: u8,
        src_port: u16,
        dst_port: u16,
    }

    #[derive(Clone, Copy, Debug)]
    struct LiveCtEntry6 {
        orig: CtTuple6,
        reply: CtTuple6,
        id: Option<u32>,
    }

    fn parse_ct_tuple6(buf: &[u8]) -> Option<CtTuple6> {
        let mut src_ip = None;
        let mut dst_ip = None;
        let mut proto = None;
        let mut src_port = None;
        let mut dst_port = None;
        for (ty, payload) in NlaIter::new(buf) {
            match ty {
                CTA_TUPLE_IP => {
                    for (ity, ip_p) in NlaIter::new(payload) {
                        if ip_p.len() == 16 {
                            let mut v = [0u8; 16];
                            v.copy_from_slice(ip_p);
                            if ity == CTA_IP_V6_SRC {
                                src_ip = Some(v);
                            } else if ity == CTA_IP_V6_DST {
                                dst_ip = Some(v);
                            }
                        }
                    }
                }
                CTA_TUPLE_PROTO => {
                    for (pty, pp) in NlaIter::new(payload) {
                        if pty == CTA_PROTO_NUM && !pp.is_empty() {
                            proto = Some(pp[0]);
                        } else if pty == CTA_PROTO_SRC_PORT && pp.len() == 2 {
                            src_port = Some(u16::from_be_bytes([pp[0], pp[1]]));
                        } else if pty == CTA_PROTO_DST_PORT && pp.len() == 2 {
                            dst_port = Some(u16::from_be_bytes([pp[0], pp[1]]));
                        }
                    }
                }
                _ => {}
            }
        }
        Some(CtTuple6 {
            src_ip: src_ip?,
            dst_ip: dst_ip?,
            proto: proto?,
            src_port: src_port?,
            dst_port: dst_port?,
        })
    }

    fn dump_dnat_udp_sctp_conntrack_v6(sock: &mut NftSocket) -> io::Result<Vec<LiveCtEntry6>> {
        let mut b = NlBatch::new();
        let seq = sock.next_seq();
        b.start_msg(
            (NFNL_SUBSYS_CTNETLINK << 8) | IPCTNL_MSG_CT_GET,
            NLM_F_REQUEST | NLM_F_DUMP,
            seq,
            NFPROTO_IPV6,
            0,
        );
        b.finish_msg();

        if unsafe { send(sock.fd, b.buf.as_ptr(), b.buf.len(), 0) } < 0 {
            return Err(io::Error::last_os_error());
        }

        let mut out = Vec::new();
        let mut recv_buf = vec![0u8; 256 * 1024];
        loop {
            let n = unsafe { recv(sock.fd, recv_buf.as_mut_ptr(), recv_buf.len(), 0) };
            if n < 0 {
                return Err(io::Error::last_os_error());
            }
            let mut off = 0usize;
            let total = n as usize;
            while off + 16 <= total {
                let nl_len = u32::from_ne_bytes([
                    recv_buf[off],
                    recv_buf[off + 1],
                    recv_buf[off + 2],
                    recv_buf[off + 3],
                ]) as usize;
                let nl_type = u16::from_ne_bytes([recv_buf[off + 4], recv_buf[off + 5]]);
                if nl_len < 16 || off + nl_len > total {
                    break;
                }
                if nl_type == NLMSG_DONE {
                    return Ok(out);
                }
                if nl_type == NLMSG_ERROR && nl_len >= 20 {
                    let err = i32::from_ne_bytes([
                        recv_buf[off + 16],
                        recv_buf[off + 17],
                        recv_buf[off + 18],
                        recv_buf[off + 19],
                    ]);
                    if err == 0 {
                        return Ok(out);
                    }
                    return Err(io::Error::from_raw_os_error(-err));
                }
                if nl_len >= 20 {
                    let body = &recv_buf[off + 20..off + nl_len];
                    let mut orig = None;
                    let mut reply = None;
                    let mut id = None;
                    for (ty, payload) in NlaIter::new(body) {
                        match ty {
                            CTA_TUPLE_ORIG => orig = parse_ct_tuple6(payload),
                            CTA_TUPLE_REPLY => reply = parse_ct_tuple6(payload),
                            CTA_ID if payload.len() == 4 => {
                                id = Some(u32::from_be_bytes([
                                    payload[0], payload[1], payload[2], payload[3],
                                ]));
                            }
                            _ => {}
                        }
                    }
                    if let (Some(o), Some(r)) = (orig, reply) {
                        if (o.proto == 17 || o.proto == 132)
                            && (o.dst_ip != r.src_ip || o.dst_port != r.src_port)
                        {
                            out.push(LiveCtEntry6 {
                                orig: o,
                                reply: r,
                                id,
                            });
                        }
                    }
                }
                off += (nl_len + 3) & !3;
            }
        }
    }

    fn delete_ct_entry_v6(sock: &mut NftSocket, entry: &LiveCtEntry6) -> io::Result<bool> {
        let mut b = NlBatch::new();
        let seq = sock.next_seq();
        b.start_msg(
            (NFNL_SUBSYS_CTNETLINK << 8) | IPCTNL_MSG_CT_DELETE,
            NLM_F_REQUEST | NLM_F_ACK,
            seq,
            NFPROTO_IPV6,
            0,
        );
        let tup = b.nest_start(CTA_TUPLE_ORIG);
        let ip = b.nest_start(CTA_TUPLE_IP);
        b.put_attr(CTA_IP_V6_SRC, &entry.orig.src_ip);
        b.put_attr(CTA_IP_V6_DST, &entry.orig.dst_ip);
        b.nest_end(ip);
        let pr = b.nest_start(CTA_TUPLE_PROTO);
        b.put_u8(CTA_PROTO_NUM, entry.orig.proto);
        b.put_attr(CTA_PROTO_SRC_PORT, &entry.orig.src_port.to_be_bytes());
        b.put_attr(CTA_PROTO_DST_PORT, &entry.orig.dst_port.to_be_bytes());
        b.nest_end(pr);
        b.nest_end(tup);
        if let Some(id) = entry.id {
            b.put_u32_be(CTA_ID, id);
        }
        b.finish_msg();

        if unsafe { send(sock.fd, b.buf.as_ptr(), b.buf.len(), 0) } < 0 {
            return Err(io::Error::last_os_error());
        }

        let mut resp = [0u8; 4096];
        let n = unsafe { recv(sock.fd, resp.as_mut_ptr(), resp.len(), 0) };
        if n < 20 {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "short IPv6 IPCTNL_MSG_CT_DELETE reply",
            ));
        }
        let err = i32::from_ne_bytes([resp[16], resp[17], resp[18], resp[19]]);
        if err == 0 {
            Ok(true)
        } else if -err == 2 {
            Ok(false)
        } else {
            Err(io::Error::from_raw_os_error(-err))
        }
    }

    /// Full-sync / drift-recovery IPv6 UDP/SCTP conntrack sweep.
    pub fn flush_stale_live_conntrack_v6(
        sock: &mut NftSocket,
        mirror: &V6Mirror,
    ) -> io::Result<usize> {
        let live = dump_dnat_udp_sctp_conntrack_v6(sock)?;
        let mut deleted = 0usize;
        for entry in &live {
            if !v6_target_valid(
                mirror,
                entry.orig.dst_ip,
                entry.orig.proto,
                entry.orig.dst_port,
                entry.reply.src_ip,
                entry.reply.src_port,
            ) && delete_ct_entry_v6(sock, entry)?
            {
                deleted += 1;
            }
        }
        Ok(deleted)
    }

    /// O(|dirty|) incremental IPv6 sync touching ONLY `old_svcs` -> `new_svcs` for dirty Services,
    /// covering both internal (`services_int`) and external (`services_ext`) paths with O(|dirty|)
    /// transactional mirror rollback if `commit` fails.
    pub fn apply_incremental_ops_v6(
        sock: &mut NftSocket,
        mirror: &mut V6Mirror,
        ops: &[NetlinkOp128],
        flushes: &[ConntrackFlush128],
    ) -> io::Result<(usize, usize, usize)> {
        if ops.is_empty() && flushes.is_empty() {
            return Ok((0, 0, 0));
        }
        enum V6Undo {
            LbChain(u32),
            Ring(([u8; 16], u8, u16, bool, u32), Option<([u8; 16], u16, bool)>),
            Single(([u8; 16], u8, u16, bool), Option<([u8; 16], u16, bool)>),
            Dispatch(([u8; 16], u8, u16, bool), Option<u32>),
            AffChain(u32),
            AffTimeout(([u8; 16], u8, u16, bool), Option<u32>),
            NoRej(([u8; 16], u8, u16, bool), bool),
            NoDrop(([u8; 16], u8, u16, bool), bool),
            MasqRef(([u8; 16], u8, u16), Option<usize>),
            ClusterIp([u8; 16], bool),
            Firewall(([u8; 16], u8, u16), Option<Vec<([u8; 40], [u8; 40])>>),
            HairpinRef(([u8; 16], u8, u16), Option<usize>),
        }

        let had_aff = !mirror.affinity_timeouts.is_empty();
        let mut b = NlBatch::new();
        b.begin_batch(sock);
        let mut undo: Vec<V6Undo> = Vec::new();
        let mut emitted = 0usize;

        let add_hp = |b: &mut NlBatch,
                      sock: &mut NftSocket,
                      mirror: &mut V6Mirror,
                      undo: &mut Vec<V6Undo>,
                      ep_ip: [u8; 16],
                      proto: Proto,
                      ep_port: u16| {
            let p = proto_num(proto);
            let hk = (ep_ip, p, ep_port);
            let prev = mirror.hairpin_refs.get(&hk).copied();
            undo.push(V6Undo::HairpinRef(hk, prev));
            let next = prev.unwrap_or(0) + 1;
            mirror.hairpin_refs.insert(hk, next);
            if next == 1 {
                let raw = enc_v6_ip_ip_key(ep_ip, ep_ip, proto, ep_port);
                b.add_elems_kv_fam(sock, NFPROTO_IPV6, "hairpin_connections", &[(&raw, None)]);
            }
        };
        let del_hp = |b: &mut NlBatch,
                      sock: &mut NftSocket,
                      mirror: &mut V6Mirror,
                      undo: &mut Vec<V6Undo>,
                      ep_ip: [u8; 16],
                      proto: Proto,
                      ep_port: u16| {
            let p = proto_num(proto);
            let hk = (ep_ip, p, ep_port);
            if let Some(prev) = mirror.hairpin_refs.get(&hk).copied() {
                undo.push(V6Undo::HairpinRef(hk, Some(prev)));
                if prev <= 1 {
                    mirror.hairpin_refs.remove(&hk);
                    let raw = enc_v6_ip_ip_key(ep_ip, ep_ip, proto, ep_port);
                    b.del_elems_k_fam(sock, NFPROTO_IPV6, "hairpin_connections", &[&raw]);
                } else {
                    mirror.hairpin_refs.insert(hk, prev - 1);
                }
            }
        };
        let add_masq = |b: &mut NlBatch,
                        sock: &mut NftSocket,
                        mirror: &mut V6Mirror,
                        undo: &mut Vec<V6Undo>,
                        vip: [u8; 16],
                        proto: Proto,
                        port: u16| {
            if mirror.cluster_ips.contains(&vip) {
                return;
            }
            let mk = (vip, proto_num(proto), port);
            let prev = mirror.masq_refs.get(&mk).copied();
            undo.push(V6Undo::MasqRef(mk, prev));
            let next = prev.unwrap_or(0) + 1;
            mirror.masq_refs.insert(mk, next);
            if next == 1 {
                let raw = enc_v6_vip_key(vip, proto, port);
                b.add_elems_kv_fam(sock, NFPROTO_IPV6, "masq_vips", &[(&raw, None)]);
            }
        };
        let del_masq = |b: &mut NlBatch,
                        sock: &mut NftSocket,
                        mirror: &mut V6Mirror,
                        undo: &mut Vec<V6Undo>,
                        vip: [u8; 16],
                        proto: Proto,
                        port: u16| {
            let mk = (vip, proto_num(proto), port);
            if let Some(prev) = mirror.masq_refs.get(&mk).copied() {
                undo.push(V6Undo::MasqRef(mk, Some(prev)));
                if prev <= 1 {
                    mirror.masq_refs.remove(&mk);
                    let raw = enc_v6_vip_key(vip, proto, port);
                    b.del_elems_k_fam(sock, NFPROTO_IPV6, "masq_vips", &[&raw]);
                } else {
                    mirror.masq_refs.insert(mk, prev - 1);
                }
            }
        };
        for op in ops {
            match op {
                NetlinkOp128::AddLbChain(k) => {
                    if mirror.lb_chains.insert(*k) {
                        undo.push(V6Undo::LbChain(*k));
                        b.add_lb_chain_v6(sock, *k);
                        emitted += 1;
                    }
                }
                NetlinkOp128::DelLbChain(_) => {}
                NetlinkOp128::AddEpRing(rk, t) => {
                    let vip = rk.path.key.vip.to_be_bytes();
                    let p = proto_num(rk.path.key.proto);
                    let key = (vip, p, rk.path.key.port, rk.path.is_external, rk.slot);
                    let ep_ip = t.ep_ip.to_be_bytes();
                    let raw_k = enc_v6_ring_key(vip, rk.path.key.proto, rk.path.key.port, rk.slot);
                    let set_name = if rk.path.is_external { "ep_ring_ext" } else { "ep_ring" };
                    let prev = mirror.ring.insert(key, (ep_ip, t.ep_port, t.ep_is_local));
                    undo.push(V6Undo::Ring(key, prev));
                    if let Some((old_ip, old_port, old_local)) = prev {
                        b.del_elems_k_fam(sock, NFPROTO_IPV6, set_name, &[&raw_k]);
                        if !rk.path.is_external {
                            del_hp(&mut b, sock, mirror, &mut undo, old_ip, rk.path.key.proto, old_port);
                        } else if !old_local {
                            del_masq(&mut b, sock, mirror, &mut undo, vip, rk.path.key.proto, rk.path.key.port);
                        }
                    }
                    let raw_v = enc_v6_target_val(ep_ip, t.ep_port);
                    b.add_elems_kv_fam(sock, NFPROTO_IPV6, set_name, &[(&raw_k, Some(&raw_v))]);
                    if !rk.path.is_external {
                        add_hp(&mut b, sock, mirror, &mut undo, ep_ip, rk.path.key.proto, t.ep_port);
                    } else if !t.ep_is_local {
                        add_masq(&mut b, sock, mirror, &mut undo, vip, rk.path.key.proto, rk.path.key.port);
                    }
                    emitted += 1;
                }
                NetlinkOp128::DelEpRing(rk) => {
                    let vip = rk.path.key.vip.to_be_bytes();
                    let p = proto_num(rk.path.key.proto);
                    let key = (vip, p, rk.path.key.port, rk.path.is_external, rk.slot);
                    if let Some((old_ip, old_port, old_local)) = mirror.ring.remove(&key) {
                        undo.push(V6Undo::Ring(key, Some((old_ip, old_port, old_local))));
                        let raw_k = enc_v6_ring_key(vip, rk.path.key.proto, rk.path.key.port, rk.slot);
                        let set_name = if rk.path.is_external { "ep_ring_ext" } else { "ep_ring" };
                        b.del_elems_k_fam(sock, NFPROTO_IPV6, set_name, &[&raw_k]);
                        if !rk.path.is_external {
                            del_hp(&mut b, sock, mirror, &mut undo, old_ip, rk.path.key.proto, old_port);
                        } else if !old_local {
                            del_masq(&mut b, sock, mirror, &mut undo, vip, rk.path.key.proto, rk.path.key.port);
                        }
                        emitted += 1;
                    }
                }
                NetlinkOp128::AddSingleEp(pk, t) => {
                    let vip = pk.key.vip.to_be_bytes();
                    let p = proto_num(pk.key.proto);
                    let key = (vip, p, pk.key.port, pk.is_external);
                    let ep_ip = t.ep_ip.to_be_bytes();
                    let raw_k = enc_v6_vip_key(vip, pk.key.proto, pk.key.port);
                    let set_name = if pk.is_external { "single_ep_ext" } else { "single_ep" };
                    let prev = mirror.single.insert(key, (ep_ip, t.ep_port, t.ep_is_local));
                    undo.push(V6Undo::Single(key, prev));
                    if let Some((old_ip, old_port, old_local)) = prev {
                        b.del_elems_k_fam(sock, NFPROTO_IPV6, set_name, &[&raw_k]);
                        if !pk.is_external {
                            del_hp(&mut b, sock, mirror, &mut undo, old_ip, pk.key.proto, old_port);
                        } else if !old_local {
                            del_masq(&mut b, sock, mirror, &mut undo, vip, pk.key.proto, pk.key.port);
                        }
                    }
                    let raw_v = enc_v6_target_val(ep_ip, t.ep_port);
                    b.add_elems_kv_fam(sock, NFPROTO_IPV6, set_name, &[(&raw_k, Some(&raw_v))]);
                    if !pk.is_external {
                        add_hp(&mut b, sock, mirror, &mut undo, ep_ip, pk.key.proto, t.ep_port);
                    } else if !t.ep_is_local {
                        add_masq(&mut b, sock, mirror, &mut undo, vip, pk.key.proto, pk.key.port);
                    }
                    emitted += 1;
                }
                NetlinkOp128::DelSingleEp(pk) => {
                    let vip = pk.key.vip.to_be_bytes();
                    let p = proto_num(pk.key.proto);
                    let key = (vip, p, pk.key.port, pk.is_external);
                    if let Some((old_ip, old_port, old_local)) = mirror.single.remove(&key) {
                        undo.push(V6Undo::Single(key, Some((old_ip, old_port, old_local))));
                        let raw_k = enc_v6_vip_key(vip, pk.key.proto, pk.key.port);
                        let set_name = if pk.is_external { "single_ep_ext" } else { "single_ep" };
                        b.del_elems_k_fam(sock, NFPROTO_IPV6, set_name, &[&raw_k]);
                        if !pk.is_external {
                            del_hp(&mut b, sock, mirror, &mut undo, old_ip, pk.key.proto, old_port);
                        } else if !old_local {
                            del_masq(&mut b, sock, mirror, &mut undo, vip, pk.key.proto, pk.key.port);
                        }
                        emitted += 1;
                    }
                }
                NetlinkOp128::AddDispatch(pk, k) => {
                    if mirror.lb_chains.insert(*k) {
                        undo.push(V6Undo::LbChain(*k));
                        b.add_lb_chain_v6(sock, *k);
                    }
                    let vip = pk.key.vip.to_be_bytes();
                    let p = proto_num(pk.key.proto);
                    let key = (vip, p, pk.key.port, pk.is_external);
                    let raw_k = enc_v6_vip_key(vip, pk.key.proto, pk.key.port);
                    let set_name = if pk.is_external {
                        "service_dispatch_ext"
                    } else {
                        "service_dispatch"
                    };
                    let prev = mirror.dispatch.insert(key, *k);
                    undo.push(V6Undo::Dispatch(key, prev));
                    if prev.is_some() {
                        b.del_elems_k_fam(sock, NFPROTO_IPV6, set_name, &[&raw_k]);
                    }
                    let chain = if pk.is_external {
                        format!("lb-ext-{k}")
                    } else {
                        format!("lb-{k}")
                    };
                    b.add_elems_goto_v6(sock, set_name, &[(raw_k, chain)]);
                    emitted += 1;
                }
                NetlinkOp128::DelDispatch(pk) => {
                    let vip = pk.key.vip.to_be_bytes();
                    let p = proto_num(pk.key.proto);
                    let key = (vip, p, pk.key.port, pk.is_external);
                    if let Some(prev_k) = mirror.dispatch.remove(&key) {
                        undo.push(V6Undo::Dispatch(key, Some(prev_k)));
                        let raw_k = enc_v6_vip_key(vip, pk.key.proto, pk.key.port);
                        let set_name = if pk.is_external {
                            "service_dispatch_ext"
                        } else {
                            "service_dispatch"
                        };
                        b.del_elems_k_fam(sock, NFPROTO_IPV6, set_name, &[&raw_k]);
                        emitted += 1;
                    }
                }
                NetlinkOp128::AddAffinityTimeout(pk, timeout) => {
                    if mirror.affinity_chains.insert(*timeout) {
                        undo.push(V6Undo::AffChain(*timeout));
                        b.add_aff_record_chain_v6(sock, *timeout);
                    }
                    let vip = pk.key.vip.to_be_bytes();
                    let p = proto_num(pk.key.proto);
                    let old_eff = mirror
                        .affinity_timeouts
                        .get(&(vip, p, pk.key.port, false))
                        .or_else(|| mirror.affinity_timeouts.get(&(vip, p, pk.key.port, true)))
                        .copied();
                    let key = (vip, p, pk.key.port, pk.is_external);
                    let prev = mirror.affinity_timeouts.insert(key, *timeout);
                    undo.push(V6Undo::AffTimeout(key, prev));
                    let new_eff = mirror
                        .affinity_timeouts
                        .get(&(vip, p, pk.key.port, false))
                        .or_else(|| mirror.affinity_timeouts.get(&(vip, p, pk.key.port, true)))
                        .copied();
                    if old_eff != new_eff {
                        let raw_k = enc_v6_vip_key(vip, pk.key.proto, pk.key.port);
                        if old_eff.is_some() {
                            b.del_elems_k_fam(sock, NFPROTO_IPV6, "affinity_dispatch", &[&raw_k]);
                        }
                        if let Some(eff_t) = new_eff {
                            b.add_elems_jump_v6(
                                sock,
                                "affinity_dispatch",
                                &[(raw_k, format!("aff-record-{eff_t}"))],
                            );
                        }
                        emitted += 1;
                    }
                }
                NetlinkOp128::DelAffinityTimeout(pk) => {
                    let vip = pk.key.vip.to_be_bytes();
                    let p = proto_num(pk.key.proto);
                    let old_eff = mirror
                        .affinity_timeouts
                        .get(&(vip, p, pk.key.port, false))
                        .or_else(|| mirror.affinity_timeouts.get(&(vip, p, pk.key.port, true)))
                        .copied();
                    let key = (vip, p, pk.key.port, pk.is_external);
                    if let Some(prev) = mirror.affinity_timeouts.remove(&key) {
                        undo.push(V6Undo::AffTimeout(key, Some(prev)));
                        let new_eff = mirror
                            .affinity_timeouts
                            .get(&(vip, p, pk.key.port, false))
                            .or_else(|| mirror.affinity_timeouts.get(&(vip, p, pk.key.port, true)))
                            .copied();
                        if old_eff != new_eff {
                            let raw_k = enc_v6_vip_key(vip, pk.key.proto, pk.key.port);
                            if old_eff.is_some() {
                                b.del_elems_k_fam(sock, NFPROTO_IPV6, "affinity_dispatch", &[&raw_k]);
                            }
                            if let Some(eff_t) = new_eff {
                                b.add_elems_jump_v6(
                                    sock,
                                    "affinity_dispatch",
                                    &[(raw_k, format!("aff-record-{eff_t}"))],
                                );
                            }
                            emitted += 1;
                        }
                    }
                }
                NetlinkOp128::AddNoEpDrop(pk) => {
                    let vip = pk.key.vip.to_be_bytes();
                    let p = proto_num(pk.key.proto);
                    let key = (vip, p, pk.key.port, pk.is_external);
                    if mirror.no_ep_drop.insert(key) {
                        undo.push(V6Undo::NoDrop(key, false));
                        let raw_k = enc_v6_vip_key(vip, pk.key.proto, pk.key.port);
                        let set_name = if pk.is_external { "no_ep_drop_ext" } else { "no_ep_drop" };
                        b.add_elems_kv_fam(sock, NFPROTO_IPV6, set_name, &[(&raw_k, None)]);
                        emitted += 1;
                    }
                }
                NetlinkOp128::DelNoEpDrop(pk) => {
                    let vip = pk.key.vip.to_be_bytes();
                    let p = proto_num(pk.key.proto);
                    let key = (vip, p, pk.key.port, pk.is_external);
                    if mirror.no_ep_drop.remove(&key) {
                        undo.push(V6Undo::NoDrop(key, true));
                        let raw_k = enc_v6_vip_key(vip, pk.key.proto, pk.key.port);
                        let set_name = if pk.is_external { "no_ep_drop_ext" } else { "no_ep_drop" };
                        b.del_elems_k_fam(sock, NFPROTO_IPV6, set_name, &[&raw_k]);
                        emitted += 1;
                    }
                }
                NetlinkOp128::AddNoEpReject(pk) => {
                    let vip = pk.key.vip.to_be_bytes();
                    let p = proto_num(pk.key.proto);
                    let key = (vip, p, pk.key.port, pk.is_external);
                    if mirror.no_ep_reject.insert(key) {
                        undo.push(V6Undo::NoRej(key, false));
                        let raw_k = enc_v6_vip_key(vip, pk.key.proto, pk.key.port);
                        let set_name = if pk.is_external {
                            "no_ep_reject_ext"
                        } else {
                            "no_ep_reject"
                        };
                        b.add_elems_kv_fam(sock, NFPROTO_IPV6, set_name, &[(&raw_k, None)]);
                        emitted += 1;
                    }
                }
                NetlinkOp128::DelNoEpReject(pk) => {
                    let vip = pk.key.vip.to_be_bytes();
                    let p = proto_num(pk.key.proto);
                    let key = (vip, p, pk.key.port, pk.is_external);
                    if mirror.no_ep_reject.remove(&key) {
                        undo.push(V6Undo::NoRej(key, true));
                        let raw_k = enc_v6_vip_key(vip, pk.key.proto, pk.key.port);
                        let set_name = if pk.is_external {
                            "no_ep_reject_ext"
                        } else {
                            "no_ep_reject"
                        };
                        b.del_elems_k_fam(sock, NFPROTO_IPV6, set_name, &[&raw_k]);
                        emitted += 1;
                    }
                }
                NetlinkOp128::AddFirewall(sk, ranges) => {
                    let vip = sk.vip.to_be_bytes();
                    let p = proto_num(sk.proto);
                    let key = (vip, p, sk.port);
                    let elems: Vec<([u8; 40], [u8; 40])> = ranges
                        .iter()
                        .map(|c| {
                            let st = c.base.to_be_bytes();
                            let en = c.base.saturating_add(c.size.saturating_sub(1)).to_be_bytes();
                            (
                                enc_v6_fw_key(vip, sk.proto, sk.port, st),
                                enc_v6_fw_key(vip, sk.proto, sk.port, en),
                            )
                        })
                        .collect();
                    let prev = mirror.firewall_ranges.insert(key, elems.clone());
                    undo.push(V6Undo::Firewall(key, prev.clone()));
                    let raw_vip = enc_v6_vip_key(vip, sk.proto, sk.port);
                    if let Some(old_elems) = prev {
                        b.put_fw_allow_elems_v6(sock, NFT_MSG_DELSETELEM, NLM_F_REQUEST, &old_elems);
                    } else {
                        b.add_elems_kv_fam(sock, NFPROTO_IPV6, "firewall_vips", &[(&raw_vip, None)]);
                    }
                    b.put_fw_allow_elems_v6(
                        sock,
                        NFT_MSG_NEWSETELEM,
                        NLM_F_REQUEST | NLM_F_CREATE,
                        &elems,
                    );
                    emitted += 1;
                }
                NetlinkOp128::DelFirewall(sk) => {
                    let vip = sk.vip.to_be_bytes();
                    let p = proto_num(sk.proto);
                    let key = (vip, p, sk.port);
                    if let Some(old_elems) = mirror.firewall_ranges.remove(&key) {
                        undo.push(V6Undo::Firewall(key, Some(old_elems.clone())));
                        let raw_vip = enc_v6_vip_key(vip, sk.proto, sk.port);
                        b.del_elems_k_fam(sock, NFPROTO_IPV6, "firewall_vips", &[&raw_vip]);
                        b.put_fw_allow_elems_v6(sock, NFT_MSG_DELSETELEM, NLM_F_REQUEST, &old_elems);
                        emitted += 1;
                    }
                }
                NetlinkOp128::AddClusterIp(ip) if *ip != 0 => {
                    let raw = ip.to_be_bytes();
                    if mirror.cluster_ips.insert(raw) {
                        undo.push(V6Undo::ClusterIp(raw, false));
                        b.add_elems_kv_fam(sock, NFPROTO_IPV6, "cluster_ips", &[(&raw, None)]);
                        emitted += 1;
                    }
                }
                NetlinkOp128::DelClusterIp(ip) if *ip != 0 => {
                    let raw = ip.to_be_bytes();
                    if mirror.cluster_ips.remove(&raw) {
                        undo.push(V6Undo::ClusterIp(raw, true));
                        b.del_elems_k_fam(sock, NFPROTO_IPV6, "cluster_ips", &[&raw]);
                        emitted += 1;
                    }
                }
                NetlinkOp128::AddClusterIp(_)
                | NetlinkOp128::DelClusterIp(_)
                | NetlinkOp128::AddServiceCidr(_)
                | NetlinkOp128::DelServiceCidr(_)
                | NetlinkOp128::AddPodCidr(_)
                | NetlinkOp128::DelPodCidr(_) => {}
            }
        }

        if emitted > 0 {
            if let Err(e) = b.commit(sock) {
                for u in undo.into_iter().rev() {
                    match u {
                        V6Undo::LbChain(k) => {
                            mirror.lb_chains.remove(&k);
                        }
                        V6Undo::Ring(k, Some(v)) => {
                            mirror.ring.insert(k, v);
                        }
                        V6Undo::Ring(k, None) => {
                            mirror.ring.remove(&k);
                        }
                        V6Undo::Single(k, Some(v)) => {
                            mirror.single.insert(k, v);
                        }
                        V6Undo::Single(k, None) => {
                            mirror.single.remove(&k);
                        }
                        V6Undo::Dispatch(k, Some(v)) => {
                            mirror.dispatch.insert(k, v);
                        }
                        V6Undo::Dispatch(k, None) => {
                            mirror.dispatch.remove(&k);
                        }
                        V6Undo::AffChain(t) => {
                            mirror.affinity_chains.remove(&t);
                        }
                        V6Undo::AffTimeout(k, Some(v)) => {
                            mirror.affinity_timeouts.insert(k, v);
                        }
                        V6Undo::AffTimeout(k, None) => {
                            mirror.affinity_timeouts.remove(&k);
                        }
                        V6Undo::NoRej(k, was) => {
                            if was {
                                mirror.no_ep_reject.insert(k);
                            } else {
                                mirror.no_ep_reject.remove(&k);
                            }
                        }
                        V6Undo::NoDrop(k, was) => {
                            if was {
                                mirror.no_ep_drop.insert(k);
                            } else {
                                mirror.no_ep_drop.remove(&k);
                            }
                        }
                        V6Undo::MasqRef(k, Some(v)) => {
                            mirror.masq_refs.insert(k, v);
                        }
                        V6Undo::MasqRef(k, None) => {
                            mirror.masq_refs.remove(&k);
                        }
                        V6Undo::ClusterIp(k, was) => {
                            if was {
                                mirror.cluster_ips.insert(k);
                            } else {
                                mirror.cluster_ips.remove(&k);
                            }
                        }
                        V6Undo::Firewall(k, Some(v)) => {
                            mirror.firewall_ranges.insert(k, v);
                        }
                        V6Undo::Firewall(k, None) => {
                            mirror.firewall_ranges.remove(&k);
                        }
                        V6Undo::HairpinRef(k, Some(v)) => {
                            mirror.hairpin_refs.insert(k, v);
                        }
                        V6Undo::HairpinRef(k, None) => {
                            mirror.hairpin_refs.remove(&k);
                        }
                    }
                }
                return Err(e);
            }
        }

        let aff_pruned = if emitted > 0 && (had_aff || !mirror.affinity_timeouts.is_empty()) {
            prune_affinity_v6(sock, mirror).unwrap_or(0)
        } else {
            0
        };

        let mut udp_flushed = 0usize;
        if !flushes.is_empty() {
            let targets: HashSet<([u8; 16], u8, u16, [u8; 16], u16)> = flushes
                .iter()
                .map(|f| {
                    (
                        f.vip.to_be_bytes(),
                        proto_num(f.proto),
                        f.port,
                        f.ep_ip.to_be_bytes(),
                        f.ep_port,
                    )
                })
                .collect();
            if let Ok(live) = dump_dnat_udp_sctp_conntrack_v6(sock) {
                for entry in &live {
                    let key = (
                        entry.orig.dst_ip,
                        entry.orig.proto,
                        entry.orig.dst_port,
                        entry.reply.src_ip,
                        entry.reply.src_port,
                    );
                    if targets.contains(&key) && delete_ct_entry_v6(sock, entry).unwrap_or(false) {
                        udp_flushed += 1;
                    }
                }
            }
        }

        Ok((emitted, aff_pruned, udp_flushed))
    }

    pub fn delete_table_v6(sock: &mut NftSocket) -> io::Result<()> {
        let mut b = NlBatch::new();
        b.begin_batch(sock);
        b.add_table_fam(sock, NFPROTO_IPV6, TABLE_NAME);
        b.del_table_fam(sock, NFPROTO_IPV6, TABLE_NAME);
        b.end_batch(sock);
        sock.commit_batch(&b)
    }

    /// Syncs IPv6 NodePort entries (`old_nps` -> `new_nps`) into `table ip6 x-proxy` `@nodeport_*` sets/maps.
    pub fn sync_nodeports_v6(
        sock: &mut NftSocket,
        mirror: &mut V6Mirror,
        old_nps: &[crate::k8s::NodePortEntryV6],
        new_nps: &[crate::k8s::NodePortEntryV6],
    ) -> io::Result<usize> {
        if old_nps.is_empty() && new_nps.is_empty() {
            return Ok(0);
        }
        let mut b = NlBatch::new();
        b.begin_batch(sock);
        let mut ops = 0usize;

        let had_np_aff = !mirror.nodeport_affinity.is_empty();
        let mut del_np_aff: Vec<(u8, u16)> = Vec::new();
        let mut add_np_aff: Vec<((u8, u16), Vec<([u8; 16], u16)>)> = Vec::new();
        let mut new_aff_chains: Vec<u32> = Vec::new();
        let mut new_np_lb: Vec<u32> = Vec::new();
        let mut seen_aff_chains = HashSet::new();
        let mut seen_np_lb = HashSet::new();

        for np in old_nps {
            let k = enc_np_key(np.proto, np.node_port);
            if np.external_policy == TrafficPolicy::Cluster && !np.endpoints.is_empty() {
                b.del_elems_k_fam(sock, NFPROTO_IPV6, "nodeport_masq", &[&k]);
                ops += 1;
            }
            if np.affinity_timeout.is_some() && !np.endpoints.is_empty() {
                b.del_elems_k_fam(sock, NFPROTO_IPV6, "nodeport_affinity_dispatch", &[&k]);
                del_np_aff.push((proto_num(np.proto), np.node_port));
                ops += 1;
            }
            match np.endpoints.as_slice() {
                [] => {
                    let set = if np.external_policy == TrafficPolicy::Local {
                        "nodeport_no_ep_drop"
                    } else {
                        "nodeport_no_ep_reject"
                    };
                    b.del_elems_k_fam(sock, NFPROTO_IPV6, set, &[&k]);
                    ops += 1;
                }
                [_] => {
                    b.del_elems_k_fam(sock, NFPROTO_IPV6, "nodeport_single_ep", &[&k]);
                    ops += 1;
                }
                many => {
                    b.del_elems_k_fam(sock, NFPROTO_IPV6, "nodeport_dispatch", &[&k]);
                    for slot in 0..many.len() {
                        let rk = enc_np_ring_key(np.proto, np.node_port, slot as u32);
                        b.del_elems_k_fam(sock, NFPROTO_IPV6, "nodeport_ep_ring", &[&rk]);
                    }
                    ops += 1 + many.len();
                }
            }
        }

        for np in new_nps {
            let k = enc_np_key(np.proto, np.node_port);
            if np.external_policy == TrafficPolicy::Cluster && !np.endpoints.is_empty() {
                b.add_elems_kv_fam(sock, NFPROTO_IPV6, "nodeport_masq", &[(&k, None)]);
                ops += 1;
            }
            if let Some(t_secs) = np.affinity_timeout.filter(|_| !np.endpoints.is_empty()) {
                let mk = (proto_num(np.proto), np.node_port);
                if mirror.nodeport_affinity.contains_key(&mk) && !del_np_aff.contains(&mk) {
                    b.del_elems_k_fam(sock, NFPROTO_IPV6, "nodeport_affinity_dispatch", &[&k]);
                }
                if !mirror.affinity_chains.contains(&t_secs) && seen_aff_chains.insert(t_secs) {
                    b.add_aff_record_chain_v6(sock, t_secs);
                    new_aff_chains.push(t_secs);
                }
                b.start_nft_msg(
                    NFT_MSG_NEWSETELEM,
                    NLM_F_REQUEST | NLM_F_CREATE,
                    sock,
                    NFPROTO_IPV6,
                );
                b.put_str(NFTA_SET_ELEM_LIST_TABLE, TABLE_NAME);
                b.put_str(NFTA_SET_ELEM_LIST_SET, "nodeport_affinity_dispatch");
                let list = b.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                let elem = b.nest_start(NFTA_LIST_ELEM);
                let ek = b.nest_start(NFTA_SET_ELEM_KEY);
                b.put_attr(NFTA_DATA_VALUE, &k);
                b.nest_end(ek);
                let ed = b.nest_start(NFTA_SET_ELEM_DATA);
                let v = b.nest_start(NFTA_DATA_VERDICT);
                b.put_u32_be(NFTA_VERDICT_CODE, NFT_JUMP as u32);
                b.put_str(NFTA_VERDICT_CHAIN, &format!("aff-record-{t_secs}"));
                b.nest_end(v);
                b.nest_end(ed);
                b.nest_end(elem);
                b.nest_end(list);
                b.finish_msg();
                add_np_aff.push((mk, np.endpoints.clone()));
                ops += 1;
            }
            match np.endpoints.as_slice() {
                [] => {
                    let set = if np.external_policy == TrafficPolicy::Local {
                        "nodeport_no_ep_drop"
                    } else {
                        "nodeport_no_ep_reject"
                    };
                    b.add_elems_kv_fam(sock, NFPROTO_IPV6, set, &[(&k, None)]);
                    ops += 1;
                }
                [(ip, port)] => {
                    let v = enc_v6_target_val(*ip, *port);
                    b.add_elems_kv_fam(sock, NFPROTO_IPV6, "nodeport_single_ep", &[(&k, Some(&v))]);
                    ops += 1;
                }
                many => {
                    let n = many.len() as u32;
                    if !mirror.np_lb_chains.contains(&n) && seen_np_lb.insert(n) {
                        b.add_np_lb_chain_v6(sock, n);
                        new_np_lb.push(n);
                    }
                    for (slot, (ip, port)) in many.iter().enumerate() {
                        let rk = enc_np_ring_key(np.proto, np.node_port, slot as u32);
                        let v = enc_v6_target_val(*ip, *port);
                        b.add_elems_kv_fam(sock, NFPROTO_IPV6, "nodeport_ep_ring", &[(&rk, Some(&v))]);
                    }
                    b.start_nft_msg(
                        NFT_MSG_NEWSETELEM,
                        NLM_F_REQUEST | NLM_F_CREATE,
                        sock,
                        NFPROTO_IPV6,
                    );
                    b.put_str(NFTA_SET_ELEM_LIST_TABLE, TABLE_NAME);
                    b.put_str(NFTA_SET_ELEM_LIST_SET, "nodeport_dispatch");
                    let list = b.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                    b.put_elem_verdict_goto(&k, &format!("np-lb-{n}"));
                    b.nest_end(list);
                    b.finish_msg();
                    ops += 1 + many.len();
                }
            }
        }

        if ops > 0 {
            b.commit(sock)?;
            for mk in del_np_aff {
                mirror.nodeport_affinity.remove(&mk);
            }
            for (mk, eps) in add_np_aff {
                mirror.nodeport_affinity.insert(mk, eps);
            }
            for t in new_aff_chains {
                mirror.affinity_chains.insert(t);
            }
            for n in new_np_lb {
                mirror.np_lb_chains.insert(n);
            }
            if had_np_aff || !mirror.nodeport_affinity.is_empty() {
                let _ = prune_affinity_v6(sock, mirror);
            }
        }
        Ok(ops)
    }
    pub const POLICY_TABLE_NAME: &str = "x-policy";
    const POLICY_SET_ADMIN_EGRESS: &str = "admin_egress";
    const POLICY_SET_ADMIN_INGRESS: &str = "admin_ingress";
    const POLICY_SET_NP_EGRESS: &str = "np_egress";
    const POLICY_SET_NP_INGRESS: &str = "np_ingress";
    const POLICY_SET_BASE_EGRESS: &str = "baseline_egress";
    const POLICY_SET_BASE_INGRESS: &str = "baseline_ingress";
    const POLICY_SET_ISO_EGRESS: &str = "isolated_egress";
    const POLICY_SET_ISO_INGRESS: &str = "isolated_ingress";
    const POLICY_SET_ADMIN_EGRESS_R: &str = "admin_egress_r";
    const POLICY_SET_ADMIN_INGRESS_R: &str = "admin_ingress_r";
    const POLICY_SET_NP_EGRESS_R: &str = "np_egress_r";
    const POLICY_SET_NP_INGRESS_R: &str = "np_ingress_r";
    const POLICY_SET_BASE_EGRESS_R: &str = "base_egress_r";
    const POLICY_SET_BASE_INGRESS_R: &str = "base_ingress_r";

    fn policy_range_set_name(
        tier: proxy_core::PolicyTier,
        dir: proxy_core::PolicyDirection,
    ) -> &'static str {
        match (tier, dir) {
            (proxy_core::PolicyTier::Admin, proxy_core::PolicyDirection::Egress) => POLICY_SET_ADMIN_EGRESS_R,
            (proxy_core::PolicyTier::Admin, proxy_core::PolicyDirection::Ingress) => POLICY_SET_ADMIN_INGRESS_R,
            (proxy_core::PolicyTier::NetworkPolicy, proxy_core::PolicyDirection::Egress) => POLICY_SET_NP_EGRESS_R,
            (proxy_core::PolicyTier::NetworkPolicy, proxy_core::PolicyDirection::Ingress) => POLICY_SET_NP_INGRESS_R,
            (proxy_core::PolicyTier::Baseline, proxy_core::PolicyDirection::Egress) => POLICY_SET_BASE_EGRESS_R,
            (proxy_core::PolicyTier::Baseline, proxy_core::PolicyDirection::Ingress) => POLICY_SET_BASE_INGRESS_R,
        }
    }

    fn encode_policy_range_v4(r: &proxy_core::PolicyRangeKey) -> ([u8; 16], [u8; 16]) {
        let mut lo = [0u8; 16];
        let mut hi = [0u8; 16];
        lo[0..4].copy_from_slice(&r.dst_lo.to_be_bytes());
        hi[0..4].copy_from_slice(&r.dst_hi.to_be_bytes());
        lo[4..8].copy_from_slice(&r.src_lo.to_be_bytes());
        hi[4..8].copy_from_slice(&r.src_hi.to_be_bytes());
        lo[8] = r.proto_lo;
        hi[8] = r.proto_hi;
        lo[12..14].copy_from_slice(&r.port_lo.to_be_bytes());
        hi[12..14].copy_from_slice(&r.port_hi.to_be_bytes());
        (lo, hi)
    }

    fn encode_policy_range_v6(r: &proxy_core::PolicyRangeKey128) -> ([u8; 40], [u8; 40]) {
        let mut lo = [0u8; 40];
        let mut hi = [0u8; 40];
        lo[0..16].copy_from_slice(&r.dst_lo.to_be_bytes());
        hi[0..16].copy_from_slice(&r.dst_hi.to_be_bytes());
        lo[16..32].copy_from_slice(&r.src_lo.to_be_bytes());
        hi[16..32].copy_from_slice(&r.src_hi.to_be_bytes());
        lo[32] = r.proto_lo;
        hi[32] = r.proto_hi;
        lo[36..38].copy_from_slice(&r.port_lo.to_be_bytes());
        hi[36..38].copy_from_slice(&r.port_hi.to_be_bytes());
        (lo, hi)
    }

    fn put_policy_range_vmap_elem(b: &mut NlBatch, r: &proxy_core::PolicyRangeKey, a: proxy_core::PolicyAction) {
        let (lo, hi) = encode_policy_range_v4(r);
        let el = b.nest_start(NFTA_LIST_ELEM);
        let kv = b.nest_start(NFTA_SET_ELEM_KEY);
        b.put_attr(NFTA_DATA_VALUE, &lo);
        b.nest_end(kv);
        let ke = b.nest_start(NFTA_SET_ELEM_KEY_END);
        b.put_attr(NFTA_DATA_VALUE, &hi);
        b.nest_end(ke);
        let dv = b.nest_start(NFTA_SET_ELEM_DATA);
        let vd = b.nest_start(NFTA_DATA_VERDICT);
        b.put_i32_be(NFTA_VERDICT_CODE, policy_verdict_code(a));
        b.nest_end(vd);
        b.nest_end(dv);
        b.nest_end(el);
    }

    fn put_policy_range_key_elem(b: &mut NlBatch, r: &proxy_core::PolicyRangeKey) {
        let (lo, hi) = encode_policy_range_v4(r);
        let el = b.nest_start(NFTA_LIST_ELEM);
        let kv = b.nest_start(NFTA_SET_ELEM_KEY);
        b.put_attr(NFTA_DATA_VALUE, &lo);
        b.nest_end(kv);
        let ke = b.nest_start(NFTA_SET_ELEM_KEY_END);
        b.put_attr(NFTA_DATA_VALUE, &hi);
        b.nest_end(ke);
        b.nest_end(el);
    }

    fn put_policy_range_vmap_elem_v6(b: &mut NlBatch, r: &proxy_core::PolicyRangeKey128, a: proxy_core::PolicyAction) {
        let (lo, hi) = encode_policy_range_v6(r);
        let el = b.nest_start(NFTA_LIST_ELEM);
        let kv = b.nest_start(NFTA_SET_ELEM_KEY);
        b.put_attr(NFTA_DATA_VALUE, &lo);
        b.nest_end(kv);
        let ke = b.nest_start(NFTA_SET_ELEM_KEY_END);
        b.put_attr(NFTA_DATA_VALUE, &hi);
        b.nest_end(ke);
        let dv = b.nest_start(NFTA_SET_ELEM_DATA);
        let vd = b.nest_start(NFTA_DATA_VERDICT);
        b.put_i32_be(NFTA_VERDICT_CODE, policy_verdict_code(a));
        b.nest_end(vd);
        b.nest_end(dv);
        b.nest_end(el);
    }

    fn put_policy_range_key_elem_v6(b: &mut NlBatch, r: &proxy_core::PolicyRangeKey128) {
        let (lo, hi) = encode_policy_range_v6(r);
        let el = b.nest_start(NFTA_LIST_ELEM);
        let kv = b.nest_start(NFTA_SET_ELEM_KEY);
        b.put_attr(NFTA_DATA_VALUE, &lo);
        b.nest_end(kv);
        let ke = b.nest_start(NFTA_SET_ELEM_KEY_END);
        b.put_attr(NFTA_DATA_VALUE, &hi);
        b.nest_end(ke);
        b.nest_end(el);
    }

    fn encode_policy_key(k: &proxy_core::PolicyKey) -> [u8; 16] {
        let mut out = [0u8; 16];
        out[0..4].copy_from_slice(&k.dst_ip.to_be_bytes());
        out[4..8].copy_from_slice(&k.src_ip.to_be_bytes());
        out[8] = proto_num(k.proto);
        out[12..14].copy_from_slice(&k.dst_port.to_be_bytes());
        out
    }

    fn policy_set_name(
        tier: proxy_core::PolicyTier,
        dir: proxy_core::PolicyDirection,
    ) -> &'static str {
        match (tier, dir) {
            (proxy_core::PolicyTier::Admin, proxy_core::PolicyDirection::Egress) => {
                POLICY_SET_ADMIN_EGRESS
            }
            (proxy_core::PolicyTier::Admin, proxy_core::PolicyDirection::Ingress) => {
                POLICY_SET_ADMIN_INGRESS
            }
            (proxy_core::PolicyTier::NetworkPolicy, proxy_core::PolicyDirection::Egress) => {
                POLICY_SET_NP_EGRESS
            }
            (proxy_core::PolicyTier::NetworkPolicy, proxy_core::PolicyDirection::Ingress) => {
                POLICY_SET_NP_INGRESS
            }
            (proxy_core::PolicyTier::Baseline, proxy_core::PolicyDirection::Egress) => {
                POLICY_SET_BASE_EGRESS
            }
            (proxy_core::PolicyTier::Baseline, proxy_core::PolicyDirection::Ingress) => {
                POLICY_SET_BASE_INGRESS
            }
        }
    }

    fn policy_verdict_code(a: proxy_core::PolicyAction) -> i32 {
        match a {
            proxy_core::PolicyAction::Accept => NFT_RETURN,
            proxy_core::PolicyAction::Pass => -1, // NFT_CONTINUE
            proxy_core::PolicyAction::Deny => NF_DROP as i32,
        }
    }

    fn put_policy_vmap_elem(b: &mut NlBatch, k: &proxy_core::PolicyKey, a: proxy_core::PolicyAction) {
        let el = b.nest_start(NFTA_LIST_ELEM);
        let kv = b.nest_start(NFTA_SET_ELEM_KEY);
        b.put_attr(NFTA_DATA_VALUE, &encode_policy_key(k));
        b.nest_end(kv);
        let dv = b.nest_start(NFTA_SET_ELEM_DATA);
        let vd = b.nest_start(NFTA_DATA_VERDICT);
        b.put_i32_be(NFTA_VERDICT_CODE, policy_verdict_code(a));
        b.nest_end(vd);
        b.nest_end(dv);
        b.nest_end(el);
    }

    fn put_policy_key_elem(b: &mut NlBatch, k: &proxy_core::PolicyKey) {
        let el = b.nest_start(NFTA_LIST_ELEM);
        let kv = b.nest_start(NFTA_SET_ELEM_KEY);
        b.put_attr(NFTA_DATA_VALUE, &encode_policy_key(k));
        b.nest_end(kv);
        b.nest_end(el);
    }

    fn put_ip4_set_elem(b: &mut NlBatch, ip: u32) {
        let el = b.nest_start(NFTA_LIST_ELEM);
        let kv = b.nest_start(NFTA_SET_ELEM_KEY);
        b.put_attr(NFTA_DATA_VALUE, &ip.to_be_bytes());
        b.nest_end(kv);
        b.nest_end(el);
    }

    pub fn delete_policy_table_v4(sock: &mut NftSocket) -> io::Result<()> {
        let mut b = NlBatch::new();
        b.begin_batch(sock);
        b.start_nft_msg(NFT_MSG_DELTABLE, NLM_F_REQUEST, sock, NFPROTO_IPV4);
        b.put_str(NFTA_TABLE_NAME, POLICY_TABLE_NAME);
        b.finish_msg();
        let _ = b.commit(sock);
        Ok(())
    }

    pub fn apply_policy_table_v4(
        sock: &mut NftSocket,
        tbl: &proxy_core::PolicyTable,
    ) -> io::Result<()> {
        let _ = delete_policy_table_v4(sock);
        let mut b = NlBatch::new();
        b.begin_batch(sock);
        b.start_nft_msg(NFT_MSG_NEWTABLE, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV4);
        b.put_str(NFTA_TABLE_NAME, POLICY_TABLE_NAME);
        b.finish_msg();

        let mut set_id = 1u32;
        for name in [
            POLICY_SET_ADMIN_EGRESS,
            POLICY_SET_ADMIN_INGRESS,
            POLICY_SET_NP_EGRESS,
            POLICY_SET_NP_INGRESS,
            POLICY_SET_BASE_EGRESS,
            POLICY_SET_BASE_INGRESS,
        ] {
            b.start_nft_msg(NFT_MSG_NEWSET, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV4);
            b.put_str(NFTA_SET_TABLE, POLICY_TABLE_NAME);
            b.put_str(NFTA_SET_NAME, name);
            b.put_u32_be(NFTA_SET_FLAGS, NFT_SET_MAP);
            b.put_u32_be(NFTA_SET_KEY_TYPE, KEY_IP_IP_PROTO_PORT);
            b.put_u32_be(NFTA_SET_KEY_LEN, 16);
            b.put_u32_be(NFTA_SET_DATA_TYPE, NFT_DATA_VERDICT);
            b.put_u32_be(NFTA_SET_ID, set_id);
            set_id += 1;
            b.finish_msg();
        }
        for name in [
            POLICY_SET_ADMIN_EGRESS_R,
            POLICY_SET_ADMIN_INGRESS_R,
            POLICY_SET_NP_EGRESS_R,
            POLICY_SET_NP_INGRESS_R,
            POLICY_SET_BASE_EGRESS_R,
            POLICY_SET_BASE_INGRESS_R,
        ] {
            b.start_nft_msg(NFT_MSG_NEWSET, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV4);
            b.put_str(NFTA_SET_TABLE, POLICY_TABLE_NAME);
            b.put_str(NFTA_SET_NAME, name);
            b.put_u32_be(NFTA_SET_FLAGS, NFT_SET_INTERVAL | NFT_SET_MAP | NFT_SET_CONCAT);
            b.put_u32_be(NFTA_SET_KEY_TYPE, KEY_IP_IP_PROTO_PORT);
            b.put_u32_be(NFTA_SET_KEY_LEN, 16);
            b.put_u32_be(NFTA_SET_DATA_TYPE, NFT_DATA_VERDICT);
            b.put_u32_be(NFTA_SET_ID, set_id);
            let d = b.nest_start(NFTA_SET_DESC);
            let c = b.nest_start(NFTA_SET_DESC_CONCAT);
            for fl in [4u32, 4, 1, 2] {
                let elem = b.nest_start(NFTA_LIST_ELEM);
                b.put_u32_be(NFTA_SET_FIELD_LEN, fl);
                b.nest_end(elem);
            }
            b.nest_end(c);
            b.nest_end(d);
            set_id += 1;
            b.finish_msg();
        }
        for name in [POLICY_SET_ISO_EGRESS, POLICY_SET_ISO_INGRESS] {
            b.start_nft_msg(NFT_MSG_NEWSET, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV4);
            b.put_str(NFTA_SET_TABLE, POLICY_TABLE_NAME);
            b.put_str(NFTA_SET_NAME, name);
            b.put_u32_be(NFTA_SET_FLAGS, 0);
            b.put_u32_be(NFTA_SET_KEY_TYPE, 7);
            b.put_u32_be(NFTA_SET_KEY_LEN, 4);
            b.put_u32_be(NFTA_SET_ID, set_id);
            set_id += 1;
            b.finish_msg();
        }
        for ch in ["policy_egress", "policy_ingress"] {
            b.start_nft_msg(NFT_MSG_NEWCHAIN, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV4);
            b.put_str(NFTA_CHAIN_TABLE, POLICY_TABLE_NAME);
            b.put_str(NFTA_CHAIN_NAME, ch);
            b.finish_msg();
        }
        b.start_nft_msg(NFT_MSG_NEWCHAIN, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV4);
        b.put_str(NFTA_CHAIN_TABLE, POLICY_TABLE_NAME);
        b.put_str(NFTA_CHAIN_NAME, "forward");
        b.put_str(NFTA_CHAIN_TYPE, "filter");
        let hk = b.nest_start(NFTA_CHAIN_HOOK);
        b.put_u32_be(NFTA_HOOK_HOOKNUM, NF_INET_FORWARD);
        b.put_u32_be(NFTA_HOOK_PRIORITY, 0);
        b.nest_end(hk);
        b.put_u32_be(NFTA_CHAIN_POLICY, NF_ACCEPT);
        b.finish_msg();

        // Dataplane rules: forward -> ct state fast-path -> jump policy_egress -> jump policy_ingress
        b.add_rule_fam(sock, NFPROTO_IPV4, POLICY_TABLE_NAME, "forward", |r| {
            // ct state established | related (0x02 | 0x04) -> accept
            r.expr_ct(NFT_REG_1, NFT_CT_STATE, None);
            r.expr_bitwise_mask(NFT_REG_1, 0x02 | 0x04);
            r.expr_cmp_neq_zero(NFT_REG_1);
            r.expr_immediate_verdict(NF_ACCEPT as i32, None);
        });
        b.add_rule_fam(sock, NFPROTO_IPV4, POLICY_TABLE_NAME, "forward", |r| {
            // ct state invalid (0x01) -> drop
            r.expr_ct(NFT_REG_1, NFT_CT_STATE, None);
            r.expr_bitwise_mask(NFT_REG_1, 0x01);
            r.expr_cmp_neq_zero(NFT_REG_1);
            r.expr_immediate_verdict(NF_DROP as i32, None);
        });
        b.add_rule_fam(sock, NFPROTO_IPV4, POLICY_TABLE_NAME, "forward", |r| {
            r.expr_immediate_verdict(NFT_JUMP, Some("policy_egress"));
        });
        b.add_rule_fam(sock, NFPROTO_IPV4, POLICY_TABLE_NAME, "forward", |r| {
            r.expr_immediate_verdict(NFT_JUMP, Some("policy_ingress"));
        });
        for (ch, admin_s, admin_r, np_s, np_r, iso_s, iso_off, base_s, base_r) in [
            (
                "policy_egress",
                POLICY_SET_ADMIN_EGRESS,
                POLICY_SET_ADMIN_EGRESS_R,
                POLICY_SET_NP_EGRESS,
                POLICY_SET_NP_EGRESS_R,
                POLICY_SET_ISO_EGRESS,
                12u32, // ip saddr
                POLICY_SET_BASE_EGRESS,
                POLICY_SET_BASE_EGRESS_R,
            ),
            (
                "policy_ingress",
                POLICY_SET_ADMIN_INGRESS,
                POLICY_SET_ADMIN_INGRESS_R,
                POLICY_SET_NP_INGRESS,
                POLICY_SET_NP_INGRESS_R,
                POLICY_SET_ISO_INGRESS,
                16u32, // ip daddr
                POLICY_SET_BASE_INGRESS,
                POLICY_SET_BASE_INGRESS_R,
            ),
        ] {
            for map_name in [admin_s, admin_r, np_s, np_r] {
                b.add_rule_fam(sock, NFPROTO_IPV4, POLICY_TABLE_NAME, ch, |r| {
                    r.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                    r.expr_payload(NFT_REG32_01, NFT_PAYLOAD_NETWORK_HEADER, 12, 4);
                    r.expr_meta(NFT_REG32_02, NFT_META_L4PROTO);
                    r.expr_payload(NFT_REG32_03, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                    r.expr_lookup(map_name, NFT_REG_1, Some(NFT_REG_VERDICT));
                });
            }
            b.add_rule_fam(sock, NFPROTO_IPV4, POLICY_TABLE_NAME, ch, |r| {
                r.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, iso_off, 4);
                r.expr_lookup(iso_s, NFT_REG_1, None);
                r.expr_immediate_verdict(NF_DROP as i32, None);
            });
            for map_name in [base_s, base_r] {
                b.add_rule_fam(sock, NFPROTO_IPV4, POLICY_TABLE_NAME, ch, |r| {
                    r.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 16, 4);
                    r.expr_payload(NFT_REG32_01, NFT_PAYLOAD_NETWORK_HEADER, 12, 4);
                    r.expr_meta(NFT_REG32_02, NFT_META_L4PROTO);
                    r.expr_payload(NFT_REG32_03, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                    r.expr_lookup(map_name, NFT_REG_1, Some(NFT_REG_VERDICT));
                });
            }
        }
        b.commit(sock)?;
        let mut eb = NlBatch::new();
        eb.begin_batch(sock);
        for (name, entries) in [
            (POLICY_SET_ADMIN_EGRESS, &tbl.admin_egress),
            (POLICY_SET_ADMIN_INGRESS, &tbl.admin_ingress),
            (POLICY_SET_NP_EGRESS, &tbl.np_egress),
            (POLICY_SET_NP_INGRESS, &tbl.np_ingress),
            (POLICY_SET_BASE_EGRESS, &tbl.baseline_egress),
            (POLICY_SET_BASE_INGRESS, &tbl.baseline_ingress),
        ] {
            for chunk in entries.chunks(128) {
                eb.start_nft_msg(NFT_MSG_NEWSETELEM, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV4);
                eb.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                eb.put_str(NFTA_SET_ELEM_LIST_SET, name);
                let list = eb.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                for (k, a) in chunk {
                    put_policy_vmap_elem(&mut eb, k, *a);
                }
                eb.nest_end(list);
                eb.finish_msg();
                eb.maybe_flush(sock);
            }
        }
        for (name, entries) in [
            (POLICY_SET_ADMIN_EGRESS_R, &tbl.admin_egress_ranges),
            (POLICY_SET_ADMIN_INGRESS_R, &tbl.admin_ingress_ranges),
            (POLICY_SET_NP_EGRESS_R, &tbl.np_egress_ranges),
            (POLICY_SET_NP_INGRESS_R, &tbl.np_ingress_ranges),
            (POLICY_SET_BASE_EGRESS_R, &tbl.baseline_egress_ranges),
            (POLICY_SET_BASE_INGRESS_R, &tbl.baseline_ingress_ranges),
        ] {
            for chunk in entries.chunks(64) {
                eb.start_nft_msg(NFT_MSG_NEWSETELEM, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV4);
                eb.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                eb.put_str(NFTA_SET_ELEM_LIST_SET, name);
                let list = eb.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                for (r, a) in chunk {
                    put_policy_range_vmap_elem(&mut eb, r, *a);
                }
                eb.nest_end(list);
                eb.finish_msg();
                eb.maybe_flush(sock);
            }
        }
        for (name, ips) in [
            (POLICY_SET_ISO_EGRESS, &tbl.isolated_egress),
            (POLICY_SET_ISO_INGRESS, &tbl.isolated_ingress),
        ] {
            for chunk in ips.chunks(256) {
                eb.start_nft_msg(NFT_MSG_NEWSETELEM, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV4);
                eb.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                eb.put_str(NFTA_SET_ELEM_LIST_SET, name);
                let list = eb.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                for &ip in chunk {
                    put_ip4_set_elem(&mut eb, ip);
                }
                eb.nest_end(list);
                eb.finish_msg();
                eb.maybe_flush(sock);
            }
        }
        eb.commit(sock)
    }

    pub fn apply_policy_ops_v4(
        sock: &mut NftSocket,
        ops: &[proxy_core::PolicyOp],
    ) -> io::Result<usize> {
        if ops.is_empty() {
            return Ok(0);
        }
        let mut b = NlBatch::new();
        b.begin_batch(sock);
        for &op in ops {
            match op {
                proxy_core::PolicyOp::AddRule(tier, dir, k, a) => {
                    b.start_nft_msg(NFT_MSG_NEWSETELEM, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV4);
                    b.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                    b.put_str(NFTA_SET_ELEM_LIST_SET, policy_set_name(tier, dir));
                    let list = b.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                    put_policy_vmap_elem(&mut b, &k, a);
                    b.nest_end(list);
                    b.finish_msg();
                }
                proxy_core::PolicyOp::DelRule(tier, dir, k) => {
                    b.start_nft_msg(NFT_MSG_DELSETELEM, NLM_F_REQUEST, sock, NFPROTO_IPV4);
                    b.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                    b.put_str(NFTA_SET_ELEM_LIST_SET, policy_set_name(tier, dir));
                    let list = b.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                    put_policy_key_elem(&mut b, &k);
                    b.nest_end(list);
                    b.finish_msg();
                }
                proxy_core::PolicyOp::AddRange(tier, dir, r, a) => {
                    b.start_nft_msg(NFT_MSG_NEWSETELEM, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV4);
                    b.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                    b.put_str(NFTA_SET_ELEM_LIST_SET, policy_range_set_name(tier, dir));
                    let list = b.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                    put_policy_range_vmap_elem(&mut b, &r, a);
                    b.nest_end(list);
                    b.finish_msg();
                }
                proxy_core::PolicyOp::DelRange(tier, dir, r) => {
                    b.start_nft_msg(NFT_MSG_DELSETELEM, NLM_F_REQUEST, sock, NFPROTO_IPV4);
                    b.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                    b.put_str(NFTA_SET_ELEM_LIST_SET, policy_range_set_name(tier, dir));
                    let list = b.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                    put_policy_range_key_elem(&mut b, &r);
                    b.nest_end(list);
                    b.finish_msg();
                }
                proxy_core::PolicyOp::AddIso(dir, ip) => {
                    let name = match dir {
                        proxy_core::PolicyDirection::Egress => POLICY_SET_ISO_EGRESS,
                        proxy_core::PolicyDirection::Ingress => POLICY_SET_ISO_INGRESS,
                    };
                    b.start_nft_msg(NFT_MSG_NEWSETELEM, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV4);
                    b.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                    b.put_str(NFTA_SET_ELEM_LIST_SET, name);
                    let list = b.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                    put_ip4_set_elem(&mut b, ip);
                    b.nest_end(list);
                    b.finish_msg();
                }
                proxy_core::PolicyOp::DelIso(dir, ip) => {
                    let name = match dir {
                        proxy_core::PolicyDirection::Egress => POLICY_SET_ISO_EGRESS,
                        proxy_core::PolicyDirection::Ingress => POLICY_SET_ISO_INGRESS,
                    };
                    b.start_nft_msg(NFT_MSG_DELSETELEM, NLM_F_REQUEST, sock, NFPROTO_IPV4);
                    b.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                    b.put_str(NFTA_SET_ELEM_LIST_SET, name);
                    let list = b.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                    put_ip4_set_elem(&mut b, ip);
                    b.nest_end(list);
                    b.finish_msg();
                }
            }
            b.maybe_flush(sock);
        }
        b.commit(sock)?;
        Ok(ops.len())
    }

    /// Deletes `table ip6 x-policy` if present.
    pub fn delete_policy_table_v6(sock: &mut NftSocket) -> io::Result<()> {
        let mut b = NlBatch::new();
        b.begin_batch(sock);
        b.start_nft_msg(NFT_MSG_DELTABLE, NLM_F_REQUEST, sock, NFPROTO_IPV6);
        b.put_str(NFTA_TABLE_NAME, POLICY_TABLE_NAME);
        b.finish_msg();
        let _ = b.commit(sock);
        Ok(())
    }

    /// Programs IPv6 `table ip6 x-policy` (6 40-byte verdict maps + 2 16-byte IPv6 isolation sets
    /// + `forward`/`policy_egress`/`policy_ingress` chains with ct fast-path and isolation drop).
    pub fn apply_policy_table_v6(
        sock: &mut NftSocket,
        tbl: &proxy_core::PolicyTable128,
    ) -> io::Result<()> {
        let _ = delete_policy_table_v6(sock);
        let mut b = NlBatch::new();
        b.begin_batch(sock);
        b.start_nft_msg(NFT_MSG_NEWTABLE, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV6);
        b.put_str(NFTA_TABLE_NAME, POLICY_TABLE_NAME);
        b.finish_msg();
        let mut set_id = 1u32;
        for name in [
            POLICY_SET_ADMIN_EGRESS,
            POLICY_SET_ADMIN_INGRESS,
            POLICY_SET_NP_EGRESS,
            POLICY_SET_NP_INGRESS,
            POLICY_SET_BASE_EGRESS,
            POLICY_SET_BASE_INGRESS,
        ] {
            b.start_nft_msg(NFT_MSG_NEWSET, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV6);
            b.put_str(NFTA_SET_TABLE, POLICY_TABLE_NAME);
            b.put_str(NFTA_SET_NAME, name);
            b.put_u32_be(NFTA_SET_FLAGS, NFT_SET_MAP);
            b.put_u32_be(NFTA_SET_KEY_TYPE, KEY_V6_IP_IP_PROTO_PORT);
            b.put_u32_be(NFTA_SET_KEY_LEN, 40);
            b.put_u32_be(NFTA_SET_DATA_TYPE, NFT_DATA_VERDICT);
            b.put_u32_be(NFTA_SET_ID, set_id);
            set_id += 1;
            b.finish_msg();
        }
        for name in [
            POLICY_SET_ADMIN_EGRESS_R,
            POLICY_SET_ADMIN_INGRESS_R,
            POLICY_SET_NP_EGRESS_R,
            POLICY_SET_NP_INGRESS_R,
            POLICY_SET_BASE_EGRESS_R,
            POLICY_SET_BASE_INGRESS_R,
        ] {
            b.start_nft_msg(NFT_MSG_NEWSET, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV6);
            b.put_str(NFTA_SET_TABLE, POLICY_TABLE_NAME);
            b.put_str(NFTA_SET_NAME, name);
            b.put_u32_be(NFTA_SET_FLAGS, NFT_SET_INTERVAL | NFT_SET_MAP | NFT_SET_CONCAT);
            b.put_u32_be(NFTA_SET_KEY_TYPE, KEY_V6_IP_IP_PROTO_PORT);
            b.put_u32_be(NFTA_SET_KEY_LEN, 40);
            b.put_u32_be(NFTA_SET_DATA_TYPE, NFT_DATA_VERDICT);
            b.put_u32_be(NFTA_SET_ID, set_id);
            let d = b.nest_start(NFTA_SET_DESC);
            let c = b.nest_start(NFTA_SET_DESC_CONCAT);
            for fl in [16u32, 16, 1, 2] {
                let elem = b.nest_start(NFTA_LIST_ELEM);
                b.put_u32_be(NFTA_SET_FIELD_LEN, fl);
                b.nest_end(elem);
            }
            b.nest_end(c);
            b.nest_end(d);
            set_id += 1;
            b.finish_msg();
        }
        for name in [POLICY_SET_ISO_EGRESS, POLICY_SET_ISO_INGRESS] {
            b.start_nft_msg(NFT_MSG_NEWSET, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV6);
            b.put_str(NFTA_SET_TABLE, POLICY_TABLE_NAME);
            b.put_str(NFTA_SET_NAME, name);
            b.put_u32_be(NFTA_SET_FLAGS, 0);
            b.put_u32_be(NFTA_SET_KEY_TYPE, 8); // ipv6_addr
            b.put_u32_be(NFTA_SET_KEY_LEN, 16);
            b.put_u32_be(NFTA_SET_ID, set_id);
            set_id += 1;
            b.finish_msg();
        }
        for ch in ["policy_egress", "policy_ingress"] {
            b.start_nft_msg(NFT_MSG_NEWCHAIN, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV6);
            b.put_str(NFTA_CHAIN_TABLE, POLICY_TABLE_NAME);
            b.put_str(NFTA_CHAIN_NAME, ch);
            b.finish_msg();
        }
        b.start_nft_msg(NFT_MSG_NEWCHAIN, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV6);
        b.put_str(NFTA_CHAIN_TABLE, POLICY_TABLE_NAME);
        b.put_str(NFTA_CHAIN_NAME, "forward");
        b.put_str(NFTA_CHAIN_TYPE, "filter");
        let hk = b.nest_start(NFTA_CHAIN_HOOK);
        b.put_u32_be(NFTA_HOOK_HOOKNUM, NF_INET_FORWARD);
        b.put_u32_be(NFTA_HOOK_PRIORITY, 0);
        b.nest_end(hk);
        b.put_u32_be(NFTA_CHAIN_POLICY, NF_ACCEPT);
        b.finish_msg();
        b.add_rule_fam(sock, NFPROTO_IPV6, POLICY_TABLE_NAME, "forward", |r| {
            r.expr_ct(NFT_REG_1, NFT_CT_STATE, None);
            r.expr_bitwise_mask(NFT_REG_1, 0x02 | 0x04);
            r.expr_cmp_neq_zero(NFT_REG_1);
            r.expr_immediate_verdict(NF_ACCEPT as i32, None);
        });
        b.add_rule_fam(sock, NFPROTO_IPV6, POLICY_TABLE_NAME, "forward", |r| {
            r.expr_ct(NFT_REG_1, NFT_CT_STATE, None);
            r.expr_bitwise_mask(NFT_REG_1, 0x01);
            r.expr_cmp_neq_zero(NFT_REG_1);
            r.expr_immediate_verdict(NF_DROP as i32, None);
        });
        b.add_rule_fam(sock, NFPROTO_IPV6, POLICY_TABLE_NAME, "forward", |r| {
            r.expr_immediate_verdict(NFT_JUMP, Some("policy_egress"));
        });
        b.add_rule_fam(sock, NFPROTO_IPV6, POLICY_TABLE_NAME, "forward", |r| {
            r.expr_immediate_verdict(NFT_JUMP, Some("policy_ingress"));
        });
        for (ch, admin_s, admin_r, np_s, np_r, iso_s, iso_off, base_s, base_r) in [
            (
                "policy_egress",
                POLICY_SET_ADMIN_EGRESS,
                POLICY_SET_ADMIN_EGRESS_R,
                POLICY_SET_NP_EGRESS,
                POLICY_SET_NP_EGRESS_R,
                POLICY_SET_ISO_EGRESS,
                8u32, // ip6 saddr
                POLICY_SET_BASE_EGRESS,
                POLICY_SET_BASE_EGRESS_R,
            ),
            (
                "policy_ingress",
                POLICY_SET_ADMIN_INGRESS,
                POLICY_SET_ADMIN_INGRESS_R,
                POLICY_SET_NP_INGRESS,
                POLICY_SET_NP_INGRESS_R,
                POLICY_SET_ISO_INGRESS,
                24u32, // ip6 daddr
                POLICY_SET_BASE_INGRESS,
                POLICY_SET_BASE_INGRESS_R,
            ),
        ] {
            for map_name in [admin_s, admin_r, np_s, np_r] {
                b.add_rule_fam(sock, NFPROTO_IPV6, POLICY_TABLE_NAME, ch, |r| {
                    r.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
                    r.expr_payload(NFT_REG_2, NFT_PAYLOAD_NETWORK_HEADER, 8, 16);
                    r.expr_meta(NFT_REG_3, NFT_META_L4PROTO);
                    r.expr_payload(NFT_REG32_09, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                    r.expr_lookup(map_name, NFT_REG_1, Some(NFT_REG_VERDICT));
                });
            }
            b.add_rule_fam(sock, NFPROTO_IPV6, POLICY_TABLE_NAME, ch, |r| {
                r.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, iso_off, 16);
                r.expr_lookup(iso_s, NFT_REG_1, None);
                r.expr_immediate_verdict(NF_DROP as i32, None);
            });
            for map_name in [base_s, base_r] {
                b.add_rule_fam(sock, NFPROTO_IPV6, POLICY_TABLE_NAME, ch, |r| {
                    r.expr_payload(NFT_REG_1, NFT_PAYLOAD_NETWORK_HEADER, 24, 16);
                    r.expr_payload(NFT_REG_2, NFT_PAYLOAD_NETWORK_HEADER, 8, 16);
                    r.expr_meta(NFT_REG_3, NFT_META_L4PROTO);
                    r.expr_payload(NFT_REG32_09, NFT_PAYLOAD_TRANSPORT_HEADER, 2, 2);
                    r.expr_lookup(map_name, NFT_REG_1, Some(NFT_REG_VERDICT));
                });
            }
        }
        b.commit(sock)?;

        let mut eb = NlBatch::new();
        eb.begin_batch(sock);
        for (name, entries) in [
            (POLICY_SET_ADMIN_EGRESS, &tbl.admin_egress),
            (POLICY_SET_ADMIN_INGRESS, &tbl.admin_ingress),
            (POLICY_SET_NP_EGRESS, &tbl.np_egress),
            (POLICY_SET_NP_INGRESS, &tbl.np_ingress),
            (POLICY_SET_BASE_EGRESS, &tbl.baseline_egress),
            (POLICY_SET_BASE_INGRESS, &tbl.baseline_ingress),
        ] {
            for chunk in entries.chunks(64) {
                eb.start_nft_msg(NFT_MSG_NEWSETELEM, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV6);
                eb.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                eb.put_str(NFTA_SET_ELEM_LIST_SET, name);
                let list = eb.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                for (k, a) in chunk {
                    let key = enc_v6_ip_ip_key(k.dst_ip.to_be_bytes(), k.src_ip.to_be_bytes(), k.proto, k.dst_port);
                    let el = eb.nest_start(NFTA_LIST_ELEM);
                    let kv = eb.nest_start(NFTA_SET_ELEM_KEY);
                    eb.put_attr(NFTA_DATA_VALUE, &key);
                    eb.nest_end(kv);
                    let dv = eb.nest_start(NFTA_SET_ELEM_DATA);
                    let vd = eb.nest_start(NFTA_DATA_VERDICT);
                    eb.put_i32_be(NFTA_VERDICT_CODE, policy_verdict_code(*a));
                    eb.nest_end(vd);
                    eb.nest_end(dv);
                    eb.nest_end(el);
                }
                eb.nest_end(list);
                eb.finish_msg();
                eb.maybe_flush(sock);
            }
        }
        for (name, entries) in [
            (POLICY_SET_ADMIN_EGRESS_R, &tbl.admin_egress_ranges),
            (POLICY_SET_ADMIN_INGRESS_R, &tbl.admin_ingress_ranges),
            (POLICY_SET_NP_EGRESS_R, &tbl.np_egress_ranges),
            (POLICY_SET_NP_INGRESS_R, &tbl.np_ingress_ranges),
            (POLICY_SET_BASE_EGRESS_R, &tbl.baseline_egress_ranges),
            (POLICY_SET_BASE_INGRESS_R, &tbl.baseline_ingress_ranges),
        ] {
            for chunk in entries.chunks(32) {
                eb.start_nft_msg(NFT_MSG_NEWSETELEM, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV6);
                eb.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                eb.put_str(NFTA_SET_ELEM_LIST_SET, name);
                let list = eb.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                for (r, a) in chunk {
                    put_policy_range_vmap_elem_v6(&mut eb, r, *a);
                }
                eb.nest_end(list);
                eb.finish_msg();
                eb.maybe_flush(sock);
            }
        }
        for (name, ips) in [
            (POLICY_SET_ISO_EGRESS, &tbl.isolated_egress),
            (POLICY_SET_ISO_INGRESS, &tbl.isolated_ingress),
        ] {
            for chunk in ips.chunks(128) {
                eb.start_nft_msg(NFT_MSG_NEWSETELEM, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV6);
                eb.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                eb.put_str(NFTA_SET_ELEM_LIST_SET, name);
                let list = eb.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                for &ip in chunk {
                    let el = eb.nest_start(NFTA_LIST_ELEM);
                    let kv = eb.nest_start(NFTA_SET_ELEM_KEY);
                    eb.put_attr(NFTA_DATA_VALUE, &ip.to_be_bytes());
                    eb.nest_end(kv);
                    eb.nest_end(el);
                }
                eb.nest_end(list);
                eb.finish_msg();
                eb.maybe_flush(sock);
            }
        }
        eb.commit(sock)
    }

    /// Applies incremental `proxy_core::PolicyOp128` changes to `table ip6 x-policy`.
    pub fn apply_policy_ops_v6(
        sock: &mut NftSocket,
        ops: &[proxy_core::PolicyOp128],
    ) -> io::Result<usize> {
        if ops.is_empty() {
            return Ok(0);
        }
        let mut b = NlBatch::new();
        b.begin_batch(sock);
        for &op in ops {
            match op {
                proxy_core::PolicyOp128::AddRule(tier, dir, k, act) => {
                    let key = enc_v6_ip_ip_key(k.dst_ip.to_be_bytes(), k.src_ip.to_be_bytes(), k.proto, k.dst_port);
                    b.start_nft_msg(NFT_MSG_NEWSETELEM, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV6);
                    b.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                    b.put_str(NFTA_SET_ELEM_LIST_SET, policy_set_name(tier, dir));
                    let list = b.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                    let el = b.nest_start(NFTA_LIST_ELEM);
                    let kv = b.nest_start(NFTA_SET_ELEM_KEY);
                    b.put_attr(NFTA_DATA_VALUE, &key);
                    b.nest_end(kv);
                    let dv = b.nest_start(NFTA_SET_ELEM_DATA);
                    let vd = b.nest_start(NFTA_DATA_VERDICT);
                    b.put_i32_be(NFTA_VERDICT_CODE, policy_verdict_code(act));
                    b.nest_end(vd);
                    b.nest_end(dv);
                    b.nest_end(el);
                    b.nest_end(list);
                    b.finish_msg();
                }
                proxy_core::PolicyOp128::DelRule(tier, dir, k) => {
                    let key = enc_v6_ip_ip_key(k.dst_ip.to_be_bytes(), k.src_ip.to_be_bytes(), k.proto, k.dst_port);
                    b.start_nft_msg(NFT_MSG_DELSETELEM, NLM_F_REQUEST, sock, NFPROTO_IPV6);
                    b.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                    b.put_str(NFTA_SET_ELEM_LIST_SET, policy_set_name(tier, dir));
                    let list = b.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                    let el = b.nest_start(NFTA_LIST_ELEM);
                    let kv = b.nest_start(NFTA_SET_ELEM_KEY);
                    b.put_attr(NFTA_DATA_VALUE, &key);
                    b.nest_end(kv);
                    b.nest_end(el);
                    b.nest_end(list);
                    b.finish_msg();
                }
                proxy_core::PolicyOp128::AddRange(tier, dir, r, act) => {
                    b.start_nft_msg(NFT_MSG_NEWSETELEM, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV6);
                    b.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                    b.put_str(NFTA_SET_ELEM_LIST_SET, policy_range_set_name(tier, dir));
                    let list = b.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                    put_policy_range_vmap_elem_v6(&mut b, &r, act);
                    b.nest_end(list);
                    b.finish_msg();
                }
                proxy_core::PolicyOp128::DelRange(tier, dir, r) => {
                    b.start_nft_msg(NFT_MSG_DELSETELEM, NLM_F_REQUEST, sock, NFPROTO_IPV6);
                    b.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                    b.put_str(NFTA_SET_ELEM_LIST_SET, policy_range_set_name(tier, dir));
                    let list = b.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                    put_policy_range_key_elem_v6(&mut b, &r);
                    b.nest_end(list);
                    b.finish_msg();
                }
                proxy_core::PolicyOp128::AddIso(dir, ip) => {
                    let name = match dir {
                        proxy_core::PolicyDirection::Egress => POLICY_SET_ISO_EGRESS,
                        proxy_core::PolicyDirection::Ingress => POLICY_SET_ISO_INGRESS,
                    };
                    b.start_nft_msg(NFT_MSG_NEWSETELEM, NLM_F_REQUEST | NLM_F_CREATE, sock, NFPROTO_IPV6);
                    b.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                    b.put_str(NFTA_SET_ELEM_LIST_SET, name);
                    let list = b.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                    let el = b.nest_start(NFTA_LIST_ELEM);
                    let kv = b.nest_start(NFTA_SET_ELEM_KEY);
                    b.put_attr(NFTA_DATA_VALUE, &ip.to_be_bytes());
                    b.nest_end(kv);
                    b.nest_end(el);
                    b.nest_end(list);
                    b.finish_msg();
                }
                proxy_core::PolicyOp128::DelIso(dir, ip) => {
                    let name = match dir {
                        proxy_core::PolicyDirection::Egress => POLICY_SET_ISO_EGRESS,
                        proxy_core::PolicyDirection::Ingress => POLICY_SET_ISO_INGRESS,
                    };
                    b.start_nft_msg(NFT_MSG_DELSETELEM, NLM_F_REQUEST, sock, NFPROTO_IPV6);
                    b.put_str(NFTA_SET_ELEM_LIST_TABLE, POLICY_TABLE_NAME);
                    b.put_str(NFTA_SET_ELEM_LIST_SET, name);
                    let list = b.nest_start(NFTA_SET_ELEM_LIST_ELEMENTS);
                    let el = b.nest_start(NFTA_LIST_ELEM);
                    let kv = b.nest_start(NFTA_SET_ELEM_KEY);
                    b.put_attr(NFTA_DATA_VALUE, &ip.to_be_bytes());
                    b.nest_end(kv);
                    b.nest_end(el);
                    b.nest_end(list);
                    b.finish_msg();
                }
            }
            b.maybe_flush(sock);
        }
        b.commit(sock)?;
        Ok(ops.len())
    }
}

#[cfg(target_os = "linux")]
pub use linux::{
    apply_full_table, apply_full_table_v6, apply_incremental_ops, apply_incremental_ops_v6,
    apply_policy_ops_v4, apply_policy_ops_v6, apply_policy_table_v4, apply_policy_table_v6,
    cleanup_kube_proxy_tables, delete_policy_table_v4, delete_policy_table_v6, delete_table,
    delete_table_v6, dump_affinity, flush_conntrack_entries, flush_stale_live_conntrack,
    flush_stale_live_conntrack_v6, sync_masq_vips_v4, sync_nodeports_v4, sync_nodeports_v6,
    NftSocket,
};

#[cfg(not(target_os = "linux"))]
pub struct NftSocket;

#[cfg(not(target_os = "linux"))]
pub struct KernelMirror;

#[cfg(not(target_os = "linux"))]
impl NftSocket {
    pub fn open() -> io::Result<Self> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "NETLINK_NETFILTER requires Linux",
        ))
    }
    pub fn query_gen_id(&mut self) -> io::Result<u32> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "NETLINK_NETFILTER requires Linux",
        ))
    }
    pub fn set_affinity_max_size(&mut self, _max_size: u32) {}
    pub fn affinity_max_size(&self) -> u32 {
        262_144
    }
    pub fn set_detect_local(&mut self, _mode: DetectLocalMode) {}
    pub fn set_pod_cidrs_v6(&mut self, _cidrs: Vec<([u8; 16], [u8; 16])>) {}
    pub fn set_nodeport_addrs(&mut self, _v4: Vec<Cidr>, _v6: Vec<([u8; 16], [u8; 16])>) {}
    pub fn query_table_handles(&mut self) -> io::Result<(Option<u64>, Option<u64>)> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "NETLINK_NETFILTER requires Linux",
        ))
    }
}

#[cfg(not(target_os = "linux"))]
pub fn cleanup_kube_proxy_tables(_sock: &mut NftSocket) -> io::Result<()> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "NETLINK_NETFILTER requires Linux",
    ))
}

#[cfg(not(target_os = "linux"))]
pub fn apply_full_table(
    _sock: &mut NftSocket,
    _tbl: &NftTable,
    _attach_hooks: bool,
) -> io::Result<KernelMirror> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "NETLINK_NETFILTER requires Linux",
    ))
}

#[cfg(not(target_os = "linux"))]
pub fn apply_incremental_ops(
    _sock: &mut NftSocket,
    _mirror: &mut KernelMirror,
    _ops: &[NetlinkOp],
) -> io::Result<()> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "NETLINK_NETFILTER requires Linux",
    ))
}

#[cfg(not(target_os = "linux"))]
pub fn delete_table(_sock: &mut NftSocket) -> io::Result<()> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "NETLINK_NETFILTER requires Linux",
    ))
}

#[cfg(not(target_os = "linux"))]
pub fn dump_affinity(_sock: &mut NftSocket) -> io::Result<Vec<(AffinityKey, u32, u16)>> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "NETLINK_NETFILTER requires Linux",
    ))
}
#[cfg(not(target_os = "linux"))]
pub fn flush_conntrack_entries(
    _sock: &mut NftSocket,
    _flushes: &[ConntrackFlush],
) -> io::Result<usize> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "NETLINK_NETFILTER requires Linux",
    ))
}

#[cfg(not(target_os = "linux"))]
pub fn flush_stale_live_conntrack(
    _sock: &mut NftSocket,
    _desired: &NftTable,
) -> io::Result<usize> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "NETLINK_NETFILTER requires Linux",
    ))
}

#[cfg(not(target_os = "linux"))]
pub struct V6Mirror;

#[cfg(not(target_os = "linux"))]
pub fn apply_full_table_v6(
    _sock: &mut NftSocket,
    _tbl: &NftTable128,
    _attach_hooks: bool,
) -> io::Result<V6Mirror> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "NETLINK_NETFILTER requires Linux",
    ))
}

#[cfg(not(target_os = "linux"))]
impl KernelMirror {
    pub fn has_affinity(&self) -> bool {
        false
    }
}

#[cfg(not(target_os = "linux"))]
pub fn apply_incremental_ops_v6(
    _sock: &mut NftSocket,
    _mirror: &mut V6Mirror,
    _ops: &[NetlinkOp128],
    _flushes: &[ConntrackFlush128],
) -> io::Result<(usize, usize, usize)> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "NETLINK_NETFILTER requires Linux",
    ))
}

#[cfg(not(target_os = "linux"))]
pub fn flush_stale_live_conntrack_v6(
    _sock: &mut NftSocket,
    _mirror: &V6Mirror,
) -> io::Result<usize> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "NETLINK_NETFILTER requires Linux",
    ))
}

#[cfg(not(target_os = "linux"))]
pub fn delete_table_v6(_sock: &mut NftSocket) -> io::Result<()> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "NETLINK_NETFILTER requires Linux",
    ))
}

#[cfg(not(target_os = "linux"))]
pub fn sync_nodeports_v4(
    _sock: &mut NftSocket,
    _mirror: &mut KernelMirror,
    _old_nps: &[NodePortEntry],
    _new_nps: &[NodePortEntry],
) -> io::Result<usize> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "NETLINK_NETFILTER requires Linux",
    ))
}

#[cfg(not(target_os = "linux"))]
pub fn sync_masq_vips_v4(
    _sock: &mut NftSocket,
    _old_vips: &[(u32, proxy_core::Proto, u16)],
    _new_vips: &[(u32, proxy_core::Proto, u16)],
) -> io::Result<usize> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "NETLINK_NETFILTER requires Linux",
    ))
}

#[cfg(not(target_os = "linux"))]
pub fn sync_nodeports_v6(
    _sock: &mut NftSocket,
    _mirror: &mut V6Mirror,
    _old_nps: &[crate::k8s::NodePortEntryV6],
    _new_nps: &[crate::k8s::NodePortEntryV6],
) -> io::Result<usize> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "NETLINK_NETFILTER requires Linux",
    ))
}

#[cfg(not(target_os = "linux"))]
pub fn delete_policy_table_v4(_sock: &mut NftSocket) -> io::Result<()> {
    Err(io::Error::new(io::ErrorKind::Unsupported, "netlink requires Linux"))
}
#[cfg(not(target_os = "linux"))]
pub fn apply_policy_table_v4(_sock: &mut NftSocket, _tbl: &proxy_core::PolicyTable) -> io::Result<()> {
    Err(io::Error::new(io::ErrorKind::Unsupported, "netlink requires Linux"))
}
#[cfg(not(target_os = "linux"))]
pub fn apply_policy_ops_v4(_sock: &mut NftSocket, _ops: &[proxy_core::PolicyOp]) -> io::Result<usize> {
    Err(io::Error::new(io::ErrorKind::Unsupported, "netlink requires Linux"))
}
#[cfg(not(target_os = "linux"))]
pub fn delete_policy_table_v6(_sock: &mut NftSocket) -> io::Result<()> {
    Err(io::Error::new(io::ErrorKind::Unsupported, "netlink requires Linux"))
}
#[cfg(not(target_os = "linux"))]
pub fn apply_policy_table_v6(_sock: &mut NftSocket, _tbl: &proxy_core::PolicyTable128) -> io::Result<()> {
    Err(io::Error::new(io::ErrorKind::Unsupported, "netlink requires Linux"))
}
#[cfg(not(target_os = "linux"))]
pub fn apply_policy_ops_v6(_sock: &mut NftSocket, _ops: &[proxy_core::PolicyOp128]) -> io::Result<usize> {
    Err(io::Error::new(io::ErrorKind::Unsupported, "netlink requires Linux"))
}

#[cfg(all(test, target_os = "linux"))]
mod linux_tests {
    use super::*;
    use std::sync::Mutex;

    static KERNEL_NETNS_LOCK: Mutex<()> = Mutex::new(());

    #[test]
    fn per_table_handle_drift_check_ignores_external_tables() {
        let _guard = KERNEL_NETNS_LOCK.lock().unwrap();
        let mut sock = match NftSocket::open() {
            Ok(s) => s,
            Err(_) => return,
        };
        if delete_table(&mut sock).is_err() {
            return;
        }
        let _ = delete_table_v6(&mut sock);
        assert_eq!(sock.query_table_handles().unwrap(), (None, None));

        let tbl = proxy_core::NftTable::default();
        let _m4 = apply_full_table(&mut sock, &tbl, false).unwrap();
        let _m6 = apply_full_table_v6(&mut sock, &NftTable128::default(), false).unwrap();
        let (h4, h6) = sock.query_table_handles().unwrap();
        assert!(h4.is_some() && h6.is_some());
        let g1 = sock.query_gen_id().unwrap();

        // Simulate another CNI (e.g. kindnet) creating/deleting its own table: global gen_id bumps,
        // while x-proxy's own IPv4/IPv6 table handles remain unchanged.
        let mut b = linux::NlBatch::new();
        b.begin_batch(&mut sock);
        b.add_table(&mut sock, "kindnet-unrelated");
        b.del_table(&mut sock, "kindnet-unrelated");
        b.end_batch(&mut sock);
        sock.commit_batch(&b).unwrap();
        let g2 = sock.query_gen_id().unwrap();
        assert_ne!(g1, g2);
        assert_eq!(sock.query_table_handles().unwrap(), (h4, h6));

        // Real external drift: deleting x-proxy IPv4 table must report None handle.
        delete_table(&mut sock).unwrap();
        let (h4_after, h6_after) = sock.query_table_handles().unwrap();
        assert_eq!(h4_after, None);
        assert_eq!(h6_after, h6);
        let _ = delete_table_v6(&mut sock);
    }

    #[test]
    fn p1_detect_local_ipv6_split_nodeport_addrs_cleanup_and_rollback() {
        let _guard = KERNEL_NETNS_LOCK.lock().unwrap();
        let mut sock = match NftSocket::open() {
            Ok(s) => s,
            Err(_) => return,
        };
        if delete_table(&mut sock).is_err() {
            return;
        }
        let _ = delete_table_v6(&mut sock);

        // 1. Stale kube-proxy cleanup succeeds both when tables exist and when absent.
        cleanup_kube_proxy_tables(&mut sock).unwrap();

        // 2. Dual-stack IPv6 @pod_cidrs + @nodeport_addrs + services_int/services_ext + fw bypass
        let pod_v6 = crate::k8s::parse_ipv6_cidr_range("fd00:10:244::/56").unwrap();
        let np_v6 = crate::k8s::parse_ipv6_cidr_range("fd00:10:1::/64").unwrap();
        let np_v4 = crate::k8s::parse_ipv4_cidr_opt("10.0.0.0/8").unwrap();
        sock.set_pod_cidrs_v6(vec![pod_v6]);
        sock.set_nodeport_addrs(vec![np_v4], vec![np_v6]);

        let v6_vip = u128::from("fd00:10:96::10".parse::<std::net::Ipv6Addr>().unwrap());
        let v6_ep_int = u128::from("fd00:10:244::2".parse::<std::net::Ipv6Addr>().unwrap());
        let v6_ep_ext = u128::from("fd00:10:244::3".parse::<std::net::Ipv6Addr>().unwrap());
        let (fw_lo, fw_hi) = crate::k8s::parse_ipv6_cidr_range("2001:db8::/32").unwrap();
        let snap6 = proxy_core::ClusterSnapshot128 {
            services: vec![proxy_core::ServiceSpec128 {
                key: proxy_core::ServiceKey128 {
                    vip: v6_vip,
                    proto: Proto::Tcp,
                    port: 80,
                },
                cluster_ip: 0,
                external_policy: proxy_core::TrafficPolicy::Local,
                internal_policy: proxy_core::TrafficPolicy::Cluster,
                session_affinity: proxy_core::SessionAffinity::ClientIp(60),
                source_ranges: vec![proxy_core::Cidr128::from_v6_inclusive(fw_lo, fw_hi)],
                endpoints: vec![
                    proxy_core::Endpoint128 {
                        ip: v6_ep_int,
                        port: 8080,
                        ready: true,
                        terminating: false,
                        is_local: false,
                    },
                    proxy_core::Endpoint128 {
                        ip: v6_ep_ext,
                        port: 8080,
                        ready: true,
                        terminating: false,
                        is_local: true,
                    },
                ],
            }],
            service_cidrs: Vec::new(),
            pod_cidrs: Vec::new(),
        };
        let tbl6 = proxy_core::compile_v6(&snap6);
        let mut snap6_next = snap6.clone();
        snap6_next.services[0].endpoints.pop();
        let tbl6_next = proxy_core::compile_v6(&snap6_next);
        let ops6_plan = proxy_core::plan_diff_v6(&tbl6, &tbl6_next);
        let flushes6 = proxy_core::plan_conntrack_flushes_v6(&tbl6, &tbl6_next);

        for mode in [
            DetectLocalMode::ClusterCidr,
            DetectLocalMode::InterfaceNamePrefix("veth".into()),
            DetectLocalMode::BridgeInterface("cbr0".into()),
        ] {
            sock.set_detect_local(mode);
            let tbl = proxy_core::NftTable {
                pod_cidrs_set: vec![crate::k8s::parse_ipv4_cidr_opt("10.244.0.0/16").unwrap()],
                ..proxy_core::NftTable::default()
            };
            let mut m4 = apply_full_table(&mut sock, &tbl, true).unwrap();
            let mut m6 = apply_full_table_v6(&mut sock, &tbl6, true).unwrap();

            // Verify incremental IPv6 internal/external path update via proxy_core::plan_diff_v6
            let (ops6, _, _) =
                apply_incremental_ops_v6(&mut sock, &mut m6, &ops6_plan, &flushes6).unwrap();
            assert!(ops6 > 0);

            // 3. Transactional rollback on netlink commit error: deleting a nonexistent element fails
            //    in kernel AND rolls back earlier mirror mutation in the same batch.
            let pk = proxy_core::PathKey {
                key: ServiceKey {
                    vip: 0x0a60_0099,
                    proto: Proto::Tcp,
                    port: 80,
                },
                is_external: false,
            };
            let bad_ops = vec![
                NetlinkOp::AddAffinityTimeout(pk, 120),
                NetlinkOp::DelSingleEp(pk), // ENOENT in kernel -> aborts whole batch!
            ];
            assert!(!m4.has_affinity());
            assert!(apply_incremental_ops(&mut sock, &mut m4, &bad_ops).is_err());
            assert!(!m4.has_affinity(), "KernelMirror must roll back on netlink commit error");
        }

        let _ = delete_table(&mut sock);
        let _ = delete_table_v6(&mut sock);
    }

    #[test]
    fn policy_table_v4_full_and_incremental_netlink_commit() {
        let _guard = KERNEL_NETNS_LOCK.lock().unwrap();
        let mut sock = match NftSocket::open() {
            Ok(s) => s,
            Err(_) => return,
        };
        if delete_policy_table_v4(&mut sock).is_err() {
            return;
        }
        let k = proxy_core::PolicyKey {
            dst_ip: 0x0a_f4_00_01,
            src_ip: 0x0a_f4_00_02,
            proto: Proto::Tcp,
            dst_port: 80,
        };
        let s1 = proxy_core::PolicySnapshot {
            rules: vec![proxy_core::PolicyRule {
                tier: proxy_core::PolicyTier::NetworkPolicy,
                direction: proxy_core::PolicyDirection::Ingress,
                priority: 10,
                key: k,
                action: proxy_core::PolicyAction::Accept,
            }],
            range_rules: vec![],
            isolated_egress: vec![],
            isolated_ingress: vec![0x0a_f4_00_01],
        };
        let t1 = proxy_core::compile_policy(&s1);
        match apply_policy_table_v4(&mut sock, &t1) {
            Ok(()) => {}
            Err(e) if e.kind() == io::ErrorKind::PermissionDenied => return,
            Err(e) => panic!("full policy commit: {e:?}"),
        }
        let s2 = proxy_core::PolicySnapshot {
            rules: vec![proxy_core::PolicyRule {
                tier: proxy_core::PolicyTier::Admin,
                direction: proxy_core::PolicyDirection::Ingress,
                priority: 1,
                key: k,
                action: proxy_core::PolicyAction::Deny,
            }],
            range_rules: vec![],
            isolated_egress: vec![0x0a_f4_00_02],
            isolated_ingress: vec![0x0a_f4_00_01],
        };
        let t2 = proxy_core::compile_policy(&s2);
        let ops = proxy_core::plan_policy_diff(&t1, &t2);
        assert!(apply_policy_ops_v4(&mut sock, &ops).expect("inc policy commit") >= 2);
        let _ = delete_policy_table_v4(&mut sock);
    }

    #[test]
    fn policy_table_v6_full_netlink_commit() {
        let _guard = KERNEL_NETNS_LOCK.lock().unwrap();
        let mut sock = match NftSocket::open() {
            Ok(s) => s,
            Err(_) => return,
        };
        if delete_policy_table_v6(&mut sock).is_err() {
            return;
        }
        let pod_v6: u128 = 0xfd00_0010_0000_0000_0000_0000_0000_0001;
        let peer_v6: u128 = 0xfd00_0010_0000_0000_0000_0000_0000_0002;
        let k = proxy_core::PolicyKey128 { dst_ip: pod_v6, src_ip: peer_v6, proto: Proto::Tcp, dst_port: 443 };
        let s1 = proxy_core::PolicySnapshot128 {
            rules: vec![proxy_core::PolicyRule128 {
                tier: proxy_core::PolicyTier::NetworkPolicy,
                direction: proxy_core::PolicyDirection::Ingress,
                priority: 0,
                key: k,
                action: proxy_core::PolicyAction::Accept,
            }],
            range_rules: vec![],
            isolated_egress: vec![],
            isolated_ingress: vec![pod_v6],
        };
        let t1 = proxy_core::compile_policy_v6(&s1);
        match apply_policy_table_v6(&mut sock, &t1) {
            Ok(()) => {}
            Err(e) if e.kind() == io::ErrorKind::PermissionDenied => return,
            Err(e) => panic!("apply_policy_table_v6: {e:?}"),
        }
        let s2 = proxy_core::PolicySnapshot128 {
            rules: vec![proxy_core::PolicyRule128 {
                tier: proxy_core::PolicyTier::NetworkPolicy,
                direction: proxy_core::PolicyDirection::Ingress,
                priority: 0,
                key: k,
                action: proxy_core::PolicyAction::Deny,
            }],
            range_rules: vec![],
            isolated_egress: vec![peer_v6],
            isolated_ingress: vec![pod_v6],
        };
        let t2 = proxy_core::compile_policy_v6(&s2);
        let ops = proxy_core::plan_policy_diff_v6(&t1, &t2);
        assert!(apply_policy_ops_v6(&mut sock, &ops).expect("apply_policy_ops_v6") >= 3);
        delete_policy_table_v6(&mut sock).expect("delete_policy_table_v6");
    }

    #[test]
    fn policy_v4_and_v6_live_packet_drop_isolated() {
        use std::process::Command;
        let _guard = KERNEL_NETNS_LOCK.lock().unwrap();
        if Command::new("ip").arg("-V").output().is_err()
            || Command::new("python3").arg("--version").output().is_err()
        {
            return;
        }
        let run = |cmd: &str| {
            let st = Command::new("sh").args(["-c", cmd]).status().expect(cmd);
            assert!(st.success(), "cmd failed: {cmd}");
        };
        let mut sock = match NftSocket::open() {
            Ok(s) => s,
            Err(_) => return,
        };
        if delete_policy_table_v4(&mut sock).is_err() || delete_policy_table_v6(&mut sock).is_err() {
            return;
        }
        let _ = Command::new("sh")
            .args(["-c", "ip netns del xp-src 2>/dev/null; ip netns del xp-dst 2>/dev/null; ip link del vxp-s0 2>/dev/null; ip link del vxp-d0 2>/dev/null"])
            .status();
        if std::fs::write("/proc/sys/net/ipv4/ip_forward", "1").is_err()
            || std::fs::write("/proc/sys/net/ipv6/conf/all/forwarding", "1").is_err()
            || !Command::new("sh")
                .args(["-c", "ip netns add xp-src && ip netns add xp-dst"])
                .status()
                .map(|s| s.success())
                .unwrap_or(false)
        {
            let _ = Command::new("sh")
                .args(["-c", "ip netns del xp-src 2>/dev/null; ip netns del xp-dst 2>/dev/null"])
                .status();
            return;
        }
        let _ = std::fs::write("/proc/sys/net/ipv6/conf/all/disable_ipv6", "0");
        let _ = std::fs::write("/proc/sys/net/ipv6/conf/default/disable_ipv6", "0");
        let _ = std::fs::write("/proc/sys/net/ipv6/conf/all/accept_dad", "0");
        let _ = std::fs::write("/proc/sys/net/ipv6/conf/default/accept_dad", "0");
        run("ip link add vxp-s0 type veth peer name vxp-s1 && ip link set vxp-s1 netns xp-src");
        run("ip link add vxp-d0 type veth peer name vxp-d1 && ip link set vxp-d1 netns xp-dst");
        run("ip addr add 10.200.1.1/24 dev vxp-s0 && ip -6 addr add fd00:200:1::1/64 dev vxp-s0 nodad && ip link set vxp-s0 up");
        run("ip addr add 10.200.2.1/24 dev vxp-d0 && ip -6 addr add fd00:200:2::1/64 dev vxp-d0 nodad && ip link set vxp-d0 up");
        run("ip netns exec xp-src sh -c 'echo 0 >/proc/sys/net/ipv6/conf/all/disable_ipv6; echo 0 >/proc/sys/net/ipv6/conf/all/accept_dad; ip link set lo up && ip addr add 10.200.1.2/24 dev vxp-s1 && ip -6 addr add fd00:200:1::2/64 dev vxp-s1 nodad && ip link set vxp-s1 up && ip route add default via 10.200.1.1 && ip -6 route add default via fd00:200:1::1'");
        run("ip netns exec xp-dst sh -c 'echo 0 >/proc/sys/net/ipv6/conf/all/disable_ipv6; echo 0 >/proc/sys/net/ipv6/conf/all/accept_dad; ip link set lo up && ip addr add 10.200.2.2/24 dev vxp-d1 && ip -6 addr add fd00:200:2::2/64 dev vxp-d1 nodad && ip link set vxp-d1 up && ip route add default via 10.200.2.1 && ip -6 route add default via fd00:200:2::1'");

        let mut srv = Command::new("ip")
            .args([
                "netns", "exec", "xp-dst", "python3", "-c",
                concat!(
                    "import socket, threading, time\n",
                    "def serve(p):\n",
                    "    s=socket.socket(socket.AF_INET6, socket.SOCK_STREAM)\n",
                    "    s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)\n",
                    "    s.setsockopt(socket.IPPROTO_IPV6, socket.IPV6_V6ONLY, 0)\n",
                    "    s.bind(('::', p)); s.listen(16)\n",
                    "    while True:\n",
                    "        c,_=s.accept(); c.sendall(b'ok'); c.close()\n",
                    "for p in (80, 81): threading.Thread(target=serve, args=(p,), daemon=True).start()\n",
                    "time.sleep(30)\n",
                ),
            ])
            .spawn()
            .expect("spawn dual-stack listener");
        std::thread::sleep(std::time::Duration::from_millis(300));

        let probe = |host: &str, port: u16| -> bool {
            let code = format!(
                "import socket; s=socket.create_connection(({host:?}, {port}), timeout=0.6); assert s.recv(2)==b'ok'; s.close()"
            );
            Command::new("ip")
                .args(["netns", "exec", "xp-src", "python3", "-c", &code])
                .status()
                .map(|s| s.success())
                .unwrap_or(false)
        };

        // Pre-policy baseline: both :80 and :81 reachable on IPv4 and IPv6
        assert!(probe("10.200.2.2", 80) && probe("10.200.2.2", 81), "IPv4 baseline should allow :80 and :81");
        assert!(probe("fd00:200:2::2", 80) && probe("fd00:200:2::2", 81), "IPv6 baseline should allow :80 and :81");
        let src_v4 = u32::from_be_bytes([10, 200, 1, 2]);
        let dst_v4 = u32::from_be_bytes([10, 200, 2, 2]);
        let src_v6 = u128::from_be_bytes("fd00:200:1::2".parse::<std::net::Ipv6Addr>().unwrap().octets());
        let dst_v6 = u128::from_be_bytes("fd00:200:2::2".parse::<std::net::Ipv6Addr>().unwrap().octets());

        let t4 = proxy_core::compile_policy(&proxy_core::PolicySnapshot {
            rules: vec![proxy_core::PolicyRule {
                tier: proxy_core::PolicyTier::NetworkPolicy,
                direction: proxy_core::PolicyDirection::Ingress,
                priority: 0,
                key: proxy_core::PolicyKey { dst_ip: dst_v4, src_ip: src_v4, proto: proxy_core::Proto::Tcp, dst_port: 80 },
                action: proxy_core::PolicyAction::Accept,
            }],
            range_rules: vec![],
            isolated_egress: vec![],
            isolated_ingress: vec![dst_v4],
        });
        let t6 = proxy_core::compile_policy_v6(&proxy_core::PolicySnapshot128 {
            rules: vec![proxy_core::PolicyRule128 {
                tier: proxy_core::PolicyTier::NetworkPolicy,
                direction: proxy_core::PolicyDirection::Ingress,
                priority: 0,
                key: proxy_core::PolicyKey128 { dst_ip: dst_v6, src_ip: src_v6, proto: proxy_core::Proto::Tcp, dst_port: 80 },
                action: proxy_core::PolicyAction::Accept,
            }],
            range_rules: vec![],
            isolated_egress: vec![],
            isolated_ingress: vec![dst_v6],
        });
        apply_policy_table_v4(&mut sock, &t4).expect("apply_policy_table_v4");
        apply_policy_table_v6(&mut sock, &t6).expect("apply_policy_table_v6");

        // Exact vmap: port 80 allowed, port 81 dropped
        assert!(probe("10.200.2.2", 80), "IPv4 :80 should be allowed by x-policy");
        assert!(!probe("10.200.2.2", 81), "IPv4 :81 should be dropped by x-policy");
        assert!(probe("fd00:200:2::2", 80), "IPv6 :80 should be allowed by x-policy");
        assert!(!probe("fd00:200:2::2", 81), "IPv6 :81 should be dropped by x-policy");

        // Incremental pipapo CIDR + endPort range (10.200.1.0/24 & fd00:200:1::/64 TCP 80..=81) opens :81
        let cidr_v4 = proxy_core::PolicyRangeKey {
            dst_lo: dst_v4, dst_hi: dst_v4,
            src_lo: u32::from_be_bytes([10, 200, 1, 0]), src_hi: u32::from_be_bytes([10, 200, 1, 255]),
            proto_lo: 6, proto_hi: 6, port_lo: 80, port_hi: 81,
        };
        let cidr_v6 = proxy_core::PolicyRangeKey128 {
            dst_lo: dst_v6, dst_hi: dst_v6,
            src_lo: u128::from_be_bytes("fd00:200:1::".parse::<std::net::Ipv6Addr>().unwrap().octets()),
            src_hi: u128::from_be_bytes("fd00:200:1::ffff:ffff:ffff:ffff".parse::<std::net::Ipv6Addr>().unwrap().octets()),
            proto_lo: 6, proto_hi: 6, port_lo: 80, port_hi: 81,
        };
        apply_policy_ops_v4(&mut sock, &[proxy_core::PolicyOp::AddRange(
            proxy_core::PolicyTier::NetworkPolicy, proxy_core::PolicyDirection::Ingress,
            cidr_v4, proxy_core::PolicyAction::Accept,
        )]).expect("inc v4 cidr range accept");
        apply_policy_ops_v6(&mut sock, &[proxy_core::PolicyOp128::AddRange(
            proxy_core::PolicyTier::NetworkPolicy, proxy_core::PolicyDirection::Ingress,
            cidr_v6, proxy_core::PolicyAction::Accept,
        )]).expect("inc v6 cidr range accept");
        assert!(probe("10.200.2.2", 81), "IPv4 :81 should be allowed by pipapo CIDR+endPort");
        assert!(probe("fd00:200:2::2", 81), "IPv6 :81 should be allowed by pipapo CIDR+endPort");

        // Incremental Admin-tier wildcard-port CIDR Deny overrides NetworkPolicy Accept on :80 and :81
        let admin_deny_v4 = proxy_core::PolicyRangeKey {
            dst_lo: dst_v4, dst_hi: dst_v4, src_lo: 0, src_hi: u32::MAX,
            proto_lo: 0, proto_hi: 255, port_lo: 0, port_hi: 65535,
        };
        let admin_deny_v6 = proxy_core::PolicyRangeKey128 {
            dst_lo: dst_v6, dst_hi: dst_v6, src_lo: 0, src_hi: u128::MAX,
            proto_lo: 0, proto_hi: 255, port_lo: 0, port_hi: 65535,
        };
        apply_policy_ops_v4(&mut sock, &[proxy_core::PolicyOp::AddRange(
            proxy_core::PolicyTier::Admin, proxy_core::PolicyDirection::Ingress,
            admin_deny_v4, proxy_core::PolicyAction::Deny,
        )]).expect("inc v4 admin wildcard deny");
        apply_policy_ops_v6(&mut sock, &[proxy_core::PolicyOp128::AddRange(
            proxy_core::PolicyTier::Admin, proxy_core::PolicyDirection::Ingress,
            admin_deny_v6, proxy_core::PolicyAction::Deny,
        )]).expect("inc v6 admin wildcard deny");
        assert!(!probe("10.200.2.2", 80) && !probe("10.200.2.2", 81), "IPv4 :80/:81 dropped by Admin wildcard Deny");
        assert!(!probe("fd00:200:2::2", 80) && !probe("fd00:200:2::2", 81), "IPv6 :80/:81 dropped by Admin wildcard Deny");
        let t4_before = proxy_core::compile_policy(&proxy_core::PolicySnapshot {
            rules: vec![proxy_core::PolicyRule {
                tier: proxy_core::PolicyTier::NetworkPolicy, direction: proxy_core::PolicyDirection::Ingress, priority: 0,
                key: proxy_core::PolicyKey { dst_ip: dst_v4, src_ip: src_v4, proto: proxy_core::Proto::Tcp, dst_port: 80 },
                action: proxy_core::PolicyAction::Accept,
            }],
            range_rules: vec![
                proxy_core::PolicyRangeRule { tier: proxy_core::PolicyTier::NetworkPolicy, direction: proxy_core::PolicyDirection::Ingress, priority: 0, range: cidr_v4, action: proxy_core::PolicyAction::Accept },
                proxy_core::PolicyRangeRule { tier: proxy_core::PolicyTier::Admin, direction: proxy_core::PolicyDirection::Ingress, priority: 0, range: admin_deny_v4, action: proxy_core::PolicyAction::Deny },
            ],
            isolated_egress: vec![], isolated_ingress: vec![dst_v4],
        });
        let t4_after = proxy_core::compile_policy(&proxy_core::PolicySnapshot {
            rules: vec![],
            range_rules: vec![proxy_core::PolicyRangeRule {
                tier: proxy_core::PolicyTier::NetworkPolicy, direction: proxy_core::PolicyDirection::Ingress, priority: 0,
                range: proxy_core::PolicyRangeKey { port_hi: 80, ..cidr_v4 },
                action: proxy_core::PolicyAction::Accept,
            }],
            isolated_egress: vec![], isolated_ingress: vec![dst_v4],
        });
        let ops4 = proxy_core::plan_policy_diff(&t4_before, &t4_after);
        assert!(ops4.iter().any(|op| matches!(op, proxy_core::PolicyOp::DelRange(..))));
        apply_policy_ops_v4(&mut sock, &ops4).expect("inc v4 DelRange + shrink");

        let t6_before = proxy_core::compile_policy_v6(&proxy_core::PolicySnapshot128 {
            rules: vec![proxy_core::PolicyRule128 {
                tier: proxy_core::PolicyTier::NetworkPolicy, direction: proxy_core::PolicyDirection::Ingress, priority: 0,
                key: proxy_core::PolicyKey128 { dst_ip: dst_v6, src_ip: src_v6, proto: proxy_core::Proto::Tcp, dst_port: 80 },
                action: proxy_core::PolicyAction::Accept,
            }],
            range_rules: vec![
                proxy_core::PolicyRangeRule128 { tier: proxy_core::PolicyTier::NetworkPolicy, direction: proxy_core::PolicyDirection::Ingress, priority: 0, range: cidr_v6, action: proxy_core::PolicyAction::Accept },
                proxy_core::PolicyRangeRule128 { tier: proxy_core::PolicyTier::Admin, direction: proxy_core::PolicyDirection::Ingress, priority: 0, range: admin_deny_v6, action: proxy_core::PolicyAction::Deny },
            ],
            isolated_egress: vec![], isolated_ingress: vec![dst_v6],
        });
        let t6_after = proxy_core::compile_policy_v6(&proxy_core::PolicySnapshot128 {
            rules: vec![],
            range_rules: vec![proxy_core::PolicyRangeRule128 {
                tier: proxy_core::PolicyTier::NetworkPolicy, direction: proxy_core::PolicyDirection::Ingress, priority: 0,
                range: proxy_core::PolicyRangeKey128 { port_hi: 80, ..cidr_v6 },
                action: proxy_core::PolicyAction::Accept,
            }],
            isolated_egress: vec![], isolated_ingress: vec![dst_v6],
        });
        let ops6 = proxy_core::plan_policy_diff_v6(&t6_before, &t6_after);
        assert!(ops6.iter().any(|op| matches!(op, proxy_core::PolicyOp128::DelRange(..))));
        apply_policy_ops_v6(&mut sock, &ops6).expect("inc v6 DelRange + shrink");

        assert!(probe("10.200.2.2", 80), "IPv4 :80 restored after DelRange");
        assert!(!probe("10.200.2.2", 81), "IPv4 :81 dropped after range shrink");
        assert!(probe("fd00:200:2::2", 80), "IPv6 :80 restored after DelRange");
        assert!(!probe("fd00:200:2::2", 81), "IPv6 :81 dropped after range shrink");
        let _ = delete_policy_table_v4(&mut sock);
        let _ = delete_policy_table_v6(&mut sock);
        let _ = srv.kill();
        let _ = srv.wait();
        let _ = Command::new("sh")
            .args(["-c", "ip netns del xp-src 2>/dev/null; ip netns del xp-dst 2>/dev/null; ip link del vxp-s0 2>/dev/null; ip link del vxp-d0 2>/dev/null"])
            .status();
    }
}
