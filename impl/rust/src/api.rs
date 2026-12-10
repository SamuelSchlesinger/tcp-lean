//! High-level safe wrappers invoking `tcp_exec` with generated op tables.
//!
//! The `api` wrappers themselves are FFI glue and are not re-verified at binary level;
//! the trust root is `tcp_exec` (decompiled and verified in Lean under arm64 `pureMem`)
//! plus each table pinned as `codeBytes <op>Code` in `tcp_<op>_subroutine_ok`. The register
//! layout here mirrors `epVals`/`segVals`/`openVals`/`outVals` from `TcpImpl.Compile`.

#![allow(clippy::bool_to_int_with_if)]

use crate::{tcp_exec, Workspace, NREGS};

#[path = "codes.rs"]
pub mod codes;

pub const BUF_CAP: usize = 2048;
pub const IN_OFF: usize = 4096;
pub const OUT_OFF: usize = 6144;

/// Low-level `extern "C"` entry points: workspace pointer plus baked table dispatch.
#[no_mangle] pub unsafe extern "C" fn tcp_abort(ws: *mut Workspace) { tcp_exec(ws, codes::ABORT_CODE.as_ptr()); }
#[no_mangle] pub unsafe extern "C" fn tcp_close(ws: *mut Workspace) { tcp_exec(ws, codes::CLOSE_CODE.as_ptr()); }
#[no_mangle] pub unsafe extern "C" fn tcp_open(ws: *mut Workspace) { tcp_exec(ws, codes::OPEN_CODE.as_ptr()); }
#[no_mangle] pub unsafe extern "C" fn tcp_poll(ws: *mut Workspace) { tcp_exec(ws, codes::POLL_CODE.as_ptr()); }
#[no_mangle] pub unsafe extern "C" fn tcp_timeout(ws: *mut Workspace) { tcp_exec(ws, codes::TIMEOUT_CODE.as_ptr()); }
#[no_mangle] pub unsafe extern "C" fn tcp_send(ws: *mut Workspace) { tcp_exec(ws, codes::SEND_CODE.as_ptr()); }
#[no_mangle] pub unsafe extern "C" fn tcp_recv(ws: *mut Workspace) { tcp_exec(ws, codes::RECV_CODE.as_ptr()); }
#[no_mangle] pub unsafe extern "C" fn tcp_handle_segment(ws: *mut Workspace) { tcp_exec(ws, codes::SEG_CODE.as_ptr()); }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum State {
    Closed = 0, Listen = 1, SynSent = 2, SynReceived = 3, Established = 4,
    FinWait1 = 5, FinWait2 = 6, CloseWait = 7, Closing = 8, LastAck = 9, TimeWait = 10,
}

impl State {
    pub fn from_u32(v: u32) -> Option<Self> {
        use State::*;
        Some(match v {
            0 => Closed, 1 => Listen, 2 => SynSent, 3 => SynReceived, 4 => Established,
            5 => FinWait1, 6 => FinWait2, 7 => CloseWait, 8 => Closing, 9 => LastAck, 10 => TimeWait,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum TcpError {
    DoesNotExist = 1, AlreadyExists = 2, RemoteUnspecified = 3, InsufficientResources = 4,
    ConnectionClosing = 5, ConnectionRefused = 6, ConnectionReset = 7, TimedOut = 8,
    WouldBlock = 9, BadParameter = 10,
}

fn decode_err(v: u32) -> Result<(), TcpError> {
    use TcpError::*;
    Err(match v {
        0 => return Ok(()),
        1 => DoesNotExist, 2 => AlreadyExists, 3 => RemoteUnspecified, 4 => InsufficientResources,
        5 => ConnectionClosing, 6 => ConnectionRefused, 7 => ConnectionReset, 8 => TimedOut,
        9 => WouldBlock, _ => BadParameter,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum TimeoutKind { UserTimeout = 0, Retransmission = 1, Persist = 2, TimeWait = 3 }

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Flags {
    pub cwr: bool, pub ece: bool, pub urg: bool, pub ack: bool,
    pub psh: bool, pub rst: bool, pub syn: bool, pub fin: bool,
}

/// Segment metadata (everything except the payload bytes).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SegHdr {
    pub src_addr: u32, pub dst_addr: u32,
    pub src_port: u16, pub dst_port: u16,
    pub seq: u32, pub ack_num: u32,
    pub ctl: Flags,
    pub window: u16, pub urg_ptr: u16,
    pub mss: Option<u16>,
    pub data_len: u16,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Signals {
    pub established: bool, pub refused: bool, pub reset: bool,
    pub timed_out: bool, pub urgent: bool, pub closing: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpenConfig {
    pub local_addr: u32, pub local_port: u16,
    pub rcv_mss: u16,
    pub snd_buf_cap: u16, pub rcv_buf_cap: u16,
    pub nagle: bool,
}

impl Default for OpenConfig {
    fn default() -> Self {
        Self { local_addr: 0, local_port: 0, rcv_mss: 1460,
               snd_buf_cap: BUF_CAP as u16, rcv_buf_cap: BUF_CAP as u16, nagle: true }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenMode {
    Active { addr: u32, port: u16 },
    Passive { remote: Option<(u32, u16)> },
}

/// Result of an op producing at most one outgoing segment. If `seg` is Some, its payload
/// lives at `ws.out_payload(hdr.data_len)`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Out {
    pub seg: Option<SegHdr>,
    pub signals: Signals,
}

fn b(x: bool) -> u32 { if x { 1 } else { 0 } }
fn ub(x: u32) -> bool { x != 0 }

/// Safe wrapper: `ws` is opaque and methods maintain `EncodesEp` for a reachable endpoint.
#[repr(transparent)]
pub struct TcpEndpoint {
    ws: Workspace,
}

impl Default for TcpEndpoint {
    fn default() -> Self { Self::new() }
}

impl TcpEndpoint {
    pub fn new() -> Self {
        let mut s = Self { ws: Workspace { regs: [0u32; NREGS], mem: [0u8; 8192] } };
        s.init_closed();
        s
    }

    /// Initialize in-place into an uninitialized backing slot (avoids stack 72 KiB in embedded contexts).
    pub fn init_uninit(slot: &mut core::mem::MaybeUninit<Self>) -> &mut Self {
        unsafe {
            core::ptr::write_bytes(slot.as_mut_ptr(), 0, 1);
            let r = slot.assume_init_mut();
            r.init_closed();
            r
        }
    }

    /// Reset to `EncodesEp ws closedEndpoint`.
    pub fn reset(&mut self) {
        self.ws.regs.fill(0);
        self.ws.mem.fill(0);
        self.init_closed();
    }

    fn init_closed(&mut self) {
        // closedEndpoint has rcvMss=1460 at 22, sndMss=536 at 23, nagle=true at 24.
        self.ws.regs[22] = 1460;
        self.ws.regs[23] = 536;
        self.ws.regs[24] = 1;
    }

    pub fn as_workspace(&self) -> &Workspace { &self.ws }

    pub fn state(&self) -> State { State::from_u32(self.ws.regs[0]).unwrap_or(State::Closed) }
    pub fn status(&self) -> Result<State, TcpError> {
        match self.state() { State::Closed => Err(TcpError::DoesNotExist), s => Ok(s) }
    }
    pub fn snd_una(&self) -> u32 { self.ws.regs[9] }
    pub fn snd_nxt(&self) -> u32 { self.ws.regs[10] }
    pub fn snd_wnd(&self) -> u16 { self.ws.regs[11] as u16 }
    pub fn rcv_nxt(&self) -> u32 { self.ws.regs[18] }
    pub fn rcv_wnd(&self) -> u16 { self.ws.regs[19] as u16 }
    pub fn send_len(&self) -> usize { self.ws.regs[27] as usize }
    pub fn recv_len(&self) -> usize { self.ws.regs[28] as usize }
    pub fn ack_now(&self) -> bool { ub(self.ws.regs[32]) }

    pub fn out_payload(&self, len: u16) -> &[u8] {
        let end = OUT_OFF + (len as usize).min(BUF_CAP);
        &self.ws.mem[OUT_OFF..end]
    }

    fn read_out(&self) -> Out {
        let seg = if ub(self.ws.regs[34]) {
            let r = &self.ws.regs[35..54];
            Some(SegHdr {
                src_addr: r[0], dst_addr: r[1],
                src_port: r[2] as u16, dst_port: r[3] as u16,
                seq: r[4], ack_num: r[5],
                ctl: Flags {
                    cwr: ub(r[6]), ece: ub(r[7]), urg: ub(r[8]), ack: ub(r[9]),
                    psh: ub(r[10]), rst: ub(r[11]), syn: ub(r[12]), fin: ub(r[13]),
                },
                window: r[14] as u16, urg_ptr: r[15] as u16,
                mss: if ub(r[16]) { Some(r[17] as u16) } else { None },
                data_len: r[18] as u16,
            })
        } else { None };
        let s = &self.ws.regs[54..60];
        Out {
            seg,
            signals: Signals {
                established: ub(s[0]), refused: ub(s[1]), reset: ub(s[2]),
                timed_out: ub(s[3]), urgent: ub(s[4]), closing: ub(s[5]),
            },
        }
    }

    pub fn open(&mut self, cfg: &OpenConfig, mode: OpenMode, iss: u32) -> Result<Out, TcpError> {
        if cfg.snd_buf_cap as usize > BUF_CAP || cfg.rcv_buf_cap as usize > BUF_CAP {
            return Err(TcpError::BadParameter);
        }
        let (act, rem) = match mode {
            OpenMode::Active { addr, port } => (true, Some((addr, port))),
            OpenMode::Passive { remote } => (false, remote),
        };
        let (ra, rp) = rem.unwrap_or((0, 0));
        self.ws.regs[34] = cfg.local_addr;
        self.ws.regs[35] = cfg.local_port as u32;
        self.ws.regs[36] = cfg.rcv_mss as u32;
        self.ws.regs[37] = cfg.snd_buf_cap as u32;
        self.ws.regs[38] = cfg.rcv_buf_cap as u32;
        self.ws.regs[39] = b(cfg.nagle);
        self.ws.regs[40] = b(act);
        self.ws.regs[41] = b(rem.is_some());
        self.ws.regs[42] = ra;
        self.ws.regs[43] = rp as u32;
        self.ws.regs[44] = iss;
        unsafe { tcp_open(&mut self.ws); }
        decode_err(self.ws.regs[60]).map(|_| self.read_out())
    }

    /// `data` in excess of `BUF_CAP` is a wrapper precondition violation (`BadParameter`).
    /// Standard per-segment data is bounded by negotiated MSS (≤ 1460 < BUF_CAP).
    pub fn handle_segment(&mut self, hdr: &SegHdr, data: &[u8], iss: u32) -> Result<Out, TcpError> {
        if data.len() > BUF_CAP || data.len() != hdr.data_len as usize {
            return Err(TcpError::BadParameter);
        }
        self.ws.mem[IN_OFF..IN_OFF + data.len()].copy_from_slice(data);
        let c = &hdr.ctl;
        let vals: [u32; 19] = [
            hdr.src_addr, hdr.dst_addr, hdr.src_port as u32, hdr.dst_port as u32,
            hdr.seq, hdr.ack_num,
            b(c.cwr), b(c.ece), b(c.urg), b(c.ack), b(c.psh), b(c.rst), b(c.syn), b(c.fin),
            hdr.window as u32, hdr.urg_ptr as u32,
            b(hdr.mss.is_some()), hdr.mss.unwrap_or(0) as u32, data.len() as u32,
        ];
        self.ws.regs[34..53].copy_from_slice(&vals);
        self.ws.regs[53] = iss;
        unsafe { tcp_handle_segment(&mut self.ws); }
        Ok(self.read_out())
    }

    pub fn send(&mut self, data: &[u8], urgent: bool, iss: u32) -> Result<Out, TcpError> {
        if data.len() > BUF_CAP { return Err(TcpError::BadParameter); }
        self.ws.mem[IN_OFF..IN_OFF + data.len()].copy_from_slice(data);
        self.ws.regs[34] = data.len() as u32;
        self.ws.regs[35] = b(urgent);
        self.ws.regs[36] = iss;
        unsafe { tcp_send(&mut self.ws); }
        decode_err(self.ws.regs[60]).map(|_| self.read_out())
    }

    /// Returns `(out_len, urgent_present)` on success; bytes at `out_payload(out_len)`.
    pub fn recv(&mut self, max_bytes: u32) -> Result<(u16, bool), TcpError> {
        self.ws.regs[34] = max_bytes;
        unsafe { tcp_recv(&mut self.ws); }
        decode_err(self.ws.regs[60]).map(|_| (self.ws.regs[61] as u16, ub(self.ws.regs[62])))
    }

    pub fn poll(&mut self) -> Out { unsafe { tcp_poll(&mut self.ws); } self.read_out() }
    pub fn close(&mut self) -> Result<(), TcpError> { unsafe { tcp_close(&mut self.ws); } decode_err(self.ws.regs[60]) }
    pub fn abort(&mut self) -> Result<Out, TcpError> { unsafe { tcp_abort(&mut self.ws); } decode_err(self.ws.regs[60]).map(|_| self.read_out()) }
    pub fn timeout(&mut self, tk: TimeoutKind) -> Out { self.ws.regs[34] = tk as u32; unsafe { tcp_timeout(&mut self.ws); } self.read_out() }
}
