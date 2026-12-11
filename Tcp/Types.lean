import Tcp.SeqNum

/-!
# Core TCP Types

Connection identifiers, segments (RFC 9293 §3.1), states (§3.3.2), and
user-interface / network primitives. The Transmission Control Block is
merged into `Endpoint` in `Tcp/State.lean` since there is no TCB separate
from per-connection queues in this model; wire encoding is in `Tcp/Codec.lean`.
-/

set_option autoImplicit false

namespace Tcp

/-- IPv4 address in host byte order. IPv4 pseudo-header checksum and default
    MSS conventions are used throughout. -/
abbrev Ipv4Addr := UInt32

/-- TCP port number. -/
abbrev Port := UInt16

/-- A socket address (address + port). RFC 9293 §3.1. -/
structure SocketAddr where
  addr : Ipv4Addr
  port : Port
deriving DecidableEq, Repr, Inhabited

/-- RFC 9293 §3.1 control bits. CWR/ECE are modeled for wire compatibility
    but ECN negotiation is out of scope and ignored by the endpoint. -/
structure ControlBits where
  cwr : Bool := false
  ece : Bool := false
  urg : Bool := false
  ack : Bool := false
  psh : Bool := false
  rst : Bool := false
  syn : Bool := false
  fin : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- Maximum data payload of a TCP-over-IPv4 segment (65535 - 20 - 20). -/
def maxPayload : Nat := 65495

/-- An abstract TCP datagram handed between TCP and IP: pseudo-header IP
    endpoints plus decoded header fields. Only the MSS option (MUST-14) affects
    base semantics and is surfaced here; unimplemented options are ignored on
    receive (MUST-6) by the codec. -/
structure Segment where
  srcAddr : Ipv4Addr := 0
  dstAddr : Ipv4Addr := 0
  srcPort : Port := 0
  dstPort : Port := 0
  seq     : SeqNum := ⟨0⟩
  ackNum  : SeqNum := ⟨0⟩
  ctl     : ControlBits := {}
  window  : UInt16 := 0
  urgPtr  : UInt16 := 0
  mss     : Option UInt16 := none
  data    : List UInt8 := []
deriving DecidableEq, Repr, Inhabited

namespace Segment

/-- SEG.LEN: data octets plus implicit SYN and FIN space (RFC 9293 §3.4).
    Returned as `Nat` to avoid silent truncation; use `len` for `UInt32`. -/
def lenNat (seg : Segment) : Nat :=
  seg.data.length + (if seg.ctl.syn then 1 else 0) + (if seg.ctl.fin then 1 else 0)

def len (seg : Segment) : UInt32 := UInt32.ofNat seg.lenNat

/-- A segment whose length fits in standard IPv4 and in the $2^{31}$ half-space. -/
def WellSized (seg : Segment) : Prop := seg.data.length ≤ maxPayload

theorem lenNat_le_of_wellSized {seg : Segment} (h : seg.WellSized) :
    seg.lenNat ≤ 65497 := by
  unfold WellSized maxPayload at h
  unfold lenNat
  cases seg.ctl.syn <;> cases seg.ctl.fin <;> simp <;> omega

theorem len_toNat_of_wellSized {seg : Segment} (h : seg.WellSized) :
    seg.len.toNat = seg.lenNat := by
  have hb := lenNat_le_of_wellSized h
  simp [len]
  omega

/-- End sequence number `SEG.SEQ + SEG.LEN`. -/
def endSeq (seg : Segment) : SeqNum := seg.seq.add seg.len

/-- Absolute urgent pointer `SEG.SEQ + urgPtr` (first octet after urgent data,
    MUST-62 / RFC 6093). Meaningful iff `ctl.urg`. -/
def up (seg : Segment) : SeqNum := seg.seq.add seg.urgPtr.toUInt32

def src (seg : Segment) : SocketAddr := ⟨seg.srcAddr, seg.srcPort⟩
def dst (seg : Segment) : SocketAddr := ⟨seg.dstAddr, seg.dstPort⟩

end Segment

/-- Connection states of RFC 9293 §3.3.2 Figure 5, plus CLOSED. -/
inductive TcpState where
  | Closed
  | Listen
  | SynSent
  | SynReceived
  | Established
  | FinWait1
  | FinWait2
  | CloseWait
  | Closing
  | LastAck
  | TimeWait
deriving DecidableEq, Repr, Inhabited

/-- RFC 9293 §3.10.1: active vs passive OPEN. -/
inductive OpenMode where
  | Active (remote : SocketAddr)
  | Passive (remote : Option SocketAddr)
deriving DecidableEq, Repr

/-- Default IPv4 send MSS when peer sends no MSS option (MUST-15). -/
def defaultMss : UInt16 := 536

/-- Timeout/internal timer events. -/
inductive TimeoutKind where
  | UserTimeout
  | Retransmission
  /-- Persist / zero-window-probe / SWS-override timer (§3.8.6.1, §3.8.6.2.1). -/
  | Persist
  | TimeWait
deriving DecidableEq, Repr

/-- Typed error codes for user calls and async signals. -/
inductive TcpError where
  | doesNotExist
  | alreadyExists
  | remoteUnspecified
  | insufficientResources
  | connectionClosing
  | connectionRefused
  | connectionReset
  | timedOut
  | wouldBlock
  | badParameter
deriving DecidableEq, Repr

/-- Asynchronous signals from TCP to the upper layer during segment or
    timeout processing. -/
inductive Signal where
  | established
  | connectionClosing
  | connectionRefused
  | connectionReset
  | timedOut
  | urgentData
deriving DecidableEq, Repr

/-- Result wrapper for user calls that return a value of type `α` or an error. -/
inductive TcpResult (α : Type) where
  | ok (val : α)
  | err (e : TcpError)
deriving DecidableEq, Repr

end Tcp
