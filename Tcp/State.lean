import Tcp.SeqNum
import Tcp.Types
import Tcp.Acceptability

/-!
# TCP State Machine and Event Processing

Functional per-endpoint TCP implementation modeling RFC 9293 §3.10 event
processing with:

* RFC 5961 §3/§4/§5 blind in-window mitigations (exact-match RST with
  challenge ACK, synchronized-state SYN challenge ACK, strict ACK range);
* byte-oriented unacknowledged send/receive buffers with proper sequence
  trimming, partial overlap handling, and `sndNxt`-monotonic output;
* MSS negotiation (MUST-14/15/16), Nagle and sender/receiver SWS avoidance
  (§3.8.6.2), zero-window persist probing (§3.8.6.1), and wrapping-safe
  urgent pointer tracking (§3.8.5, MUST-62/66);
* polling `pollOutput` + `ackNow` piggybacking decoupled from ingress (each
  atomic step emits at most one segment, enabling bounded `no_std` code);
* RFC-9293 corrections of known RFC 793 errata (strict ACK in SYN-RECEIVED,
  duplicate-ACK window update, CLOSE-WAIT → LAST-ACK on close, queued close
  with `synAcked`/`finAcked`/`closeRequested` tracking).

## Explicit non-goals / abstractions

* Congestion control (RFC 5681), RTO RTT estimation (RFC 6298), delayed ACK
  timers and 2MSL wall-clock are left to an external timer/scheduler invoking
  `handleTimeout` — all safety properties are timer-independent.
* Out-of-order reassembly buffering (SHLD-31) is omitted: forward in-window
  segments advance no receive data and elicit a dup ACK (MAY-13), relying on
  peer retransmission. This is a compliant go-back-N receiver simplification.
* Window scaling / timestamps / SACK / TFO / ECN / IP security compartments
  are out of scope for base RFC 9293 TCB processing. Pre-3WHS bare-SYN
  payloads are not consumed by passive/simultaneous 3WHS (avoiding blind
  half-open FIN/data injection); peer retransmission delivers them post-sync.
-/

set_option autoImplicit false

namespace Tcp

open SeqNum

/-- Clamp MSS: non-zero (avoids `pollOutput` spin and DoS tinygrams) and bounded
    by `maxPayload`. Upper cap is standard Ethernet 1460. -/
def clampMss (m : UInt16) : UInt16 :=
  if m < 64 then 64 else if m > 1460 then 1460 else m

/-- Bound send buffer capacity to stay well under half sequence space. -/
def maxSndBuf : Nat := 0x4000000  -- 64 MiB

/-- Open parameters independent of peer / 4-tuple mode. -/
structure OpenConfig where
  localAddr : Ipv4Addr := 0
  localPort : Port := 0
  rcvMss    : UInt16 := 1460
  sndBufCap : Nat := 65535
  rcvBufCap : UInt16 := 65535
  nagle     : Bool := true
deriving DecidableEq, Repr, Inhabited

/-- A single TCP endpoint / TCB instance. `state = Closed` means no TCB. -/
structure Endpoint where
  state              : TcpState := .Closed
  localAddr          : Ipv4Addr := 0
  localPort          : Port := 0
  remoteAddr         : Ipv4Addr := 0
  remotePort         : Port := 0
  remoteSpecified    : Bool := false
  /-- Original specificity of a passive open, for RST-back-to-LISTEN. -/
  remoteWasSpecified : Bool := false
  /-- Entered SYN-RECEIVED from LISTEN (passive) vs SYN-SENT (active/simul). -/
  passive            : Bool := false
  -- Send sequence variables (§3.3.1):
  iss       : SeqNum := ⟨0⟩
  sndUna    : SeqNum := ⟨0⟩
  sndNxt    : SeqNum := ⟨0⟩
  sndWnd    : UInt16 := 0
  sndWl1    : SeqNum := ⟨0⟩
  sndWl2    : SeqNum := ⟨0⟩
  /-- `Max(SND.WND)` for SWS and RFC 5961 §5 `MAX.SND.WND`. -/
  sndMaxWnd : UInt16 := 0
  sndUrg    : Bool := false
  sndUp     : SeqNum := ⟨0⟩
  -- Receive sequence variables:
  irs    : SeqNum := ⟨0⟩
  rcvNxt : SeqNum := ⟨0⟩
  rcvWnd : UInt16 := 0
  rcvUrg : Bool := false
  rcvUp  : SeqNum := ⟨0⟩
  -- MSS and tuning:
  rcvMss : UInt16 := 1460
  sndMss : UInt16 := defaultMss
  nagle  : Bool := true
  -- Buffers. For established-like states, `sendBuf[i]` corresponds to
  -- `sndUna + (if synAcked then 0 else 1) + i`; `recvBuf` ends just before
  -- data-portion `rcvNxt` (or `rcvNxt - 1` if peer FIN consumed).
  sndBufCap : Nat := 0
  rcvBufCap : UInt16 := 0
  sendBuf   : List UInt8 := []
  recvBuf   : List UInt8 := []
  -- Logical flags (unacked SYN / deferred close / deferred ack):
  synAcked       : Bool := false
  closeRequested : Bool := false
  finAcked       : Bool := false
  ackNow         : Bool := false
  swsOverride    : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- Deleted-TCB endpoint. -/
def closedEndpoint : Endpoint := {}

/-- Result of ingress or timeout processing. -/
structure ProcessResult where
  ep      : Endpoint
  segs    : List Segment := []
  signals : List Signal := []
deriving DecidableEq, Repr

-- ============================================================================
-- Segment construction and MSS
-- ============================================================================

/-- Compute `Eff.snd.MSS` from peer's SYN option or default (MUST-15/16),
    assuming 20-byte headers on data and local `rcvMss` as `MMS_S - 20`. -/
def negotiateSndMss (rcvMss : UInt16) (opt : Option UInt16) : UInt16 :=
  let remote := match opt with | some m => m | none => defaultMss
  clampMss (min remote rcvMss)

/-- Build an outgoing segment using current rcv state and 4-tuple of `ep`.
    Per §3.7 all synchronized non-RST segments carry current ACK and window;
    retransmissions via this function therefore never advertise stale ACKs. -/
def mkSeg (ep : Endpoint) (seq : SeqNum) (ctl : ControlBits)
    (data : List UInt8 := []) (mss : Option UInt16 := none) : Segment :=
  let ackN := if ctl.ack then ep.rcvNxt else ⟨0⟩
  let w := if ctl.rst then 0 else ep.rcvWnd
  let urgActive := !ctl.rst && !ctl.syn && !data.isEmpty && ep.sndUrg && lt seq ep.sndUp
  let up : UInt16 :=
    if urgActive then
      let d := diff ep.sndUp seq
      if d > 65535 then 65535 else d.toUInt16
    else 0
  { srcAddr := ep.localAddr, dstAddr := ep.remoteAddr,
    srcPort := ep.localPort, dstPort := ep.remotePort,
    seq := seq, ackNum := ackN,
    ctl := { ctl with urg := urgActive },
    window := w, urgPtr := up, mss := mss, data := data }

/-- RST generation when there is no synchronized TCB for `seg` (§3.5.2 case 1,
    §3.10.7.1, LISTEN second/third): swap segment endpoints. Discards RSTs. -/
def mkClosedRst (seg : Segment) : Option Segment :=
  if seg.ctl.rst then none
  else if seg.ctl.ack then
    some { srcAddr := seg.dstAddr, dstAddr := seg.srcAddr,
           srcPort := seg.dstPort, dstPort := seg.srcPort,
           seq := seg.ackNum, ctl := { rst := true } }
  else
    some { srcAddr := seg.dstAddr, dstAddr := seg.srcAddr,
           srcPort := seg.dstPort, dstPort := seg.srcPort,
           seq := ⟨0⟩, ackNum := seg.endSeq, ctl := { rst := true, ack := true } }

def rstReply (ep : Endpoint) (seg : Segment) : ProcessResult :=
  match mkClosedRst seg with
  | some r => { ep, segs := [r] }
  | none => { ep }

-- ============================================================================
-- Polling output / segmentize
-- ============================================================================

def stateCanOutput : TcpState → Bool
  | .Closed | .Listen | .SynSent => false
  | _ => true

/-- Bytes of new payload to send in the next outgoing data segment per
    §3.8.6.2.1 sender SWS avoidance + Nagle (treating queued bytes up to
    `sendBuf` end as pushed) and zero-window probing on persist override. -/
def pollDataAmt (ep : Endpoint) (inflight synOff : Nat) : Nat :=
  let unsent := ep.sendBuf.length - (inflight - synOff)
  let wnd := ep.sndWnd.toNat
  let usable := wnd - inflight
  let mss := max 1 ep.sndMss.toNat
  let canSend := min unsent usable
  let effNagle := ep.nagle && !ep.closeRequested
  let idle := inflight == 0
  let swsOk := canSend >= mss ||
    (unsent <= usable && (!effNagle || idle)) ||
    (canSend * 2 >= ep.sndMaxWnd.toNat && (!effNagle || idle)) ||
    ep.swsOverride
  if !ep.synAcked then 0
  else if canSend > 0 && swsOk then min canSend mss
  else if ep.swsOverride && unsent > 0 && wnd == 0 && idle then 1
  else 0

/-- Produce at most one outgoing data/FIN/ACK segment if protocol rules allow.
    FIN does not require data send-window credit in this model (peer accepts
    FIN at `RCV.NXT` regardless of `RCV.WND` since FIN consumes no buffer). -/
def pollOutput (ep : Endpoint) : Option (Endpoint × Segment) :=
  if !stateCanOutput ep.state then none
  else
    let inflight : Nat := (diff ep.sndNxt ep.sndUna).toNat
    let synOff : Nat := if ep.synAcked then 0 else 1
    if inflight < synOff then none
    else
      let dataTotal := ep.sendBuf.length
      let dataAmt := pollDataAmt ep inflight synOff
      let finPending := ep.closeRequested && !ep.finAcked &&
        (ep.synAcked || dataTotal == 0) &&
        inflight + dataAmt == synOff + dataTotal
      if dataAmt > 0 || finPending then
        let dataSent := inflight - synOff
        let chunk := (ep.sendBuf.drop dataSent).take dataAmt
        let psh := dataAmt > 0 && dataSent + dataAmt == dataTotal
        let ctl : ControlBits := { ack := true, psh := psh, fin := finPending }
        let seg := mkSeg ep ep.sndNxt ctl chunk
        let adv := dataAmt + (if finPending then 1 else 0)
        let ep' := { ep with
          sndNxt := ep.sndNxt.addNat adv
          ackNow := false
          swsOverride := false }
        some (ep', seg)
      else if ep.ackNow then
        let seg := mkSeg ep ep.sndNxt { ack := true }
        some ({ ep with ackNow := false }, seg)
      else none

/-- Repeatedly poll output up to `fuel` segments (for batch traces / tests). -/
def drainOutput : Nat → Endpoint → Endpoint × List Segment
  | 0, ep => (ep, [])
  | n + 1, ep =>
    match pollOutput ep with
    | none => (ep, [])
    | some (ep', s) =>
      let (ep'', rest) := drainOutput n ep'
      (ep'', s :: rest)

-- ============================================================================
-- User Calls — §3.10.1–3.10.6
-- ============================================================================

/-- OPEN call (§3.10.1). `iss` supplied by the caller/environment clock; only
    used for active opens (passive ISS chosen on SYN arrival). Fails if any
    required config bound is violated. -/
def handleOpen (ep : Endpoint) (cfg : OpenConfig) (mode : OpenMode) (iss : SeqNum) :
    ProcessResult × TcpResult Unit :=
  let rmss := clampMss cfg.rcvMss
  let scap := min cfg.sndBufCap maxSndBuf
  let mkActive (remote : SocketAddr) : ProcessResult × TcpResult Unit :=
    let ep' : Endpoint := {
      state := .SynSent
      localAddr := cfg.localAddr, localPort := cfg.localPort
      remoteAddr := remote.addr, remotePort := remote.port
      remoteSpecified := true, remoteWasSpecified := true, passive := false
      iss := iss, sndUna := iss, sndNxt := iss.add 1
      rcvWnd := cfg.rcvBufCap
      rcvMss := rmss, sndMss := defaultMss, nagle := cfg.nagle
      sndBufCap := scap, rcvBufCap := cfg.rcvBufCap }
    let syn := mkSeg ep' iss { syn := true } [] (some rmss)
    ({ ep := ep', segs := [syn] }, .ok ())
  if cfg.rcvBufCap == 0 || scap == 0 then ({ ep }, .err .badParameter)
  else match ep.state with
  | .Closed =>
    match mode with
    | .Active remote => mkActive remote
    | .Passive orem =>
      let ep' : Endpoint := {
        state := .Listen
        localAddr := cfg.localAddr, localPort := cfg.localPort
        remoteAddr := match orem with | some r => r.addr | none => 0
        remotePort := match orem with | some r => r.port | none => 0
        remoteSpecified := orem.isSome, remoteWasSpecified := orem.isSome
        passive := true
        rcvWnd := cfg.rcvBufCap
        rcvMss := rmss, sndMss := defaultMss, nagle := cfg.nagle
        sndBufCap := scap, rcvBufCap := cfg.rcvBufCap }
      ({ ep := ep' }, .ok ())
  | .Listen =>
    match mode with
    | .Active remote =>
      -- Re-use LISTEN's local binding and caps if desired via cfg.
      if cfg.localAddr == ep.localAddr && cfg.localPort == ep.localPort then
        mkActive remote
      else ({ ep }, .err .alreadyExists)
    | .Passive _ => ({ ep }, .err .alreadyExists)
  | _ => ({ ep }, .err .alreadyExists)

/-- SEND call (§3.10.2). Queues data; actual established-mode transmission is
    via `pollOutput`. `iss` only used for SEND-in-LISTEN implicit active open. -/
def handleSend (ep : Endpoint) (data : List UInt8) (urgent : Bool := false)
    (iss : SeqNum := ⟨0⟩) : ProcessResult × TcpResult Unit :=
  let doQueue (base : Endpoint) (segs : List Segment) : ProcessResult × TcpResult Unit :=
    if base.closeRequested then ({ ep }, .err .connectionClosing)
    else if base.sendBuf.length + data.length > base.sndBufCap then
      ({ ep }, .err .insufficientResources)
    else
      let newBuf := base.sendBuf ++ data
      let synOff : Nat := if base.synAcked then 0 else 1
      let up := base.sndUna.addNat (synOff + newBuf.length)
      let base' := { base with
        sendBuf := newBuf
        sndUrg := base.sndUrg || (urgent && !data.isEmpty)
        sndUp := if urgent && !data.isEmpty then up else base.sndUp }
      ({ ep := base', segs := segs }, .ok ())
  match ep.state with
  | .Closed => ({ ep }, .err .doesNotExist)
  | .Listen =>
    if !ep.remoteSpecified then ({ ep }, .err .remoteUnspecified)
    else if data.length > ep.sndBufCap then ({ ep }, .err .insufficientResources)
    else
      let ep' := { ep with
        state := .SynSent, passive := false
        iss := iss, sndUna := iss, sndNxt := iss.add 1
        sndUrg := false, sndUp := iss, synAcked := false }
      let syn := mkSeg ep' iss { syn := true } [] (some ep'.rcvMss)
      doQueue ep' [syn]
  | .SynSent | .SynReceived | .Established | .CloseWait => doQueue ep []
  | _ => ({ ep }, .err .connectionClosing)

/-- Recompute `rcvWnd` after `recvBuf` shrinks per §3.8.6.2.2 receiver SWS. -/
def maybeOpenRcvWnd (ep : Endpoint) : Endpoint :=
  let cap := ep.rcvBufCap.toNat
  let used := ep.recvBuf.length
  let w := ep.rcvWnd.toNat
  if used + w > cap then ep  -- defensive (ill-formed or FIN right-edge artifact)
  else
    let reduction := cap - used - w
    let thresh := min (max 1 (cap / 2)) (max 1 ep.sndMss.toNat)
    if reduction >= thresh then
      -- Window update ACK: notify peer promptly, especially if previously 0.
      { ep with rcvWnd := UInt16.ofNat (cap - used), ackNow := true }
    else ep

/-- Advance rcvUrg past `consumed` bytes delivered from base.
    If peer FIN was received, rcvNxt is 1 past data. -/
def rcvFinOffset : TcpState → Nat
  | .CloseWait | .Closing | .LastAck | .TimeWait => 1
  | _ => 0

def consumeUrg (ep : Endpoint) (oldLen consumed : Nat) : Endpoint :=
  if !ep.rcvUrg then ep
  else
    let base := ep.rcvNxt.sub (UInt32.ofNat (oldLen + rcvFinOffset ep.state))
    let dist := (diff ep.rcvUp base).toNat
    if consumed >= dist then { ep with rcvUrg := false } else ep

/-- RECEIVE call (§3.10.3), non-blocking variant taking up to `maxBytes`.
    Returns `(bytes, urgentInAdvance)`. Note closing/last-ack/time-wait allow
    draining residual buffered data under simplex/half-close semantics (§3.6). -/
def handleReceive (ep : Endpoint) (maxBytes : Nat) :
    Endpoint × TcpResult (List UInt8 × Bool) :=
  let doDrain (eof : Bool) : Endpoint × TcpResult (List UInt8 × Bool) :=
    if ep.recvBuf.isEmpty then
      (ep, .err (if eof then .connectionClosing else .wouldBlock))
    else
      let oldLen := ep.recvBuf.length
      let n := min maxBytes oldLen
      let chunk := ep.recvBuf.take n
      let ep1 := consumeUrg { ep with recvBuf := ep.recvBuf.drop n } oldLen n
      let ep2 := if eof then ep1 else maybeOpenRcvWnd ep1
      (ep2, .ok (chunk, ep2.rcvUrg))
  match ep.state with
  | .Closed => (ep, .err .doesNotExist)
  | .Listen | .SynSent | .SynReceived => (ep, .err .wouldBlock)
  | .Established | .FinWait1 | .FinWait2 => doDrain false
  | .CloseWait | .Closing | .LastAck | .TimeWait => doDrain true

/-- CLOSE call (§3.10.4). FIN emission deferred to `pollOutput` after queued sends. -/
def handleClose (ep : Endpoint) : Endpoint × TcpResult Unit :=
  match ep.state with
  | .Closed => (ep, .err .doesNotExist)
  | .Listen | .SynSent => (closedEndpoint, .ok ())
  | .SynReceived =>
    if ep.closeRequested then (ep, .err .connectionClosing)
    else if ep.sendBuf.isEmpty then
      ({ ep with state := .FinWait1, closeRequested := true }, .ok ())
    else
      ({ ep with closeRequested := true }, .ok ())
  | .Established =>
    ({ ep with state := .FinWait1, closeRequested := true }, .ok ())
  | .CloseWait =>
    ({ ep with state := .LastAck, closeRequested := true }, .ok ())
  | _ => (ep, .err .connectionClosing)

/-- ABORT call (§3.10.5). -/
def handleAbort (ep : Endpoint) : ProcessResult × TcpResult Unit :=
  match ep.state with
  | .Closed => ({ ep }, .err .doesNotExist)
  | .Listen | .SynSent | .Closing | .LastAck | .TimeWait =>
    ({ ep := closedEndpoint }, .ok ())
  | .SynReceived | .Established | .FinWait1 | .FinWait2 | .CloseWait =>
    let rst := mkSeg ep ep.sndNxt { rst := true }
    ({ ep := closedEndpoint, segs := [rst] }, .ok ())

/-- STATUS call (§3.10.6). -/
def handleStatus (ep : Endpoint) : TcpResult TcpState :=
  match ep.state with
  | .Closed => .err .doesNotExist
  | s => .ok s

-- ============================================================================
-- Segment Arrival — §3.10.7
-- ============================================================================

/-- 4-tuple check for demultiplexing / misrouted-segment filtering. -/
def connMatch (ep : Endpoint) (seg : Segment) : Bool :=
  match ep.state with
  | .Closed => false
  | .Listen =>
    seg.dstAddr == ep.localAddr && seg.dstPort == ep.localPort &&
      (!ep.remoteSpecified ||
        (seg.srcAddr == ep.remoteAddr && seg.srcPort == ep.remotePort))
  | _ =>
    seg.dstAddr == ep.localAddr && seg.dstPort == ep.localPort &&
      seg.srcAddr == ep.remoteAddr && seg.srcPort == ep.remotePort

/-- §3.10.7.2 LISTEN. -/
def handleListen (ep : Endpoint) (seg : Segment) (iss : SeqNum) : ProcessResult :=
  if seg.ctl.rst then { ep }
  else if seg.ctl.ack then rstReply ep seg
  else if seg.ctl.syn then
    let rn := seg.seq.add 1
    let ep' : Endpoint := { ep with
      state := .SynReceived
      remoteAddr := seg.srcAddr, remotePort := seg.srcPort
      remoteSpecified := true, passive := true
      iss := iss, sndUna := iss, sndNxt := iss.add 1
      sndWnd := 0, sndWl1 := seg.seq, sndWl2 := ⟨0⟩, sndMaxWnd := 0
      sndUrg := false, sndUp := iss
      irs := seg.seq, rcvNxt := rn, rcvWnd := ep.rcvBufCap
      rcvUrg := false, rcvUp := rn
      sndMss := negotiateSndMss ep.rcvMss seg.mss
      sendBuf := [], recvBuf := []
      synAcked := false, closeRequested := false, finAcked := false
      ackNow := false, swsOverride := false }
    let sa := mkSeg ep' iss { syn := true, ack := true } [] (some ep'.rcvMss)
    { ep := ep', segs := [sa] }
  else { ep }

/-- Return a passive SYN-RECEIVED TCB to LISTEN on RST or in-window SYN. -/
def backToListen (ep : Endpoint) : ProcessResult :=
  let hadData := !ep.sendBuf.isEmpty
  let sigs : List Signal := if hadData then [.connectionReset] else []
  if ep.closeRequested then
    { ep := closedEndpoint, signals := sigs }
  else
    let ep' : Endpoint := { ep with
      state := .Listen
      remoteAddr := if ep.remoteWasSpecified then ep.remoteAddr else 0
      remotePort := if ep.remoteWasSpecified then ep.remotePort else 0
      remoteSpecified := ep.remoteWasSpecified
      iss := ⟨0⟩, sndUna := ⟨0⟩, sndNxt := ⟨0⟩, sndWnd := 0
      sndWl1 := ⟨0⟩, sndWl2 := ⟨0⟩, sndMaxWnd := 0
      sndUrg := false, sndUp := ⟨0⟩
      irs := ⟨0⟩, rcvNxt := ⟨0⟩, rcvWnd := ep.rcvBufCap
      rcvUrg := false, rcvUp := ⟨0⟩
      sndMss := defaultMss
      sendBuf := [], recvBuf := []
      synAcked := false, finAcked := false, ackNow := false, swsOverride := false }
    { ep := ep', signals := sigs }

def stateRcvOpen : TcpState → Bool
  | .Established | .FinWait1 | .FinWait2 => true
  | _ => false

/-- Sixth step: URG. `rcvUrg` guards against dormant wrapped `rcvUp`. -/
def stepUrg (ep : Endpoint) (seg : Segment) : Endpoint × Bool :=
  if stateRcvOpen ep.state && seg.ctl.urg then
    let sup := seg.up
    let base := ep.rcvNxt.sub (UInt32.ofNat ep.recvBuf.length)
    if lt base sup then
      if !ep.rcvUrg then
        ({ ep with rcvUrg := true, rcvUp := sup }, true)
      else if lt ep.rcvUp sup then
        ({ ep with rcvUp := sup }, true)
      else (ep, false)
    else (ep, false)
  else (ep, false)

/-- Seventh step: text. Trims data before `RCV.NXT` and past window; forward
    gaps are ignored (no OOO reassembly) but force an ACK. -/
def stepText (ep : Endpoint) (seg : Segment) (forceAck : Bool) : Endpoint × Bool :=
  if !stateRcvOpen ep.state then (ep, forceAck)
  else if seg.data.isEmpty then (ep, forceAck)
  else
    let synOff : UInt32 := if seg.ctl.syn then 1 else 0
    let dataStart := seg.seq.add synOff
    let dlen : UInt32 := UInt32.ofNat seg.data.length
    if inRange dataStart ep.rcvNxt dlen then
      let skip : Nat := (diff ep.rcvNxt dataStart).toNat
      let avail : Nat := seg.data.length - skip
      let wnd : Nat := ep.rcvWnd.toNat
      let room : Nat := ep.rcvBufCap.toNat - ep.recvBuf.length
      let take : Nat := min avail (min wnd room)
      if take == 0 then (ep, true)
      else
        let newBytes := (seg.data.drop skip).take take
        let ep' := { ep with
          rcvNxt := ep.rcvNxt.addNat take
          rcvWnd := UInt16.ofNat (wnd - take)
          recvBuf := ep.recvBuf ++ newBytes }
        (ep', true)
    else (ep, true)

/-- Eighth step: FIN. Processed iff FIN's sequence position equals post-text
    `RCV.NXT` in an open-receive state (spurious duplicate FIN at `RCV.NXT`
    after peer FIN, or trimmed/OOO FIN, only elicits an ACK — no spurious advance). -/
def stepFin (ep : Endpoint) (seg : Segment) (forceAck urgSig : Bool) : ProcessResult :=
  let baseSigs : List Signal := if urgSig then [.urgentData] else []
  let synOff : UInt32 := if seg.ctl.syn then 1 else 0
  let finSeq := seg.seq.add (synOff + UInt32.ofNat seg.data.length)
  let finAtNxt := seg.ctl.fin && finSeq == ep.rcvNxt
  if finAtNxt && stateRcvOpen ep.state then
    let st' := match ep.state with
      | .Established => TcpState.CloseWait
      | .FinWait1 => if ep.finAcked then TcpState.TimeWait else TcpState.Closing
      | .FinWait2 => TcpState.TimeWait
      | other => other
    let ep' := { ep with state := st', rcvNxt := ep.rcvNxt.add 1, ackNow := true }
    { ep := ep', signals := baseSigs ++ [.connectionClosing] }
  else if forceAck || seg.ctl.fin then
    { ep := { ep with ackNow := true }, signals := baseSigs }
  else { ep, signals := baseSigs }

/-- Steps 6–8 composed (also reused from SYN-SENT fourth). -/
def process678 (ep : Endpoint) (seg : Segment) (forceAck : Bool) : ProcessResult :=
  let (ep, us) := stepUrg ep seg
  let (ep, fa) := stepText ep seg forceAck
  stepFin ep seg fa us

/-- §3.10.7.3 SYN-SENT. RFC 5961 RST seq-exact check is vacuous here since
    `RCV.NXT`/IRS are unset pre-SYN; spoof rejection is via acceptable ACK. -/
def handleSynSent (ep : Endpoint) (seg : Segment) : ProcessResult :=
  let ackBad := seg.ctl.ack && !(lt ep.iss seg.ackNum && le seg.ackNum ep.sndNxt)
  if ackBad then
    if seg.ctl.rst then { ep } else rstReply ep seg
  else if seg.ctl.rst then
    if seg.ctl.ack then { ep := closedEndpoint, signals := [.connectionReset] }
    else { ep }
  else if seg.ctl.syn then
    let rn := seg.seq.add 1
    let una := if seg.ctl.ack then seg.ackNum else ep.sndUna
    let base : Endpoint := { ep with
      irs := seg.seq, rcvNxt := rn, rcvWnd := ep.rcvBufCap
      rcvUrg := false, rcvUp := rn
      sndUna := una
      sndWnd := seg.window, sndWl1 := seg.seq, sndWl2 := seg.ackNum
      sndMaxWnd := seg.window
      sndMss := negotiateSndMss ep.rcvMss seg.mss }
    if lt base.iss base.sndUna then
      let ep' := { base with state := .Established, synAcked := true, ackNow := true }
      let res := process678 ep' seg true
      { res with signals := .established :: res.signals }
    else
      let ep' := { base with state := .SynReceived, passive := false }
      let sa := mkSeg ep' ep'.iss { syn := true, ack := true } [] (some ep'.rcvMss)
      { ep := ep', segs := [sa] }
  else { ep }

-- ============================================================================
-- ACK advancing helpers (fifth step)
-- ============================================================================

/-- Advance unacked pointers and drop acknowledged bytes. Caller ensures
    `ackNew una ackNum nxt` and invariant consistency. -/
def advanceAck (ep : Endpoint) (ackNum : SeqNum) : Endpoint :=
  let delta : Nat := (diff ackNum ep.sndUna).toNat
  let synConsumed := if !ep.synAcked && delta > 0 then 1 else 0
  let rem := delta - synConsumed
  let dataConsumed := min rem ep.sendBuf.length
  let finConsumed := rem > ep.sendBuf.length
  let surg' := ep.sndUrg && delta < (diff ep.sndUp ep.sndUna).toNat
  { ep with
    sndUna := ackNum
    synAcked := ep.synAcked || synConsumed == 1
    sendBuf := ep.sendBuf.drop dataConsumed
    finAcked := ep.finAcked || finConsumed
    sndUrg := surg' }

def updateWnd (ep : Endpoint) (seg : Segment) : Endpoint :=
  if lt ep.sndWl1 seg.seq || (ep.sndWl1 == seg.seq && le ep.sndWl2 seg.ackNum) then
    { ep with sndWnd := seg.window, sndWl1 := seg.seq, sndWl2 := seg.ackNum,
              sndMaxWnd := max ep.sndMaxWnd seg.window }
  else ep

def forceWnd (ep : Endpoint) (seg : Segment) : Endpoint :=
  { ep with sndWnd := seg.window, sndWl1 := seg.seq, sndWl2 := seg.ackNum,
            sndMaxWnd := max ep.sndMaxWnd seg.window }

/-- State transition induced by a valid `ackNew` once `synAcked` and
    `finAcked` of `ep1` reflect the post-advance logical progress. -/
def stAckNext (st : TcpState) (cr fa : Bool) : TcpState :=
  match st with
  | .SynReceived => if cr then .FinWait1 else .Established
  | .FinWait1 => if fa then .FinWait2 else .FinWait1
  | .Closing => if fa then .TimeWait else .Closing
  | s => s

/-- Tail of step 5 plus 6–8 dispatch given `ep1` (after advance/window). -/
def finishAck (ep1 : Endpoint) (seg : Segment) (acceptable : Bool) (sLen : UInt32) :
    ProcessResult :=
  let st1 := stAckNext ep1.state ep1.closeRequested ep1.finAcked
  if st1 == .LastAck && ep1.finAcked then { ep := closedEndpoint }
  else if acceptable then process678 { ep1 with state := st1 } seg (sLen != 0)
  else { ep := { ep1 with state := st1, ackNow := true } }

/-- Step 5 onward, assuming ACK bit on. Bad `ackNew` when `!synAcked` sends RST
    (this also covers FIN-WAIT-1 reached via close-in-SYN-RECEIVED, which would
    otherwise bypass 3WHS validation under literal ESTABLISHED fall-through). -/
def processAckOn (ep : Endpoint) (seg : Segment) (acceptable : Bool) (sLen : UInt32) :
    ProcessResult :=
  if !ep.synAcked then
    if ackNew ep.sndUna seg.ackNum ep.sndNxt then
      let res := finishAck (forceWnd (advanceAck ep seg.ackNum) seg) seg acceptable sLen
      if ep.state == .SynReceived then
        { res with signals := .established :: res.signals }
      else res
    else rstReply ep seg
  else if !ackIn5961Range ep.sndUna seg.ackNum ep.sndNxt ep.sndMaxWnd then
    { ep := { ep with ackNow := true } }
  else
    let ep1 := if ackNew ep.sndUna seg.ackNum ep.sndNxt
               then advanceAck ep seg.ackNum else ep
    let ep1 := if ackValid ep1.sndUna seg.ackNum ep1.sndNxt
               then updateWnd ep1 seg else ep1
    finishAck ep1 seg acceptable sLen

/-- §3.10.7.4 "Other States" pipeline. -/
def handleOtherwise (ep : Endpoint) (seg : Segment) : ProcessResult :=
  let sLen := seg.len
  let acceptable := segmentAcceptable ep.rcvNxt ep.rcvWnd seg.seq sLen
  -- Appendix A.2 mitigation: an out-of-window segment whose end is at most a
  -- window before RCV.NXT (e.g. simultaneous-open SYN-ACK or simultaneous-close
  -- FIN-ACK whose seq space was already advanced past) has its ACK ignored by
  -- bare Table 6, stalling handshake/close. Salvage ACK-only processing, gated
  -- by `ackNew`/RFC 5961 §5 and bounded lookback to preserve off-path rejection.
  let ackSalvage := !acceptable && !seg.ctl.rst && seg.ctl.ack &&
    diff ep.rcvNxt seg.endSeq ≤ 65535 &&
    (if !ep.synAcked then ackNew ep.sndUna seg.ackNum ep.sndNxt
     else ackIn5961Range ep.sndUna seg.ackNum ep.sndNxt ep.sndMaxWnd)
  if !acceptable && !ackSalvage then
    if seg.ctl.rst then { ep }
    else { ep := { ep with ackNow := true } }
  else if seg.ctl.rst then
    if seg.seq == ep.rcvNxt then
      match ep.state with
      | .SynReceived =>
        if ep.passive then backToListen ep
        else { ep := closedEndpoint, signals := [.connectionRefused] }
      | .Established | .FinWait1 | .FinWait2 | .CloseWait =>
        { ep := closedEndpoint, signals := [.connectionReset] }
      | _ => { ep := closedEndpoint }
    else { ep, segs := [mkSeg ep ep.sndNxt { ack := true }] }
  else if acceptable && seg.ctl.syn && le ep.rcvNxt seg.seq then
    if ep.state == .SynReceived && ep.passive then backToListen ep
    else { ep, segs := [mkSeg ep ep.sndNxt { ack := true }] }
  else if !seg.ctl.ack then { ep }
  else processAckOn ep seg acceptable sLen

/-- Top-level segment arrival dispatcher. Rejects oversized segments and routes
    unmatched 4-tuples to closed-state RST handling (§3.10.7.1). -/
def handleSegment (ep : Endpoint) (seg : Segment) (iss : SeqNum := ⟨0⟩) : ProcessResult :=
  if seg.data.length > maxPayload then { ep }
  else if ep.state == .Closed || !connMatch ep seg then rstReply ep seg
  else match ep.state with
    | .Closed => rstReply ep seg
    | .Listen => handleListen ep seg iss
    | .SynSent => handleSynSent ep seg
    | _ => handleOtherwise ep seg

-- ============================================================================
-- Timeouts — §3.10.8 and persist
-- ============================================================================

/-- Build earliest unacked retransmission (repackaged with current ACK/window;
    MAY-7 permits retransmitting unacked data beyond shrunk window). -/
def mkRetransmit (ep : Endpoint) : Option Segment :=
  if ep.state == .SynSent then
    some (mkSeg ep ep.iss { syn := true } [] (some ep.rcvMss))
  else if !stateCanOutput ep.state then none
  else if !ep.synAcked then
    some (mkSeg ep ep.iss { syn := true, ack := true } [] (some ep.rcvMss))
  else
    let inflight := (diff ep.sndNxt ep.sndUna).toNat
    if inflight == 0 then none
    else
      let dataTotal := ep.sendBuf.length
      let mss := max 1 ep.sndMss.toNat
      let dataAmt := min (min inflight dataTotal) mss
      let finBit := ep.closeRequested && !ep.finAcked &&
        dataAmt == dataTotal && inflight == dataTotal + 1
      let chunk := ep.sendBuf.take dataAmt
      let psh := dataAmt > 0 && dataAmt == dataTotal
      some (mkSeg ep ep.sndUna { ack := true, psh := psh, fin := finBit } chunk)

def handleTimeout (ep : Endpoint) (kind : TimeoutKind) : ProcessResult :=
  match kind with
  | .UserTimeout =>
    if ep.state == .Closed then { ep }
    else { ep := closedEndpoint, signals := [.timedOut] }
  | .Retransmission =>
    match mkRetransmit ep with
    | some s => { ep := { ep with ackNow := false }, segs := [s] }
    | none => { ep }
  | .Persist =>
    if !stateCanOutput ep.state || !ep.synAcked then { ep }
    else
      let inflight := (diff ep.sndNxt ep.sndUna).toNat
      if inflight > 0 && ep.sndWnd == 0 then
        match mkRetransmit ep with
        | some s => { ep := { ep with ackNow := false }, segs := [s] }
        | none => { ep }
      else if inflight < ep.sendBuf.length then
        { ep := { ep with swsOverride := true } }
      else { ep }
  | .TimeWait =>
    if ep.state == .TimeWait then { ep := closedEndpoint } else { ep }

-- ============================================================================
-- Two-endpoint async network system
-- ============================================================================

/-- Directed network model: `aToB` and `bToA` are unordered multisets (lists
    with positional remove for reordering/dup/loss). Direction prevents bogus
    self-delivery when ISS values and ephemeral ports interact. -/
structure System where
  a    : Endpoint := {}
  b    : Endpoint := {}
  aToB : List Segment := []
  bToA : List Segment := []
deriving Repr, Inhabited

/-- Nondeterministic atomic user/internal events other than delivery. -/
inductive LocalEvent where
  | open_ (cfg : OpenConfig) (mode : OpenMode) (iss : SeqNum)
  | send (data : List UInt8) (urgent : Bool) (iss : SeqNum)
  | recv (maxBytes : Nat)
  | close
  | abort
  | timeout (kind : TimeoutKind)
  | transmit
deriving Repr

/-- Apply a local event to an endpoint, returning new endpoint and emitted segments. -/
def stepLocal (ep : Endpoint) : LocalEvent → Endpoint × List Segment
  | .open_ c m i => let r := (handleOpen ep c m i).1; (r.ep, r.segs)
  | .send d u i  => let r := (handleSend ep d u i).1; (r.ep, r.segs)
  | .recv n      => ((handleReceive ep n).1, [])
  | .close       => ((handleClose ep).1, [])
  | .abort       => let r := (handleAbort ep).1; (r.ep, r.segs)
  | .timeout k   => let r := handleTimeout ep k; (r.ep, r.segs)
  | .transmit    => match pollOutput ep with
                    | some (ep', s) => (ep', [s])
                    | none => (ep, [])

/-- Single-step asynchronous transition relation for a two-endpoint TCP system,
    modeling out-of-order delivery (`pre ++ seg :: post`), local user/timer/poll
    events, segment loss, and segment duplication on each directed channel. -/
inductive SystemStep : System → System → Prop where
  | deliverA (s : System) (pre post : List Segment) (seg : Segment) (iss : SeqNum)
      (r : ProcessResult) (hm : s.bToA = pre ++ seg :: post)
      (hr : r = handleSegment s.a seg iss) :
      SystemStep s { s with a := r.ep, bToA := pre ++ post, aToB := s.aToB ++ r.segs }
  | deliverB (s : System) (pre post : List Segment) (seg : Segment) (iss : SeqNum)
      (r : ProcessResult) (hm : s.aToB = pre ++ seg :: post)
      (hr : r = handleSegment s.b seg iss) :
      SystemStep s { s with b := r.ep, aToB := pre ++ post, bToA := s.bToA ++ r.segs }
  | localA (s : System) (ev : LocalEvent) (ep' : Endpoint) (out : List Segment)
      (hr : stepLocal s.a ev = (ep', out)) :
      SystemStep s { s with a := ep', aToB := s.aToB ++ out }
  | localB (s : System) (ev : LocalEvent) (ep' : Endpoint) (out : List Segment)
      (hr : stepLocal s.b ev = (ep', out)) :
      SystemStep s { s with b := ep', bToA := s.bToA ++ out }
  | dropAB (s : System) (pre post : List Segment) (seg : Segment)
      (hm : s.aToB = pre ++ seg :: post) :
      SystemStep s { s with aToB := pre ++ post }
  | dropBA (s : System) (pre post : List Segment) (seg : Segment)
      (hm : s.bToA = pre ++ seg :: post) :
      SystemStep s { s with bToA := pre ++ post }
  | dupAB (s : System) (seg : Segment) (hm : seg ∈ s.aToB) :
      SystemStep s { s with aToB := seg :: s.aToB }
  | dupBA (s : System) (seg : Segment) (hm : seg ∈ s.bToA) :
      SystemStep s { s with bToA := seg :: s.bToA }

/-- Reachability in zero or more system steps. -/
inductive SystemReachable : System → System → Prop where
  | refl (s : System) : SystemReachable s s
  | tail {s1 s2 s3 : System} :
      SystemReachable s1 s2 → SystemStep s2 s3 → SystemReachable s1 s3

end Tcp
