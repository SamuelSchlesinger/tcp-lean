import Tcp.Handshake

/-!
# Connection Teardown and Reset Behavior

Theorems about normal close (Figure 12), TIME-WAIT 2MSL expiry, ABORT vs RST,
and RFC 5961 challenge-ACK behavior for blind in-window RST attempts.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Tcp

open SeqNum

theorem timeWait_timeout_closes (ep : Endpoint) (h : ep.state = .TimeWait) :
    (handleTimeout ep .TimeWait).ep = closedEndpoint := by
  simp [handleTimeout, h]

theorem abort_established_rst_closed (ep : Endpoint) (h : ep.state = .Established) :
    (handleAbort ep).1.ep = closedEndpoint ∧
    ∃ s, (handleAbort ep).1.segs = [s] ∧ s.ctl.rst = true ∧ s.seq = ep.sndNxt := by
  simp [handleAbort, h, mkSeg]

/-- RFC 5961 §3 mitigation: an in-window RST not exactly at `RCV.NXT` does NOT
    reset an established connection and triggers a challenge ACK. -/
theorem blind_rst_challenged (ep : Endpoint) (seg : Segment)
    (hst : ep.state = .Established)
    (hws : seg.WellSized) (hcm : connMatch ep seg = true)
    (hacc : segmentAcceptable ep.rcvNxt ep.rcvWnd seg.seq seg.len = true)
    (hrst : seg.ctl.rst = true) (hne : seg.seq ≠ ep.rcvNxt) :
    (handleSegment ep seg).ep = ep ∧
    ∃ ca, (handleSegment ep seg).segs = [ca] ∧ ca.ctl.ack = true ∧
      ca.ctl.rst = false ∧ ca.ackNum = ep.rcvNxt := by
  have hnb : ¬ seg.data.length > maxPayload := Nat.not_lt.mpr hws
  have hne' : (seg.seq == ep.rcvNxt) = false := beq_eq_false_iff_ne.mpr hne
  simp [handleSegment, hnb, hst, hcm, handleOtherwise, hacc, hrst, hne', mkSeg]

/-- Exact-match in-window RST DOES tear down ESTABLISHED with reset signal. -/
theorem exact_rst_resets (ep : Endpoint) (seg : Segment)
    (hst : ep.state = .Established)
    (hws : seg.WellSized) (hcm : connMatch ep seg = true)
    (hacc : segmentAcceptable ep.rcvNxt ep.rcvWnd seg.seq seg.len = true)
    (hrst : seg.ctl.rst = true) (heq : seg.seq = ep.rcvNxt) :
    (handleSegment ep seg).ep = closedEndpoint ∧
    (handleSegment ep seg).signals = [.connectionReset] := by
  have hnb : ¬ seg.data.length > maxPayload := Nat.not_lt.mpr hws
  rw [heq] at hacc
  simp [handleSegment, hnb, hst, hcm, handleOtherwise, hacc, hrst, heq]

/-- RFC 5961 §4 mitigation: an in-window non-RST SYN on an established
    connection does NOT reset it and triggers a challenge ACK. -/
theorem blind_syn_challenged (ep : Endpoint) (seg : Segment)
    (hst : ep.state = .Established)
    (hws : seg.WellSized) (hcm : connMatch ep seg = true)
    (hacc : segmentAcceptable ep.rcvNxt ep.rcvWnd seg.seq seg.len = true)
    (hnrst : seg.ctl.rst = false) (hsyn : seg.ctl.syn = true)
    (hle : le ep.rcvNxt seg.seq = true) :
    (handleSegment ep seg).ep = ep ∧
    ∃ ca, (handleSegment ep seg).segs = [ca] ∧ ca.ctl.ack = true ∧
      ca.ctl.rst = false ∧ ca.ackNum = ep.rcvNxt := by
  have hnb : ¬ seg.data.length > maxPayload := Nat.not_lt.mpr hws
  simp [handleSegment, hnb, hst, hcm, handleOtherwise, hacc, hnrst, hsyn, hle, mkSeg]

/-- CLOSED (no TCB) silently discards any incoming RST segment (§3.10.7.1). -/
theorem closed_discards_rst (seg : Segment) (hr : seg.ctl.rst = true) (iss : SeqNum) :
    handleSegment closedEndpoint seg iss = { ep := closedEndpoint } := by
  unfold handleSegment
  split
  · rfl
  · simp [closedEndpoint, rstReply, mkClosedRst, hr]

/-- CLOSED (no TCB) replies with a single RST to any well-sized non-RST segment (§3.10.7.1). -/
theorem closed_replies_rst (seg : Segment) (hws : seg.WellSized)
    (hr : seg.ctl.rst = false) (iss : SeqNum) :
    (handleSegment closedEndpoint seg iss).ep = closedEndpoint ∧
    ∃ r, (handleSegment closedEndpoint seg iss).segs = [r] ∧ r.ctl.rst = true := by
  have hnb : ¬ seg.data.length > maxPayload := Nat.not_lt.mpr hws
  cases ha : seg.ctl.ack <;>
    simp [handleSegment, hnb, closedEndpoint, rstReply, mkClosedRst, hr, ha]

/-- Concrete standard open-send-close trace (Figure 6 + data + Figure 12). -/
def standardTraceOk : Bool :=
  let cfgA : OpenConfig := { localAddr := 1, localPort := 100 }
  let cfgB : OpenConfig := { localAddr := 2, localPort := 80 }
  let (rA, _) := handleOpen {} cfgA (.Active ⟨2, 80⟩) ⟨1000⟩
  let (rB, _) := handleOpen {} cfgB (.Passive none) ⟨0⟩
  let rB := handleSegment rB.ep rA.segs.head! ⟨5000⟩
  let rA := handleSegment rA.ep rB.segs.head!
  let (epA, segsA) := drainOutput 2 rA.ep
  let rB := handleSegment rB.ep segsA.head!
  let ok1 := epA.state == .Established && rB.ep.state == .Established
  let (rA2, _) := handleSend epA [1, 2, 3, 4]
  let (epA, dsegs) := drainOutput 2 rA2.ep
  let rB := handleSegment rB.ep dsegs.head!
  let (epB, got) := handleReceive rB.ep 10
  let ok2 := got == .ok ([1, 2, 3, 4], false)
  let (epB, asegs) := drainOutput 2 epB
  let rA := handleSegment epA asegs.head!
  let ok3 := rA.ep.sendBuf == [] && rA.ep.sndUna == rA.ep.sndNxt
  let (epA, _) := handleClose rA.ep
  let (epA, fsegs) := drainOutput 2 epA
  let rB := handleSegment epB fsegs.head!
  let ok4 := epA.state == .FinWait1 && rB.ep.state == .CloseWait
  let (epB, fasegs) := drainOutput 2 rB.ep
  let rA := handleSegment epA fasegs.head!
  let (epB, _) := handleClose epB
  let (epB, f2) := drainOutput 2 epB
  let rA := handleSegment rA.ep f2.head!
  let (epA, fa2) := drainOutput 2 rA.ep
  let rB := handleSegment epB fa2.head!
  let ok5 := epA.state == .TimeWait && rB.ep.state == .Closed
  let rA := handleTimeout epA .TimeWait
  ok1 && ok2 && ok3 && ok4 && ok5 && rA.ep.state == .Closed

theorem standardTrace_ok : standardTraceOk = true := by decide

theorem list_eq_head {α : Type} [Inhabited α] {l : List α} (h : l.length = 1) :
    l = [l.head!] := by
  rcases l with _ | ⟨x, _ | _⟩ <;> simp [List.head!] at h ⊢

/-- Reachability witness: ESTABLISHED/ESTABLISHED is reachable from `{}` via
    `SystemStep` for any valid configs and ISS values. -/
theorem handshake_reachable (cfgA cfgB : OpenConfig) (issA issB : SeqNum)
    (hva : validCfg cfgA) (hvb : validCfg cfgB) :
    ∃ s : System, SystemReachable {} s ∧
      s.a.state = .Established ∧ s.b.state = .Established := by
  have hc := threeWayHandshake_correct cfgA cfgB issA issB hva hvb
  dsimp only at hc
  generalize hra1 : (handleOpen {} cfgA (.Active ⟨cfgB.localAddr, cfgB.localPort⟩) issA).1 = ra1 at hc
  generalize hrb0 : (handleOpen {} cfgB (.Passive none) ⟨0⟩).1 = rb0 at hc
  generalize hrb1 : handleSegment rb0.ep ra1.segs.head! issB = rb1 at hc
  generalize hra2 : handleSegment ra1.ep rb1.segs.head! ⟨0⟩ = ra2 at hc
  generalize hack : pollOutput ra2.ep = ackOpt at hc
  generalize hrb2 : handleSegment rb1.ep (ackOpt.getD (ra2.ep, default)).2 ⟨0⟩ = rb2 at hc
  obtain ⟨⟨epA3, ack⟩, hao⟩ := Option.isSome_iff_exists.mp hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hao
  simp only [Option.getD_some] at hrb2 hc
  refine ⟨{ a := epA3, b := rb2.ep, aToB := [], bToA := rb2.segs }, ?_,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc.2.2.2.2.2.1⟩
  have hr := SystemReachable.refl ({} : System)
  have hr := SystemReachable.tail hr (SystemStep.localA _
    (.open_ cfgA (.Active ⟨cfgB.localAddr, cfgB.localPort⟩) issA) ra1.ep ra1.segs
    (by simp [stepLocal, hra1]))
  have hr := SystemReachable.tail hr (SystemStep.localB _ (.open_ cfgB (.Passive none) ⟨0⟩) rb0.ep rb0.segs
    (by simp [stepLocal, hrb0]))
  have hr := SystemReachable.tail hr (SystemStep.deliverB _ [] [] ra1.segs.head! issB rb1
    (list_eq_head hc.1) hrb1.symm)
  have hr := SystemReachable.tail hr (SystemStep.deliverA _ [] [] rb1.segs.head! ⟨0⟩ ra2
    (by show [] ++ rb0.segs ++ rb1.segs = _; rw [hc.2.1, List.nil_append, List.nil_append]; exact list_eq_head hc.2.2.1) hra2.symm)
  have hr := SystemReachable.tail hr (SystemStep.localA _ .transmit epA3 [ack]
    (by simp [stepLocal, hack]))
  have hr := SystemReachable.tail hr (SystemStep.deliverB _ [] [] ack ⟨0⟩ rb2
    (by dsimp; rw [hc.2.2.2.1]; rfl) hrb2.symm)
  exact hr

end Tcp
