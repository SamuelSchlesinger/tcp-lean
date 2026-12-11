import Tcp.State

/-!
# Handshake Correctness

Symbolic (arbitrary ISS and valid configs/addresses) correctness of the
three-way handshake (§3.5 Figure 6) and simultaneous open (Figure 7). Note
that simultaneous open requires the Appendix A.2 `ackSalvage` processing on
the third flight: each SYN-ACK's sequence space was already consumed by the
crossing bare SYN and is strictly before `RCV.NXT`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Tcp
open SeqNum

def validCfg (c : OpenConfig) : Prop :=
  c.rcvBufCap ≠ 0 ∧ c.sndBufCap ≠ 0

theorem threeWayHandshake_correct
    (cfgA cfgB : OpenConfig) (issA issB : SeqNum)
    (hva : validCfg cfgA) (hvb : validCfg cfgB) :
    let ra1 := (handleOpen {} cfgA (.Active ⟨cfgB.localAddr, cfgB.localPort⟩) issA).1
    let rb0 := (handleOpen {} cfgB (.Passive none) ⟨0⟩).1
    let rb1 := handleSegment rb0.ep ra1.segs.head! issB
    let ra2 := handleSegment ra1.ep rb1.segs.head!
    let ackOpt := pollOutput ra2.ep
    let rb2 := handleSegment rb1.ep (ackOpt.getD (ra2.ep, default)).2
    ra1.segs.length = 1 ∧ rb0.segs = [] ∧ rb1.segs.length = 1 ∧ ra2.segs = [] ∧
    ra2.ep.state = .Established ∧
    rb2.ep.state = .Established ∧
    ra2.ep.irs = issB ∧ rb2.ep.irs = issA ∧
    ra2.ep.synAcked = true ∧ rb2.ep.synAcked = true ∧
    ra2.ep.sndUna = issA.add 1 ∧ ra2.ep.rcvNxt = issB.add 1 ∧
    rb2.ep.sndUna = issB.add 1 ∧ rb2.ep.rcvNxt = issA.add 1 ∧
    ackOpt.isSome = true ∧
    (ackOpt.getD (ra2.ep, default)).1.state = .Established := by
  have har : (cfgA.rcvBufCap == 0) = false := beq_eq_false_iff_ne.mpr hva.1
  have has : (min cfgA.sndBufCap maxSndBuf == 0) = false := by
    apply beq_eq_false_iff_ne.mpr; have := hva.2; unfold maxSndBuf; omega
  have hbr : (cfgB.rcvBufCap == 0) = false := beq_eq_false_iff_ne.mpr hvb.1
  have hbs : (min cfgB.sndBufCap maxSndBuf == 0) = false := by
    apply beq_eq_false_iff_ne.mpr; have := hvb.2; unfold maxSndBuf; omega
  have hbgt : 0 < cfgB.rcvBufCap.toUInt32 := by have := hvb.1; revert this; grind
  have hbrb : (cfgB.rcvBufCap.toUInt32 == 0) = false := by revert hbgt; grind
  simp [handleOpen, har, has, hbr, hbs, handleSegment, connMatch, mkSeg,
    handleListen, handleSynSent, process678, stepUrg, stepText, stepFin,
    handleOtherwise, processAckOn, finishAck, stAckNext,
    segmentAcceptable, Segment.len, Segment.lenNat, inRange,
    ackNew, advanceAck, forceWnd, hbgt, hbrb,
    pollOutput, pollDataAmt, stateCanOutput, maxPayload, beq_self_eq_true,
    le_refl, lt_add_one, List.head!, Option.getD]

theorem simultaneousOpen_correct
    (cfgA cfgB : OpenConfig) (issA issB : SeqNum)
    (hva : validCfg cfgA) (hvb : validCfg cfgB) :
    let ra1 := (handleOpen {} cfgA (.Active ⟨cfgB.localAddr, cfgB.localPort⟩) issA).1
    let rb1 := (handleOpen {} cfgB (.Active ⟨cfgA.localAddr, cfgA.localPort⟩) issB).1
    let ra2 := handleSegment ra1.ep rb1.segs.head!
    let rb2 := handleSegment rb1.ep ra1.segs.head!
    let ra3 := handleSegment ra2.ep rb2.segs.head!
    let rb3 := handleSegment rb2.ep ra2.segs.head!
    ra2.ep.state = .SynReceived ∧ rb2.ep.state = .SynReceived ∧
    ra3.ep.state = .Established ∧ rb3.ep.state = .Established ∧
    ra3.ep.irs = issB ∧ rb3.ep.irs = issA ∧
    ra3.ep.synAcked = true ∧ rb3.ep.synAcked = true ∧
    ra3.ep.sndUna = issA.add 1 ∧ ra3.ep.rcvNxt = issB.add 1 ∧
    rb3.ep.sndUna = issB.add 1 ∧ rb3.ep.rcvNxt = issA.add 1 := by
  have har : (cfgA.rcvBufCap == 0) = false := beq_eq_false_iff_ne.mpr hva.1
  have has : (min cfgA.sndBufCap maxSndBuf == 0) = false := by
    apply beq_eq_false_iff_ne.mpr; have := hva.2; unfold maxSndBuf; omega
  have hbr : (cfgB.rcvBufCap == 0) = false := beq_eq_false_iff_ne.mpr hvb.1
  have hbs : (min cfgB.sndBufCap maxSndBuf == 0) = false := by
    apply beq_eq_false_iff_ne.mpr; have := hvb.2; unfold maxSndBuf; omega
  have hbgt : 0 < cfgB.rcvBufCap.toUInt32 := by have := hvb.1; revert this; grind
  have hagt : 0 < cfgA.rcvBufCap.toUInt32 := by have := hva.1; revert this; grind
  have hbrb : (cfgB.rcvBufCap.toUInt32 == 0) = false := by revert hbgt; grind
  have harb : (cfgA.rcvBufCap.toUInt32 == 0) = false := by revert hagt; grind
  have hba : ∀ s : SeqNum, (s.add 1).val - s.val = 1 := by intro s; seq_decide
  have hbn : ∀ s : SeqNum, s.val - (s.add 1).val = 0xFFFFFFFF := by intro s; seq_decide
  have hle : ∀ w : UInt16, ¬ 0xFFFFFFFF < w.toUInt32 := by intro w; grind
  simp [handleOpen, har, has, hbr, hbs, handleSegment, connMatch, mkSeg,
    handleSynSent, process678, stepUrg, stepText, stepFin, lt_irrefl,
    handleOtherwise, processAckOn, finishAck, stAckNext,
    segmentAcceptable, Segment.endSeq, Segment.len, Segment.lenNat, inRange,
    ackNew, advanceAck, forceWnd, hbgt, hagt, hbrb, harb, hba, hbn, hle,
    maxPayload, beq_self_eq_true, le_refl, lt_add_one, List.head!]

end Tcp
