import Tcp.Types

/-!
# Segment and ACK Acceptability

RFC 9293 §3.10.7.4 first-check and fifth-check acceptability predicates, plus
RFC 5961 blind-in-window mitigation helpers and MUST-66 zero-window allowance.
-/

set_option autoImplicit false

namespace Tcp

open SeqNum

/-- Literal Table 6 of RFC 9293 §3.10.7.4. Note that for `segLen > wnd` this
    table technically omits segments that completely envelop the window. -/
def acceptableTable (rcvNxt : SeqNum) (rcvWnd : UInt16) (segSeq : SeqNum) (segLen : UInt32) : Bool :=
  let w : UInt32 := rcvWnd.toUInt32
  if segLen == 0 then
    if w == 0 then segSeq == rcvNxt
    else le rcvNxt segSeq && lt segSeq (rcvNxt.add w)
  else
    if w == 0 then false
    else
      let last := segSeq.add (segLen - 1)
      let hi := rcvNxt.add w
      (le rcvNxt segSeq && lt segSeq hi) || (le rcvNxt last && lt last hi)

/-- Overlap-based acceptability implementing Table 6 plus:
    * enveloping `>0 / >0` segments (any non-empty intersection of segment
      and window); and
    * MUST-66 / §3.10.7.4 special allowance: a `>0 / 0` probe or partial
      segment covering `RCV.NXT` is admitted so its RST/ACK/URG are processed
      (text trimming then accepts 0 bytes and forces a zero-window ACK reply). -/
def segmentAcceptable (rcvNxt : SeqNum) (rcvWnd : UInt16) (segSeq : SeqNum) (segLen : UInt32) : Bool :=
  let w : UInt32 := rcvWnd.toUInt32
  if segLen == 0 then
    if w == 0 then segSeq == rcvNxt
    else inRange rcvNxt segSeq w
  else
    let effW : UInt32 := if w == 0 then 1 else w
    inRange rcvNxt segSeq effW || inRange segSeq rcvNxt segLen

/-- Any zero-length or standard-sized table-acceptable segment is
    `segmentAcceptable`. -/
theorem acceptableTable_implies_segmentAcceptable
    (rcvNxt : SeqNum) (rcvWnd : UInt16) (segSeq : SeqNum) (segLen : UInt32)
    (h : acceptableTable rcvNxt rcvWnd segSeq segLen = true) :
    segmentAcceptable rcvNxt rcvWnd segSeq segLen = true := by
  have hwsm : rcvWnd.toUInt32 < halfSpace := by unfold halfSpace; grind
  unfold acceptableTable at h
  unfold segmentAcceptable
  dsimp only at h ⊢
  split at h <;> simp_all only [↓reduceIte, Bool.false_eq_true]
  · split at h <;> simp_all only [↓reduceIte]
    rw [Bool.and_eq_true] at h
    exact (inRange_iff_le_lt hwsm).mpr h
  · split at h
    · cases h
    · rename_i hne hnw
      simp only [hnw, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · rw [Bool.and_eq_true] at h; exact Or.inl ((inRange_iff_le_lt hwsm).mpr h)
      · rw [Bool.and_eq_true] at h
        have hr := (inRange_iff_le_lt hwsm).mpr h
        -- segLen-1 < segLen since segLen != 0, so by nonzero backward direction:
        have hl1 : segLen - 1 < segLen := by revert hne; simp; grind
        rcases rcvNxt with ⟨rn⟩; rcases segSeq with ⟨ss⟩
        simp only [inRange, add, decide_eq_true_eq] at hr ⊢
        grind

/-- ACK acceptability: strictly new and not beyond `SND.NXT`. Used for
    SYN-SENT (with `una = iss`), SYN-RECEIVED, and ESTABLISHED SND.UNA
    advancement in RFC 9293 (which corrects RFC 793's `=<` for SYN-RECEIVED). -/
def ackNew (sndUna ackNum sndNxt : SeqNum) : Bool :=
  lt sndUna ackNum && le ackNum sndNxt

/-- Non-strict left bound, used for window-update gating. -/
def ackValid (sndUna ackNum sndNxt : SeqNum) : Bool :=
  le sndUna ackNum && le ackNum sndNxt

/-- RFC 5961 §5 blind data injection / forged-ACK mitigation input check:
    `SND.UNA - MAX.SND.WND <= SEG.ACK <= SND.NXT`. -/
def ackIn5961Range (sndUna ackNum sndNxt : SeqNum) (maxWnd : UInt16) : Bool :=
  le (sndUna.sub maxWnd.toUInt32) ackNum && le ackNum sndNxt

theorem ackNew_implies_valid {u a n : SeqNum} (h : ackNew u a n = true) :
    ackValid u a n = true := by
  simp only [ackNew, ackValid, Bool.and_eq_true] at *
  exact ⟨le_of_lt h.1, h.2⟩

theorem ackValid_implies_5961 {u a n : SeqNum} (mw : UInt16)
    (hun : diff n u < halfSpace - mw.toUInt32)
    (h : ackValid u a n = true) :
    ackIn5961Range u a n mw = true := by
  revert hun h
  unfold ackValid ackIn5961Range
  rcases u with ⟨u⟩; rcases a with ⟨a⟩; rcases n with ⟨n⟩
  seq_decide

/-- Advancing SND.UNA to an acceptable ACK preserves `le una nxt`. -/
theorem ackNew_le_nxt {u a n : SeqNum} (h : ackNew u a n = true) :
    le a n = true := by
  simp [ackNew] at h; exact h.2

/-- `segmentAcceptable` exactly characterizes non-empty intersection of the
    segment's sequence space with the receive window when both are nonzero,
    regardless of half-space boundaries. -/
theorem segmentAcceptable_nonzero_iff
    (rcvNxt : SeqNum) (rcvWnd : UInt16) (segSeq : SeqNum) (segLen : UInt32)
    (hlen : segLen ≠ 0) (hwnd : rcvWnd ≠ 0) :
    segmentAcceptable rcvNxt rcvWnd segSeq segLen = true ↔
      ∃ o : UInt32, o < segLen ∧ SeqNum.inRange rcvNxt (segSeq.add o) rcvWnd.toUInt32 = true := by
  have h1 : (segLen == 0) = false := beq_eq_false_iff_ne.mpr hlen
  have h2 : (rcvWnd.toUInt32 == 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    revert hwnd; grind
  simp only [segmentAcceptable, h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
  constructor
  · rintro (ha | hb)
    · refine ⟨0, by revert hlen; grind, ?_⟩
      simpa using ha
    · refine ⟨rcvNxt.val - segSeq.val, ?_, ?_⟩
      · simpa [SeqNum.inRange] using hb
      · revert h2; rcases rcvNxt with ⟨rn⟩; rcases segSeq with ⟨ss⟩
        simp only [SeqNum.inRange, SeqNum.add]
        grind
  · rintro ⟨o, ho, hr⟩
    revert ho hr
    rcases rcvNxt with ⟨rn⟩; rcases segSeq with ⟨ss⟩
    simp only [SeqNum.inRange, SeqNum.add]
    grind

end Tcp
