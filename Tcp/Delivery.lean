import Tcp.Invariants

/-!
# Reliable In-Order Delivery (Prefix Safety)

This module proves the core data-integrity guarantee of TCP text/FIN
reassembly and acknowledgment for a single direction of a synchronized
incarnation whose total length fits in $2^{31}$:

* `GoodSeg irs stream seg`: a well-sized non-SYN segment whose payload and
  FIN are positioned consistently with `stream` starting at `irs + 1`.
* `RcvOk`: receiver-side relational invariant giving `delivered ++ recvBuf`
  as `stream.take (rcvNxt - (irs+1) - finOff)` in synchronized states, and
  `delivered <+: stream` always (even across aborts). Preserved by any
  `handleSegment` of a `GoodSeg` (arbitrary dup/reorder/partial-overlap/old
  retransmission) and any receive/non-open local step.
* `SndOk`: sender-side invariant relating `sendBuf`/`una`/`nxt` to `stream`,
  implying every segment emitted by poll, timeout/retransmit, or
  ACK/challenge/RST handling satisfies `NetInv` (either RST or `GoodSeg`).
* `StreamStep` / `StreamReach`: a post-handshake trace relation for a fixed
  stream that composes these into `stream_prefix_safety` (`delivered <+: stream`).

The total-length bound `< 2^31 - 2` plus single-incarnation assumption
substitutes for PAWS / quiet 2MSL: without it, an old duplicate from $2^{32}$
bytes ago is in-window and indistinguishable in standard RFC 9293 TCP.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Tcp

open SeqNum

def stRcvSynced : TcpState → Bool
  | .Closed | .Listen | .SynSent => false
  | _ => true

def rcvOff (irs : SeqNum) (ep : Endpoint) : Nat :=
  (diff ep.rcvNxt (irs.add 1)).toNat

structure RcvOk (irs : SeqNum) (stream delivered : List UInt8) (ep : Endpoint) : Prop where
  del_pref : delivered <+: stream
  synced : stRcvSynced ep.state = true →
    ep.irs = irs ∧
    rcvFinOffset ep.state ≤ rcvOff irs ep ∧
    rcvOff irs ep ≤ stream.length + rcvFinOffset ep.state ∧
    delivered ++ ep.recvBuf = stream.take (rcvOff irs ep - rcvFinOffset ep.state) ∧
    (rcvFinOffset ep.state = 1 → rcvOff irs ep = stream.length + 1)

def segOff (irs : SeqNum) (seg : Segment) : Nat :=
  (diff seg.seq (irs.add 1)).toNat

structure GoodSeg (irs : SeqNum) (stream : List UInt8) (seg : Segment) : Prop where
  ws : seg.WellSized
  nosyn : seg.ctl.syn = false
  bound : segOff irs seg + seg.data.length + (if seg.ctl.fin then 1 else 0) ≤ stream.length + 1
  dbound : seg.data ≠ [] → segOff irs seg + seg.data.length ≤ stream.length
  payload : seg.data ≠ [] →
    seg.data = (stream.drop (segOff irs seg)).take seg.data.length
  finend : seg.ctl.fin = true → segOff irs seg + seg.data.length = stream.length

theorem rcvOk_closed {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint}
    (hr : RcvOk irs stream delivered ep) :
    RcvOk irs stream delivered closedEndpoint :=
  ⟨hr.del_pref, by intro hc; cases hc⟩

theorem rcvOk_congr {irs : SeqNum} {stream delivered : List UInt8} {e1 e2 : Endpoint}
    (hr : RcvOk irs stream delivered e1)
    (hst : e2.state = e1.state) (hi : e2.irs = e1.irs)
    (hn : e2.rcvNxt = e1.rcvNxt) (hb : e2.recvBuf = e1.recvBuf) :
    RcvOk irs stream delivered e2 := by
  refine ⟨hr.del_pref, ?_⟩
  have hs := hr.synced
  unfold rcvOff at hs ⊢
  rw [hst, hi, hn, hb]
  exact hs

theorem rcvOk_unsync {irs : SeqNum} {stream delivered : List UInt8} {e1 e2 : Endpoint}
    (hr : RcvOk irs stream delivered e1) (hu : stRcvSynced e2.state = false) :
    RcvOk irs stream delivered e2 :=
  ⟨hr.del_pref, by intro hc; simp [hu] at hc⟩

/-- Key offset arithmetic: small forward diffs compose as plain addition. -/
theorem diff_eq_sub {a b base : SeqNum}
    (ha : (diff a base).toNat < 2 ^ 31)
    (_hb : (diff b base).toNat < 2 ^ 31)
    (hab : (diff b a).toNat < 2 ^ 31) :
    (diff a base).toNat ≤ (diff b base).toNat ∧
    (diff b a).toNat = (diff b base).toNat - (diff a base).toNat := by
  have heq : diff b a + diff a base = diff b base := by seq_decide
  have := congrArg UInt32.toNat heq
  rw [UInt32.toNat_add] at this
  have : ((diff b a).toNat + (diff a base).toNat) % 2 ^ 32 = (diff b base).toNat := this
  omega

theorem diff_addNat {a base : SeqNum} (k : Nat)
    (hk : (diff a base).toNat + k < 2 ^ 32) :
    (diff (a.addNat k) base).toNat = (diff a base).toNat + k := by
  have hd : diff (a.add (UInt32.ofNat k)) base = diff a base + UInt32.ofNat k := by seq_decide
  unfold addNat; rw [hd, UInt32.toNat_add]
  have ha : (UInt32.ofNat k).toNat = k := by simp; omega
  rw [ha]
  show ((diff a base).toNat + k) % 2 ^ 32 = _
  omega

theorem take_append_slice {α : Type} (l : List α) (a b : Nat) (hab : a ≤ b) (_hb : b ≤ l.length) :
    l.take a ++ (l.drop a).take (b - a) = l.take b := by
  have h1 : b = a + (b - a) := by omega
  conv => rhs; rw [h1, List.take_add]

theorem drop_take_sub {α : Type} (l : List α) (off skip len tk : Nat)
    (hst : skip + tk ≤ len) :
    ((l.drop off).take len |>.drop skip).take tk = (l.drop (off + skip)).take tk := by
  rw [List.drop_take, List.drop_drop, List.take_take]
  have : min tk (len - skip) = tk := by omega
  rw [this]

theorem rcvOk_stepText {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint} {seg : Segment}
    (hsmall : stream.length + 2 < 2 ^ 31)
    (hr : RcvOk irs stream delivered ep) (hg : GoodSeg irs stream seg) (fa : Bool) :
    RcvOk irs stream delivered (stepText ep seg fa).1 := by
  unfold stepText
  by_cases hro : stateRcvOpen ep.state = true
  · have hsy : stRcvSynced ep.state = true := by
      revert hro; cases ep.state <;> decide
    have hfo : rcvFinOffset ep.state = 0 := by
      revert hro; cases ep.state <;> decide
    rcases hr.synced hsy with ⟨hi, _, hrbnd, hdata, _⟩
    rw [hfo, Nat.add_zero] at hrbnd
    rw [hfo, Nat.sub_zero] at hdata
    simp only [hro, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hg.nosyn, add_zero]
    by_cases hem : seg.data.isEmpty = true
    · simp [hem]; exact hr
    · simp only [hem, ↓reduceIte]
      have hnn : seg.data ≠ [] := by intro hc; simp [hc] at hem
      have hdb := hg.dbound hnn
      have hdl_nat : (UInt32.ofNat seg.data.length).toNat = seg.data.length := by
        simp; omega
      by_cases hir : inRange seg.seq ep.rcvNxt (UInt32.ofNat seg.data.length) = true
      · simp only [hir, ↓reduceIte]
        have hir' : (diff ep.rcvNxt seg.seq).toNat < seg.data.length := by
          unfold inRange at hir; rw [decide_eq_true_eq] at hir
          have : (ep.rcvNxt.val - seg.seq.val).toNat < (UInt32.ofNat seg.data.length).toNat := hir
          rw [hdl_nat] at this; exact this
        have hda : segOff irs seg < 2 ^ 31 := by omega
        have hdb' : rcvOff irs ep < 2 ^ 31 := by omega
        have hdab : (diff ep.rcvNxt seg.seq).toNat < 2 ^ 31 := by omega
        obtain ⟨hos, hsk⟩ := diff_eq_sub (base := irs.add 1) hda hdb' hdab
        change segOff irs seg ≤ rcvOff irs ep at hos
        change (diff ep.rcvNxt seg.seq).toNat = rcvOff irs ep - segOff irs seg at hsk
        generalize htk : min (seg.data.length - (diff ep.rcvNxt seg.seq).toNat)
          (min ep.rcvWnd.toNat (ep.rcvBufCap.toNat - ep.recvBuf.length)) = tk
        by_cases hz : (tk == 0) = true
        · simp [hz]; exact hr
        · simp only [hz, ↓reduceIte]
          have htkle : (diff ep.rcvNxt seg.seq).toNat + tk ≤ seg.data.length := by omega
          have hnb : rcvOff irs ep + tk ≤ stream.length := by omega
          have hd' : (diff (ep.rcvNxt.addNat tk) (irs.add 1)).toNat = rcvOff irs ep + tk :=
            diff_addNat tk (by unfold rcvOff at hdb'; omega)
          refine ⟨hr.del_pref, fun _ => ⟨hi, ?_, ?_, ?_, ?_⟩⟩
          · dsimp; rw [hfo]; omega
          · show (diff (ep.rcvNxt.addNat tk) (irs.add 1)).toNat ≤ stream.length + rcvFinOffset ep.state
            rw [hd', hfo]; omega
          · show delivered ++ (ep.recvBuf ++ (seg.data.drop (diff ep.rcvNxt seg.seq).toNat).take tk) =
              stream.take ((diff (ep.rcvNxt.addNat tk) (irs.add 1)).toNat - rcvFinOffset ep.state)
            rw [hd', hfo, Nat.sub_zero, ← List.append_assoc, hdata]
            have hpl : (seg.data.drop (diff ep.rcvNxt seg.seq).toNat).take tk =
                (stream.drop (segOff irs seg + (diff ep.rcvNxt seg.seq).toNat)).take tk := by
              conv => lhs; arg 2; arg 2; rw [hg.payload hnn]
              exact drop_take_sub _ _ _ _ _ htkle
            rw [hpl]
            have hoplus : segOff irs seg + (diff ep.rcvNxt seg.seq).toNat = rcvOff irs ep := by omega
            rw [hoplus]
            have := take_append_slice stream (rcvOff irs ep) (rcvOff irs ep + tk) (by omega) hnb
            have hsub : rcvOff irs ep + tk - rcvOff irs ep = tk := by omega
            rw [hsub] at this; exact this
          · intro hc; dsimp at hc; rw [hfo] at hc; cases hc
      · simp [hir]; exact hr
  · simp [hro]; exact hr

end Tcp

namespace Tcp
open SeqNum

theorem rcvOk_stepUrg {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint}
    (hr : RcvOk irs stream delivered ep) (seg : Segment) :
    RcvOk irs stream delivered (stepUrg ep seg).1 := by
  unfold stepUrg; dsimp only
  repeat first | exact hr | exact rcvOk_congr hr rfl rfl rfl rfl | split

theorem rcvOk_stepFin {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint} {seg : Segment}
    (hsmall : stream.length + 2 < 2 ^ 31)
    (hr : RcvOk irs stream delivered ep) (hg : GoodSeg irs stream seg) (fa us : Bool) :
    RcvOk irs stream delivered (stepFin ep seg fa us).ep := by
  unfold stepFin; dsimp only
  simp only [hg.nosyn, Bool.false_eq_true, ↓reduceIte, UInt32.zero_add]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨⟨hfin, hfseq⟩, hro⟩
    have hsy : stRcvSynced ep.state = true := by revert hro; cases ep.state <;> decide
    have hfo : rcvFinOffset ep.state = 0 := by revert hro; cases ep.state <;> decide
    rcases hr.synced hsy with ⟨hi, _, hrbnd, hdata, _⟩
    rw [hfo, Nat.sub_zero] at hdata
    have hfe := hg.finend hfin
    have hroe : rcvOff irs ep = stream.length := by
      unfold rcvOff; rw [← hfseq]
      have := diff_addNat (a := seg.seq) (base := irs.add 1) seg.data.length (by
        change segOff irs seg + seg.data.length < 2 ^ 32; omega)
      unfold addNat at this; rw [this]
      exact hfe
    have hro1 : (diff (ep.rcvNxt.add 1) (irs.add 1)).toNat = stream.length + 1 := by
      have := diff_addNat (a := ep.rcvNxt) (base := irs.add 1) 1 (by
        change rcvOff irs ep + 1 < 2 ^ 32; omega)
      unfold addNat at this
      have ho : (UInt32.ofNat 1) = (1 : UInt32) := rfl
      rw [ho] at this; rw [this]; change rcvOff irs ep + 1 = _; omega
    have hfo1 : rcvFinOffset (match ep.state with
        | .Established => TcpState.CloseWait
        | .FinWait1 => if ep.finAcked then TcpState.TimeWait else TcpState.Closing
        | .FinWait2 => TcpState.TimeWait
        | other => other) = 1 := by
      cases ep.finAcked <;> revert hro <;> cases ep.state <;> decide
    refine ⟨hr.del_pref, fun _ => ⟨hi, ?_, ?_, ?_, ?_⟩⟩
    · dsimp [rcvOff]; erw [hfo1, hro1]; omega
    · dsimp [rcvOff]; erw [hfo1, hro1]; omega
    · dsimp [rcvOff]; erw [hfo1, hro1, Nat.add_sub_cancel, hdata, hroe]
    · intro _; dsimp [rcvOff]; exact hro1
  · split
    · exact rcvOk_congr hr rfl rfl rfl rfl
    · exact hr

theorem rcvOk_process678 {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint} {seg : Segment}
    (hsmall : stream.length + 2 < 2 ^ 31)
    (hr : RcvOk irs stream delivered ep) (hg : GoodSeg irs stream seg) (fa : Bool) :
    RcvOk irs stream delivered (process678 ep seg fa).ep :=
  rcvOk_stepFin hsmall (rcvOk_stepText hsmall (rcvOk_stepUrg hr seg) hg fa) hg _ _

theorem rcvOk_ackNext {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint}
    (hr : RcvOk irs stream delivered ep) (cr fa : Bool) :
    RcvOk irs stream delivered { ep with state := stAckNext ep.state cr fa } := by
  refine ⟨hr.del_pref, fun hc => ?_⟩
  have hsy : stRcvSynced ep.state = true := by
    dsimp at hc; revert hc cr fa; cases ep.state <;> intro cr fa hc <;> cases cr <;> cases fa <;> trivial
  have hfoe : rcvFinOffset (stAckNext ep.state cr fa) = rcvFinOffset ep.state := by
    clear hc; revert cr fa; cases ep.state <;> decide
  have hs := hr.synced hsy
  dsimp [rcvOff] at hs ⊢
  rw [hfoe]; exact hs

theorem rcvOk_finishAck {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint} {seg : Segment}
    (hsmall : stream.length + 2 < 2 ^ 31)
    (hr : RcvOk irs stream delivered ep) (hg : GoodSeg irs stream seg) (acc : Bool) (sl : UInt32) :
    RcvOk irs stream delivered (finishAck ep seg acc sl).ep := by
  have hr' := rcvOk_ackNext hr ep.closeRequested ep.finAcked
  unfold finishAck; dsimp only
  split; · exact rcvOk_closed hr
  split
  · exact rcvOk_process678 hsmall hr' hg _
  · exact rcvOk_congr hr' rfl rfl rfl rfl

theorem rcvOk_processAckOn {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint} {seg : Segment}
    (hsmall : stream.length + 2 < 2 ^ 31)
    (hr : RcvOk irs stream delivered ep) (hg : GoodSeg irs stream seg) (acc : Bool) (sl : UInt32) :
    RcvOk irs stream delivered (processAckOn ep seg acc sl).ep := by
  have hadv : RcvOk irs stream delivered (advanceAck ep seg.ackNum) :=
    rcvOk_congr hr rfl rfl rfl rfl
  have hfw : RcvOk irs stream delivered (forceWnd (advanceAck ep seg.ackNum) seg) :=
    rcvOk_congr hadv rfl rfl rfl rfl
  have hupd : ∀ e : Endpoint, RcvOk irs stream delivered e →
      RcvOk irs stream delivered (updateWnd e seg) := by
    intro e he; unfold updateWnd; split
    · exact rcvOk_congr he rfl rfl rfl rfl
    · exact he
  unfold processAckOn
  split
  · split
    · have hf := rcvOk_finishAck hsmall hfw hg acc sl
      dsimp only; split <;> exact hf
    · unfold rstReply; cases mkClosedRst seg <;> exact hr
  · split
    · exact rcvOk_congr hr rfl rfl rfl rfl
    · dsimp only
      repeat first
        | exact rcvOk_finishAck hsmall hr hg acc sl
        | exact rcvOk_finishAck hsmall hadv hg acc sl
        | exact rcvOk_finishAck hsmall (hupd _ hr) hg acc sl
        | exact rcvOk_finishAck hsmall (hupd _ hadv) hg acc sl
        | split

theorem rcvOk_backToListen {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint}
    (hr : RcvOk irs stream delivered ep) :
    RcvOk irs stream delivered (backToListen ep).ep := by
  unfold backToListen; dsimp only; split
  · exact rcvOk_closed hr
  · exact rcvOk_unsync hr rfl

theorem rcvOk_handleOtherwise {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint} {seg : Segment}
    (hsmall : stream.length + 2 < 2 ^ 31)
    (hr : RcvOk irs stream delivered ep) (hg : GoodSeg irs stream seg) :
    RcvOk irs stream delivered (handleOtherwise ep seg).ep := by
  have hpao := fun a => rcvOk_processAckOn hsmall hr hg a seg.len
  have hc := rcvOk_closed hr
  have hack : RcvOk irs stream delivered { ep with ackNow := true } :=
    rcvOk_congr hr rfl rfl rfl rfl
  have hbtl := rcvOk_backToListen hr
  unfold handleOtherwise; dsimp only
  generalize segmentAcceptable ep.rcvNxt ep.rcvWnd seg.seq seg.len = acc
  generalize (!acc && !seg.ctl.rst && seg.ctl.ack &&
    decide (diff ep.rcvNxt seg.endSeq ≤ 65535) &&
    (if !ep.synAcked then ackNew ep.sndUna seg.ackNum ep.sndNxt
     else ackIn5961Range ep.sndUna seg.ackNum ep.sndNxt ep.sndMaxWnd)) = salv
  repeat first | exact hr | exact hc | exact hack | exact hbtl | exact hpao acc | split

/-- Main per-segment receiver-safety theorem: delivering any `GoodSeg` to any
    endpoint preserves prefix/`RcvOk` (with `nosyn` excluding spurious resync in
    LISTEN/SYN-SENT). -/
theorem rcvOk_handleSegment {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint}
    {seg : Segment} (iss : SeqNum) (hsmall : stream.length + 2 < 2 ^ 31)
    (hr : RcvOk irs stream delivered ep) (hg : GoodSeg irs stream seg) :
    RcvOk irs stream delivered (handleSegment ep seg iss).ep := by
  have hrst : RcvOk irs stream delivered (rstReply ep seg).ep := by
    unfold rstReply; cases mkClosedRst seg <;> exact hr
  unfold handleSegment
  split; · exact hr
  split; · exact hrst
  cases hst : ep.state with
  | Closed => exact hrst
  | Listen =>
    unfold handleListen; simp only [hg.nosyn, Bool.false_eq_true, ↓reduceIte]
    repeat first | exact hr | exact hrst | split
  | SynSent =>
    have hc := rcvOk_closed hr
    unfold handleSynSent; dsimp only
    simp only [hg.nosyn, Bool.false_eq_true, ↓reduceIte]
    repeat first | exact hr | exact hrst | exact hc | split
  | _ => exact rcvOk_handleOtherwise hsmall hr hg

end Tcp

namespace Tcp
open SeqNum

/-- Bytes extracted by a receive result (for delivered-history ghost). -/
def recvOut (r : TcpResult (List UInt8 × Bool)) : List UInt8 :=
  match r with | .ok (bs, _) => bs | .err _ => []

theorem rcvOk_drop {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint}
    (hr : RcvOk irs stream delivered ep) (hsy : stRcvSynced ep.state = true) (n : Nat) :
    RcvOk irs stream (delivered ++ ep.recvBuf.take n) { ep with recvBuf := ep.recvBuf.drop n } := by
  have hs := hr.synced hsy
  have hpref : delivered ++ ep.recvBuf <+: stream := by
    rw [hs.2.2.2.1]; exact List.take_prefix _ _
  refine ⟨?_, fun _ => ?_⟩
  · have : delivered ++ ep.recvBuf.take n <+: delivered ++ ep.recvBuf :=
      List.prefix_append_right_inj _ |>.mpr (List.take_prefix _ _)
    exact this.trans hpref
  · dsimp [rcvOff] at hs ⊢
    rw [List.append_assoc, List.take_append_drop]
    exact hs

theorem rcvOk_consume {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint}
    (hr : RcvOk irs stream delivered ep) (ol c : Nat) :
    RcvOk irs stream delivered (consumeUrg ep ol c) := by
  unfold consumeUrg; dsimp only
  repeat first | exact hr | exact rcvOk_congr hr rfl rfl rfl rfl | split

theorem rcvOk_maybe {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint}
    (hr : RcvOk irs stream delivered ep) :
    RcvOk irs stream delivered (maybeOpenRcvWnd ep) := by
  unfold maybeOpenRcvWnd; dsimp only
  repeat first | exact hr | exact rcvOk_congr hr rfl rfl rfl rfl | split

theorem rcvOk_handleReceive {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint}
    (hr : RcvOk irs stream delivered ep) (mb : Nat) :
    RcvOk irs stream (delivered ++ recvOut (handleReceive ep mb).2) (handleReceive ep mb).1 := by
  unfold handleReceive
  cases hst : ep.state <;> dsimp only
  all_goals try (simpa [recvOut] using hr)
  all_goals (
    have hsy : stRcvSynced ep.state = true := by simp [hst, stRcvSynced]
    have h1 := rcvOk_consume (rcvOk_drop hr hsy (min mb ep.recvBuf.length))
      ep.recvBuf.length (min mb ep.recvBuf.length)
    have h2 := rcvOk_maybe h1
    rw [hst] at h1 h2
    by_cases hem : ep.recvBuf.isEmpty = true
    · simp only [hem, ↓reduceIte, recvOut, List.append_nil]; exact hr
    · simp only [hem, Bool.false_eq_true, ↓reduceIte, recvOut]
      first | exact h1 | exact h2)

/-- Corollary: any reachable `receive` output from `RcvOk` extends delivered to
    another prefix of stream. Combined inductively with `rcvOk_handleSegment`,
    arbitrary loss/reordering/duplication/retransmission/partial overlap of
    good segments cannot violate in-order non-duplicated prefix delivery. -/
theorem rcvOk_receive_prefix {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint}
    (hr : RcvOk irs stream delivered ep) (mb : Nat) :
    delivered ++ recvOut (handleReceive ep mb).2 <+: stream :=
  (rcvOk_handleReceive hr mb).del_pref

end Tcp

namespace Tcp
open SeqNum

/-- RST segments never advance/corrupt data or FIN; `RcvOk` preserved unconditionally. -/
theorem rcvOk_handleSegment_rst {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint}
    {seg : Segment} (iss : SeqNum) (hr : RcvOk irs stream delivered ep)
    (hrst : seg.ctl.rst = true) :
    RcvOk irs stream delivered (handleSegment ep seg iss).ep := by
  have hc := rcvOk_closed hr
  have hbtl := rcvOk_backToListen hr
  unfold handleSegment
  split; · exact hr
  split; · simp [rstReply, mkClosedRst, hrst]; exact hr
  cases ep.state with
  | Closed => simp [rstReply, mkClosedRst, hrst]; exact hr
  | Listen => simp [handleListen, hrst]; exact hr
  | SynSent =>
    unfold handleSynSent; dsimp only; simp only [hrst, ↓reduceIte]
    repeat first | exact hr | exact hc | split
  | _ =>
    unfold handleOtherwise; dsimp only
    generalize segmentAcceptable ep.rcvNxt ep.rcvWnd seg.seq seg.len = acc
    simp only [hrst, Bool.not_true, Bool.and_false, Bool.false_and, Bool.not_false,
      Bool.and_true, ↓reduceIte]
    repeat first | exact hr | exact hc | exact hbtl | split

/-- Net-level goodness: either a RST or a data/ack/fin `GoodSeg`. -/
def NetGood (irs : SeqNum) (stream : List UInt8) (seg : Segment) : Prop :=
  seg.ctl.rst = true ∨ GoodSeg irs stream seg

theorem rcvOk_handleSegment_net {irs : SeqNum} {stream delivered : List UInt8} {ep : Endpoint}
    {seg : Segment} (iss : SeqNum) (hsmall : stream.length + 2 < 2 ^ 31)
    (hr : RcvOk irs stream delivered ep) (hg : NetGood irs stream seg) :
    RcvOk irs stream delivered (handleSegment ep seg iss).ep := by
  rcases hg with h | h
  · exact rcvOk_handleSegment_rst iss hr h
  · exact rcvOk_handleSegment iss hsmall hr h

end Tcp

namespace Tcp
open SeqNum

def unaOff (iss : SeqNum) (ep : Endpoint) : Nat := (diff ep.sndUna (iss.add 1)).toNat

structure SndOk (iss : SeqNum) (stream : List UInt8) (cgh : Bool) (ep : Endpoint) : Prop where
  alive : ep.state ≠ .Closed →
    ep.synAcked = true ∧ stPreSync ep.state = false ∧ ep.state ≠ .Listen ∧
    (if ep.finAcked then 1 else 0) ≤ unaOff iss ep ∧
    unaOff iss ep + ep.sendBuf.length =
      stream.length + (if ep.finAcked then 1 else 0) ∧
    ep.sendBuf = stream.drop (unaOff iss ep - (if ep.finAcked then 1 else 0)) ∧
    ep.closeRequested = cgh

def NetInv (irs : SeqNum) (stream : List UInt8) (cgh : Bool) (seg : Segment) : Prop :=
  seg.ctl.rst = true ∨
    (GoodSeg irs stream seg ∧
      (cgh = false → seg.ctl.fin = false ∧ segOff irs seg + seg.data.length ≤ stream.length))

theorem netInv_good {irs : SeqNum} {stream : List UInt8} {cgh : Bool} {seg : Segment}
    (hn : NetInv irs stream cgh seg) : NetGood irs stream seg := by
  rcases hn with h | ⟨h, _⟩; exact Or.inl h; exact Or.inr h

theorem rstReply_netInv (irs : SeqNum) (stream : List UInt8) (cgh : Bool)
    (ep : Endpoint) (seg : Segment) :
    ∀ s ∈ (rstReply ep seg).segs, NetInv irs stream cgh s := by
  intro s hs
  cases hr : seg.ctl.rst <;> cases ha : seg.ctl.ack <;> simp [rstReply, mkClosedRst, hr, ha] at hs <;> subst hs <;> exact Or.inl rfl

/-- Challenge/pure ACK from handleOtherwise when alive and Wf. -/
theorem mkAck_netInv {iss : SeqNum} {stream : List UInt8} {cgh : Bool} {ep : Endpoint}
    (hsmall : stream.length + 2 < 2 ^ 31) (hw : Wf ep)
    (hs : SndOk iss stream cgh ep) (hnc : ep.state ≠ .Closed) :
    NetInv iss stream cgh (mkSeg ep ep.sndNxt { ack := true }) := by
  rcases hs.alive hnc with ⟨hsa, _, _, hfale, hub, _, hcre⟩
  have hfacr := (ackInv_of_wf hw hsa).fa_empty
  have hhi := hw.inflight_hi
  simp only [synSpace, finSpace, hsa, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, Nat.zero_add] at hhi
  have hbd : unaOff iss ep + inflightNat ep ≤ stream.length + (if cgh then 1 else 0) := by
    clear hw hs hnc; rw [hcre] at hhi hfacr
    cases cgh <;> cases hfe : ep.finAcked <;> simp_all <;> omega
  clear hw hs hfale hub hcre hfacr hhi; have hcgh1 : (if cgh = true then 1 else 0) ≤ 1 := by cases cgh <;> simp
  have hso : segOff iss (mkSeg ep ep.sndNxt { ack := true }) = unaOff iss ep + inflightNat ep := by
    unfold segOff mkSeg; dsimp only
    have hlt : unaOff iss ep + inflightNat ep < 2 ^ 32 := by omega
    have hdn := diff_addNat (a := ep.sndUna) (base := iss.add 1) (inflightNat ep) hlt
    have ho : UInt32.ofNat (inflightNat ep) = diff ep.sndNxt ep.sndUna := UInt32.ofNat_toNat
    unfold addNat at hdn; rw [ho, add_diff] at hdn; exact hdn
  right; refine ⟨⟨by unfold Segment.WellSized maxPayload mkSeg; simp, rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hso]; simp [mkSeg]; omega
  · intro hc; simp [mkSeg] at hc
  · intro hc; simp [mkSeg] at hc
  · intro hc; simp [mkSeg] at hc
  · intro hcgh; refine ⟨rfl, ?_⟩
    rw [hso]; simp [mkSeg]; simp [hcgh] at hbd; exact hbd

end Tcp

namespace Tcp
open SeqNum

theorem sndOk_closed {iss : SeqNum} {stream : List UInt8} {cgh : Bool} :
    SndOk iss stream cgh closedEndpoint :=
  ⟨by intro hc; exact absurd rfl hc⟩

theorem sndOk_congr {iss : SeqNum} {stream : List UInt8} {cgh : Bool} {e1 e2 : Endpoint}
    (hs : SndOk iss stream cgh e1)
    (hst : e2.state = e1.state) (hsa : e2.synAcked = e1.synAcked)
    (hfa : e2.finAcked = e1.finAcked) (hu : e2.sndUna = e1.sndUna)
    (hsb : e2.sendBuf = e1.sendBuf) (hcr : e2.closeRequested = e1.closeRequested) :
    SndOk iss stream cgh e2 := by
  refine ⟨?_⟩; have ha := hs.alive; unfold unaOff at ha ⊢
  rw [hst, hsa, hfa, hu, hsb, hcr]; exact ha

theorem sndOk_st {iss : SeqNum} {stream : List UInt8} {cgh : Bool} {ep : Endpoint} {st : TcpState}
    (hs : SndOk iss stream cgh ep) (hnc : ep.state ≠ .Closed)
    (hnps : stPreSync st = false) (hnl : st ≠ .Listen) :
    SndOk iss stream cgh { ep with state := st } := by
  rcases hs.alive hnc with ⟨a, _, _, d, e, f, g⟩
  exact ⟨fun _ => ⟨a, hnps, hnl, d, e, f, g⟩⟩

theorem sndOk_advanceAck {iss : SeqNum} {stream : List UInt8} {cgh : Bool} {ep : Endpoint} {ack : SeqNum}
    (hsmall : stream.length + 2 < 2 ^ 31) (hw : Wf ep)
    (hs : SndOk iss stream cgh ep) (hnc : ep.state ≠ .Closed)
    (han : ackNew ep.sndUna ack ep.sndNxt = true) :
    SndOk iss stream cgh (advanceAck ep ack) := by
  rcases hs.alive hnc with ⟨hsa, hps, hnl, hfale, hub, hsb, hcre⟩
  obtain ⟨hsum, hpos⟩ := ackNew_diff_add hw han
  have hhi := hw.inflight_hi
  have hfacr := (ackInv_of_wf hw hsa).fa_empty
  simp only [synSpace, finSpace, hsa, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, Nat.zero_add] at hhi
  have hfa : ep.finAcked = false := by
    cases hfe : ep.finAcked with
    | false => rfl
    | true =>
      exfalso; have hem := (hfacr hfe).1; rw [hfe, hem] at hhi; simp at hhi; omega
  have hfsp : (if (ep.closeRequested && !ep.finAcked) = true then 1 else 0) ≤ 1 := by
    cases ep.closeRequested <;> cases ep.finAcked <;> simp
  have huo' : (diff ack (iss.add 1)).toNat = unaOff iss ep + (diff ack ep.sndUna).toNat := by
    have hlt : unaOff iss ep + (diff ack ep.sndUna).toNat < 2 ^ 32 := by
      rw [hfa] at hub; simp at hub; omega
    have hdn := diff_addNat (a := ep.sndUna) (base := iss.add 1) (diff ack ep.sndUna).toNat hlt
    have ho : UInt32.ofNat (diff ack ep.sndUna).toNat = diff ack ep.sndUna := UInt32.ofNat_toNat
    unfold addNat at hdn; rw [ho, add_diff] at hdn; exact hdn
  refine ⟨fun _ => ?_⟩
  unfold advanceAck unaOff at *
  dsimp only
  simp only [hsa, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero,
    Bool.true_or, hfa, Bool.false_or, huo'] at *
  refine ⟨trivial, hps, hnl, ?_, ?_, ?_, hcre⟩
  · cases hc : decide ((diff ack ep.sndUna).toNat > ep.sendBuf.length) <;> simp <;> omega
  · rw [List.length_drop]
    cases hc : decide ((diff ack ep.sndUna).toNat > ep.sendBuf.length) with
    | false => simp at hc ⊢; omega
    | true =>
      simp at hc ⊢
      have : (diff ack ep.sndUna).toNat = ep.sendBuf.length + 1 := by
        cases hcr2 : ep.closeRequested <;> simp [hcr2] at hhi <;> omega
      omega
  · rw [hsb, List.drop_drop]
    have hlen : (stream.drop (diff ep.sndUna (iss.add 1)).toNat).length = ep.sendBuf.length := by
      rw [← hsb]
    rw [hlen]
    cases hc : decide ((diff ack ep.sndUna).toNat > ep.sendBuf.length) with
    | false =>
      simp at hc ⊢
      have : min (diff ack ep.sndUna).toNat ep.sendBuf.length = (diff ack ep.sndUna).toNat := by omega
      rw [this]
    | true =>
      simp at hc ⊢
      have heq1 : (diff ack ep.sndUna).toNat = ep.sendBuf.length + 1 := by
        cases hcr2 : ep.closeRequested <;> simp [hcr2] at hhi <;> omega
      have : (diff ep.sndUna (iss.add 1)).toNat + min (diff ack ep.sndUna).toNat ep.sendBuf.length =
        (diff ep.sndUna (iss.add 1)).toNat + (diff ack ep.sndUna).toNat - 1 := by omega
      rw [this]

/-- Pair lemma: 678 emits no segments and preserves SndOk for live ep. -/
theorem sndOk_678 {iss : SeqNum} {stream : List UInt8} {cgh : Bool} {ep : Endpoint}
    (hs : SndOk iss stream cgh ep) (hnc : ep.state ≠ .Closed) (seg : Segment) (fa : Bool) :
    SndOk iss stream cgh (process678 ep seg fa).ep ∧ (process678 ep seg fa).segs = [] := by
  have h1 : SndOk iss stream cgh (stepUrg ep seg).1 ∧ (stepUrg ep seg).1.state ≠ .Closed := by
    unfold stepUrg; dsimp only
    repeat first | exact ⟨hs, hnc⟩ | exact ⟨sndOk_congr hs rfl rfl rfl rfl rfl rfl, hnc⟩ | split
  have h2 : SndOk iss stream cgh (stepText (stepUrg ep seg).1 seg fa).1 ∧
      (stepText (stepUrg ep seg).1 seg fa).1.state ≠ .Closed := by
    generalize (stepUrg ep seg).1 = e1 at h1 ⊢
    unfold stepText; dsimp only
    generalize (if seg.ctl.syn then (1 : UInt32) else 0) = so
    repeat first | exact h1 | exact ⟨sndOk_congr h1.1 rfl rfl rfl rfl rfl rfl, h1.2⟩ | split
  unfold process678; dsimp only
  generalize (stepText (stepUrg ep seg).1 seg fa).2 = fa2
  generalize (stepUrg ep seg).2 = us
  generalize (stepText (stepUrg ep seg).1 seg fa).1 = e2 at h2 ⊢
  rcases h2 with ⟨hs2, hnc2⟩
  have hps2 := (hs2.alive hnc2).2.1
  have hnl2 := (hs2.alive hnc2).2.2.1
  unfold stepFin; dsimp only
  generalize (if seg.ctl.syn then (1 : UInt32) else 0) = so
  split
  · refine ⟨sndOk_congr (sndOk_st hs2 hnc2
      (st := match e2.state with
        | .Established => TcpState.CloseWait
        | .FinWait1 => if e2.finAcked then TcpState.TimeWait else TcpState.Closing
        | .FinWait2 => TcpState.TimeWait
        | other => other) ?_ ?_) rfl rfl rfl rfl rfl rfl, rfl⟩
    · cases e2.finAcked <;> revert hps2 <;> cases e2.state <;> decide
    · cases e2.finAcked <;> revert hnl2 <;> cases e2.state <;> decide
  · split
    · exact ⟨sndOk_congr hs2 rfl rfl rfl rfl rfl rfl, rfl⟩
    · exact ⟨hs2, rfl⟩

theorem sndOk_handleSegment {iss : SeqNum} {stream : List UInt8} {cgh : Bool} {ep : Endpoint}
    (seg : Segment) (issIn : SeqNum) (hsmall : stream.length + 2 < 2 ^ 31) (hw : Wf ep)
    (hs : SndOk iss stream cgh ep) :
    SndOk iss stream cgh (handleSegment ep seg issIn).ep ∧
    ∀ so ∈ (handleSegment ep seg issIn).segs, NetInv iss stream cgh so := by
  have hni : ∀ so ∈ ([] : List Segment), NetInv iss stream cgh so := by intro so hm; cases hm
  have hrst := rstReply_netInv iss stream cgh ep seg
  have hrstE : SndOk iss stream cgh (rstReply ep seg).ep := by
    unfold rstReply; cases mkClosedRst seg <;> exact hs
  unfold handleSegment
  split; · exact ⟨hs, hni⟩
  split; · exact ⟨hrstE, hrst⟩
  have hgo : ep.state ≠ .Closed →
      SndOk iss stream cgh (handleOtherwise ep seg).ep ∧
      ∀ so ∈ (handleOtherwise ep seg).segs, NetInv iss stream cgh so := by
    intro hnc
    have hal := hs.alive hnc
    have hsa := hal.1
    have hnsr : (ep.state == .SynReceived) = false := by
      have hp := hal.2.1; revert hp; cases ep.state <;> decide
    have hack : SndOk iss stream cgh { ep with ackNow := true } :=
      sndOk_congr hs rfl rfl rfl rfl rfl rfl
    have hca : ∀ so ∈ [mkSeg ep ep.sndNxt { ack := true }], NetInv iss stream cgh so := by
      intro so hm; simp at hm; subst hm; exact mkAck_netInv hsmall hw hs hnc
    have hpao : ∀ a sl,
        SndOk iss stream cgh (processAckOn ep seg a sl).ep ∧
        ∀ so ∈ (processAckOn ep seg a sl).segs, NetInv iss stream cgh so := by
      intro a sl
      unfold processAckOn
      split; · rename_i hc; simp [hsa] at hc
      split; · exact ⟨hack, hni⟩
      have hupd : ∀ e : Endpoint, SndOk iss stream cgh e ∧ e.state ≠ .Closed →
          SndOk iss stream cgh (updateWnd e seg) ∧ (updateWnd e seg).state ≠ .Closed := by
        intro e ⟨hse, hce⟩; unfold updateWnd; split
        · exact ⟨sndOk_congr hse rfl rfl rfl rfl rfl rfl, hce⟩
        · exact ⟨hse, hce⟩
      have h1 : ∃ e1, e1 = (if ackNew ep.sndUna seg.ackNum ep.sndNxt then advanceAck ep seg.ackNum else ep) ∧
          SndOk iss stream cgh e1 ∧ e1.state ≠ .Closed := by
        split
        · rename_i han; exact ⟨_, rfl, sndOk_advanceAck hsmall hw hs hnc han, hnc⟩
        · exact ⟨_, rfl, hs, hnc⟩
      rcases h1 with ⟨e1, he1, hs1, hc1⟩
      dsimp only; rw [← he1]
      have h2 : ∃ e2, e2 = (if ackValid e1.sndUna seg.ackNum e1.sndNxt then updateWnd e1 seg else e1) ∧
          SndOk iss stream cgh e2 ∧ e2.state ≠ .Closed := by
        split
        · exact ⟨_, rfl, hupd e1 ⟨hs1, hc1⟩⟩
        · exact ⟨_, rfl, hs1, hc1⟩
      rcases h2 with ⟨e2, he2, hs2, hc2⟩
      rw [← he2]
      have hps2 := (hs2.alive hc2).2.1
      have hnl2 := (hs2.alive hc2).2.2.1
      have hs3 : SndOk iss stream cgh { e2 with state := stAckNext e2.state e2.closeRequested e2.finAcked } := by
        refine sndOk_st hs2 hc2 ?_ ?_
        · cases e2.closeRequested <;> cases e2.finAcked <;> revert hps2 <;> cases e2.state <;> decide
        · cases e2.closeRequested <;> cases e2.finAcked <;> revert hnl2 <;> cases e2.state <;> decide
      have hc3 : ({ e2 with state := stAckNext e2.state e2.closeRequested e2.finAcked } : Endpoint).state ≠ .Closed := by
        dsimp; cases e2.closeRequested <;> cases e2.finAcked <;> revert hc2 <;> cases e2.state <;> decide
      unfold finishAck; dsimp only
      split; · exact ⟨sndOk_closed, hni⟩
      split
      · have h678 := sndOk_678 hs3 hc3 seg (sl != 0)
        refine ⟨h678.1, ?_⟩; rw [h678.2]; exact hni
      · exact ⟨sndOk_congr hs3 rfl rfl rfl rfl rfl rfl, hni⟩
    unfold handleOtherwise; dsimp only
    generalize segmentAcceptable ep.rcvNxt ep.rcvWnd seg.seq seg.len = acc
    generalize (!acc && !seg.ctl.rst && seg.ctl.ack &&
      decide (diff ep.rcvNxt seg.endSeq ≤ 65535) &&
      (if !ep.synAcked then ackNew ep.sndUna seg.ackNum ep.sndNxt
       else ackIn5961Range ep.sndUna seg.ackNum ep.sndNxt ep.sndMaxWnd)) = salv
    simp only [hnsr, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hnsr' : ep.state ≠ .SynReceived := by simpa using hnsr
    repeat first
      | exact ⟨hs, hni⟩
      | exact ⟨hack, hni⟩
      | exact ⟨sndOk_closed, hni⟩
      | exact ⟨hs, hca⟩
      | exact hpao acc seg.len
      | (exfalso; apply hnsr'; assumption)
      | split
  cases hst : ep.state with
  | Closed => exact ⟨hrstE, hrst⟩
  | Listen => exfalso; exact (hs.alive (by simp [hst])).2.2.1 hst
  | SynSent =>
    exfalso; have := (hs.alive (by simp [hst])).2.1; simp [hst, stPreSync] at this
  | _ => exact hgo (by simp [hst])

end Tcp

namespace Tcp
open SeqNum

theorem sndOk_pollOutput {iss : SeqNum} {stream : List UInt8} {cgh : Bool}
    {ep ep' : Endpoint} {seg : Segment}
    (hsmall : stream.length + 2 < 2 ^ 31) (hw : Wf ep) (hs : SndOk iss stream cgh ep)
    (hp : pollOutput ep = some (ep', seg)) :
    SndOk iss stream cgh ep' ∧ NetInv iss stream cgh seg := by
  unfold pollOutput at hp
  by_cases hco : stateCanOutput ep.state = true
  · have hnc : ep.state ≠ .Closed := by intro hc; simp [hc, stateCanOutput] at hco
    rcases hs.alive hnc with ⟨hsa, _, _, hfale, hub, hsb, hcre⟩
    simp only [hco, hsa, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Nat.not_lt_zero, Nat.sub_zero, Nat.zero_add] at hp
    have hinf : (diff ep.sndNxt ep.sndUna).toNat = inflightNat ep := rfl
    rw [hinf] at hp
    generalize hdae : pollDataAmt ep (inflightNat ep) 0 = da at hp
    generalize hfpe : (ep.closeRequested && !ep.finAcked && (true || (ep.sendBuf.length == 0)) &&
      (inflightNat ep + da == ep.sendBuf.length)) = fp at hp
    by_cases hsend : (decide (da > 0) || fp) = true
    · rw [ite_eq_left hsend] at hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      refine ⟨?_, ?_⟩
      · rw [← hp.1]; exact sndOk_congr hs rfl hsa.symm rfl rfl rfl rfl
      · have hfa : ep.finAcked = false := by
          cases hfe : ep.finAcked with
          | false => rfl
          | true =>
            exfalso
            have hem := hw.finAcked_empty hfe
            have hdal : da ≤ ep.sendBuf.length - (inflightNat ep - 0) :=
              hdae ▸ pollDataAmt_le ep _ _
            have hdz : da = 0 := by rw [hem] at hdal; simp at hdal; exact hdal
            have hfpt : fp = true := by simp [hdz] at hsend; exact hsend
            rw [hfpt] at hfpe; simp [hfe] at hfpe
        simp [hfa] at hub hsb hfpe
        have hdal : da ≤ ep.sendBuf.length - inflightNat ep := by
          have := hdae ▸ pollDataAmt_le ep (inflightNat ep) 0; simpa using this
        have hifle : inflightNat ep ≤ ep.sendBuf.length := by
          cases hfp : fp with
          | false => have : da > 0 := by simp [hfp] at hsend; exact hsend
                     omega
          | true => rw [hfp] at hfpe; simp at hfpe; omega
        have hws : da ≤ maxPayload := by
          have hmss := hw.mss_bound
          have : da ≤ max 1 ep.sndMss.toNat := by
            rw [← hdae]; unfold pollDataAmt; dsimp only
            split; · omega
            split; · omega
            split; · omega
            omega
          unfold maxPayload; omega
        have hclen : ((ep.sendBuf.drop (inflightNat ep)).take da).length = da := by
          rw [List.length_take, List.length_drop]; omega
        have hso : segOff iss seg = unaOff iss ep + inflightNat ep := by
          rw [← hp.2]; unfold segOff mkSeg; dsimp only
          have hlt : unaOff iss ep + inflightNat ep < 2 ^ 32 := by omega
          have hdn := diff_addNat (a := ep.sndUna) (base := iss.add 1) (inflightNat ep) hlt
          have ho : UInt32.ofNat (inflightNat ep) = diff ep.sndNxt ep.sndUna := UInt32.ofNat_toNat
          unfold addNat at hdn; rw [ho, add_diff] at hdn; exact hdn
        have hsdat : seg.data = (ep.sendBuf.drop (inflightNat ep)).take da := by
          rw [← hp.2]; rfl
        have hsfin : seg.ctl.fin = fp := by rw [← hp.2]; rfl
        right
        refine ⟨⟨?_, by rw [← hp.2]; rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
        · unfold Segment.WellSized; rw [hsdat, hclen]; exact hws
        · rw [hso, hsdat, hclen, hsfin]; cases fp <;> simp <;> omega
        · intro _; rw [hso, hsdat, hclen]; omega
        · intro _; rw [hsdat, hclen, hso, hsb, List.drop_drop]
        · intro hf; rw [hsfin] at hf; rw [hf] at hfpe; simp at hfpe
          rw [hso, hsdat, hclen]; omega
        · intro hcgh; refine ⟨?_, ?_⟩
          · rw [hsfin]; rw [← hfpe, hcre, hcgh]; rfl
          · rw [hso, hsdat, hclen]; omega
    · rw [ite_eq_right hsend] at hp
      split at hp
      · simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rw [← hp.1, ← hp.2]
        exact ⟨sndOk_congr hs rfl hsa.symm rfl rfl rfl rfl, mkAck_netInv hsmall hw hs hnc⟩
      · cases hp
  · simp [hco] at hp

end Tcp

namespace Tcp
open SeqNum

theorem mkRetx_netInv {iss : SeqNum} {stream : List UInt8} {cgh : Bool}
    {ep : Endpoint} {seg : Segment} (hw : Wf ep)
    (hs : SndOk iss stream cgh ep) (hm : mkRetransmit ep = some seg) :
    NetInv iss stream cgh seg := by
  have hnc : ep.state ≠ .Closed := by
    intro hc; unfold mkRetransmit at hm; simp [hc, stateCanOutput] at hm
  rcases hs.alive hnc with ⟨hsa, hps, _, _, hub, hsb, hcre⟩
  have hnss : (ep.state == .SynSent) = false := by
    cases h : ep.state <;> simp [h, stPreSync] at hps ⊢
  unfold mkRetransmit at hm
  simp only [hnss, Bool.false_eq_true, ↓reduceIte, hsa, Bool.not_true] at hm
  split at hm; · cases hm
  have hnz : inflightNat ep ≠ 0 := by
    intro hz; unfold inflightNat at hz; rw [hz] at hm; simp at hm
  have hnzt : ((diff ep.sndNxt ep.sndUna).toNat == 0) = false := by
    unfold inflightNat at hnz; cases hc : ((diff ep.sndNxt ep.sndUna).toNat == 0) with
    | false => rfl
    | true => simp at hc; exact absurd hc hnz
  simp only [hnzt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm
  subst hm
  have hfa : ep.finAcked = false := by
    cases hfe : ep.finAcked with
    | false => rfl
    | true =>
      exfalso; have hem := hw.finAcked_empty hfe; have hhi := hw.inflight_hi
      simp [synSpace, finSpace, hsa, hfe, hem] at hhi; omega
  simp [hfa] at hub hsb
  have hclen : ∀ da, da ≤ ep.sendBuf.length → (ep.sendBuf.take da).length = da := by
    intro da hd; rw [List.length_take]; omega
  have hdale : min (min (diff ep.sndNxt ep.sndUna).toNat ep.sendBuf.length) (max 1 ep.sndMss.toNat)
      ≤ ep.sendBuf.length := Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  have hso : segOff iss (mkSeg ep ep.sndUna { ack := true, psh := (min (min (diff ep.sndNxt ep.sndUna).toNat ep.sendBuf.length) (max 1 ep.sndMss.toNat) > 0 && min (min (diff ep.sndNxt ep.sndUna).toNat ep.sendBuf.length) (max 1 ep.sndMss.toNat) == ep.sendBuf.length), fin := (ep.closeRequested && !ep.finAcked && min (min (diff ep.sndNxt ep.sndUna).toNat ep.sendBuf.length) (max 1 ep.sndMss.toNat) == ep.sendBuf.length && (diff ep.sndNxt ep.sndUna).toNat == ep.sendBuf.length + 1) } (ep.sendBuf.take (min (min (diff ep.sndNxt ep.sndUna).toNat ep.sendBuf.length) (max 1 ep.sndMss.toNat)))) = unaOff iss ep := rfl
  generalize hdae : min (min (diff ep.sndNxt ep.sndUna).toNat ep.sendBuf.length) (max 1 ep.sndMss.toNat) = da at *
  generalize hfbe : (ep.closeRequested && !ep.finAcked && da == ep.sendBuf.length &&
      (diff ep.sndNxt ep.sndUna).toNat == ep.sendBuf.length + 1) = fb at *
  right; refine ⟨⟨?_, rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold Segment.WellSized; dsimp only [mkSeg]; rw [hclen da hdale]
    have hmss := hw.mss_bound; unfold maxPayload; omega
  · rw [hso]; dsimp only [mkSeg]; rw [hclen da hdale]; cases fb <;> simp <;> omega
  · intro _; rw [hso]; dsimp only [mkSeg]; rw [hclen da hdale]; omega
  · intro _; rw [hso]; dsimp only [mkSeg]; rw [hclen da hdale, hsb]
  · intro hf; change fb = true at hf; rw [hf] at hfbe; simp [Bool.and_eq_true, beq_iff_eq] at hfbe
    rw [hso]; dsimp only [mkSeg]; rw [hclen da hdale]; omega
  · intro hcgh; refine ⟨?_, ?_⟩
    · show fb = false; rw [← hfbe, hcre, hcgh]; rfl
    · rw [hso]; dsimp only [mkSeg]; rw [hclen da hdale]; omega

theorem sndOk_handleTimeout {iss : SeqNum} {stream : List UInt8} {cgh : Bool}
    {ep : Endpoint} (tk : TimeoutKind) (hw : Wf ep) (hs : SndOk iss stream cgh ep) :
    SndOk iss stream cgh (handleTimeout ep tk).ep ∧
      ∀ s ∈ (handleTimeout ep tk).segs, NetInv iss stream cgh s := by
  have h1 : SndOk iss stream cgh { ep with ackNow := false } :=
    sndOk_congr hs rfl rfl rfl rfl rfl rfl
  have h2 : SndOk iss stream cgh { ep with swsOverride := true } :=
    sndOk_congr hs rfl rfl rfl rfl rfl rfl
  have hem : ∀ s : Segment, s ∈ ([] : List Segment) → NetInv iss stream cgh s := by intro s hm; cases hm
  have hmrok : SndOk iss stream cgh (match mkRetransmit ep with
      | some s => ({ ep := { ep with ackNow := false }, segs := [s] } : ProcessResult)
      | none => { ep }).ep ∧
      ∀ s ∈ (match mkRetransmit ep with
      | some s => ({ ep := { ep with ackNow := false }, segs := [s] } : ProcessResult)
      | none => { ep }).segs, NetInv iss stream cgh s := by
    cases hmk : mkRetransmit ep with
    | none => exact ⟨hs, hem⟩
    | some sg => refine ⟨h1, ?_⟩; intro s hsm; simp at hsm; subst hsm; exact mkRetx_netInv hw hs hmk
  unfold handleTimeout
  cases tk <;> dsimp only <;>
    repeat first | exact ⟨hs, hem⟩ | exact ⟨sndOk_closed, hem⟩ | exact ⟨h2, hem⟩ | exact hmrok | split

end Tcp

namespace Tcp
open SeqNum

theorem rcvOk_pollOutput {irs : SeqNum} {stream delivered : List UInt8}
    {ep ep' : Endpoint} {seg : Segment}
    (hr : RcvOk irs stream delivered ep) (hp : pollOutput ep = some (ep', seg)) :
    RcvOk irs stream delivered ep' := by
  unfold pollOutput at hp
  by_cases hco : stateCanOutput ep.state = true
  · simp only [hco, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
    generalize (if ep.synAcked = true then 0 else 1) = so at hp
    by_cases hbad : (diff ep.sndNxt ep.sndUna).toNat < so
    · rw [ite_eq_left hbad] at hp; cases hp
    · rw [ite_eq_right hbad] at hp
      generalize pollDataAmt ep _ so = da at hp
      split at hp
      · simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rw [← hp.1]; exact rcvOk_congr hr rfl rfl rfl rfl
      · split at hp
        · simp only [Option.some.injEq, Prod.mk.injEq] at hp
          rw [← hp.1]; exact rcvOk_congr hr rfl rfl rfl rfl
        · cases hp
  · simp [hco] at hp

theorem rcvOk_handleTimeout {irs : SeqNum} {stream delivered : List UInt8}
    {ep : Endpoint} (hr : RcvOk irs stream delivered ep) (tk : TimeoutKind) :
    RcvOk irs stream delivered (handleTimeout ep tk).ep := by
  have h1 : RcvOk irs stream delivered { ep with ackNow := false } := rcvOk_congr hr rfl rfl rfl rfl
  have h2 : RcvOk irs stream delivered { ep with swsOverride := true } := rcvOk_congr hr rfl rfl rfl rfl
  have hc := rcvOk_closed hr
  have hmr : RcvOk irs stream delivered (match mkRetransmit ep with
      | some s => ({ ep := { ep with ackNow := false }, segs := [s] } : ProcessResult)
      | none => { ep }).ep := by cases mkRetransmit ep with | none => exact hr | some _ => exact h1
  unfold handleTimeout; cases tk <;> dsimp only <;>
    repeat first | exact hr | exact hc | exact h2 | exact hmr | split

end Tcp

namespace Tcp

/-- One-direction delivery configuration with ghost `delivered` at B.
    Reverse-direction traffic into A is modeled adversarially (any segment in
    `ackA`), capturing B's acks/window updates as well as noise/spurious acks. -/
structure StreamCfg where
  a         : Endpoint
  b         : Endpoint
  aToB      : List Segment
  delivered : List UInt8

inductive StreamStep : StreamCfg → StreamCfg → Prop where
  | ackA (c : StreamCfg) (seg : Segment) (iss : SeqNum) :
      StreamStep c { c with a := (handleSegment c.a seg iss).ep,
                            aToB := c.aToB ++ (handleSegment c.a seg iss).segs }
  | deliverB (c : StreamCfg) (pre post : List Segment) (seg : Segment) (iss : SeqNum)
      (hm : c.aToB = pre ++ seg :: post) :
      StreamStep c { c with b := (handleSegment c.b seg iss).ep, aToB := pre ++ post }
  | transmitA (c : StreamCfg) (ep' : Endpoint) (seg : Segment)
      (hp : pollOutput c.a = some (ep', seg)) :
      StreamStep c { c with a := ep', aToB := c.aToB ++ [seg] }
  | timeoutA (c : StreamCfg) (tk : TimeoutKind) :
      StreamStep c { c with a := (handleTimeout c.a tk).ep,
                            aToB := c.aToB ++ (handleTimeout c.a tk).segs }
  | transmitB (c : StreamCfg) (ep' : Endpoint) (seg : Segment)
      (hp : pollOutput c.b = some (ep', seg)) :
      StreamStep c { c with b := ep' }
  | timeoutB (c : StreamCfg) (tk : TimeoutKind) :
      StreamStep c { c with b := (handleTimeout c.b tk).ep }
  | recvB (c : StreamCfg) (mb : Nat) :
      StreamStep c { c with b := (handleReceive c.b mb).1,
                            delivered := c.delivered ++ recvOut (handleReceive c.b mb).2 }
  | drop (c : StreamCfg) (pre post : List Segment) (seg : Segment)
      (hm : c.aToB = pre ++ seg :: post) :
      StreamStep c { c with aToB := pre ++ post }
  | dup (c : StreamCfg) (seg : Segment) (hm : seg ∈ c.aToB) :
      StreamStep c { c with aToB := seg :: c.aToB }

inductive StreamReach : StreamCfg → StreamCfg → Prop where
  | refl (c : StreamCfg) : StreamReach c c
  | tail {c1 c2 c3 : StreamCfg} : StreamReach c1 c2 → StreamStep c2 c3 → StreamReach c1 c3

structure StreamInv (iss : SeqNum) (stream : List UInt8) (cgh : Bool) (c : StreamCfg) : Prop where
  wfa : Wf c.a
  wfb : Wf c.b
  snd : SndOk iss stream cgh c.a
  rcv : RcvOk iss stream c.delivered c.b
  net : ∀ s ∈ c.aToB, NetInv iss stream cgh s

theorem streamInv_step {iss : SeqNum} {stream : List UInt8} {cgh : Bool} {c c' : StreamCfg}
    (hsmall : stream.length + 2 < 2 ^ 31) (hi : StreamInv iss stream cgh c)
    (hs : StreamStep c c') : StreamInv iss stream cgh c' := by
  cases hs with
  | ackA seg issIn =>
    have ho := sndOk_handleSegment seg issIn hsmall hi.wfa hi.snd
    refine ⟨wf_handleSegment hi.wfa seg issIn, hi.wfb, ho.1, hi.rcv, ?_⟩
    intro s hm; rw [List.mem_append] at hm
    rcases hm with hm | hm; exact hi.net s hm; exact ho.2 s hm
  | deliverB pre post seg issIn hm =>
    have hmem : seg ∈ c.aToB := by rw [hm]; simp
    refine ⟨hi.wfa, wf_handleSegment hi.wfb seg issIn, hi.snd,
      rcvOk_handleSegment_net issIn hsmall hi.rcv (netInv_good (hi.net seg hmem)), ?_⟩
    intro s hs'; apply hi.net; rw [hm]
    rw [List.mem_append] at hs' ⊢
    rcases hs' with h | h; exact Or.inl h; exact Or.inr (List.mem_cons_of_mem _ h)
  | transmitA ep' seg hp =>
    have ho := sndOk_pollOutput hsmall hi.wfa hi.snd hp
    refine ⟨wf_pollOutput hi.wfa hp, hi.wfb, ho.1, hi.rcv, ?_⟩
    intro s hm; rw [List.mem_append] at hm
    rcases hm with hm | hm; exact hi.net s hm
    simp at hm; subst hm; exact ho.2
  | timeoutA tk =>
    have ho := sndOk_handleTimeout tk hi.wfa hi.snd
    refine ⟨wf_handleTimeout hi.wfa tk, hi.wfb, ho.1, hi.rcv, ?_⟩
    intro s hm; rw [List.mem_append] at hm
    rcases hm with hm | hm; exact hi.net s hm; exact ho.2 s hm
  | transmitB ep' seg hp =>
    exact ⟨hi.wfa, wf_pollOutput hi.wfb hp, hi.snd, rcvOk_pollOutput hi.rcv hp, hi.net⟩
  | timeoutB tk =>
    exact ⟨hi.wfa, wf_handleTimeout hi.wfb tk, hi.snd, rcvOk_handleTimeout hi.rcv tk, hi.net⟩
  | recvB mb =>
    exact ⟨hi.wfa, wf_handleReceive hi.wfb mb, hi.snd, rcvOk_handleReceive hi.rcv mb, hi.net⟩
  | drop pre post seg hm =>
    refine ⟨hi.wfa, hi.wfb, hi.snd, hi.rcv, ?_⟩
    intro s hs'; apply hi.net; rw [hm]
    rw [List.mem_append] at hs' ⊢
    rcases hs' with h | h; exact Or.inl h; exact Or.inr (List.mem_cons_of_mem _ h)
  | dup seg hm =>
    refine ⟨hi.wfa, hi.wfb, hi.snd, hi.rcv, ?_⟩
    intro s hs'; rcases List.mem_cons.mp hs' with rfl | h
    · exact hi.net s hm
    · exact hi.net s h

/-- **End-to-end prefix safety / reliable ordered delivery**: starting from
    any synchronized configuration of `stream`, after arbitrarily interleaved
    transmissions, loss/dup/reorder, deliveries to B, receives at B, and
    adversarial ACKs/resets to A, B's `delivered` history is a prefix of A's
    sent `stream` (no corruption, gaps, reordering, or duplicate delivery). -/
theorem stream_prefix_safety {iss : SeqNum} {stream : List UInt8} {cgh : Bool}
    {c c' : StreamCfg} (hsmall : stream.length + 2 < 2 ^ 31)
    (hi : StreamInv iss stream cgh c) (hr : StreamReach c c') :
    c'.delivered <+: stream := by
  have hinv : StreamInv iss stream cgh c' := by
    induction hr with
    | refl => exact hi
    | tail _ hst ih => exact streamInv_step hsmall ih hst
  exact hinv.rcv.del_pref

end Tcp

namespace Tcp
open SeqNum

/-- Non-vacuity / initial conditions after handshake + SEND: established endpoints
    with `a.sendBuf = stream` and no unacked/buffered data satisfy `StreamInv`. -/
theorem streamInv_established {iss : SeqNum} {stream : List UInt8} {a b : Endpoint}
    (hwa : Wf a) (hwb : Wf b)
    (hsta : a.state = .Established) (hsaa : a.synAcked = true)
    (hua : a.sndUna = iss.add 1) (hsba : a.sendBuf = stream)
    (hstb : b.state = .Established) (hirsb : b.irs = iss)
    (hrnb : b.rcvNxt = iss.add 1) (hrbb : b.recvBuf = []) :
    StreamInv iss stream false ⟨a, b, [], []⟩ := by
  have hcra : a.closeRequested = false := hwa.no_close_req (by simp [hsta, stNoClose])
  have hfaa : a.finAcked = false := by rw [hwa.finAcked_eq, hsta]; rfl
  have huoa : unaOff iss a = 0 := by unfold unaOff; rw [hua, diff_self]; rfl
  have hrob : rcvOff iss b = 0 := by unfold rcvOff; rw [hrnb, diff_self]; rfl
  refine ⟨hwa, hwb, ⟨fun _ => ?_⟩, ⟨List.nil_prefix, fun _ => ?_⟩, by intro s hs; cases hs⟩
  · dsimp only
    refine ⟨hsaa, by simp [hsta, stPreSync], by simp [hsta], ?_, ?_, ?_, hcra⟩
    · rw [hfaa]; simp
    · rw [huoa, hsba, hfaa]; simp
    · rw [huoa, hsba, hfaa]; simp
  · dsimp only
    have hfob : rcvFinOffset b.state = 0 := by rw [hstb]; rfl
    rw [hfob, hrob, hrbb]
    exact ⟨hirsb, Nat.le_refl _, Nat.zero_le _, rfl, by intro hc; cases hc⟩

end Tcp
