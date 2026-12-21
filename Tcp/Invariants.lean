import Tcp.State

/-!
# Endpoint and System Well-Formedness Invariants

Defines the 16-field single-endpoint invariant `Wf` (buffer/window capacity
bounds, MSS bound, `synSpace ≤ inflightNat ≤ synSpace + sendBuf.length + finSpace`,
and coherence between `TcpState` and `synAcked`/`closeRequested`/`finAcked`),
and proves it is preserved unconditionally by every user call, timeout,
`pollOutput`, `handleSegment` (for arbitrary incoming segments), and
`SystemStep`. Concludes `reachable_una_le_nxt` for all states reachable from `{}`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Tcp

open SeqNum

def hasSyn : TcpState → Bool
  | .Closed | .Listen => false
  | _ => true

def stClosed : TcpState → Bool
  | .FinWait1 | .FinWait2 | .Closing | .LastAck | .TimeWait => true
  | _ => false

def stFinAck : TcpState → Bool
  | .FinWait2 | .TimeWait => true
  | _ => false

def stPreRecv : TcpState → Bool
  | .Closed | .Listen | .SynSent | .SynReceived => true
  | _ => false

def stPreSync : TcpState → Bool
  | .SynSent | .SynReceived => true
  | _ => false

def stNoClose : TcpState → Bool
  | .Closed | .Listen | .SynSent | .Established | .CloseWait => true
  | _ => false

def synSpace (ep : Endpoint) : Nat := if hasSyn ep.state && !ep.synAcked then 1 else 0
def finSpace (ep : Endpoint) : Nat := if ep.closeRequested && !ep.finAcked then 1 else 0
def inflightNat (ep : Endpoint) : Nat := (diff ep.sndNxt ep.sndUna).toNat

/-- Single-endpoint well-formedness: buffer/window bounds, monotonic unacked
    range `una ≤ nxt ≤ una + syn + data + fin`, and coherence between protocol
    state and deferred `synAcked`/`closeRequested`/`finAcked` flags. -/
structure Wf (ep : Endpoint) : Prop where
  sndBuf_cap    : ep.sendBuf.length ≤ ep.sndBufCap
  sndCap_bound  : ep.sndBufCap ≤ maxSndBuf
  recv_wnd      : ep.recvBuf.length + ep.rcvWnd.toNat ≤ ep.rcvBufCap.toNat
  mss_bound     : ep.sndMss.toNat ≤ 1460
  inflight_lo   : synSpace ep ≤ inflightNat ep
  inflight_hi   : inflightNat ep ≤ synSpace ep + ep.sendBuf.length + finSpace ep
  no_syn_clean  : hasSyn ep.state = false → ep.sendBuf = [] ∧ ep.synAcked = false
  pre_recv      : stPreRecv ep.state = true → ep.recvBuf = []
  unacked_iss   : hasSyn ep.state = true → ep.synAcked = false → ep.sndUna = ep.iss
  synAcked_false : hasSyn ep.state = true → ep.synAcked = false →
    (stPreSync ep.state = true ∧ ep.sndNxt = ep.iss.add 1) ∨
      (ep.state = .FinWait1 ∧ ep.sendBuf = [])
  pre_unsync    : stPreSync ep.state = true → ep.synAcked = false
  close_req     : stClosed ep.state = true → ep.closeRequested = true
  no_close_req  : stNoClose ep.state = true → ep.closeRequested = false
  sr_close_data : ep.state = .SynReceived → ep.closeRequested = true → ep.sendBuf ≠ []
  finAcked_eq   : ep.finAcked = stFinAck ep.state
  finAcked_empty : ep.finAcked = true → ep.sendBuf = []

theorem wf_closed : Wf closedEndpoint := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [closedEndpoint, defaultMss, hasSyn, stClosed, stFinAck, stPreRecv, stPreSync,
      stNoClose, synSpace, finSpace, inflightNat]

theorem wf_default : Wf {} := wf_closed

theorem synSpace_le_one (ep : Endpoint) : synSpace ep ≤ 1 := by
  unfold synSpace; split <;> omega

theorem finSpace_le_one (ep : Endpoint) : finSpace ep ≤ 1 := by
  unfold finSpace; split <;> omega

theorem wf_inflight_lt_half {ep : Endpoint} (hw : Wf ep) :
    inflightNat ep < 2147483648 := by
  have hi := hw.inflight_hi
  have hl := hw.sndBuf_cap
  have hc := hw.sndCap_bound
  have hs := synSpace_le_one ep
  have hf := finSpace_le_one ep
  unfold maxSndBuf at hc
  omega

/-- `SND.UNA ≤ SND.NXT` always holds for any `Wf` endpoint. -/
theorem wf_le_una_nxt {ep : Endpoint} (hw : Wf ep) : le ep.sndUna ep.sndNxt = true := by
  have hlt := wf_inflight_lt_half hw
  simp only [le, decide_eq_true_eq]
  show inflightNat ep < halfSpace.toNat
  exact hlt

/-- No data queued in receive before handshake completes (RFC 9293 §3.5). -/
theorem wf_no_data_pre_est (ep : Endpoint) (n : Nat)
    (hs : stPreRecv ep.state = true) :
    ∀ chunk urg, (handleReceive ep n).2 ≠ .ok (chunk, urg) := by
  intro chunk urg hc
  cases hst : ep.state <;> simp [hst, stPreRecv, handleReceive] at hs hc

/-- `Wf` depends only on a subset of fields; if all are equal, Wf transfers. -/
theorem wf_congr {e1 e2 : Endpoint} (hw : Wf e1)
    (hst : e2.state = e1.state) (hsb : e2.sendBuf = e1.sendBuf)
    (hsbc : e2.sndBufCap = e1.sndBufCap) (hrb : e2.recvBuf = e1.recvBuf)
    (hrw : e2.rcvWnd = e1.rcvWnd) (hrc : e2.rcvBufCap = e1.rcvBufCap)
    (hm : e2.sndMss = e1.sndMss) (hsa : e2.synAcked = e1.synAcked)
    (hcr : e2.closeRequested = e1.closeRequested) (hfa : e2.finAcked = e1.finAcked)
    (hi : e2.iss = e1.iss) (hu : e2.sndUna = e1.sndUna) (hn : e2.sndNxt = e1.sndNxt) :
    Wf e2 := by
  rcases hw with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp_all [synSpace, finSpace, inflightNat]

theorem wf_ackNow {ep : Endpoint} (hw : Wf ep) (b : Bool) : Wf { ep with ackNow := b } :=
  wf_congr hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem wf_swsOverride {ep : Endpoint} (hw : Wf ep) (b : Bool) : Wf { ep with swsOverride := b } :=
  wf_congr hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem wf_updateWnd {ep : Endpoint} (hw : Wf ep) (seg : Segment) : Wf (updateWnd ep seg) := by
  unfold updateWnd; split
  · exact wf_congr hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact hw

theorem wf_forceWnd {ep : Endpoint} (hw : Wf ep) (seg : Segment) : Wf (forceWnd ep seg) :=
  wf_congr hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

macro "wf_triv" hw:ident : tactic =>
  `(tactic| exact wf_congr $hw rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem wf_stepUrg {ep : Endpoint} (hw : Wf ep) (seg : Segment) : Wf (stepUrg ep seg).1 := by
  unfold stepUrg; dsimp only
  repeat (first | exact hw | wf_triv hw | split)

theorem wf_recv_open {ep : Endpoint} (hw : Wf ep) (hro : stateRcvOpen ep.state = true)
    (rb : List UInt8) (rw : UInt16) (rn : SeqNum)
    (hsum : rb.length + rw.toNat ≤ ep.rcvBufCap.toNat) :
    Wf { ep with rcvNxt := rn, rcvWnd := rw, recvBuf := rb } := by
  refine { hw with recv_wnd := hsum, pre_recv := ?_ }
  intro hp; cases hst : ep.state <;> simp [hst, stPreRecv, stateRcvOpen] at hp hro

theorem ofNat_sub_toNat16 (w : UInt16) (k : Nat) :
    (UInt16.ofNat (w.toNat - k)).toNat = w.toNat - k := by
  have : w.toNat < 2 ^ 16 := w.toNat_lt_size
  simp; omega

theorem wf_stepText {ep : Endpoint} (hw : Wf ep) (seg : Segment) (fa : Bool) :
    Wf (stepText ep seg fa).1 := by
  unfold stepText
  by_cases hro : stateRcvOpen ep.state = true
  · simp only [hro, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    generalize (if seg.ctl.syn then (1 : UInt32) else 0) = so
    split
    · exact hw
    · split
      · split
        · exact hw
        · apply wf_recv_open hw hro
          have := hw.recv_wnd
          rw [ofNat_sub_toNat16, List.length_append, List.length_take, List.length_drop]
          omega
      · exact hw
  · simp [hro]; exact hw

end Tcp

namespace Tcp
open SeqNum

theorem wf_stepFin_trans {ep : Endpoint} (hw : Wf ep) (hsa : ep.synAcked = true)
    (hro : stateRcvOpen ep.state = true) (rn : SeqNum) :
    Wf { ep with state := match ep.state with
          | .Established => TcpState.CloseWait
          | .FinWait1 => if ep.finAcked then TcpState.TimeWait else TcpState.Closing
          | .FinWait2 => TcpState.TimeWait
          | other => other, rcvNxt := rn, ackNow := true } := by
  have hfa := hw.finAcked_eq
  have hcr := hw.close_req
  have hnc := hw.no_close_req
  rcases hw with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩
  refine ⟨c1, c2, c3, c4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (cases hst : ep.state <;> simp_all [stateRcvOpen, hasSyn, stClosed, stFinAck,
      stPreRecv, stPreSync, stNoClose, synSpace, finSpace, inflightNat])

theorem wf_stepFin {ep : Endpoint} (hw : Wf ep) (hsa : ep.synAcked = true)
    (seg : Segment) (fa us : Bool) : Wf (stepFin ep seg fa us).ep := by
  unfold stepFin; dsimp only
  generalize (if seg.ctl.syn then (1 : UInt32) else 0) = so
  split
  · rename_i hc; simp at hc; exact wf_stepFin_trans hw hsa hc.2 _
  · split
    · exact wf_ackNow hw true
    · exact hw

theorem wf_process678 {ep : Endpoint} (hw : Wf ep) (hsa : ep.synAcked = true)
    (seg : Segment) (fa : Bool) : Wf (process678 ep seg fa).ep := by
  have hsa1 : (stepUrg ep seg).1.synAcked = true := by
    unfold stepUrg; dsimp only; repeat (first | exact hsa | split)
  have hsa2 : (stepText (stepUrg ep seg).1 seg fa).1.synAcked = true := by
    generalize (stepUrg ep seg).1 = e1 at hsa1 ⊢
    unfold stepText; dsimp only
    generalize (if seg.ctl.syn then (1 : UInt32) else 0) = so
    repeat (first | exact hsa1 | split)
  exact wf_stepFin (wf_stepText (wf_stepUrg hw seg) seg fa) hsa2 seg _ _

end Tcp

namespace Tcp
open SeqNum

theorem ackNew_diff_add {ep : Endpoint} {ack : SeqNum} (hw : Wf ep)
    (hn : ackNew ep.sndUna ack ep.sndNxt = true) :
    (diff ack ep.sndUna).toNat + (diff ep.sndNxt ack).toNat = inflightNat ep ∧
    0 < (diff ack ep.sndUna).toNat := by
  simp only [ackNew, Bool.and_eq_true] at hn
  refine ⟨diff_add_diff (le_of_lt hn.1) hn.2 (wf_le_una_nxt hw), ?_⟩
  have h1 := hn.1
  simp only [lt, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1.1

/-- State-free part of what advanceAck maintains or newly achieves. -/
structure AckInv (ep : Endpoint) : Prop where
  sa : ep.synAcked = true
  sb_cap : ep.sendBuf.length ≤ ep.sndBufCap
  hi : inflightNat ep ≤ ep.sendBuf.length + (if ep.closeRequested && !ep.finAcked then 1 else 0)
  fa_empty : ep.finAcked = true → ep.sendBuf = [] ∧ ep.closeRequested = true

theorem advanceAck_inv {ep : Endpoint} {ack : SeqNum} (hw : Wf ep)
    (hhs : hasSyn ep.state = true)
    (hn : ackNew ep.sndUna ack ep.sndNxt = true) :
    AckInv (advanceAck ep ack) := by
  obtain ⟨hsum, hpos⟩ := ackNew_diff_add hw hn
  have hhi := hw.inflight_hi
  have hfa := hw.finAcked_empty
  have hsb := hw.sndBuf_cap
  have hcr : ep.finAcked = true → ep.closeRequested = true := by
    intro hf; rw [hw.finAcked_eq] at hf
    apply hw.close_req; revert hf; cases ep.state <;> decide
  clear hw hn
  unfold advanceAck synSpace finSpace at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only; cases hsa : ep.synAcked <;> simp [hpos]
  · dsimp only; rw [List.length_drop]; omega
  · show (diff ep.sndNxt ack).toNat ≤ _
    dsimp only; rw [List.length_drop]
    cases hsa : ep.synAcked <;> cases hcre : ep.closeRequested <;> cases hfae : ep.finAcked <;>
      simp_all [hpos] <;> (try split) <;> omega
  · intro hf
    dsimp only at hf ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hf
    rcases hf with hf | hf
    · exact ⟨by rw [hfa hf]; simp, hcr hf⟩
    · refine ⟨by rw [List.drop_eq_nil_iff]; omega, ?_⟩
      cases hsa : ep.synAcked <;> cases hcre : ep.closeRequested <;> cases hfae : ep.finAcked <;>
        simp_all [hpos] <;> (try split) <;> omega

end Tcp

namespace Tcp
open SeqNum

theorem ackInv_of_wf {ep : Endpoint} (hw : Wf ep) (hsa : ep.synAcked = true) : AckInv ep := by
  refine ⟨hsa, hw.sndBuf_cap, ?_, ?_⟩
  · have := hw.inflight_hi
    unfold synSpace finSpace at this; simp [hsa] at this ⊢; exact this
  · intro hf; refine ⟨hw.finAcked_empty hf, hw.close_req ?_⟩
    rw [hw.finAcked_eq] at hf; revert hf; cases ep.state <;> decide

theorem ackInv_updateWnd {ep : Endpoint} (hi : AckInv ep) (seg : Segment) :
    AckInv (updateWnd ep seg) := by
  rcases hi with ⟨a, b, c, d⟩; unfold updateWnd; split <;> exact ⟨a, b, c, d⟩

theorem ackInv_forceWnd {ep : Endpoint} (hi : AckInv ep) (seg : Segment) :
    AckInv (forceWnd ep seg) := by
  rcases hi with ⟨a, b, c, d⟩; exact ⟨a, b, c, d⟩

/-- State-independent invariants of `Wf` needed to reconstruct after ack. -/
structure BaseInv (ep : Endpoint) : Prop where
  sndCap_bound : ep.sndBufCap ≤ maxSndBuf
  recv_wnd : ep.recvBuf.length + ep.rcvWnd.toNat ≤ ep.rcvBufCap.toNat
  mss_bound : ep.sndMss.toNat ≤ 1460

theorem baseInv_of_wf {ep : Endpoint} (hw : Wf ep) : BaseInv ep :=
  ⟨hw.sndCap_bound, hw.recv_wnd, hw.mss_bound⟩

theorem baseInv_advance {ep : Endpoint} (hb : BaseInv ep) (a : SeqNum) : BaseInv (advanceAck ep a) :=
  ⟨hb.1, hb.2, hb.3⟩
theorem baseInv_force {ep : Endpoint} (hb : BaseInv ep) (s : Segment) : BaseInv (forceWnd ep s) :=
  ⟨hb.1, hb.2, hb.3⟩
theorem baseInv_upd {ep : Endpoint} (hb : BaseInv ep) (s : Segment) : BaseInv (updateWnd ep s) := by
  rcases hb with ⟨a, b, c⟩; unfold updateWnd; split <;> exact ⟨a, b, c⟩

theorem wf_of_ack {ep : Endpoint} {st : TcpState} (hb : BaseInv ep) (ha : AckInv ep)
    (hhs : hasSyn st = true) (hnps : stPreSync st = false) (hnpr : stPreRecv st = false)
    (hcr : stClosed st = true → ep.closeRequested = true)
    (hnc : stNoClose st = true → ep.closeRequested = false)
    (hfe : ep.finAcked = stFinAck st) :
    Wf { ep with state := st } := by
  refine ⟨ha.sb_cap, hb.1, hb.2, hb.3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfe, fun hf => (ha.fa_empty hf).1⟩
  · simp [synSpace, ha.sa]
  · have := ha.hi; simp [synSpace, finSpace, ha.sa] at this ⊢; exact this
  · intro hc; simp [hhs] at hc
  · intro hc; simp [hnpr] at hc
  · intro _ hc; simp [ha.sa] at hc
  · intro _ hc; simp [ha.sa] at hc
  · intro hc; simp [hnps] at hc
  · exact hcr
  · exact hnc
  · intro hc; cases st <;> simp [stPreSync] at hnps hc

end Tcp

namespace Tcp
open SeqNum

@[simp] theorem updateWnd_state (ep : Endpoint) (s : Segment) : (updateWnd ep s).state = ep.state := by
  unfold updateWnd; split <;> rfl
@[simp] theorem updateWnd_cr (ep : Endpoint) (s : Segment) : (updateWnd ep s).closeRequested = ep.closeRequested := by
  unfold updateWnd; split <;> rfl
@[simp] theorem updateWnd_fa (ep : Endpoint) (s : Segment) : (updateWnd ep s).finAcked = ep.finAcked := by
  unfold updateWnd; split <;> rfl

theorem advanceAck_fa_mono {ep : Endpoint} {a : SeqNum} (hf : ep.finAcked = true) :
    (advanceAck ep a).finAcked = true := by
  simp [advanceAck, hf]

/-- Generalizes both branches of step 5. Assumes `¬ (st = LastAck ∧ fa')`. -/
theorem stAckNext_props (st : TcpState) (cr fa : Bool)
    (hoth : st ≠ .Closed ∧ st ≠ .Listen ∧ st ≠ .SynSent)
    (hcr : stClosed st = true → cr = true)
    (hnc : stNoClose st = true → cr = false)
    (hfm : stFinAck st = true → fa = true)
    (hfacr : fa = true → cr = true)
    (hsrfa : st = .SynReceived → fa = false)
    (hnla : ¬ (st = .LastAck ∧ fa = true)) :
    let st1 := stAckNext st cr fa
    hasSyn st1 = true ∧ stPreSync st1 = false ∧ stPreRecv st1 = false ∧
      (stClosed st1 = true → cr = true) ∧ (stNoClose st1 = true → cr = false) ∧
      fa = stFinAck st1 := by
  revert hoth hcr hnc hfm hfacr hsrfa hnla; cases st <;> cases cr <;> cases fa <;> decide

theorem wf_ack_next {ep ep1 : Endpoint} (hw : Wf ep) (hb : BaseInv ep1) (ha : AckInv ep1)
    (hst : ep1.state = ep.state) (hcr : ep1.closeRequested = ep.closeRequested)
    (hfm : ep.finAcked = true → ep1.finAcked = true)
    (hoth : ep.state ≠ .Closed ∧ ep.state ≠ .Listen ∧ ep.state ≠ .SynSent)
    (hsrfa : ep.state = .SynReceived → ep1.finAcked = false)
    (hnla : ¬ (ep1.state = .LastAck ∧ ep1.finAcked = true)) :
    Wf { ep1 with state := stAckNext ep1.state ep1.closeRequested ep1.finAcked } := by
  have hp := stAckNext_props ep1.state ep1.closeRequested ep1.finAcked
    (hst ▸ hoth) (fun h => hcr.trans (hw.close_req (hst ▸ h)))
    (fun h => hcr.trans (hw.no_close_req (hst ▸ h)))
    (fun h => hfm (hw.finAcked_eq.trans (hst ▸ h)))
    (fun h => (ha.fa_empty h).2)
    (fun h => hsrfa (hst ▸ h)) hnla
  exact wf_of_ack hb ha hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2

end Tcp

namespace Tcp
open SeqNum

theorem advanceAck_sr_no_fa {ep : Endpoint} {ack : SeqNum} (hw : Wf ep)
    (hsr : ep.state = .SynReceived) (hn : ackNew ep.sndUna ack ep.sndNxt = true) :
    (advanceAck ep ack).finAcked = false := by
  have hsa : ep.synAcked = false := hw.pre_unsync (by simp [hsr, stPreSync])
  have hu := hw.unacked_iss (by simp [hsr, hasSyn]) hsa
  have hnx : ep.sndNxt = ep.iss.add 1 := by
    rcases hw.synAcked_false (by simp [hsr, hasSyn]) hsa with ⟨_, hx⟩ | ⟨hx, _⟩
    · exact hx
    · simp [hsr] at hx
  have hinfl : inflightNat ep = 1 := by
    unfold inflightNat; rw [hu, hnx, diff_add]; rfl
  obtain ⟨hsum, hpos⟩ := ackNew_diff_add hw hn
  have hofa : ep.finAcked = false := by rw [hw.finAcked_eq, hsr]; rfl
  unfold advanceAck; dsimp only; rw [hsa, hofa]
  simp [hpos]; omega

theorem wf_backToListen {ep : Endpoint} (hw : Wf ep) : Wf (backToListen ep).ep := by
  unfold backToListen; dsimp only
  split
  · exact wf_closed
  · rename_i hcr
    refine ⟨by simp, hw.sndCap_bound, by simp, by simp [defaultMss], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp_all [hasSyn, stClosed, stFinAck, stPreRecv, stPreSync, stNoClose, synSpace, finSpace, inflightNat]

theorem wf_rstReply {ep : Endpoint} (hw : Wf ep) (seg : Segment) : Wf (rstReply ep seg).ep := by
  unfold rstReply; cases mkClosedRst seg <;> exact hw

theorem wf_finishAck {ep ep1 : Endpoint} (hw : Wf ep) (hb : BaseInv ep1) (ha : AckInv ep1)
    (hst : ep1.state = ep.state) (hcr : ep1.closeRequested = ep.closeRequested)
    (hfm : ep.finAcked = true → ep1.finAcked = true)
    (hoth : ep.state ≠ .Closed ∧ ep.state ≠ .Listen ∧ ep.state ≠ .SynSent)
    (hsrfa : ep.state = .SynReceived → ep1.finAcked = false)
    (seg : Segment) (acc : Bool) (sl : UInt32) :
    Wf (finishAck ep1 seg acc sl).ep := by
  unfold finishAck; dsimp only
  split
  · exact wf_closed
  · rename_i hnla
    have hnla' : ¬ (ep1.state = .LastAck ∧ ep1.finAcked = true) := by
      intro ⟨h1, h2⟩; apply hnla; simp [stAckNext, h1, h2]
    have hwn := wf_ack_next hw hb ha hst hcr hfm hoth hsrfa hnla'
    split
    · exact wf_process678 hwn ha.sa seg _
    · exact wf_ackNow hwn true

theorem wf_processAckOn {ep : Endpoint} (hw : Wf ep) (seg : Segment) (acc : Bool) (sl : UInt32)
    (hoth : ep.state ≠ .Closed ∧ ep.state ≠ .Listen ∧ ep.state ≠ .SynSent) :
    Wf (processAckOn ep seg acc sl).ep := by
  have hhs : hasSyn ep.state = true := by
    rcases hoth with ⟨a, b, _⟩; revert a b; cases ep.state <;> decide
  unfold processAckOn
  split
  · split
    · rename_i _ han
      have hfin := wf_finishAck hw
        (baseInv_force (baseInv_advance (baseInv_of_wf hw) seg.ackNum) seg)
        (ackInv_forceWnd (advanceAck_inv hw hhs han) seg)
        rfl rfl (fun hf => advanceAck_fa_mono hf) hoth
        (fun hsr => advanceAck_sr_no_fa hw hsr han) seg acc sl
      dsimp only; split <;> exact hfin
    · exact wf_rstReply hw seg
  · split
    · exact wf_ackNow hw true
    · rename_i hsa_not _
      have hsa : ep.synAcked = true := by simpa using hsa_not
      have hnsr : ep.state ≠ .SynReceived := by
        intro hc; have := hw.pre_unsync (by simp [hc, stPreSync]); simp [hsa] at this
      have hstep1 : ∃ ep1,
          ep1 = (if ackNew ep.sndUna seg.ackNum ep.sndNxt then advanceAck ep seg.ackNum else ep) ∧
          BaseInv ep1 ∧ AckInv ep1 ∧ ep1.state = ep.state ∧
          ep1.closeRequested = ep.closeRequested ∧
          (ep.finAcked = true → ep1.finAcked = true) := by
        split
        · rename_i han
          exact ⟨_, rfl, baseInv_advance (baseInv_of_wf hw) _, advanceAck_inv hw hhs han,
            rfl, rfl, fun hf => advanceAck_fa_mono hf⟩
        · exact ⟨_, rfl, baseInv_of_wf hw, ackInv_of_wf hw hsa, rfl, rfl, id⟩
      rcases hstep1 with ⟨ep1, hep1, hb1, ha1, hst1, hcr1, hfm1⟩
      dsimp only; rw [← hep1]
      split
      · exact wf_finishAck hw (baseInv_upd hb1 seg) (ackInv_updateWnd ha1 seg)
          ((updateWnd_state _ _).trans hst1) ((updateWnd_cr _ _).trans hcr1)
          (fun hf => (updateWnd_fa _ _).trans (hfm1 hf)) hoth
          (fun hsr => absurd hsr hnsr) seg acc sl
      · exact wf_finishAck hw hb1 ha1 hst1 hcr1 hfm1 hoth
          (fun hsr => absurd hsr hnsr) seg acc sl

theorem wf_handleOtherwise {ep : Endpoint} (hw : Wf ep) (seg : Segment)
    (hoth : ep.state ≠ .Closed ∧ ep.state ≠ .Listen ∧ ep.state ≠ .SynSent) :
    Wf (handleOtherwise ep seg).ep := by
  have hpao := fun a => wf_processAckOn hw seg a seg.len hoth
  have hack := wf_ackNow hw true
  have hbtl := wf_backToListen hw
  unfold handleOtherwise; dsimp only
  generalize segmentAcceptable ep.rcvNxt ep.rcvWnd seg.seq seg.len = acc
  generalize (!acc && !seg.ctl.rst && seg.ctl.ack &&
    decide (diff ep.rcvNxt seg.endSeq ≤ 65535) &&
    (if !ep.synAcked then ackNew ep.sndUna seg.ackNum ep.sndNxt
     else ackIn5961Range ep.sndUna seg.ackNum ep.sndNxt ep.sndMaxWnd)) = salv
  repeat first
    | exact hw
    | exact wf_closed
    | exact hack
    | exact hbtl
    | exact hpao acc
    | split

end Tcp

namespace Tcp
open SeqNum

theorem clampMss_le (m : UInt16) : (clampMss m).toNat ≤ 1460 := by
  unfold clampMss; split
  · decide
  · split
    · decide
    · rename_i _ h; have : m.toNat ≤ 1460 := Nat.le_of_not_lt h; exact this

theorem negotiate_le (r : UInt16) (o : Option UInt16) : (negotiateSndMss r o).toNat ≤ 1460 :=
  clampMss_le _

theorem inflight_add_one (iss : SeqNum) : (diff (iss.add 1) iss).toNat = 1 := by
  rw [diff_add]; rfl

theorem wf_handleListen {ep : Endpoint} (hw : Wf ep) (seg : Segment) (iss : SeqNum)
    (hl : ep.state = .Listen) : Wf (handleListen ep seg iss).ep := by
  have hrp := hw.pre_recv (by simp [hl, stPreRecv])
  unfold handleListen
  split; · exact hw
  split; · exact wf_rstReply hw seg
  split
  · refine ⟨by simp, hw.sndCap_bound, by simp, negotiate_le _ _,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hasSyn, stClosed, stFinAck, stPreRecv, stPreSync, stNoClose,
        synSpace, finSpace, inflightNat, inflight_add_one]
  · exact hw

theorem ack_bad_una_eq_nxt {iss nxt ack : SeqNum} (hnx : nxt = iss.add 1)
    (h1 : lt iss ack = true) (h2 : le ack nxt = true) : ack = nxt := by
  subst hnx; revert h1 h2; seq_decide

theorem wf_handleSynSent {ep : Endpoint} (hw : Wf ep) (seg : Segment)
    (hss : ep.state = .SynSent) : Wf (handleSynSent ep seg).ep := by
  have hsa := hw.pre_unsync (by simp [hss, stPreSync])
  have hu := hw.unacked_iss (by simp [hss, hasSyn]) hsa
  have hnx : ep.sndNxt = ep.iss.add 1 := by
    rcases hw.synAcked_false (by simp [hss, hasSyn]) hsa with ⟨_, hx⟩ | ⟨hx, _⟩
    · exact hx
    · simp [hss] at hx
  have hrp := hw.pre_recv (by simp [hss, stPreRecv])
  have hnc := hw.no_close_req (by simp [hss, stNoClose])
  have hfe : ep.finAcked = false := by rw [hw.finAcked_eq, hss]; rfl
  unfold handleSynSent; dsimp only
  cases hack : seg.ctl.ack <;> simp only [hack, Bool.true_and, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  · -- no ack
    split; · exact hw
    split
    · have hngt : ¬ (lt ep.iss ep.sndUna = true) := by simp [hu]
      simp only [hngt, ↓reduceIte]
      refine ⟨hw.sndBuf_cap, hw.sndCap_bound, by simp [hrp], negotiate_le _ _,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [hasSyn, stClosed, stFinAck, stPreRecv, stPreSync, stNoClose,
          synSpace, finSpace, inflightNat, hu, hnx, hsa, hnc, hfe, hrp, inflight_add_one]
    · exact hw
  · -- ack present
    split
    · split; exact hw; exact wf_rstReply hw seg
    · rename_i hok
      have hok' : lt ep.iss seg.ackNum = true ∧ le seg.ackNum ep.sndNxt = true := by simpa using hok
      split; · exact wf_closed
      split
      · simp only [hok'.1, ↓reduceIte]
        have hackeq : seg.ackNum = ep.sndNxt := ack_bad_una_eq_nxt hnx hok'.1 hok'.2
        have hwe : Wf { ep with
            irs := seg.seq, rcvNxt := seg.seq.add 1, rcvWnd := ep.rcvBufCap
            rcvUrg := false, rcvUp := seg.seq.add 1
            sndUna := seg.ackNum
            sndWnd := seg.window, sndWl1 := seg.seq, sndWl2 := seg.ackNum
            sndMaxWnd := seg.window
            sndMss := negotiateSndMss ep.rcvMss seg.mss
            state := .Established, synAcked := true, ackNow := true } := by
          refine ⟨hw.sndBuf_cap, hw.sndCap_bound, by simp [hrp], negotiate_le _ _,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [hasSyn, stClosed, stFinAck, stPreRecv, stPreSync, stNoClose,
              synSpace, finSpace, inflightNat, hackeq, hnc, hfe]
        exact wf_process678 hwe rfl seg true
      · exact hw

theorem wf_handleSegment {ep : Endpoint} (hw : Wf ep) (seg : Segment) (iss : SeqNum) :
    Wf (handleSegment ep seg iss).ep := by
  unfold handleSegment
  split; · exact hw
  split; · exact wf_rstReply hw seg
  cases hst : ep.state with
  | Closed => exact wf_rstReply hw seg
  | Listen => exact wf_handleListen hw seg iss hst
  | SynSent => exact wf_handleSynSent hw seg hst
  | _ => exact wf_handleOtherwise hw seg (by simp [hst])

end Tcp

namespace Tcp
open SeqNum

theorem wf_handleOpen {ep : Endpoint} (hw : Wf ep) (cfg : OpenConfig)
    (mode : OpenMode) (iss : SeqNum) :
    Wf (handleOpen ep cfg mode iss).1.ep := by
  have hact : ∀ r : SocketAddr, Wf {
      state := .SynSent
      localAddr := cfg.localAddr, localPort := cfg.localPort
      remoteAddr := r.addr, remotePort := r.port
      remoteSpecified := true, remoteWasSpecified := true, passive := false
      iss := iss, sndUna := iss, sndNxt := iss.add 1
      rcvWnd := cfg.rcvBufCap
      rcvMss := clampMss cfg.rcvMss, sndMss := defaultMss, nagle := cfg.nagle
      sndBufCap := min cfg.sndBufCap maxSndBuf, rcvBufCap := cfg.rcvBufCap : Endpoint } := by
    intro r
    refine ⟨by simp, Nat.min_le_right _ _, by simp, by simp [defaultMss],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hasSyn, stClosed, stFinAck, stPreRecv, stPreSync, stNoClose,
        synSpace, finSpace, inflightNat, inflight_add_one]
  have hpas : ∀ orem : Option SocketAddr, Wf {
      state := .Listen
      localAddr := cfg.localAddr, localPort := cfg.localPort
      remoteAddr := match orem with | some r => r.addr | none => 0
      remotePort := match orem with | some r => r.port | none => 0
      remoteSpecified := orem.isSome, remoteWasSpecified := orem.isSome
      passive := true, rcvWnd := cfg.rcvBufCap
      rcvMss := clampMss cfg.rcvMss, sndMss := defaultMss, nagle := cfg.nagle
      sndBufCap := min cfg.sndBufCap maxSndBuf, rcvBufCap := cfg.rcvBufCap : Endpoint } := by
    intro orem
    refine ⟨by simp, Nat.min_le_right _ _, by simp, by simp [defaultMss],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hasSyn, stClosed, stFinAck, stPreRecv, stPreSync, stNoClose,
        synSpace, finSpace, inflightNat]
  unfold handleOpen; dsimp only
  repeat first | exact hw | exact hact _ | exact hpas _ | split

theorem wf_doQueue {base : Endpoint} (hw : Wf base) (data : List UInt8)
    (hhs : hasSyn base.state = true) (hnfa : base.finAcked = false)
    (hnfw : base.state ≠ .FinWait1)
    (hle : base.sendBuf.length + data.length ≤ base.sndBufCap)
    (urg : Bool) (up : SeqNum) :
    Wf { base with sendBuf := base.sendBuf ++ data, sndUrg := urg, sndUp := up } := by
  refine { hw with sndBuf_cap := by simpa [List.length_append] using hle
                   inflight_hi := ?_
                   no_syn_clean := by intro hc; simp [hhs] at hc
                   synAcked_false := ?_
                   sr_close_data := ?_
                   finAcked_empty := by intro hc; dsimp at hc; simp [hnfa] at hc }
  · have := hw.inflight_hi
    simp [synSpace, finSpace, inflightNat, List.length_append] at this ⊢; omega
  · intro _ hsa
    rcases hw.synAcked_false hhs hsa with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact absurd h1 hnfw
  · intro hsr hcr hc
    have := hw.sr_close_data hsr hcr
    exact this (List.append_eq_nil_iff.mp hc).1

theorem wf_handleSend_aux {ep base : Endpoint} (hw : Wf ep) (hwb : Wf base)
    (data : List UInt8) (u : Bool) (segs : List Segment)
    (hhs : hasSyn base.state = true) (hnfa : base.finAcked = false)
    (hnfw : base.state ≠ .FinWait1) :
    Wf (if base.closeRequested = true then (({ ep := ep } : ProcessResult), (TcpResult.err .connectionClosing : TcpResult Unit))
        else if base.sendBuf.length + data.length > base.sndBufCap then
          ({ ep := ep }, .err .insufficientResources)
        else
          ({ ep := { base with sendBuf := base.sendBuf ++ data
                               sndUrg := base.sndUrg || (u && !data.isEmpty)
                               sndUp := if (u && !data.isEmpty) = true then base.sndUna.addNat
                                 ((if base.synAcked = true then 0 else 1) + (base.sendBuf ++ data).length)
                                 else base.sndUp }, segs := segs }, .ok ())).1.ep := by
  by_cases hcr : base.closeRequested = true
  · simp [hcr]; exact hw
  · rw [ite_eq_right hcr]
    by_cases hgt : base.sendBuf.length + data.length > base.sndBufCap
    · simp [hgt]; exact hw
    · rw [ite_eq_right hgt]
      exact wf_doQueue hwb data hhs hnfa hnfw (Nat.le_of_not_lt hgt) _ _

theorem wf_handleSend {ep : Endpoint} (hw : Wf ep) (data : List UInt8) (u : Bool) (iss : SeqNum) :
    Wf (handleSend ep data u iss).1.ep := by
  unfold handleSend
  cases hst : ep.state <;> dsimp only
  all_goals try exact hw
  · by_cases hr : (!ep.remoteSpecified) = true
    · rw [ite_eq_left hr]; exact hw
    · rw [ite_eq_right hr]
      by_cases hl : data.length > ep.sndBufCap
      · rw [ite_eq_left hl]; exact hw
      · rw [ite_eq_right hl]
        have hc := hw.no_syn_clean (by simp [hst, hasSyn])
        have hrp := hw.pre_recv (by simp [hst, stPreRecv])
        have hnc := hw.no_close_req (by simp [hst, stNoClose])
        have hfe : ep.finAcked = false := by rw [hw.finAcked_eq, hst]; rfl
        have hwb : Wf { ep with state := .SynSent, passive := false
                                iss := iss, sndUna := iss, sndNxt := iss.add 1
                                sndUrg := false, sndUp := iss, synAcked := false } := by
          refine ⟨hw.sndBuf_cap, hw.sndCap_bound, hw.recv_wnd, hw.mss_bound,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [hasSyn, stClosed, stFinAck, stPreRecv, stPreSync, stNoClose,
              synSpace, finSpace, inflightNat, inflight_add_one, hrp, hnc, hfe]
        have hnlen' : ¬ ep.sendBuf.length + data.length > ep.sndBufCap := by rw [hc.1]; simpa using hl
        rw [ite_eq_right (by simp [hnc]), ite_eq_right hnlen']
        exact wf_doQueue hwb data rfl hfe (by simp) (Nat.le_of_not_lt hnlen') _ _
  all_goals (
    have hfe : ep.finAcked = false := by rw [hw.finAcked_eq, hst]; rfl
    exact wf_handleSend_aux hw hw data u [] (by simp [hst, hasSyn]) hfe (by simp [hst]))

end Tcp

namespace Tcp
open SeqNum

theorem wf_maybeOpen {ep : Endpoint} (hw : Wf ep) : Wf (maybeOpenRcvWnd ep) := by
  unfold maybeOpenRcvWnd; dsimp only
  split; · exact hw
  rename_i hnle
  split
  · refine { hw with recv_wnd := ?_ }
    dsimp only; rw [ofNat_sub_toNat16]; omega
  · exact hw

theorem wf_consumeUrg {ep : Endpoint} (hw : Wf ep) (ol c : Nat) : Wf (consumeUrg ep ol c) := by
  unfold consumeUrg; dsimp only
  repeat first | exact hw | wf_triv hw | split

theorem wf_dropRecv {ep : Endpoint} (hw : Wf ep) (n : Nat)
    (hnpr : stPreRecv ep.state = false) : Wf { ep with recvBuf := ep.recvBuf.drop n } := by
  refine { hw with recv_wnd := ?_, pre_recv := by intro hc; simp [hnpr] at hc }
  dsimp only; rw [List.length_drop]; have := hw.recv_wnd; omega

theorem wf_handleReceive {ep : Endpoint} (hw : Wf ep) (mb : Nat) :
    Wf (handleReceive ep mb).1 := by
  unfold handleReceive
  cases hst : ep.state <;> dsimp only
  all_goals try exact hw
  all_goals (
    have hnpr : stPreRecv ep.state = false := by simp [hst, stPreRecv]
    have h1 := wf_consumeUrg (wf_dropRecv hw (min mb ep.recvBuf.length) hnpr)
      ep.recvBuf.length (min mb ep.recvBuf.length)
    have h2 := wf_maybeOpen h1; rw [hst] at h1 h2
    by_cases hem : ep.recvBuf.isEmpty = true
    · simp only [hem, ↓reduceIte]; exact hw
    · simp only [hem, Bool.false_eq_true, ↓reduceIte]
      first | exact h1 | exact h2)

theorem wf_handleAbort {ep : Endpoint} (hw : Wf ep) : Wf (handleAbort ep).1.ep := by
  unfold handleAbort; cases ep.state <;> dsimp only <;> first | exact hw | exact wf_closed

theorem wf_handleTimeout {ep : Endpoint} (hw : Wf ep) (k : TimeoutKind) :
    Wf (handleTimeout ep k).ep := by
  have ha := wf_ackNow hw false
  have hs := wf_swsOverride hw true
  unfold handleTimeout; cases k <;> dsimp only <;>
    repeat first | exact hw | exact wf_closed | exact ha | exact hs | split

end Tcp

namespace Tcp
open SeqNum

theorem wf_close_trans {ep : Endpoint} (hw : Wf ep) (st' : TcpState)
    (hhs : hasSyn ep.state = true) (hhs' : hasSyn st' = true)
    (hnfa : ep.finAcked = false) (hnfa' : stFinAck st' = false)
    (hnpr : stPreRecv st' = true → stPreRecv ep.state = true)
    (hsaf : ep.synAcked = false →
      (stPreSync st' = true ∧ ep.sndNxt = ep.iss.add 1) ∨ (st' = .FinWait1 ∧ ep.sendBuf = []))
    (hpuns : stPreSync st' = true → ep.synAcked = false)
    (hnnc : stNoClose st' = false)
    (hsrcd : st' = .SynReceived → ep.sendBuf ≠ []) :
    Wf { ep with state := st', closeRequested := true } := by
  have hi := hw.inflight_hi
  have hl := hw.inflight_lo
  refine ⟨hw.sndBuf_cap, hw.sndCap_bound, hw.recv_wnd, hw.mss_bound,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [synSpace, inflightNat, hhs, hhs'] at hl ⊢; exact hl
  · have := finSpace_le_one ep
    simp [synSpace, finSpace, inflightNat, hhs, hhs', hnfa] at hi this ⊢; omega
  · intro hc; simp [hhs'] at hc
  · intro hc; exact hw.pre_recv (hnpr hc)
  · intro _ hsa; exact hw.unacked_iss hhs hsa
  · intro _ hsa; exact hsaf hsa
  · intro hc; exact hpuns hc
  · intro _; rfl
  · intro hc; simp [hnnc] at hc
  · intro hsr _; exact hsrcd hsr
  · dsimp; rw [hnfa, hnfa']
  · intro hf; simp [hnfa] at hf

theorem wf_handleClose {ep : Endpoint} (hw : Wf ep) : Wf (handleClose ep).1 := by
  have hfe := hw.finAcked_eq
  unfold handleClose
  split
  · exact hw
  · exact wf_closed
  · exact wf_closed
  · rename_i hst
    have hfa : ep.finAcked = false := by rw [hfe, hst]; rfl
    have hsa : ep.synAcked = false := hw.pre_unsync (by simp [hst, stPreSync])
    have hnx : ep.sndNxt = ep.iss.add 1 := by
      rcases hw.synAcked_false (by simp [hst, hasSyn]) hsa with ⟨_, hx⟩ | ⟨hx, _⟩
      · exact hx
      · simp [hst] at hx
    split; · exact hw
    split
    · rename_i hem
      have hnil : ep.sendBuf = [] := List.isEmpty_iff.mp hem
      exact wf_close_trans hw .FinWait1 (by simp [hst, hasSyn]) rfl hfa rfl
        (by intro hc; cases hc) (fun _ => Or.inr ⟨rfl, hnil⟩) (by intro hc; cases hc) rfl (by intro hc; cases hc)
    · rename_i hnem
      have hnnil : ep.sendBuf ≠ [] := by intro hc; simp [hc] at hnem
      have hr := wf_close_trans hw ep.state (by simp [hst, hasSyn]) (by simp [hst, hasSyn])
        hfa (by rw [hst]; rfl) id (fun _ => Or.inl ⟨by simp [hst, stPreSync], hnx⟩)
        (fun _ => hsa) (by simp [hst, stNoClose]) (fun _ => hnnil)
      exact hr
  · rename_i hst
    have hfa : ep.finAcked = false := by rw [hfe, hst]; rfl
    have hsa : ep.synAcked = true := by
      cases hsae : ep.synAcked with
      | true => rfl
      | false =>
        exfalso
        rcases hw.synAcked_false (by simp [hst, hasSyn]) hsae with ⟨hp, _⟩ | ⟨hp, _⟩ <;>
          simp [hst, stPreSync] at hp
    exact wf_close_trans hw .FinWait1 (by simp [hst, hasSyn]) rfl hfa rfl
      (by intro hc; cases hc) (by intro hc; simp [hsa] at hc) (by intro hc; cases hc) rfl (by intro hc; cases hc)
  · rename_i hst
    have hfa : ep.finAcked = false := by rw [hfe, hst]; rfl
    have hsa : ep.synAcked = true := by
      cases hsae : ep.synAcked with
      | true => rfl
      | false =>
        exfalso
        rcases hw.synAcked_false (by simp [hst, hasSyn]) hsae with ⟨hp, _⟩ | ⟨hp, _⟩ <;>
          simp [hst, stPreSync] at hp
    exact wf_close_trans hw .LastAck (by simp [hst, hasSyn]) rfl hfa rfl
      (by intro hc; cases hc) (by intro hc; simp [hsa] at hc) (by intro hc; cases hc) rfl (by intro hc; cases hc)
  · exact hw

end Tcp

namespace Tcp
open SeqNum

theorem inflight_addNat {ep : Endpoint} (adv : Nat)
    (hle : inflightNat ep + adv < 2 ^ 32) :
    (diff (ep.sndNxt.addNat adv) ep.sndUna).toNat = inflightNat ep + adv := by
  have hd : diff (ep.sndNxt.add (UInt32.ofNat adv)) ep.sndUna =
      diff ep.sndNxt ep.sndUna + UInt32.ofNat adv := by seq_decide
  unfold addNat; rw [hd, UInt32.toNat_add]
  have ha : (UInt32.ofNat adv).toNat = adv := by simp; omega
  rw [ha]
  show (inflightNat ep + adv) % 2 ^ 32 = inflightNat ep + adv
  omega

theorem wf_advance_nxt {ep : Endpoint} (hw : Wf ep) (adv : Nat)
    (hub : inflightNat ep + adv ≤ synSpace ep + ep.sendBuf.length + finSpace ep)
    (hnps : stPreSync ep.state = true → adv = 0) :
    Wf { ep with sndNxt := ep.sndNxt.addNat adv, ackNow := false, swsOverride := false } := by
  have hlt : inflightNat ep + adv < 2 ^ 32 := by
    have := hw.sndBuf_cap; have hc := hw.sndCap_bound
    have := synSpace_le_one ep; have := finSpace_le_one ep
    unfold maxSndBuf at hc; omega
  have heq := inflight_addNat (ep := ep) adv hlt
  refine { hw with
    inflight_lo := by
      have := hw.inflight_lo; simp only [inflightNat, synSpace] at heq this ⊢; rw [heq]; omega
    inflight_hi := by
      simp only [inflightNat, synSpace, finSpace] at heq hub ⊢; rw [heq]; exact hub
    synAcked_false := by
      intro hhs hsa
      rcases hw.synAcked_false hhs hsa with ⟨hp, hx⟩ | ⟨hp, hx⟩
      · left; refine ⟨hp, ?_⟩
        dsimp; rw [hnps hp]; unfold addNat; simp [hx]
      · exact Or.inr ⟨hp, hx⟩ }

theorem pollDataAmt_le (ep : Endpoint) (inf so : Nat) :
    pollDataAmt ep inf so ≤ ep.sendBuf.length - (inf - so) := by
  unfold pollDataAmt; dsimp only
  split; · omega
  split; · omega
  split
  · rename_i hc
    have : ep.sendBuf.length - (inf - so) > 0 := by
      simp [Bool.and_eq_true] at hc; exact hc.1.1.2
    omega
  · omega

theorem pollDataAmt_unsync {ep : Endpoint} {inf so : Nat} (h : ep.synAcked = false) :
    pollDataAmt ep inf so = 0 := by
  unfold pollDataAmt; simp [h]

theorem wf_pollOutput {ep ep' : Endpoint} {seg : Segment} (hw : Wf ep)
    (hp : pollOutput ep = some (ep', seg)) : Wf ep' := by
  unfold pollOutput at hp
  by_cases hco : stateCanOutput ep.state = true
  · simp only [hco, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
    have hhs : hasSyn ep.state = true := by clear hw hp; revert hco; cases ep.state <;> decide
    have hso : synSpace ep = (if ep.synAcked = true then 0 else 1) := by unfold synSpace; rw [hhs]; cases ep.synAcked <;> rfl
    generalize hsoe : (if ep.synAcked = true then 0 else 1) = so at hp hso
    have hinf : (diff ep.sndNxt ep.sndUna).toNat = inflightNat ep := rfl
    rw [hinf] at hp
    by_cases hbad : inflightNat ep < so
    · rw [ite_eq_left hbad] at hp; cases hp
    · rw [ite_eq_right hbad] at hp
      generalize hdae : pollDataAmt ep (inflightNat ep) so = da at hp
      generalize hfpe : (ep.closeRequested && !ep.finAcked &&
        (ep.synAcked || (ep.sendBuf.length == 0)) &&
        (inflightNat ep + da == so + ep.sendBuf.length)) = fp at hp
      by_cases hsend : (decide (da > 0) || fp) = true
      · rw [ite_eq_left hsend] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rw [← hp.1]
        have hdale : da ≤ ep.sendBuf.length - (inflightNat ep - so) :=
          hdae ▸ pollDataAmt_le ep _ _
        have hhi := hw.inflight_hi
        apply wf_advance_nxt hw
        · rw [hso] at hhi ⊢
          cases hfpv : fp with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            have : da > 0 := by simp [hfpv] at hsend; exact hsend
            omega
          | true =>
            simp only [↓reduceIte]
            rw [hfpv] at hfpe
            have hfpe' := hfpe
            simp [Bool.and_eq_true, beq_iff_eq] at hfpe'
            have hfs : finSpace ep = 1 := by simp [finSpace, hfpe'.1.1.1, hfpe'.1.1.2]
            omega
        · intro hps
          exfalso
          have hsr : ep.state = .SynReceived := by
            clear hw hp hhi hhs hso hfpe; revert hps hco; cases ep.state <;> decide
          have hsa := hw.pre_unsync hps
          have hdz : da = 0 := hdae ▸ pollDataAmt_unsync hsa
          have hfpt : fp = true := by simp [hdz] at hsend; exact hsend
          rw [hfpt] at hfpe
          simp [Bool.and_eq_true, hsa] at hfpe
          have := hw.sr_close_data hsr hfpe.1.1.1
          exact this hfpe.1.2
      · rw [ite_eq_right hsend] at hp
        split at hp
        · simp only [Option.some.injEq, Prod.mk.injEq] at hp
          rw [← hp.1]; exact wf_ackNow hw false
        · cases hp
  · simp [hco] at hp

end Tcp

namespace Tcp

theorem wf_stepLocal {ep : Endpoint} (hw : Wf ep) (ev : LocalEvent) :
    Wf (stepLocal ep ev).1 := by
  cases ev with
  | open_ c m i => exact wf_handleOpen hw c m i
  | send d u i => exact wf_handleSend hw d u i
  | recv n => exact wf_handleReceive hw n
  | close => exact wf_handleClose hw
  | abort => exact wf_handleAbort hw
  | timeout k => exact wf_handleTimeout hw k
  | transmit =>
    simp only [stepLocal]
    cases hp : pollOutput ep with
    | none => exact hw
    | some p => exact wf_pollOutput hw hp

def SystemWf (s : System) : Prop := Wf s.a ∧ Wf s.b

theorem systemWf_step {s s' : System} (hw : SystemWf s) (hs : SystemStep s s') :
    SystemWf s' := by
  rcases hw with ⟨ha, hb⟩
  cases hs with
  | deliverA _ _ seg iss r _ hr => subst hr; exact ⟨wf_handleSegment ha seg iss, hb⟩
  | deliverB _ _ seg iss r _ hr => subst hr; exact ⟨ha, wf_handleSegment hb seg iss⟩
  | localA ev ep' out hr =>
    have := wf_stepLocal ha ev; rw [hr] at this; exact ⟨this, hb⟩
  | localB ev ep' out hr =>
    have := wf_stepLocal hb ev; rw [hr] at this; exact ⟨ha, this⟩
  | dropAB => exact ⟨ha, hb⟩
  | dropBA => exact ⟨ha, hb⟩
  | dupAB => exact ⟨ha, hb⟩
  | dupBA => exact ⟨ha, hb⟩

theorem systemWf_reachable {s s' : System} (hw : SystemWf s) (hr : SystemReachable s s') :
    SystemWf s' := by
  induction hr with
  | refl => exact hw
  | tail _ hst ih => exact systemWf_step ih hst

theorem systemWf_init : SystemWf {} := ⟨wf_default, wf_default⟩

/-- Corollary: `SND.UNA ≤ SND.NXT` and bounded buffers hold in every reachable
    state, under arbitrary adversarial delivery/loss/duplication. -/
theorem reachable_una_le_nxt {s : System} (hr : SystemReachable {} s) :
    SeqNum.le s.a.sndUna s.a.sndNxt = true ∧
    SeqNum.le s.b.sndUna s.b.sndNxt = true :=
  let hw := systemWf_reachable systemWf_init hr
  ⟨wf_le_una_nxt hw.1, wf_le_una_nxt hw.2⟩

end Tcp
