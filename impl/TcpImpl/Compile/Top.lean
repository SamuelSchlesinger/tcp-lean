import TcpImpl.Compile.Recv

set_option autoImplicit false

namespace TcpImpl
open Tcp SeqNum

def gId (a : S32) : WC S32 := gBor a a

theorem or_self_bv (v : BV) : v ||| v = v := by simp

theorem sp_id {env o oa a va} (ha : Is env oa a va := by assumption) (hla : oa ≤ o := by omega) :
    Sp env o (gId a) (fun r o1 => Is env o1 r va) := by
  unfold gId; sc sp_bor; exact or_self_bv va

-- Emit a list of gIds in order, returning Unit but knowing `env (o + k) = vals[k]`.
def gEmitOut : List S32 → WC Unit
  | [] => pure ()
  | s :: rest => do let _ ← gId s; gEmitOut rest

theorem gEmitOut_len (l : List S32) (o : Nat) : ((gEmitOut l).run o).2.length = l.length := by
  induction l generalizing o with
  | nil => rfl
  | cons hd tl ih =>
    show ([if hd.idx < o ∧ hd.idx < o then UOp.bor hd.idx hd.idx else UOp.cnst 0#32] ++ ((gEmitOut tl).run (o + 1)).2).length = tl.length + 1
    rw [List.length_append, ih]; simp; omega

def AllIs (env : Nat → BV) (o : Nat) : List S32 → List BV → Prop
  | [], [] => True
  | s :: ss, v :: vs => Is env o s v ∧ AllIs env o ss vs
  | _, _ => False

theorem AllIs.mono {env o o' ss vs} (h : AllIs env o ss vs) (hle : o ≤ o') : AllIs env o' ss vs := by
  induction ss generalizing vs with
  | nil => cases vs with | nil => trivial | cons _ _ => exact h.elim
  | cons _ tl ih =>
    cases vs with
    | nil => exact h.elim
    | cons _ _ => exact ⟨is_mono h.1 hle, ih h.2⟩

theorem AllIs.len_eq {env o ss vs} (h : AllIs env o ss vs) : ss.length = vs.length := by
  induction ss generalizing vs with
  | nil => cases vs with | nil => rfl | cons _ _ => exact h.elim
  | cons _ tl ih => cases vs with | nil => exact h.elim | cons _ _ => simp [ih h.2]

theorem ev_emitOut {env o} : ∀ {ss vs}, AllIs env o ss vs → Ev env o ((gEmitOut ss).run o).2 →
    ∀ k (hk : k < vs.length), env (o + k) = vs[k] := by
  intro ss
  induction ss generalizing o with
  | nil => intro vs ha _ k hk; cases vs with | nil => cases hk | cons _ _ => exact ha.elim
  | cons hd tl ih =>
    intro vs ha hev k hk
    cases vs with
    | nil => exact ha.elim
    | cons v vtl =>
      have hc : hd.idx < o ∧ hd.idx < o := ⟨ha.1.1, ha.1.1⟩
      change Ev env o ([if hd.idx < o ∧ hd.idx < o then UOp.bor hd.idx hd.idx else UOp.cnst 0#32] ++
        ((gEmitOut tl).run (o + 1)).2) at hev
      rw [ev_append_iff] at hev
      cases k with
      | zero =>
        have h0 := hev.1.1
        simp [hc, evalOp, ha.1.2] at h0
        simpa using h0
      | succ k =>
        have hk' : k < vtl.length := by simp at hk; omega
        have hr := ih (ha.2.mono (Nat.le_succ o)) hev.2 k hk'
        have hoe : o + 1 + k = o + (k + 1) := by omega
        rw [hoe] at hr; exact hr

-- Wrap top: gen body (producing 128 outs), then emit them.
def compileTop (body : WC (List S32)) : List UOp :=
  ((do let outs ← body; gEmitOut outs).run nin).2

theorem compileTop_wf (body : WC (List S32)) : Wf nin (compileTop body) :=
  WC.hwf _ nin

theorem compileTop_len (body : WC (List S32)) :
    (compileTop body).length = (body.run nin).2.length + (body.run nin).1.length := by
  show ((body.run nin).2 ++ ((gEmitOut (body.run nin).1).run (nin + (body.run nin).2.length)).2).length = _
  rw [List.length_append, gEmitOut_len]

theorem compileTop_ok {body : WC (List S32)} {regs : Nat → BV} {vs : List BV}
    (hlen : vs.length = nin)
    (hsp : Sp (execCode regs nin (compileTop body)) nin body (fun outs o1 => AllIs (execCode regs nin (compileTop body)) o1 outs vs)) :
    ∀ k (hk : k < nin), writeback (compileTop body).length (execCode regs nin (compileTop body)) k =
      vs[k]'(hlen.symm ▸ hk) := by
  intro k hk
  let env := execCode regs nin (compileTop body)
  have hev : Ev env nin (compileTop body) := execCode_ev (compileTop_wf body)
  change Ev env nin ((body.run nin).2 ++ ((gEmitOut (body.run nin).1).run (nin + (body.run nin).2.length)).2) at hev
  rw [ev_append_iff] at hev
  have hall : AllIs env (endO body nin) (body.run nin).1 vs := hsp hev.1
  have hout := ev_emitOut hall hev.2 k (hlen.symm ▸ hk)
  have hslen : (body.run nin).1.length = nin := hall.len_eq.trans hlen
  unfold writeback
  rw [ite_eq_left hk, compileTop_len, hslen]
  have hoe : (body.run nin).2.length + nin + k = endO body nin + k := by unfold endO; omega
  rw [hoe]; exact hout


theorem AllIs.append {env o ss1 vs1 ss2 vs2} (h1 : AllIs env o ss1 vs1) (h2 : AllIs env o ss2 vs2) :
    AllIs env o (ss1 ++ ss2) (vs1 ++ vs2) := by
  induction ss1 generalizing vs1 with
  | nil => cases vs1 with | nil => exact h2 | cons _ _ => exact h1.elim
  | cons _ tl ih => cases vs1 with | nil => exact h1.elim | cons _ _ => exact ⟨h1.1, ih h1.2⟩

def epVals (ep : Endpoint) : List BV := [
  encState ep.state,
  encU32 ep.localAddr,
  encU16 ep.localPort,
  encU32 ep.remoteAddr,
  encU16 ep.remotePort,
  boolBv ep.remoteSpecified,
  boolBv ep.remoteWasSpecified,
  boolBv ep.passive,
  encSeq ep.iss,
  encSeq ep.sndUna,
  encSeq ep.sndNxt,
  encU16 ep.sndWnd,
  encSeq ep.sndWl1,
  encSeq ep.sndWl2,
  encU16 ep.sndMaxWnd,
  boolBv ep.sndUrg,
  encSeq ep.sndUp,
  encSeq ep.irs,
  encSeq ep.rcvNxt,
  encU16 ep.rcvWnd,
  boolBv ep.rcvUrg,
  encSeq ep.rcvUp,
  encU16 ep.rcvMss,
  encU16 ep.sndMss,
  boolBv ep.nagle,
  encNat ep.sndBufCap,
  encU16 ep.rcvBufCap,
  encNat ep.sendBuf.length,
  encNat ep.recvBuf.length,
  boolBv ep.synAcked,
  boolBv ep.closeRequested,
  boolBv ep.finAcked,
  boolBv ep.ackNow,
  boolBv ep.swsOverride]

def SEp.toList (e : SEp) : List S32 := [
e.state, e.localAddr, e.localPort, e.remoteAddr, e.remotePort, e.remoteSpecified, e.remoteWasSpecified, e.passive, e.iss, e.sndUna, e.sndNxt, e.sndWnd, e.sndWl1, e.sndWl2, e.sndMaxWnd, e.sndUrg, e.sndUp, e.irs, e.rcvNxt, e.rcvWnd, e.rcvUrg, e.rcvUp, e.rcvMss, e.sndMss, e.nagle, e.sndBufCap, e.rcvBufCap, e.sendLen, e.recvLen, e.synAcked, e.closeRequested, e.finAcked, e.ackNow, e.swsOverride]

theorem allIs_ep {env o e ep} (h : IsEp env o e ep) : AllIs env o e.toList (epVals ep) :=
  ⟨h.state, h.localAddr, h.localPort, h.remoteAddr, h.remotePort, h.remoteSpecified, h.remoteWasSpecified, h.passive, h.iss, h.sndUna, h.sndNxt, h.sndWnd, h.sndWl1, h.sndWl2, h.sndMaxWnd, h.sndUrg, h.sndUp, h.irs, h.rcvNxt, h.rcvWnd, h.rcvUrg, h.rcvUp, h.rcvMss, h.sndMss, h.nagle, h.sndBufCap.1, h.rcvBufCap, h.sendLen.1, h.recvLen.1, h.synAcked, h.closeRequested, h.finAcked, h.ackNow, h.swsOverride, trivial⟩

structure SmallEp (ep : Endpoint) : Prop where
  sndBufCap_le : ep.sndBufCap ≤ bufCap
  rcvBufCap_le : ep.rcvBufCap.toNat ≤ bufCap
  sendLen_le : ep.sendBuf.length ≤ bufCap
  recvLen_le : ep.recvBuf.length ≤ bufCap

theorem IsEp.small {env o e ep} (h : IsEp env o e ep) : SmallEp ep :=
  ⟨h.sndBufCap_le, h.rcvBufCap_le, h.sendLen_le, h.recvLen_le⟩

def HoldsAt (regs : Nat → BV) (base : Nat) : List BV → Prop
  | [] => True
  | v :: vs => regs base = v ∧ HoldsAt regs (base + 1) vs

theorem is_exec_in {regs cs k v} (hk : k < nin) (hv : regs k = v) :
    Is (execCode regs nin cs) nin ⟨k⟩ v := ⟨hk, (execCode_lt hk).trans hv⟩

theorem bufCap_lt32 {n : Nat} (h : n ≤ bufCap) : n < 2 ^ 32 := by unfold bufCap at h; omega

def inEp : SEp where
  state := ⟨0⟩
  localAddr := ⟨1⟩
  localPort := ⟨2⟩
  remoteAddr := ⟨3⟩
  remotePort := ⟨4⟩
  remoteSpecified := ⟨5⟩
  remoteWasSpecified := ⟨6⟩
  passive := ⟨7⟩
  iss := ⟨8⟩
  sndUna := ⟨9⟩
  sndNxt := ⟨10⟩
  sndWnd := ⟨11⟩
  sndWl1 := ⟨12⟩
  sndWl2 := ⟨13⟩
  sndMaxWnd := ⟨14⟩
  sndUrg := ⟨15⟩
  sndUp := ⟨16⟩
  irs := ⟨17⟩
  rcvNxt := ⟨18⟩
  rcvWnd := ⟨19⟩
  rcvUrg := ⟨20⟩
  rcvUp := ⟨21⟩
  rcvMss := ⟨22⟩
  sndMss := ⟨23⟩
  nagle := ⟨24⟩
  sndBufCap := ⟨25⟩
  rcvBufCap := ⟨26⟩
  sendLen := ⟨27⟩
  recvLen := ⟨28⟩
  synAcked := ⟨29⟩
  closeRequested := ⟨30⟩
  finAcked := ⟨31⟩
  ackNow := ⟨32⟩
  swsOverride := ⟨33⟩

def HoldsIdx (regs : Nat → BV) (base : Nat) (vs : List BV) : Prop :=
  ∀ i (hi : i < vs.length), regs (base + i) = vs[i]

theorem holdsIdx_append {regs base vs1 vs2}
    (h1 : HoldsIdx regs base vs1) (h2 : HoldsIdx regs (base + vs1.length) vs2) :
    HoldsIdx regs base (vs1 ++ vs2) := by
  intro i hi
  by_cases hlt : i < vs1.length
  · rw [List.getElem_append_left hlt]; exact h1 i hlt
  · rw [List.getElem_append_right (by omega)]
    have := h2 (i - vs1.length) (by rw [List.length_append] at hi; omega)
    have ha : base + vs1.length + (i - vs1.length) = base + i := by omega
    rw [ha] at this; exact this

theorem holdsIdx_left {regs base vs1 vs2} (h : HoldsIdx regs base (vs1 ++ vs2)) :
    HoldsIdx regs base vs1 := by
  intro i hi
  have := h i (by rw [List.length_append]; omega)
  rw [List.getElem_append_left hi] at this; exact this

theorem holdsIdx_right {regs base vs1 vs2} (h : HoldsIdx regs base (vs1 ++ vs2)) :
    HoldsIdx regs (base + vs1.length) vs2 := by
  intro i hi
  have hv := h (vs1.length + i) (by rw [List.length_append]; omega)
  rw [List.getElem_append_right (by omega)] at hv
  have ha : base + (vs1.length + i) = base + vs1.length + i := by omega
  have hs : vs1.length + i - vs1.length = i := by omega
  rw [ha] at hv; simp only [hs] at hv; exact hv

theorem holdsIdx_getD {regs vs k v} (h : HoldsIdx regs 0 vs) (hk : k < vs.length)
    (heq : vs.getD k 0#32 = v) : regs k = v := by
  have hv := h k hk; simp only [Nat.zero_add] at hv
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at heq
  exact hv.trans heq

theorem epVals_len (ep : Endpoint) : (epVals ep).length = 34 := rfl

theorem isEp_in {regs cs ep} (hh : HoldsIdx regs 0 (epVals ep)) (hs : SmallEp ep) :
    IsEp (execCode regs nin cs) nin inEp ep where
  state := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  localAddr := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  localPort := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  remoteAddr := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  remotePort := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  remoteSpecified := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  remoteWasSpecified := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  passive := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  iss := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  sndUna := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  sndNxt := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  sndWnd := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  sndWl1 := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  sndWl2 := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  sndMaxWnd := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  sndUrg := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  sndUp := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  irs := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  rcvNxt := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  rcvWnd := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  rcvUrg := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  rcvUp := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  rcvMss := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  sndMss := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  nagle := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  sndBufCap := ⟨is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl), bufCap_lt32 hs.sndBufCap_le⟩
  sndBufCap_le := hs.sndBufCap_le
  rcvBufCap := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  rcvBufCap_le := hs.rcvBufCap_le
  sendLen := ⟨is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl), bufCap_lt32 hs.sendLen_le⟩
  sendLen_le := hs.sendLen_le
  recvLen := ⟨is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl), bufCap_lt32 hs.recvLen_le⟩
  recvLen_le := hs.recvLen_le
  synAcked := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  closeRequested := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  finAcked := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  ackNow := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)
  swsOverride := is_exec_in (by decide) (holdsIdx_getD hh (by rw [epVals_len]; decide) rfl)

def segVals (seg : Segment) : List BV := [
  encU32 seg.srcAddr,
  encU32 seg.dstAddr,
  encU16 seg.srcPort,
  encU16 seg.dstPort,
  encSeq seg.seq,
  encSeq seg.ackNum,
  boolBv seg.ctl.cwr,
  boolBv seg.ctl.ece,
  boolBv seg.ctl.urg,
  boolBv seg.ctl.ack,
  boolBv seg.ctl.psh,
  boolBv seg.ctl.rst,
  boolBv seg.ctl.syn,
  boolBv seg.ctl.fin,
  encU16 seg.window,
  encU16 seg.urgPtr,
  boolBv seg.mss.isSome,
  encU16 (seg.mss.getD 0),
  encNat seg.data.length]

def SSeg.toList (s : SSeg) : List S32 := [
s.srcAddr, s.dstAddr, s.srcPort, s.dstPort, s.seq, s.ackNum, s.cwr, s.ece, s.urg, s.ack, s.psh, s.rst, s.syn, s.fin, s.window, s.urgPtr, s.mssSome, s.mssVal, s.dataLen]

theorem allIs_seg {env o s sg} (h : IsSeg env o s sg) : AllIs env o s.toList (segVals sg) :=
  ⟨h.srcAddr, h.dstAddr, h.srcPort, h.dstPort, h.seq, h.ackNum, h.cwr, h.ece, h.urg, h.ack, h.psh, h.rst, h.syn, h.fin, h.window, h.urgPtr, h.mssSome, h.mssVal, h.dataLen.1, trivial⟩

theorem segVals_len (seg : Segment) : (segVals seg).length = 19 := rfl

def inSeg : SSeg where
  srcAddr := ⟨34⟩
  dstAddr := ⟨35⟩
  srcPort := ⟨36⟩
  dstPort := ⟨37⟩
  seq := ⟨38⟩
  ackNum := ⟨39⟩
  cwr := ⟨40⟩
  ece := ⟨41⟩
  urg := ⟨42⟩
  ack := ⟨43⟩
  psh := ⟨44⟩
  rst := ⟨45⟩
  syn := ⟨46⟩
  fin := ⟨47⟩
  window := ⟨48⟩
  urgPtr := ⟨49⟩
  mssSome := ⟨50⟩
  mssVal := ⟨51⟩
  dataLen := ⟨52⟩

theorem holdsIdx_getD' {regs vs base k v} (h : HoldsIdx regs base vs) (hle : base ≤ k)
    (hk : k - base < vs.length) (heq : vs.getD (k - base) 0#32 = v) : regs k = v := by
  have hv := h (k - base) hk
  have ha : base + (k - base) = k := by omega
  rw [ha] at hv
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at heq
  exact hv.trans heq

theorem isSeg_in {regs cs seg} (hh : HoldsIdx regs 34 (segVals seg)) (hsl : seg.data.length ≤ bufCap) :
    IsSeg (execCode regs nin cs) nin inSeg seg where
  srcAddr := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  dstAddr := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  srcPort := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  dstPort := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  seq := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  ackNum := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  cwr := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  ece := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  urg := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  ack := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  psh := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  rst := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  syn := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  fin := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  window := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  urgPtr := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  mssSome := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  mssVal := is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl)
  dataLen := ⟨is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [segVals_len]; decide) rfl), bufCap_lt32 hsl⟩
  dataLen_le := hsl

theorem compileTop_holds {body : WC (List S32)} {regs : Nat → BV} {vs : List BV}
    (hlen : vs.length = nin)
    (hsp : Sp (execCode regs nin (compileTop body)) nin body
      (fun outs o1 => AllIs (execCode regs nin (compileTop body)) o1 outs vs)) :
    HoldsIdx (writeback (compileTop body).length (execCode regs nin (compileTop body))) 0 vs := by
  intro i hi
  simp only [Nat.zero_add]
  exact compileTop_ok hlen hsp i (hlen ▸ hi)


def gCanonSegs (ss : SSegs) : WC SSegs := do
  let em ← gEmptySeg
  let sg ← gIteSeg ss.present ss.seg em
  pure ⟨ss.present, sg⟩

def segsVals : List Segment → List BV
  | [s] => boolBv true :: segVals s
  | _ => boolBv false :: segVals {}

theorem segsVals_len (ls : List Segment) : (segsVals ls).length = 20 := by
  rcases ls with _ | ⟨hd, _ | _⟩ <;> rfl

def SSegs.toList (ss : SSegs) : List S32 := ss.present :: ss.seg.toList

theorem sp_canonSegs {env o os ss ls} (h : IsSegs env os ss ls := by assumption) (hls : os ≤ o := by omega) :
    Sp env o (gCanonSegs ss) (fun r o1 => AllIs env o1 r.toList (segsVals ls)) := by
  rcases h with ⟨b, sg, hb, hsg, heq⟩
  unfold gCanonSegs
  sb sp_emptySeg
  refine sp_bind sp_iteSeg fun _ _ _ hsg' => ?_
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at heq hsg'
    subst heq
    exact sp_pure ⟨is_mono hb, allIs_seg hsg'⟩
  · simp only [↓reduceIte] at heq hsg'
    subst heq
    exact sp_pure ⟨is_mono hb, allIs_seg hsg'⟩

def sigsVals (ls : List Signal) : List BV := [
  boolBv (decide (.established ∈ ls)), boolBv (decide (.connectionRefused ∈ ls)),
  boolBv (decide (.connectionReset ∈ ls)), boolBv (decide (.timedOut ∈ ls)),
  boolBv (decide (.urgentData ∈ ls)), boolBv (decide (.connectionClosing ∈ ls))]

theorem sigsVals_len (ls : List Signal) : (sigsVals ls).length = 6 := rfl

def SSigs.toList (ss : SSigs) : List S32 := [ss.est, ss.ref, ss.rst, ss.tim, ss.urg, ss.cls]

theorem decode_mem_est (a b c d e f : Bool) : decide (Signal.established ∈ decodeSigs a b c d e f) = a := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
theorem decode_mem_ref (a b c d e f : Bool) : decide (Signal.connectionRefused ∈ decodeSigs a b c d e f) = b := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
theorem decode_mem_rst (a b c d e f : Bool) : decide (Signal.connectionReset ∈ decodeSigs a b c d e f) = c := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
theorem decode_mem_tim (a b c d e f : Bool) : decide (Signal.timedOut ∈ decodeSigs a b c d e f) = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
theorem decode_mem_urg (a b c d e f : Bool) : decide (Signal.urgentData ∈ decodeSigs a b c d e f) = e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
theorem decode_mem_cls (a b c d e f : Bool) : decide (Signal.connectionClosing ∈ decodeSigs a b c d e f) = f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem allIs_sigs {env o ss ls} (h : IsSigs env o ss ls) : AllIs env o ss.toList (sigsVals ls) := by
  rcases h with ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6, rfl⟩
  unfold sigsVals
  rw [decode_mem_est, decode_mem_ref, decode_mem_rst, decode_mem_tim, decode_mem_urg, decode_mem_cls]
  exact ⟨h1, h2, h3, h4, h5, h6, trivial⟩


def SegsOk (ls : List Segment) : Prop :=
  ls.length ≤ 1 ∧ ∀ s ∈ ls, s.data.length ≤ bufCap

theorem IsSegs.ok {env o ss ls} (h : IsSegs env o ss ls) : SegsOk ls := by
  rcases h with ⟨b, sg, _, hs, rfl⟩
  cases b
  · simp [SegsOk]
  · refine ⟨by simp, fun s hm => ?_⟩
    simp at hm; subst hm; exact hs.dataLen_le

def SigsOk (ls : List Signal) : Prop :=
  ∃ a b c d e f, ls = decodeSigs a b c d e f

theorem IsSigs.ok {env o ss ls} (h : IsSigs env o ss ls) : SigsOk ls := by
  rcases h with ⟨a, b, c, d, e, f, _, _, _, _, _, _, he⟩
  exact ⟨a, b, c, d, e, f, he⟩

def ResOk (pr : ProcessResult) : Prop := SmallEp pr.ep ∧ SegsOk pr.segs ∧ SigsOk pr.signals

theorem IsRes.ok {env o sr pr} (h : IsRes env o sr pr) : ResOk pr :=
  ⟨h.ep.small, h.segs.ok, h.sigs.ok⟩

def resVals (pr : ProcessResult) : List BV :=
  epVals pr.ep ++ segsVals pr.segs ++ sigsVals pr.signals

theorem resVals_len (pr : ProcessResult) : (resVals pr).length = 60 := by
  simp [resVals, epVals_len, segsVals_len, sigsVals_len]

def gCanonRes (sr : SRes) : WC (List S32) := do
  let css ← gCanonSegs sr.segs
  pure (sr.ep.toList ++ css.toList ++ sr.sigs.toList)

theorem sp_canonRes {env o os sr pr} (h : IsRes env os sr pr := by assumption) (hls : os ≤ o := by omega) :
    Sp env o (gCanonRes sr) (fun r o1 => AllIs env o1 r (resVals pr) ∧ ResOk pr) := by
  have _ := h.segs
  unfold gCanonRes
  refine sp_bind sp_canonSegs fun _ _ _ hcss => sp_pure ⟨?_, h.ok⟩
  exact ((allIs_ep h.ep).mono (by omega)).append hcss |>.append ((allIs_sigs h.sigs).mono (by omega))

theorem allIs_replicate_zero {env o z} (hz : Is env o z 0#32) (n : Nat) :
    AllIs env o (List.replicate n z) (List.replicate n 0#32) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨hz, ih⟩

-- outVals assembles: res (60), extra (3 for err/outLen/urg), 57 pad, 6 copies, 2 pad = 128.
def outVals (pr : ProcessResult) (extra copies : List BV) : List BV :=
  resVals pr ++ extra ++ List.replicate 57 0#32 ++ copies ++ List.replicate 2 0#32

theorem outVals_len {pr extra copies} (he : extra.length = 3) (hc : copies.length = 6) :
    (outVals pr extra copies).length = nin := by
  simp [outVals, resVals_len, he, hc, nin]

def gAssemble (sr : SRes) (extra copies : List S32) : WC (List S32) := do
  let rl ← gCanonRes sr
  let z ← gCnst 0#32
  pure (rl ++ extra ++ List.replicate 57 z ++ copies ++ List.replicate 2 z)

theorem sp_assemble {env o os sr pr extra vex copies vcp}
    (hr : IsRes env os sr pr) (he : AllIs env os extra vex) (hc : AllIs env os copies vcp)
    (hls : os ≤ o := by omega) :
    Sp env o (gAssemble sr extra copies) (fun r o1 => AllIs env o1 r (outVals pr vex vcp) ∧ ResOk pr) := by
  have hr' := hr.mono hls
  unfold gAssemble
  refine sp_bind (sp_canonRes (h := hr') (hls := Nat.le_refl o)) fun _ _ _ hrl => ?_
  refine sp_bind sp_cnst fun _ _ _ hz => sp_pure ⟨?_, hrl.2⟩
  exact (((hrl.1.mono (by omega)).append (he.mono (by omega))).append
    (allIs_replicate_zero hz 57)).append (hc.mono (by omega)) |>.append (allIs_replicate_zero hz 2)

-- Get ok properties from compileTop:
theorem compileTop_holds_and {body : WC (List S32)} {regs : Nat → BV} {vs : List BV} {Q : Prop}
    (hlen : vs.length = nin)
    (hsp : Sp (execCode regs nin (compileTop body)) nin body
      (fun outs o1 => AllIs (execCode regs nin (compileTop body)) o1 outs vs ∧ Q)) :
    HoldsIdx (writeback (compileTop body).length (execCode regs nin (compileTop body))) 0 vs ∧ Q := by
  have hev : Ev (execCode regs nin (compileTop body)) nin (compileTop body) := execCode_ev (compileTop_wf body)
  change Ev _ nin ((body.run nin).2 ++ _) at hev
  rw [ev_append_iff] at hev
  refine ⟨compileTop_holds hlen (sp_conseq hsp fun _ _ _ hp => hp.1), (hsp hev.1).2⟩

theorem outVals_copies {regs pr vex v0 v1 v2 v3 v4 v5} (he : vex.length = 3)
    (hh : HoldsIdx regs 0 (outVals pr vex [v0, v1, v2, v3, v4, v5])) :
    regs 120 = v0 ∧ regs 121 = v1 ∧ regs 122 = v2 ∧ regs 123 = v3 ∧ regs 124 = v4 ∧ regs 125 = v5 := by
  unfold outVals at hh
  have hh1 := holdsIdx_right (holdsIdx_left hh)
  have hpre : (resVals pr ++ vex ++ List.replicate 57 0#32).length = 120 := by
    simp [resVals_len, he]
  rw [hpre, Nat.zero_add] at hh1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact holdsIdx_getD' hh1 (by decide) (by simp) rfl

theorem outVals_ep {regs pr vex vcp}
    (hh : HoldsIdx regs 0 (outVals pr vex vcp)) : HoldsIdx regs 0 (epVals pr.ep) := by
  unfold outVals resVals at hh
  exact holdsIdx_left (holdsIdx_left (holdsIdx_left (holdsIdx_left (holdsIdx_left (holdsIdx_left hh)))))

theorem outVals_segs {regs pr vex vcp}
    (hh : HoldsIdx regs 0 (outVals pr vex vcp)) : HoldsIdx regs 34 (segsVals pr.segs) := by
  have hr : HoldsIdx regs 0 (resVals pr) := by
    unfold outVals at hh
    exact holdsIdx_left (holdsIdx_left (holdsIdx_left (holdsIdx_left hh)))
  unfold resVals at hr
  have := holdsIdx_right (holdsIdx_left hr)
  rw [epVals_len, Nat.zero_add] at this; exact this

theorem outVals_sigs {regs pr vex vcp}
    (hh : HoldsIdx regs 0 (outVals pr vex vcp)) : HoldsIdx regs 54 (sigsVals pr.signals) := by
  have hr : HoldsIdx regs 0 (resVals pr) := by
    unfold outVals at hh
    exact holdsIdx_left (holdsIdx_left (holdsIdx_left (holdsIdx_left hh)))
  unfold resVals at hr
  have := holdsIdx_right hr
  have hl : (epVals pr.ep ++ segsVals pr.segs).length = 54 := by simp [epVals_len, segsVals_len]
  rw [hl, Nat.zero_add] at this; exact this

theorem outVals_extra {regs pr vex vcp}
    (hh : HoldsIdx regs 0 (outVals pr vex vcp)) : HoldsIdx regs 60 vex := by
  unfold outVals at hh
  have := holdsIdx_right (holdsIdx_left (holdsIdx_left (holdsIdx_left hh)))
  rw [resVals_len, Nat.zero_add] at this; exact this


def u8bv (u : UInt8) : BitVec 8 := u.toBitVec

def MemHas (mem : Nat → BitVec 8) (base : Nat) (bs : List UInt8) : Prop :=
  ∀ i (hi : i < bs.length), mem (base + i) = u8bv bs[i]

theorem doCopy_spec {so dn ln : Nat} {mem : Nat → BitVec 8} (hnd : dn ≤ so ∨ so + ln ≤ dn) (x : Nat) :
    doCopy so dn ln mem x = if dn ≤ x ∧ x < dn + ln then mem (so + (x - dn)) else mem x := by
  induction ln generalizing so dn mem with
  | zero =>
    have hn : ¬ (dn ≤ x ∧ x < dn + 0) := by omega
    simp only [doCopy, hn, ↓reduceIte]
  | succ ln ih =>
    unfold doCopy
    rw [ih (by omega)]
    by_cases h1 : dn + 1 ≤ x ∧ x < dn + 1 + ln
    · have h2 : dn ≤ x ∧ x < dn + (ln + 1) := by omega
      have hne : so + 1 + (x - (dn + 1)) ≠ dn := by omega
      have ha : so + 1 + (x - (dn + 1)) = so + (x - dn) := by omega
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right hne, ha]
    · rw [ite_eq_right h1]
      by_cases hxd : x = dn
      · subst hxd
        have h2 : x ≤ x ∧ x < x + (ln + 1) := by omega
        rw [ite_eq_left rfl, ite_eq_left h2, Nat.sub_self, Nat.add_zero]
      · have hn : ¬ (dn ≤ x ∧ x < dn + (ln + 1)) := by omega
        rw [ite_eq_right hxd, ite_eq_right hn]

theorem memHas_frame {so dn ln base : Nat} {mem : Nat → BitVec 8} {bs : List UInt8}
    (hnd : dn ≤ so ∨ so + ln ≤ dn)
    (hdisj : base + bs.length ≤ dn ∨ dn + ln ≤ base)
    (hm : MemHas mem base bs) :
    MemHas (doCopy so dn ln mem) base bs := by
  intro i hi
  rw [doCopy_spec hnd]
  have hn : ¬ (dn ≤ base + i ∧ base + i < dn + ln) := by omega
  simp only [hn, ↓reduceIte, hm i hi]

theorem memHas_zero {so dn : Nat} {mem : Nat → BitVec 8} :
    doCopy so dn 0 mem = mem := rfl

-- forward copy with disjoint or shift-left into slice:
theorem memHas_copy {sbase dbase off ln : Nat} {mem : Nat → BitVec 8} {bs : List UInt8}
    (hnd : dbase ≤ sbase + off ∨ sbase + off + ln ≤ dbase)
    (hoff : off + ln ≤ bs.length)
    (hm : MemHas mem sbase bs) :
    MemHas (doCopy (sbase + off) dbase ln mem) dbase ((bs.drop off).take ln) := by
  intro i hi
  have hilt : i < ln := by simp at hi; omega
  rw [doCopy_spec hnd]
  have hy : dbase ≤ dbase + i ∧ dbase + i < dbase + ln := by omega
  simp only [hy, and_self, ↓reduceIte]
  have ha : sbase + off + (dbase + i - dbase) = sbase + (off + i) := by omega
  rw [ha, hm (off + i) (by omega)]
  congr 1; rw [List.getElem_take, List.getElem_drop]

theorem memHas_append {sbase dbase off ln : Nat} {mem : Nat → BitVec 8} {sbs dbs : List UInt8}
    (hnd : dbase + dbs.length ≤ sbase + off ∨ sbase + off + ln ≤ dbase + dbs.length)
    (hoff : off + ln ≤ sbs.length)
    (hms : MemHas mem sbase sbs) (hmd : MemHas mem dbase dbs) :
    MemHas (doCopy (sbase + off) (dbase + dbs.length) ln mem) dbase (dbs ++ (sbs.drop off).take ln) := by
  intro i hi
  by_cases hlt : i < dbs.length
  · rw [List.getElem_append_left hlt]
    exact memHas_frame hnd (Or.inl (Nat.le_refl _)) hmd i hlt
  · rw [List.getElem_append_right (by omega)]
    have hi' : i - dbs.length < ((sbs.drop off).take ln).length := by
      rw [List.length_append] at hi; omega
    have := memHas_copy hnd hoff hms (i - dbs.length) hi'
    have ha : dbase + dbs.length + (i - dbs.length) = dbase + i := by omega
    rw [ha] at this; exact this

theorem memHas_nil {mem : Nat → BitVec 8} {base : Nat} : MemHas mem base [] := by
  intro i hi; cases hi

-- region offsets: 0 send, 2048 recv, 4096 in, 6144 out.
def EpMem (mem : Nat → BitVec 8) (ep : Endpoint) : Prop :=
  MemHas mem 0 ep.sendBuf ∧ MemHas mem 2048 ep.recvBuf

def EncodesEp (st : VState) (ep : Endpoint) : Prop :=
  HoldsIdx st.regs 0 (epVals ep) ∧ SmallEp ep ∧ EpMem st.mem ep

end TcpImpl
