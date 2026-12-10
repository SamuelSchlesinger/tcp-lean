import TcpImpl.Compile.WrapRest

set_option autoImplicit false

namespace TcpImpl
open Tcp SeqNum

def gWrapRecv : WC (List S32) := do
  let rr ← gHandleReceive inEp ⟨34⟩
  let pr ← gResEp rr.ep
  let recvB ← gCnst (encNat 2048)
  let outB ← gCnst (encNat 6144)
  let so2 ← gAdd recvB rr.outLen
  gAssemble pr [rr.err, rr.outLen, rr.urgOut] [recvB, outB, rr.outLen, so2, recvB, rr.ep.recvLen]

def recvCd (pr : Endpoint × TcpResult (List UInt8 × Bool)) : CopyDesc :=
  let ol := (encRR pr.2).2.1
  { so1 := 2048, dn1 := 6144, ln1 := ol, so2 := 2048 + ol, dn2 := 2048, ln2 := pr.1.recvBuf.length }

def recvExtra (pr : Endpoint × TcpResult (List UInt8 × Bool)) : List BV :=
  [(encRR pr.2).1, encNat (encRR pr.2).2.1, boolBv (encRR pr.2).2.2]

theorem sp_wrapRecv {env rep nmx} (he : IsEp env nin inEp rep) (hm : IsN env nin ⟨34⟩ nmx) :
    let pr := handleReceive rep nmx
    Sp env nin gWrapRecv (fun outs o1 =>
      AllIs env o1 outs (outVals { ep := pr.1 } (recvExtra pr) (recvCd pr).vals) ∧ ResOk { ep := pr.1 }) := by
  dsimp only
  unfold gWrapRecv
  refine sp_bind sp_handleReceive fun rr _ _ hrr => ?_
  have _ := hrr.ep; have _ := hrr.outLen; have holle := hrr.outLen_le
  refine sp_bind sp_resEp fun pr _ _ hpr => ?_
  refine sp_bind (sp_cnstN 2048) fun recvB _ _ hrb => ?_
  refine sp_bind (sp_cnstN 6144) fun outB _ _ hob => ?_
  refine sp_bind (sp_addN (hbnd := by unfold bufCap at holle; omega)) fun so2 oso2 _ hso2 => ?_
  have hpr' : IsRes env oso2 pr _ := hpr.mono
  exact sp_assemble hpr'
    ⟨is_mono hrr.err, is_mono hrr.outLen.1, is_mono hrr.urgOut, trivial⟩
    ⟨is_mono hrb.1, is_mono hob.1, is_mono hrr.outLen.1, hso2.1, is_mono hrb.1, is_mono hrr.ep.recvLen.1, trivial⟩
    (Nat.le_refl _)

def recvChunk : TcpResult (List UInt8 × Bool) → List UInt8
  | .ok (bs, _) => bs
  | .err _ => []

theorem recv_shape (ep : Endpoint) (mx : Nat) :
    let pr := handleReceive ep mx
    let ol := (encRR pr.2).2.1
    ol ≤ ep.recvBuf.length ∧
    pr.1.sendBuf = ep.sendBuf ∧
    pr.1.recvBuf = ep.recvBuf.drop ol ∧
    recvChunk pr.2 = ep.recvBuf.take ol := by
  have hmo : ∀ e : Endpoint, (maybeOpenRcvWnd e).sendBuf = e.sendBuf ∧ (maybeOpenRcvWnd e).recvBuf = e.recvBuf := by
    intro e; unfold maybeOpenRcvWnd; dsimp only
    repeat (first | exact ⟨rfl, rfl⟩ | split)
  have hcu : ∀ e o c, (consumeUrg e o c).sendBuf = e.sendBuf ∧ (consumeUrg e o c).recvBuf = e.recvBuf := by
    intro e o c; unfold consumeUrg; dsimp only
    repeat (first | exact ⟨rfl, rfl⟩ | split)
  have hd : ∀ b,
      (encRR (doDrain' ep mx b).2).2.1 ≤ ep.recvBuf.length ∧
      (doDrain' ep mx b).1.sendBuf = ep.sendBuf ∧
      (doDrain' ep mx b).1.recvBuf = ep.recvBuf.drop (encRR (doDrain' ep mx b).2).2.1 ∧
      recvChunk (doDrain' ep mx b).2 = ep.recvBuf.take (encRR (doDrain' ep mx b).2).2.1 := by
    intro b; unfold doDrain'
    split
    · exact ⟨Nat.zero_le _, rfl, rfl, rfl⟩
    · dsimp only [encRR, recvChunk]
      have htkl : (ep.recvBuf.take (min mx ep.recvBuf.length)).length = min mx ep.recvBuf.length := by simp
      rw [htkl]
      refine ⟨by omega, ?_, ?_, rfl⟩
      · cases b <;> simp [(hmo _).1, (hcu _ _ _).1]
      · cases b <;> simp [(hmo _).2, (hcu _ _ _).2]
  have hrhs : handleReceive ep mx = match ep.state with
    | .Closed => (ep, .err .doesNotExist)
    | .Listen | .SynSent | .SynReceived => (ep, .err .wouldBlock)
    | .Established | .FinWait1 | .FinWait2 => doDrain' ep mx false
    | _ => doDrain' ep mx true := by unfold handleReceive doDrain'; cases ep.state <;> rfl
  dsimp only; rw [hrhs]
  generalize ep.state = ss
  cases ss <;> first | exact ⟨Nat.zero_le _, rfl, rfl, rfl⟩ | exact hd _

def EncodesRRes (st : VState) (pr : Endpoint × TcpResult (List UInt8 × Bool)) : Prop :=
  EncodesEp st pr.1 ∧ HoldsIdx st.regs 60 (recvExtra pr) ∧
  MemHas st.mem 6144 (recvChunk pr.2) ∧ (recvChunk pr.2).length ≤ bufCap

def recvCode : List UOp := compileTop gWrapRecv
set_option maxRecDepth 200000 in
theorem recvCode_n1 : nin ≤ recvCode.length := by decide +kernel
set_option maxRecDepth 200000 in
theorem recvCode_n2 : recvCode.length + nin ≤ nregs := by decide +kernel

theorem tcp_recv_subroutine_ok (entry cbase : BitVec 64) :
    Specs.Dsl.subroutine_ok (tcpExecLoaded entry cbase recvCode) entry
      (tcpExecDslSpec (γ := Endpoint × Nat) cbase
        (fun g st => EncodesEp st g.1 ∧ g.2 < 2 ^ 32 ∧ st.regs 34 = encNat g.2)
        (fun g st' => EncodesRRes st' (handleReceive g.1 g.2))) := by
  refine tcp_exec_subroutine_ok (compileTop_wf _) recvCode_n1 recvCode_n2 ?_
  rintro ⟨rep, nmx⟩ st ⟨henc, hmxlt, h34⟩
  dsimp only at *
  let pr := handleReceive rep nmx
  let ol := (encRR pr.2).2.1
  have ⟨holle, hsb, hrb, hrc⟩ := recv_shape rep nmx
  change ol ≤ rep.recvBuf.length at holle
  have hrbe : pr.1.recvBuf = rep.recvBuf.drop ol := hrb
  have hrbl : pr.1.recvBuf.length = rep.recvBuf.length - ol := by rw [hrbe, List.length_drop]
  have hrlle := henc.2.1.recvLen_le
  have h2048 : rep.recvBuf.length ≤ 2048 := by unfold bufCap at hrlle; omega
  have hcdok : (recvCd pr).ok := by
    unfold CopyDesc.ok CopyOk recvCd; dsimp only; unfold memSz
    change _ ∧ (2048 + ol + pr.1.recvBuf.length ≤ 8192 ∧ 2048 + pr.1.recvBuf.length ≤ 8192)
    rw [hrbl]; refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hm1_ep : EpMem (doCopy 2048 6144 ol st.mem) rep := by
    have hsl := henc.2.1.sendLen_le; unfold bufCap at hsl
    exact ⟨memHas_frame (Or.inr (by omega)) (Or.inl (by omega)) henc.2.2.1,
           memHas_frame (Or.inr (by omega)) (Or.inl (by omega)) henc.2.2.2⟩
  have hm1_out : MemHas (doCopy 2048 6144 ol st.mem) 6144 (recvChunk pr.2) := by
    rw [show recvChunk pr.2 = _ from hrc]
    have hc := memHas_copy (sbase := 2048) (dbase := 6144) (off := 0) (ln := ol)
      (Or.inr (by omega)) (by omega) henc.2.2.2
    simpa using hc
  have hmem : EpMem ((recvCd pr).apply st.mem) pr.1 := by
    unfold CopyDesc.apply recvCd; dsimp only
    change EpMem (doCopy (2048 + ol) 2048 pr.1.recvBuf.length (doCopy 2048 6144 ol st.mem)) pr.1
    have hnd2 : 2048 ≤ 2048 + ol ∨ 2048 + ol + pr.1.recvBuf.length ≤ 2048 := Or.inl (by omega)
    refine ⟨?_, ?_⟩
    · rw [show pr.1.sendBuf = _ from hsb]
      have hsl := henc.2.1.sendLen_le; unfold bufCap at hsl
      exact memHas_frame hnd2 (Or.inl (by omega)) hm1_ep.1
    · rw [hrbl, hrbe]
      have hc := memHas_copy (sbase := 2048) (dbase := 2048) (off := ol) (ln := rep.recvBuf.length - ol)
        (Or.inl (by omega)) (by omega) hm1_ep.2
      have htk : (rep.recvBuf.drop ol).take (rep.recvBuf.length - ol) = rep.recvBuf.drop ol :=
        List.take_of_length_le (by rw [List.length_drop]; omega)
      rw [htk] at hc; exact hc
  have hout : MemHas ((recvCd pr).apply st.mem) 6144 (recvChunk pr.2) := by
    unfold CopyDesc.apply recvCd; dsimp only
    change MemHas (doCopy (2048 + ol) 2048 pr.1.recvBuf.length (doCopy 2048 6144 ol st.mem)) 6144 _
    rw [hrbl]
    exact memHas_frame (Or.inl (by omega)) (Or.inr (by omega)) hm1_out
  have he := isEp_in (cs := recvCode) henc.1 henc.2.1
  have hmxi : IsN (execCode st.regs nin recvCode) nin ⟨34⟩ nmx :=
    ⟨is_exec_in (by decide) h34, hmxlt⟩
  have hres := href_gen (pr := { ep := pr.1 }) rfl hcdok (sp_wrapRecv he hmxi) hmem (by intro s hs; cases hs)
  have hclen : (recvChunk pr.2).length ≤ bufCap := by
    rw [show recvChunk pr.2 = _ from hrc, List.length_take]; unfold bufCap; omega
  exact ⟨hres.1, hres.2.1.1, hres.2.2.2, hres.2.2.1 ▸ hout, hclen⟩
end TcpImpl
