import TcpImpl.Compile.User

set_option autoImplicit false

namespace TcpImpl
open Tcp SeqNum

def gMaybeOpen (ep : SEp) : WC SEp := do
  let uw ← gAdd ep.recvLen ep.rcvWnd
  let bad ← gUlt ep.rcvBufCap uw
  let cu ← gSsub ep.rcvBufCap ep.recvLen
  let red ← gSsub cu ep.rcvWnd
  let one ← gCnst (encNat 1)
  let ge1 ← gUle one red
  let r2 ← gAdd red red
  let r21 ← gAdd r2 one
  let chalf ← gUle ep.rcvBufCap r21
  let thalf ← gBand ge1 chalf
  let mssm ← gMax one ep.sndMss
  let tmss ← gUle mssm red
  let tok ← gBor thalf tmss
  let nbad ← gNot bad
  let doit ← gBand nbad tok
  let nwd ← gIte doit cu ep.rcvWnd
  let nak ← gBor ep.ackNow doit
  pure { ep with rcvWnd := nwd, ackNow := nak }

theorem sp_maybeOpen {env o oe ep rep}
    (he : IsEp env oe ep rep := by assumption) (hle : oe ≤ o := by omega) :
    Sp env o (gMaybeOpen ep) (fun r o1 => IsEp env o1 r (maybeOpenRcvWnd rep)) := by
  have _ := he.recvLen; have _ := isN_of_u16 he.rcvWnd; have _ := isN_of_u16 he.rcvBufCap
  have _ := isN_of_u16 he.sndMss; have _ := he.ackNow; have hrwi := he.rcvWnd
  have _ := he.recvLen_le
  have _ : rep.rcvWnd.toNat < 65536 := rep.rcvWnd.toNat_lt_size
  have _ : rep.rcvBufCap.toNat < 65536 := rep.rcvBufCap.toNat_lt_size
  unfold gMaybeOpen
  sb (sp_addN (hbnd := by unfold bufCap at *; omega))
  sb sp_ultN
  refine sp_bind sp_ssubN fun cu ocu _ hcun => ?_
  have _ := is_ofNat16 hcun (by omega)
  sb sp_ssubN; sb (sp_cnstN 1); sb sp_uleN
  sb (sp_addN (hbnd := by omega))
  sb (sp_addN (hbnd := by omega))
  sb sp_uleN; sb sp_andB; sb sp_maxN; sb sp_uleN; sb sp_orB; sb sp_not; sb sp_andB
  refine sp_bind sp_ite16 fun _ _ _ hnwd => ?_
  refine sp_bind sp_orB fun _ _ _ hnak => ?_
  have hdoit : ((!decide (rep.rcvBufCap.toNat < rep.recvBuf.length + rep.rcvWnd.toNat) &&
    ((decide (1 ≤ rep.rcvBufCap.toNat - rep.recvBuf.length - rep.rcvWnd.toNat) &&
      decide (rep.rcvBufCap.toNat ≤
        (rep.rcvBufCap.toNat - rep.recvBuf.length - rep.rcvWnd.toNat) +
        (rep.rcvBufCap.toNat - rep.recvBuf.length - rep.rcvWnd.toNat) + 1)) ||
     decide (max 1 rep.sndMss.toNat ≤ rep.rcvBufCap.toNat - rep.recvBuf.length - rep.rcvWnd.toNat))) = true) ↔
    (¬ rep.recvBuf.length + rep.rcvWnd.toNat > rep.rcvBufCap.toNat ∧
     rep.rcvBufCap.toNat - rep.recvBuf.length - rep.rcvWnd.toNat >=
       min (max 1 (rep.rcvBufCap.toNat / 2)) (max 1 rep.sndMss.toNat)) := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  refine sp_pure ?_
  generalize hbe : (!decide (rep.rcvBufCap.toNat < rep.recvBuf.length + rep.rcvWnd.toNat) &&
    ((decide (1 ≤ rep.rcvBufCap.toNat - rep.recvBuf.length - rep.rcvWnd.toNat) &&
      decide (rep.rcvBufCap.toNat ≤
        (rep.rcvBufCap.toNat - rep.recvBuf.length - rep.rcvWnd.toNat) +
        (rep.rcvBufCap.toNat - rep.recvBuf.length - rep.rcvWnd.toNat) + 1)) ||
     decide (max 1 rep.sndMss.toNat ≤ rep.rcvBufCap.toNat - rep.recvBuf.length - rep.rcvWnd.toNat))) = dd at hnwd hnak hdoit
  unfold maybeOpenRcvWnd; dsimp only
  cases dd
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false, false_iff] at hnwd hnak hdoit
    by_cases hc1 : rep.recvBuf.length + rep.rcvWnd.toNat > rep.rcvBufCap.toNat
    · simp only [hc1, ↓reduceIte]
      exact { he.mono with rcvWnd := is_mono hnwd, ackNow := hnak }
    · have hc2 : ¬ (rep.rcvBufCap.toNat - rep.recvBuf.length - rep.rcvWnd.toNat >=
          min (max 1 (rep.rcvBufCap.toNat / 2)) (max 1 rep.sndMss.toNat)) := fun h => hdoit ⟨hc1, h⟩
      simp only [hc1, hc2, ↓reduceIte]
      exact { he.mono with rcvWnd := is_mono hnwd, ackNow := hnak }
  · simp only [↓reduceIte, Bool.or_true, true_iff] at hnwd hnak hdoit
    simp only [hdoit.1, hdoit.2, ↓reduceIte]
    exact { he.mono with rcvWnd := is_mono hnwd, ackNow := hnak }


def gRcvFinOff (st : S32) : WC S32 := do
  let a ← gIsState st .CloseWait; let b ← gIsState st .Closing
  let c ← gIsState st .LastAck; let d ← gIsState st .TimeWait
  let ab ← gBor a b; let cd ← gBor c d; gBor ab cd

theorem sp_rcvFinOff {env o os st rst}
    (hs : Is env os st (encState rst) := by assumption) (hls : os ≤ o := by omega) :
    Sp env o (gRcvFinOff st) (fun r o1 => IsN env o1 r (rcvFinOffset rst)) := by
  unfold gRcvFinOff
  sb (sp_isState .CloseWait); sb (sp_isState .Closing); sb (sp_isState .LastAck); sb (sp_isState .TimeWait)
  sb sp_orB; sb sp_orB
  refine sp_conseq sp_orB fun _ _ _ hr => ?_
  have hr' := isN_of_bool hr
  cases rst <;> exact hr'

theorem rcvFinOff_le (st : TcpState) : rcvFinOffset st ≤ 1 := by cases st <;> decide

def gConsumeUrg (ep : SEp) (ol cn : S32) : WC SEp := do
  let fo ← gRcvFinOff ep.state
  let olfo ← gAdd ol fo
  let bs ← gSub ep.rcvNxt olfo
  let dist ← gSub ep.rcvUp bs
  let nlt ← gUlt cn dist
  let nu ← gBand ep.rcvUrg nlt
  pure { ep with rcvUrg := nu }

theorem sp_consumeUrg {env o oe ool ocn ep ol cn rep nol ncn}
    (he : IsEp env oe ep rep := by assumption)
    (hol : IsN env ool ol nol := by assumption) (hcn : IsN env ocn cn ncn := by assumption)
    (holb : nol ≤ bufCap)
    (hle : oe ≤ o := by omega) (hlol : ool ≤ o := by omega) (hlcn : ocn ≤ o := by omega) :
    Sp env o (gConsumeUrg ep ol cn) (fun r o1 => IsEp env o1 r (consumeUrg rep nol ncn)) := by
  have _ := he.state; have _ := he.rcvNxt; have _ := he.rcvUp; have _ := he.rcvUrg
  have _ := rcvFinOff_le rep.state
  unfold gConsumeUrg
  sb sp_rcvFinOff
  refine sp_bind (sp_addN (hbnd := by unfold bufCap at holb; omega)) fun _ _ _ holfo => ?_
  sb (sp_seqSub (hb := is_ofNat32 holfo))
  refine sp_bind sp_seqDiff fun _ _ _ hdf => ?_
  have _ := isN_of_u32 hdf
  sb sp_ultN
  refine sp_bind sp_andB fun _ _ _ hnu => ?_
  have heq : consumeUrg rep nol ncn = { rep with
    rcvUrg := rep.rcvUrg &&
      decide (ncn < (diff rep.rcvUp (rep.rcvNxt.sub (UInt32.ofNat (nol + rcvFinOffset rep.state)))).toNat) } := by
    unfold consumeUrg; dsimp only
    cases hru : rep.rcvUrg <;> simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte]
    · cases rep; dsimp at hru ⊢; subst hru; rfl
    · by_cases hlt : ncn < (diff rep.rcvUp (rep.rcvNxt.sub (UInt32.ofNat (nol + rcvFinOffset rep.state)))).toNat
      · have hng : ¬ ncn >= (diff rep.rcvUp (rep.rcvNxt.sub (UInt32.ofNat (nol + rcvFinOffset rep.state)))).toNat := by omega
        simp only [hlt, hng, decide_true, ↓reduceIte]
        cases rep; dsimp at hru ⊢; subst hru; rfl
      · have hge : ncn >= (diff rep.rcvUp (rep.rcvNxt.sub (UInt32.ofNat (nol + rcvFinOffset rep.state)))).toNat := by omega
        simp only [hlt, hge, decide_false, ↓reduceIte]
  rw [heq]
  exact sp_pure { he.mono with rcvUrg := hnu }

structure SRRes where
  ep : SEp
  err : S32
  outLen : S32
  urgOut : S32

def encRR (r : TcpResult (List UInt8 × Bool)) : BV × Nat × Bool := match r with
  | .ok (bs, ub) => (0#32, bs.length, ub)
  | .err e => (encErr e, 0, false)

structure IsRRes (env : Nat → BV) (o : Nat) (sr : SRRes)
    (pr : Endpoint × TcpResult (List UInt8 × Bool)) : Prop where
  ep : IsEp env o sr.ep pr.1
  err : Is env o sr.err (encRR pr.2).1
  outLen : IsN env o sr.outLen (encRR pr.2).2.1
  outLen_le : (encRR pr.2).2.1 ≤ bufCap
  urgOut : Is env o sr.urgOut (boolBv (encRR pr.2).2.2)

def gIteRRes (c : S32) (t f : SRRes) : WC SRRes := do
  let ep ← gIteEp c t.ep f.ep; let er ← gIte c t.err f.err
  let ol ← gIte c t.outLen f.outLen; let uo ← gIte c t.urgOut f.urgOut
  pure ⟨ep, er, ol, uo⟩

theorem sp_iteRRes {env o oc ot of_ c t f bc rt rf}
    (hc : Is env oc c (boolBv bc) := by assumption)
    (ht : IsRRes env ot t rt := by assumption) (hf : IsRRes env of_ f rf := by assumption)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIteRRes c t f) (fun r o1 => IsRRes env o1 r (if bc then rt else rf)) := by
  have _ := ht.ep; have _ := ht.err; have _ := ht.outLen; have _ := ht.urgOut
  have _ := hf.ep; have _ := hf.err; have _ := hf.outLen; have _ := hf.urgOut
  unfold gIteRRes
  refine sp_bind sp_iteEp fun _ _ _ hep => ?_
  refine sp_bind sp_ite fun _ _ _ her => ?_
  refine sp_bind sp_iteN fun _ _ _ hol => ?_
  refine sp_bind sp_iteB fun _ _ _ huo => sp_pure ?_
  cases bc
  · exact ⟨hep.mono, is_mono her, isN_mono hol, hf.outLen_le, huo⟩
  · exact ⟨hep.mono, is_mono her, isN_mono hol, ht.outLen_le, huo⟩

def gErrRRes (ep : SEp) (e : TcpError) : WC SRRes := do
  let er ← gCnst (encErr e); let z ← gCnst 0#32; pure ⟨ep, er, z, z⟩

theorem sp_errRRes {env o oe ep rep} (e : TcpError)
    (he : IsEp env oe ep rep := by assumption) (hle : oe ≤ o := by omega) :
    Sp env o (gErrRRes ep e) (fun r o1 => IsRRes env o1 r (rep, .err e)) := by
  unfold gErrRRes
  refine sp_bind sp_cnst fun _ _ _ her => ?_
  refine sp_bind sp_cnst fun _ _ _ hz => sp_pure
    ⟨he.mono, is_mono her, ⟨hz, show 0 < 2 ^ 32 by decide⟩, Nat.zero_le _, hz⟩

def doDrain' (ep : Endpoint) (maxBytes : Nat) (eof : Bool) :
    Endpoint × TcpResult (List UInt8 × Bool) :=
  if ep.recvBuf.isEmpty then
    (ep, .err (if eof then .connectionClosing else .wouldBlock))
  else
    let oldLen := ep.recvBuf.length
    let n := min maxBytes oldLen
    let chunk := ep.recvBuf.take n
    let ep1 := consumeUrg { ep with recvBuf := ep.recvBuf.drop n } oldLen n
    let ep2 := if eof then ep1 else maybeOpenRcvWnd ep1
    (ep2, .ok (chunk, ep2.rcvUrg))

def gDoDrain (ep : SEp) (mx eof : S32) : WC SRRes := do
  let n ← gMin mx ep.recvLen
  let nrl ← gSsub ep.recvLen n
  let ep1 ← gConsumeUrg { ep with recvLen := nrl } ep.recvLen n
  let epmo ← gMaybeOpen ep1
  let ep2 ← gIteEp eof ep1 epmo
  let z ← gCnst 0#32
  let rok : SRRes := ⟨ep2, z, n, ep2.rcvUrg⟩
  let rcc ← gErrRRes ep .connectionClosing
  let rwb ← gErrRRes ep .wouldBlock
  let remp ← gIteRRes eof rcc rwb
  let emp ← gBeq ep.recvLen z
  gIteRRes emp remp rok

theorem sp_doDrain {env o oe omx oeof ep mx eof rep nmx beof}
    (he : IsEp env oe ep rep := by assumption)
    (hmx : IsN env omx mx nmx := by assumption)
    (heof : Is env oeof eof (boolBv beof) := by assumption)
    (hle : oe ≤ o := by omega) (hlmx : omx ≤ o := by omega) (hleof : oeof ≤ o := by omega) :
    Sp env o (gDoDrain ep mx eof) (fun r o1 => IsRRes env o1 r (doDrain' rep nmx beof)) := by
  have _ := he.recvLen; have hrlle := he.recvLen_le
  unfold gDoDrain
  refine sp_bind sp_minN fun n on_ _ hn => ?_
  refine sp_bind sp_ssubN fun nrl orl _ hnrl => ?_
  let nn := min nmx rep.recvBuf.length
  have hdl : (rep.recvBuf.drop nn).length = rep.recvBuf.length - nn := by simp [List.length_drop]
  have hnrl' : IsN env orl nrl (rep.recvBuf.drop nn).length := hdl.symm ▸ hnrl
  have hle' : (rep.recvBuf.drop nn).length ≤ bufCap := by rw [hdl]; omega
  have he' : IsEp env orl { ep with recvLen := nrl } { rep with recvBuf := rep.recvBuf.drop nn } :=
    { (he.mono : IsEp env orl ep rep) with recvLen := hnrl', recvLen_le := hle' }
  sb (sp_consumeUrg (he := he') (hol := he.recvLen) (hcn := hn) (holb := hrlle))
  sb sp_maybeOpen
  refine sp_bind sp_iteEp fun ep2 _ _ hep2 => ?_
  refine sp_bind sp_cnst fun z oz _ hz => ?_
  have htkl : (rep.recvBuf.take nn).length = nn := by simp [nn]
  have htkle : (rep.recvBuf.take nn).length ≤ bufCap := by rw [htkl]; unfold nn; omega
  have hn' : IsN env oz n (rep.recvBuf.take nn).length := htkl.symm ▸ isN_mono hn
  have hrok : IsRRes env oz ⟨ep2, z, n, ep2.rcvUrg⟩
      (_, .ok (rep.recvBuf.take nn, (if beof then consumeUrg { rep with recvBuf := rep.recvBuf.drop nn } rep.recvBuf.length nn
        else maybeOpenRcvWnd (consumeUrg { rep with recvBuf := rep.recvBuf.drop nn } rep.recvBuf.length nn)).rcvUrg)) :=
    ⟨hep2.mono, hz, hn', htkle, is_mono hep2.rcvUrg⟩
  sb (sp_errRRes .connectionClosing (he := he)); sb (sp_errRRes .wouldBlock (he := he))
  sb sp_iteRRes
  have _ : IsN env oz z 0 := ⟨hz, show 0 < 2 ^ 32 by decide⟩
  sb sp_beqN
  refine sp_conseq sp_iteRRes fun _ _ _ hr => ?_
  refine (?_ : _ = doDrain' rep nmx beof) ▸ hr
  have hem : (rep.recvBuf.length == 0) = rep.recvBuf.isEmpty := by cases rep.recvBuf <;> rfl
  rw [hem]; unfold doDrain'; dsimp only
  cases rep.recvBuf.isEmpty <;> cases beof <;> rfl

def gHandleReceive (ep : SEp) (mx : S32) : WC SRRes := do
  let eof ← gRcvFinOff ep.state
  let rd ← gDoDrain ep mx eof
  let rdne ← gErrRRes ep .doesNotExist
  let rwb ← gErrRRes ep .wouldBlock
  let il ← gIsState ep.state .Listen
  let iss ← gIsState ep.state .SynSent
  let isr ← gIsState ep.state .SynReceived
  let pre ← gOr3 il iss isr
  let icl ← gIsState ep.state .Closed
  let r1 ← gIteRRes pre rwb rd
  gIteRRes icl rdne r1

theorem sp_handleReceive {env o oe omx ep mx rep nmx}
    (he : IsEp env oe ep rep := by assumption) (hmx : IsN env omx mx nmx := by assumption)
    (hle : oe ≤ o := by omega) (hlmx : omx ≤ o := by omega) :
    Sp env o (gHandleReceive ep mx) (fun r o1 => IsRRes env o1 r (handleReceive rep nmx)) := by
  have _ := he.state
  unfold gHandleReceive
  refine sp_bind sp_rcvFinOff fun eof oef _ heof => ?_
  have heofb : Is env oef eof (boolBv (decide (rcvFinOffset rep.state = 1))) := by
    have := heof.1
    cases hst : rep.state <;> simp [hst, rcvFinOffset] at this ⊢ <;> exact this
  sb sp_doDrain
  sb (sp_errRRes .doesNotExist (he := he)); sb (sp_errRRes .wouldBlock (he := he))
  sb (sp_isState .Listen); sb (sp_isState .SynSent); sb (sp_isState .SynReceived); sb sp_or3
  sb (sp_isState .Closed); sb sp_iteRRes
  refine sp_conseq sp_iteRRes fun _ _ _ hr => ?_
  refine (?_ : _ = handleReceive rep nmx) ▸ hr
  have hrhs : handleReceive rep nmx = match rep.state with
    | .Closed => (rep, .err .doesNotExist)
    | .Listen | .SynSent | .SynReceived => (rep, .err .wouldBlock)
    | .Established | .FinWait1 | .FinWait2 => doDrain' rep nmx false
    | _ => doDrain' rep nmx true := by unfold handleReceive doDrain'; cases rep.state <;> rfl
  rw [hrhs]
  generalize rep.state = ss; cases ss <;> rfl

end TcpImpl
