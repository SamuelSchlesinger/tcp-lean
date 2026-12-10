import TcpImpl.Compile.Endpoint

set_option autoImplicit false

namespace TcpImpl
open Tcp SeqNum

def gIsState (st : S32) (s : TcpState) : WC S32 := do
  let c ← gCnst (encState s); gBeq st c

theorem sp_isState {env o os st rst} (s : TcpState)
    (hs : Is env os st (encState rst) := by assumption) (hls : os ≤ o := by omega) :
    Sp env o (gIsState st s) (fun r o1 => Is env o1 r (boolBv (rst == s))) := by
  unfold gIsState; sb (sp_cnstSt s); exact sp_beqSt

def gOr3 (a b c : S32) : WC S32 := do let ab ← gBor a b; gBor ab c
theorem sp_or3 {env o oa ob oc a b c ba bb bc}
    (ha : Is env oa a (boolBv ba) := by assumption) (hb : Is env ob b (boolBv bb) := by assumption)
    (hc : Is env oc c (boolBv bc) := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) (hlc : oc ≤ o := by omega) :
    Sp env o (gOr3 a b c) (fun r o1 => Is env o1 r (boolBv (ba || bb || bc))) := by
  unfold gOr3; sb sp_orB; exact sp_orB

def gStateRcvOpen (st : S32) : WC S32 := do
  let a ← gIsState st .Established
  let b ← gIsState st .FinWait1
  let c ← gIsState st .FinWait2
  gOr3 a b c

theorem sp_stateRcvOpen {env o os st rst}
    (hs : Is env os st (encState rst) := by assumption) (hls : os ≤ o := by omega) :
    Sp env o (gStateRcvOpen st) (fun r o1 => Is env o1 r (boolBv (stateRcvOpen rst))) := by
  unfold gStateRcvOpen
  sb (sp_isState .Established); sb (sp_isState .FinWait1); sb (sp_isState .FinWait2); sc sp_or3
  cases rst <;> rfl

def gConnMatch (ep : SEp) (sg : SSeg) : WC S32 := do
  let da ← gBeq sg.dstAddr ep.localAddr
  let dp ← gBeq sg.dstPort ep.localPort
  let sa ← gBeq sg.srcAddr ep.remoteAddr
  let sp_ ← gBeq sg.srcPort ep.remotePort
  let dst ← gBand da dp
  let src ← gBand sa sp_
  let full ← gBand dst src
  let nr ← gNot ep.remoteSpecified
  let lsrc ← gBor nr src
  let lfull ← gBand dst lsrc
  let isC ← gIsState ep.state .Closed
  let isL ← gIsState ep.state .Listen
  let m1 ← gIte isL lfull full
  let bf ← gCnst (boolBv false)
  gIte isC bf m1

theorem sp_connMatch {env o oe os ep sg rep rseg}
    (he : IsEp env oe ep rep := by assumption) (hs : IsSeg env os sg rseg := by assumption)
    (hle : oe ≤ o := by omega) (hls : os ≤ o := by omega) :
    Sp env o (gConnMatch ep sg) (fun r o1 => Is env o1 r (boolBv (connMatch rep rseg))) := by
  have _ := he.localAddr; have _ := he.localPort; have _ := he.remoteAddr; have _ := he.remotePort
  have _ := he.remoteSpecified; have _ := he.state
  have _ := hs.dstAddr; have _ := hs.dstPort; have _ := hs.srcAddr; have _ := hs.srcPort
  unfold gConnMatch
  sb sp_beq32; sb sp_beq16; sb sp_beq32; sb sp_beq16
  sb sp_andB; sb sp_andB; sb sp_andB; sb sp_not; sb sp_orB; sb sp_andB
  sb (sp_isState .Closed); sb (sp_isState .Listen); sb sp_iteB; sb (sp_cnstB false); sc sp_iteB
  congr 1; cases hst : rep.state <;> simp [connMatch, hst, Bool.and_assoc]

def gStepUrg (ep : SEp) (sg : SSeg) : WC (SEp × S32) := do
  let rop ← gStateRcvOpen ep.state
  let c1 ← gBand rop sg.urg
  let sup ← gSegUp sg
  let base ← gSub ep.rcvNxt ep.recvLen
  let c2 ← gSeqLt base sup
  let nu ← gNot ep.rcvUrg
  let ltup ← gSeqLt ep.rcvUp sup
  let c3 ← gBor nu ltup
  let c12 ← gBand c1 c2
  let us ← gBand c12 c3
  let nru ← gBor ep.rcvUrg us
  let nup ← gIte us sup ep.rcvUp
  pure ({ ep with rcvUrg := nru, rcvUp := nup }, us)

theorem stepUrg_eq (ep : Endpoint) (seg : Segment) :
    let sup := seg.up
    let base := ep.rcvNxt.sub (UInt32.ofNat ep.recvBuf.length)
    let us := (stateRcvOpen ep.state && seg.ctl.urg) && lt base sup &&
      (!ep.rcvUrg || lt ep.rcvUp sup)
    stepUrg ep seg = ({ ep with rcvUrg := ep.rcvUrg || us,
                                rcvUp := if us then sup else ep.rcvUp }, us) := by
  unfold stepUrg; dsimp only
  cases stateRcvOpen ep.state <;> cases seg.ctl.urg <;> simp
  cases lt (ep.rcvNxt.sub (UInt32.ofNat ep.recvBuf.length)) seg.up <;> simp
  cases hru : ep.rcvUrg <;> simp
  cases lt ep.rcvUp seg.up <;> simp
  cases ep; dsimp at hru ⊢; subst hru; rfl

theorem sp_stepUrg {env o oe os ep sg rep rseg}
    (he : IsEp env oe ep rep := by assumption) (hs : IsSeg env os sg rseg := by assumption)
    (hle : oe ≤ o := by omega) (hls : os ≤ o := by omega) :
    Sp env o (gStepUrg ep sg) (fun r o1 =>
      IsEp env o1 r.1 (stepUrg rep rseg).1 ∧ Is env o1 r.2 (boolBv (stepUrg rep rseg).2)) := by
  have _ := he.state; have _ := hs.urg; have _ := he.rcvNxt
  have _ := is_ofNat32 he.recvLen; have _ := he.rcvUrg; have _ := he.rcvUp
  unfold gStepUrg
  sb sp_stateRcvOpen; sb sp_andB; sb sp_segUp; sb sp_seqSub; sb sp_seqLt
  sb sp_not; sb sp_seqLt; sb sp_orB; sb sp_andB
  refine sp_bind sp_andB fun _ _ _ hus => ?_
  refine sp_bind sp_orB fun _ _ _ hru => ?_
  refine sp_bind sp_iteSeq fun _ _ _ hup => ?_
  rw [stepUrg_eq]
  exact sp_pure ⟨{ he.mono with rcvUrg := is_mono hru, rcvUp := hup }, is_mono hus⟩


def gStepText (ep : SEp) (sg : SSeg) (fa : S32) : WC (SEp × S32) := do
  let rop ← gStateRcvOpen ep.state
  let z ← gCnst 0#32
  let de ← gBeq sg.dataLen z
  let nde ← gNot de
  let go ← gBand rop nde
  let ds ← gAdd sg.seq sg.syn
  let ir ← gInRange ds ep.rcvNxt sg.dataLen
  let sk ← gSub ep.rcvNxt ds
  let av ← gSsub sg.dataLen sk
  let rm ← gSsub ep.rcvBufCap ep.recvLen
  let m1 ← gMin ep.rcvWnd rm
  let tk ← gMin av m1
  let tkz ← gBeq tk z
  let ntkz ← gNot tkz
  let goir ← gBand go ir
  let doit ← gBand goir ntkz
  let nrn0 ← gAdd ep.rcvNxt tk
  let nwd0 ← gSsub ep.rcvWnd tk
  let nrl0 ← gAdd ep.recvLen tk
  let nrn ← gIte doit nrn0 ep.rcvNxt
  let nwd ← gIte doit nwd0 ep.rcvWnd
  let nrl ← gIte doit nrl0 ep.recvLen
  let nfa ← gBor fa go
  pure ({ ep with rcvNxt := nrn, rcvWnd := nwd, recvLen := nrl }, nfa)

theorem is32_of_bool {env o x b} (h : Is env o x (boolBv b)) :
    Is env o x (encU32 (if b then 1 else 0)) := by cases b <;> exact h

theorem stepText_eq (ep : Endpoint) (seg : Segment) (fa : Bool) :
    let go := stateRcvOpen ep.state && !(seg.data.length == 0)
    let ds := seg.seq.add (if seg.ctl.syn then 1 else 0)
    let ir := inRange ds ep.rcvNxt (UInt32.ofNat seg.data.length)
    let tk := min (seg.data.length - (diff ep.rcvNxt ds).toNat)
                  (min ep.rcvWnd.toNat (ep.rcvBufCap.toNat - ep.recvBuf.length))
    let doit := go && ir && !(tk == 0)
    stepText ep seg fa =
      (if doit then { ep with rcvNxt := ep.rcvNxt.addNat tk,
                              rcvWnd := UInt16.ofNat (ep.rcvWnd.toNat - tk),
                              recvBuf := ep.recvBuf ++ (seg.data.drop (diff ep.rcvNxt ds).toNat).take tk }
       else ep, fa || go) := by
  have hem : (seg.data.length == 0) = seg.data.isEmpty := by cases seg.data <;> rfl
  unfold stepText; dsimp only; rw [hem]
  cases stateRcvOpen ep.state <;> cases seg.data.isEmpty <;> simp only [Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.and_false, Bool.true_and, Bool.or_false, Bool.or_true,
    Bool.false_eq_true, ↓reduceIte]
  generalize seg.seq.add (if seg.ctl.syn = true then 1 else 0) = ds
  cases inRange ds ep.rcvNxt (UInt32.ofNat seg.data.length) <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  generalize min (seg.data.length - (diff ep.rcvNxt ds).toNat)
    (min ep.rcvWnd.toNat (ep.rcvBufCap.toNat - ep.recvBuf.length)) = tk
  cases tk == 0 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

theorem sp_stepText {env o oe os ofa ep sg fa rep rseg bfa}
    (he : IsEp env oe ep rep := by assumption) (hs : IsSeg env os sg rseg := by assumption)
    (hfa : Is env ofa fa (boolBv bfa) := by assumption)
    (hle : oe ≤ o := by omega) (hls : os ≤ o := by omega) (hlf : ofa ≤ o := by omega) :
    Sp env o (gStepText ep sg fa) (fun r o1 =>
      IsEp env o1 r.1 (stepText rep rseg bfa).1 ∧ Is env o1 r.2 (boolBv (stepText rep rseg bfa).2)) := by
  have _ := he.state; have hdl := hs.dataLen; have _ := hs.seq; have _ := is32_of_bool hs.syn
  have hrni := he.rcvNxt; have _ := isN_of_u16 he.rcvBufCap; have hrli := he.recvLen
  have hrwn := isN_of_u16 he.rcvWnd; have hrwi := he.rcvWnd
  have _ : rseg.data.length ≤ bufCap := hs.dataLen_le
  have _ : rep.recvBuf.length ≤ bufCap := he.recvLen_le
  unfold gStepText
  sb sp_stateRcvOpen; sb (sp_cnstN 0); sb sp_beqN; sb sp_not; sb sp_andB
  sb sp_seqAdd
  refine sp_bind (sp_inRange (hs := is_ofNat32 hdl)) fun _ _ _ hir => ?_
  refine sp_bind sp_seqDiff fun _ _ _ hsk => ?_
  have _ := isN_of_u32 hsk
  sb sp_ssubN; sb sp_ssubN; sb sp_minN
  refine sp_bind sp_minN fun _ _ _ htk => ?_
  sb sp_beqN; sb sp_not; sb sp_andB; sb sp_andB
  refine sp_bind (sp_seqAdd (hb := is_ofNat32 htk)) fun _ _ _ hrn0 => ?_
  refine sp_bind sp_ssubN fun _ _ _ hwd0n => ?_
  have hw_lt : rep.rcvWnd.toNat < 65536 := rep.rcvWnd.toNat_lt_size
  have _ := is_ofNat16 hwd0n (by omega)
  sb (sp_addN (hbnd := by unfold bufCap at *; omega))
  refine sp_bind sp_iteSeq fun _ _ _ hrnf => ?_
  refine sp_bind sp_ite16 fun _ _ _ hwdf => ?_
  refine sp_bind sp_iteN fun _ _ _ hrlf => ?_
  refine sp_bind sp_orB fun _ _ _ hfaf => ?_
  rw [stepText_eq]
  refine sp_pure ⟨?_, hfaf⟩
  generalize (stateRcvOpen rep.state && !(rseg.data.length == 0) &&
    inRange (rseg.seq.add (if rseg.ctl.syn then 1 else 0)) rep.rcvNxt (UInt32.ofNat rseg.data.length) &&
    !(min (rseg.data.length - (diff rep.rcvNxt (rseg.seq.add (if rseg.ctl.syn then 1 else 0))).toNat)
      (min rep.rcvWnd.toNat (rep.rcvBufCap.toNat - rep.recvBuf.length)) == 0)) = doit at hrnf hwdf hrlf ⊢
  cases doit
  · simp only [Bool.false_eq_true, ↓reduceIte] at hrnf hwdf hrlf ⊢
    exact { he.mono with rcvNxt := is_mono hrnf, rcvWnd := is_mono hwdf, recvLen := isN_mono hrlf }
  · simp only [↓reduceIte] at hrnf hwdf hrlf ⊢
    generalize (diff rep.rcvNxt (rseg.seq.add (if rseg.ctl.syn then 1 else 0))).toNat = sk at hrnf hwdf hrlf ⊢
    generalize hteq : min (rseg.data.length - sk)
      (min rep.rcvWnd.toNat (rep.rcvBufCap.toNat - rep.recvBuf.length)) = tk at hrnf hwdf hrlf ⊢
    have hltake : (rep.recvBuf ++ (rseg.data.drop sk).take tk).length = rep.recvBuf.length + tk := by
      simp [List.length_append, List.length_take, List.length_drop]; omega
    rw [← hltake] at hrlf
    have hle' : (rep.recvBuf ++ (rseg.data.drop sk).take tk).length ≤ bufCap := by
      have := he.rcvBufCap_le; rw [hltake]; omega
    exact { he.mono with rcvNxt := is_mono hrnf, rcvWnd := is_mono hwdf, recvLen := isN_mono hrlf, recvLen_le := hle' }


def gFinNext (st fa : S32) : WC S32 := do
  let cw ← gCnst (encState .CloseWait)
  let tw ← gCnst (encState .TimeWait)
  let cl ← gCnst (encState .Closing)
  let fw1r ← gIte fa tw cl
  let ie ← gIsState st .Established
  let if1 ← gIsState st .FinWait1
  let if2 ← gIsState st .FinWait2
  let r2 ← gIte if2 tw st
  let r1 ← gIte if1 fw1r r2
  gIte ie cw r1

def finNext (st : TcpState) (fa : Bool) : TcpState := match st with
  | .Established => .CloseWait
  | .FinWait1 => if fa then .TimeWait else .Closing
  | .FinWait2 => .TimeWait
  | other => other

theorem sp_finNext {env o os ofa st fa rst bfa}
    (hs : Is env os st (encState rst) := by assumption) (hf : Is env ofa fa (boolBv bfa) := by assumption)
    (hls : os ≤ o := by omega) (hlf : ofa ≤ o := by omega) :
    Sp env o (gFinNext st fa) (fun r o1 => Is env o1 r (encState (finNext rst bfa))) := by
  unfold gFinNext
  sb (sp_cnstSt .CloseWait); sb (sp_cnstSt .TimeWait); sb (sp_cnstSt .Closing); sb sp_iteSt
  sb (sp_isState .Established); sb (sp_isState .FinWait1); sb (sp_isState .FinWait2)
  sb sp_iteSt; sb sp_iteSt; sc sp_iteSt
  cases rst <;> cases bfa <;> rfl

def gStepFin (ep : SEp) (sg : SSeg) (fa us : S32) : WC SRes := do
  let dlso ← gAdd sg.syn sg.dataLen
  let fseq ← gAdd sg.seq dlso
  let eq ← gBeq fseq ep.rcvNxt
  let fan ← gBand sg.fin eq
  let rop ← gStateRcvOpen ep.state
  let doFin ← gBand fan rop
  let st1 ← gFinNext ep.state ep.finAcked
  let one ← gCnst 1#32
  let rn1 ← gAdd ep.rcvNxt one
  let nst ← gIte doFin st1 ep.state
  let nrn ← gIte doFin rn1 ep.rcvNxt
  let faof ← gBor fa sg.fin
  let ack1 ← gBor doFin faof
  let nak ← gBor ep.ackNow ack1
  let sg0 ← gNoSegs
  let z ← gCnst 0#32
  pure ⟨{ ep with state := nst, rcvNxt := nrn, ackNow := nak }, sg0, ⟨z, z, z, z, us, doFin⟩⟩

theorem sp_add32 {env o oa ob a b ua ub}
    (ha : Is env oa a (encU32 ua) := by assumption) (hb : Is env ob b (encU32 ub) := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gAdd a b) (fun r o1 => Is env o1 r (encU32 (ua + ub))) := sp_add

theorem stepFin_eq (ep : Endpoint) (seg : Segment) (fa us : Bool) :
    let doFin := (seg.ctl.fin &&
      seg.seq.add ((if seg.ctl.syn then (1:UInt32) else 0) + UInt32.ofNat seg.data.length) == ep.rcvNxt) &&
      stateRcvOpen ep.state
    stepFin ep seg fa us =
      { ep := { ep with state := if doFin then finNext ep.state ep.finAcked else ep.state,
                        rcvNxt := if doFin then ep.rcvNxt.add 1 else ep.rcvNxt,
                        ackNow := ep.ackNow || (doFin || (fa || seg.ctl.fin)) },
        signals := decodeSigs false false false false us doFin } := by
  unfold stepFin; dsimp only
  generalize (seg.seq.add ((if seg.ctl.syn = true then (1:UInt32) else 0) + UInt32.ofNat seg.data.length) == ep.rcvNxt) = beq
  cases seg.ctl.fin <;> cases beq <;> cases stateRcvOpen ep.state <;>
    cases fa <;> cases us <;> simp [decodeSigs, finNext] <;> rfl

theorem sp_stepFin {env o oe os ofa ous ep sg fa us rep rseg bfa bus}
    (he : IsEp env oe ep rep := by assumption) (hs : IsSeg env os sg rseg := by assumption)
    (hfa : Is env ofa fa (boolBv bfa) := by assumption) (hus : Is env ous us (boolBv bus) := by assumption)
    (hle : oe ≤ o := by omega) (hls : os ≤ o := by omega)
    (hlfa : ofa ≤ o := by omega) (hlus : ous ≤ o := by omega) :
    Sp env o (gStepFin ep sg fa us) (fun r o1 => IsRes env o1 r (stepFin rep rseg bfa bus)) := by
  have _ := is32_of_bool hs.syn; have _ := is_ofNat32 hs.dataLen; have _ := hs.seq
  have _ := he.rcvNxt; have _ := hs.fin; have _ := he.state; have _ := he.finAcked; have _ := he.ackNow
  unfold gStepFin
  sb sp_add32; sb sp_seqAdd; sb sp_seqBeq; sb sp_andB; sb sp_stateRcvOpen
  refine sp_bind sp_andB fun _ _ _ hdo => ?_
  sb sp_finNext; sb (sp_cnst32 1); sb sp_seqAdd
  refine sp_bind sp_iteSt fun _ _ _ hnst => ?_
  refine sp_bind sp_iteSeq fun _ _ _ hnrn => ?_
  sb sp_orB; sb sp_orB
  refine sp_bind sp_orB fun _ _ _ hnak => ?_
  refine sp_bind sp_noSegs fun _ _ _ hsgs => ?_
  refine sp_bind (sp_cnstB false) fun _ _ _ hz => ?_
  rw [stepFin_eq]
  exact sp_pure ⟨{ he.mono with state := is_mono hnst, rcvNxt := is_mono hnrn, ackNow := is_mono hnak },
    hsgs.mono, ⟨false, false, false, false, bus, _, hz, hz, hz, hz, is_mono hus, is_mono hdo, rfl⟩⟩

def gProcess678 (ep : SEp) (sg : SSeg) (fa : S32) : WC SRes := do
  let p1 ← gStepUrg ep sg
  let p2 ← gStepText p1.1 sg fa
  gStepFin p2.1 sg p2.2 p1.2

theorem sp_process678 {env o oe os ofa ep sg fa rep rseg bfa}
    (he : IsEp env oe ep rep := by assumption) (hs : IsSeg env os sg rseg := by assumption)
    (hfa : Is env ofa fa (boolBv bfa) := by assumption)
    (hle : oe ≤ o := by omega) (hls : os ≤ o := by omega) (hlf : ofa ≤ o := by omega) :
    Sp env o (gProcess678 ep sg fa) (fun r o1 => IsRes env o1 r (process678 rep rseg bfa)) := by
  unfold gProcess678
  refine sp_bind sp_stepUrg fun _ _ _ h1 => ?_
  have _ := h1.1; have _ := h1.2
  refine sp_bind sp_stepText fun _ _ _ h2 => ?_
  have _ := h2.1; have _ := h2.2
  exact sp_stepFin

theorem stepFin_no_est (ep : Endpoint) (seg : Segment) (fa us : Bool) :
    .established ∉ (stepFin ep seg fa us).signals := by
  have hgen : ∀ a b : Bool, .established ∉ decodeSigs false false false false a b := by decide
  rw [stepFin_eq]; exact hgen _ _

theorem process678_no_est (ep : Endpoint) (seg : Segment) (fa : Bool) :
    .established ∉ (process678 ep seg fa).signals :=
  stepFin_no_est _ _ _ _


def gResSeg (e : SEp) (s : SSeg) : WC SRes := do
  let sg ← gOneSeg s; let si ← gNoSigs; pure ⟨e, sg, si⟩

theorem sp_resSeg {env o oe os e s ep sg}
    (he : IsEp env oe e ep := by assumption) (hs : IsSeg env os s sg := by assumption)
    (hle : oe ≤ o := by omega) (hls : os ≤ o := by omega) :
    Sp env o (gResSeg e s) (fun r o1 => IsRes env o1 r { ep, segs := [sg] }) := by
  unfold gResSeg
  refine sp_bind sp_oneSeg fun _ _ _ hsg => ?_
  refine sp_bind sp_noSigs fun _ _ _ hsi => sp_pure ⟨he.mono, hsg.mono, hsi⟩

def gResSig (e : SEp) (si : SSigs) : WC SRes := do
  let sg ← gNoSegs; pure ⟨e, sg, si⟩

theorem sp_resSig {env o oe osi e si ep sigs}
    (he : IsEp env oe e ep := by assumption) (hsi : IsSigs env osi si sigs := by assumption)
    (hle : oe ≤ o := by omega) (hlsi : osi ≤ o := by omega) :
    Sp env o (gResSig e si) (fun r o1 => IsRes env o1 r { ep, signals := sigs }) := by
  unfold gResSig
  refine sp_bind sp_noSegs fun _ _ _ hsg => sp_pure ⟨he.mono, hsg, hsi.mono⟩

theorem sp_conseq_res {env o m pr pr'} (hm : Sp env o m (fun r o1 => IsRes env o1 r pr)) (heq : pr = pr') :
    Sp env o m (fun r o1 => IsRes env o1 r pr') := heq ▸ hm

def gHandleListen (ep : SEp) (sg : SSeg) (iss : S32) : WC SRes := do
  let one ← gCnst 1#32
  let rn ← gAdd sg.seq one
  let snxt ← gAdd iss one
  let smss ← gNegotiate ep.rcvMss sg.mssSome sg.mssVal
  let z ← gCnst 0#32
  let t ← gCnst (boolBv true)
  let sr ← gCnst (encState .SynReceived)
  let ep' : SEp := { ep with
    state := sr, remoteAddr := sg.srcAddr, remotePort := sg.srcPort,
    remoteSpecified := t, passive := t,
    iss := iss, sndUna := iss, sndNxt := snxt,
    sndWnd := z, sndWl1 := sg.seq, sndWl2 := z, sndMaxWnd := z,
    sndUrg := z, sndUp := iss,
    irs := sg.seq, rcvNxt := rn, rcvWnd := ep.rcvBufCap,
    rcvUrg := z, rcvUp := rn, sndMss := smss,
    sendLen := z, recvLen := z,
    synAcked := z, closeRequested := z, finAcked := z, ackNow := z, swsOverride := z }
  let sa ← gMkCtrl ep' iss true false true true
  let rsa ← gResSeg ep' sa
  let rnothing ← gResEp ep
  let rsyn ← gIteRes sg.syn rsa rnothing
  let rrst ← gRstReply ep sg
  let rack ← gIteRes sg.ack rrst rsyn
  gIteRes sg.rst rnothing rack

theorem sp_handleListen {env o oe os oi ep sg iss rep rseg riss}
    (he : IsEp env oe ep rep := by assumption) (hs : IsSeg env os sg rseg := by assumption)
    (hi : Is env oi iss (encSeq riss) := by assumption)
    (hle : oe ≤ o := by omega) (hls : os ≤ o := by omega) (hli : oi ≤ o := by omega) :
    Sp env o (gHandleListen ep sg iss) (fun r o1 => IsRes env o1 r (handleListen rep rseg riss)) := by
  have _ := hs.seq; have _ := he.rcvMss; have _ := hs.mssSome; have _ := hs.mssVal
  have _ := hs.syn; have _ := hs.ack; have _ := hs.rst
  unfold gHandleListen
  sb (sp_cnst32 1)
  refine sp_bind sp_seqAdd fun rn _ _ hrn => ?_
  refine sp_bind sp_seqAdd fun snxt _ _ hsnxt => ?_
  refine sp_bind sp_negotiate fun smss _ _ hsmss => ?_
  refine sp_bind sp_cnst fun z _ _ hz => ?_
  refine sp_bind (sp_cnstB true) fun t _ _ ht => ?_
  refine sp_bind (sp_cnstSt .SynReceived) fun sr oz _ hsr => ?_
  have hz' : Is env oz z 0#32 := is_mono hz
  have hzn : IsN env oz z 0 := ⟨hz', by decide⟩
  let rep' : Endpoint := { rep with
    state := .SynReceived
    remoteAddr := rseg.srcAddr, remotePort := rseg.srcPort
    remoteSpecified := true, passive := true
    iss := riss, sndUna := riss, sndNxt := riss.add 1
    sndWnd := 0, sndWl1 := rseg.seq, sndWl2 := ⟨0⟩, sndMaxWnd := 0
    sndUrg := false, sndUp := riss
    irs := rseg.seq, rcvNxt := rseg.seq.add 1, rcvWnd := rep.rcvBufCap
    rcvUrg := false, rcvUp := rseg.seq.add 1
    sndMss := negotiateSndMss rep.rcvMss rseg.mss
    sendBuf := [], recvBuf := []
    synAcked := false, closeRequested := false, finAcked := false
    ackNow := false, swsOverride := false }
  have hep' : IsEp env oz { ep with
    state := sr, remoteAddr := sg.srcAddr, remotePort := sg.srcPort,
    remoteSpecified := t, passive := t,
    iss := iss, sndUna := iss, sndNxt := snxt,
    sndWnd := z, sndWl1 := sg.seq, sndWl2 := z, sndMaxWnd := z,
    sndUrg := z, sndUp := iss,
    irs := sg.seq, rcvNxt := rn, rcvWnd := ep.rcvBufCap,
    rcvUrg := z, rcvUp := rn, sndMss := smss,
    sendLen := z, recvLen := z,
    synAcked := z, closeRequested := z, finAcked := z, ackNow := z, swsOverride := z } rep' :=
  { (he.mono : IsEp env oz ep rep) with
    state := hsr, remoteAddr := is_mono hs.srcAddr, remotePort := is_mono hs.srcPort,
    remoteSpecified := is_mono ht, passive := is_mono ht,
    iss := is_mono hi, sndUna := is_mono hi, sndNxt := is_mono hsnxt,
    sndWnd := hz', sndWl1 := is_mono hs.seq, sndWl2 := hz', sndMaxWnd := hz',
    sndUrg := hz', sndUp := is_mono hi,
    irs := is_mono hs.seq, rcvNxt := is_mono hrn, rcvWnd := is_mono he.rcvBufCap,
    rcvUrg := hz', rcvUp := is_mono hrn, sndMss := is_mono hsmss,
    sendLen := hzn, sendLen_le := Nat.zero_le _,
    recvLen := hzn, recvLen_le := Nat.zero_le _,
    synAcked := hz', closeRequested := hz', finAcked := hz', ackNow := hz', swsOverride := hz' }
  sb (sp_mkCtrl true false true true (hep := hep'))
  sb (sp_resSeg (he := hep'))
  sb (sp_resEp (he := he))
  sb sp_iteRes; sb sp_rstReply; sb sp_iteRes
  refine sp_conseq_res sp_iteRes ?_
  unfold handleListen
  cases rseg.ctl.rst <;> cases rseg.ctl.ack <;> cases rseg.ctl.syn <;> rfl


def gBackToListen (ep : SEp) : WC SRes := do
  let z ← gCnst 0#32
  let emp ← gBeq ep.sendLen z
  let hd ← gNot emp
  let ra ← gIte ep.remoteWasSpecified ep.remoteAddr z
  let rp ← gIte ep.remoteWasSpecified ep.remotePort z
  let dm ← gCnst (encU16 defaultMss)
  let lst ← gCnst (encState .Listen)
  let ep' : SEp := { ep with
    state := lst, remoteAddr := ra, remotePort := rp, remoteSpecified := ep.remoteWasSpecified,
    iss := z, sndUna := z, sndNxt := z, sndWnd := z, sndWl1 := z, sndWl2 := z, sndMaxWnd := z,
    sndUrg := z, sndUp := z, irs := z, rcvNxt := z, rcvWnd := ep.rcvBufCap,
    rcvUrg := z, rcvUp := z, sndMss := dm, sendLen := z, recvLen := z,
    synAcked := z, finAcked := z, ackNow := z, swsOverride := z }
  let cep ← gClosedEp
  let fe ← gIteEp ep.closeRequested cep ep'
  let sg ← gNoSegs
  pure ⟨fe, sg, ⟨z, z, hd, z, z, z⟩⟩

theorem sp_backToListen {env o oe ep rep}
    (he : IsEp env oe ep rep := by assumption) (hle : oe ≤ o := by omega) :
    Sp env o (gBackToListen ep) (fun r o1 => IsRes env o1 r (backToListen rep)) := by
  have _ := he.sendLen; have _ := he.remoteWasSpecified; have _ := he.remoteAddr; have _ := he.remotePort
  have _ := he.closeRequested
  unfold gBackToListen
  refine sp_bind sp_cnst fun z oz _ hz => ?_
  have _ : IsN env oz z 0 := ⟨hz, by decide⟩
  have _ : Is env oz z (encU32 0) := hz
  have _ : Is env oz z (encU16 0) := hz
  sb sp_beqN
  refine sp_bind sp_not fun _ _ _ hhd => ?_
  refine sp_bind sp_ite32 fun ra _ _ hra => ?_
  refine sp_bind sp_ite16 fun rp _ _ hrp => ?_
  refine sp_bind (sp_cnst16 defaultMss) fun dm _ _ hdm => ?_
  refine sp_bind (sp_cnstSt .Listen) fun lst ol _ hlst => ?_
  have hz' : Is env ol z 0#32 := is_mono hz
  have hzn : IsN env ol z 0 := ⟨hz', by decide⟩
  let rep' : Endpoint := { rep with
    state := .Listen
    remoteAddr := if rep.remoteWasSpecified then rep.remoteAddr else 0
    remotePort := if rep.remoteWasSpecified then rep.remotePort else 0
    remoteSpecified := rep.remoteWasSpecified
    iss := ⟨0⟩, sndUna := ⟨0⟩, sndNxt := ⟨0⟩, sndWnd := 0
    sndWl1 := ⟨0⟩, sndWl2 := ⟨0⟩, sndMaxWnd := 0
    sndUrg := false, sndUp := ⟨0⟩
    irs := ⟨0⟩, rcvNxt := ⟨0⟩, rcvWnd := rep.rcvBufCap
    rcvUrg := false, rcvUp := ⟨0⟩
    sndMss := defaultMss
    sendBuf := [], recvBuf := []
    synAcked := false, finAcked := false, ackNow := false, swsOverride := false }
  have hep' : IsEp env ol { ep with
    state := lst, remoteAddr := ra, remotePort := rp, remoteSpecified := ep.remoteWasSpecified,
    iss := z, sndUna := z, sndNxt := z, sndWnd := z, sndWl1 := z, sndWl2 := z, sndMaxWnd := z,
    sndUrg := z, sndUp := z, irs := z, rcvNxt := z, rcvWnd := ep.rcvBufCap,
    rcvUrg := z, rcvUp := z, sndMss := dm, sendLen := z, recvLen := z,
    synAcked := z, finAcked := z, ackNow := z, swsOverride := z } rep' :=
  { (he.mono : IsEp env ol ep rep) with
    state := hlst, remoteAddr := is_mono hra, remotePort := is_mono hrp,
    remoteSpecified := is_mono he.remoteWasSpecified,
    iss := hz', sndUna := hz', sndNxt := hz', sndWnd := hz', sndWl1 := hz', sndWl2 := hz', sndMaxWnd := hz',
    sndUrg := hz', sndUp := hz', irs := hz', rcvNxt := hz', rcvWnd := is_mono he.rcvBufCap,
    rcvUrg := hz', rcvUp := hz', sndMss := is_mono hdm,
    sendLen := hzn, sendLen_le := Nat.zero_le _, recvLen := hzn, recvLen_le := Nat.zero_le _,
    synAcked := hz', finAcked := hz', ackNow := hz', swsOverride := hz' }
  sb sp_closedEp
  refine sp_bind sp_iteEp fun _ _ _ hfe => ?_
  refine sp_bind sp_noSegs fun _ ofin _ hsg => ?_
  have hzbf : Is env ofin z (boolBv false) := is_mono hz
  refine sp_pure ?_
  have hem : (!(rep.sendBuf.length == 0)) = !rep.sendBuf.isEmpty := by cases rep.sendBuf <;> rfl
  rw [hem] at hhd
  have hfe' : IsEp env ofin _ (if rep.closeRequested then closedEndpoint else rep') := hfe.mono
  unfold backToListen; dsimp only
  cases hcr : rep.closeRequested <;> simp only [hcr, Bool.false_eq_true, ↓reduceIte] at hfe' ⊢
  · refine ⟨?_, hsg, false, false, !rep.sendBuf.isEmpty, false, false, false,
      hzbf, hzbf, is_mono hhd, hzbf, hzbf, hzbf, ?_⟩
    · have hc : rep' = { rep' with closeRequested := false } := by
        dsimp [rep']; cases rep; dsimp at hcr ⊢; subst hcr; rfl
      rw [hc] at hfe'; exact hfe'
    · cases rep.sendBuf.isEmpty <;> rfl
  · refine ⟨hfe', hsg, false, false, !rep.sendBuf.isEmpty, false, false, false,
      hzbf, hzbf, is_mono hhd, hzbf, hzbf, hzbf, ?_⟩
    cases rep.sendBuf.isEmpty <;> rfl

def gClosedWithSig (refused : Bool) : WC SRes := do
  let ce ← gClosedEp
  let sg ← gNoSegs
  let z ← gCnst (boolBv false)
  let t ← gCnst (boolBv true)
  pure ⟨ce, sg, if refused then ⟨z, t, z, z, z, z⟩ else ⟨z, z, t, z, z, z⟩⟩

theorem sp_closedReset {env o} : Sp env o (gClosedWithSig false)
    (fun r o1 => IsRes env o1 r { ep := closedEndpoint, signals := [.connectionReset] }) := by
  unfold gClosedWithSig
  refine sp_bind sp_closedEp fun _ _ _ hc => ?_
  refine sp_bind sp_noSegs fun _ _ _ hs => ?_
  refine sp_bind (sp_cnstB false) fun _ _ _ hz => ?_
  refine sp_bind (sp_cnstB true) fun _ _ _ ht => sp_pure ⟨hc.mono, hs.mono,
    false, false, true, false, false, false, is_mono hz, is_mono hz, ht, is_mono hz, is_mono hz, is_mono hz, rfl⟩

theorem sp_closedRefused {env o} : Sp env o (gClosedWithSig true)
    (fun r o1 => IsRes env o1 r { ep := closedEndpoint, signals := [.connectionRefused] }) := by
  unfold gClosedWithSig
  refine sp_bind sp_closedEp fun _ _ _ hc => ?_
  refine sp_bind sp_noSegs fun _ _ _ hs => ?_
  refine sp_bind (sp_cnstB false) fun _ _ _ hz => ?_
  refine sp_bind (sp_cnstB true) fun _ _ _ ht => sp_pure ⟨hc.mono, hs.mono,
    false, true, false, false, false, false, is_mono hz, ht, is_mono hz, is_mono hz, is_mono hz, is_mono hz, rfl⟩

def gHandleSynSent (ep : SEp) (sg : SSeg) : WC SRes := do
  let lti ← gSeqLt ep.iss sg.ackNum
  let lenx ← gSeqLe sg.ackNum ep.sndNxt
  let ok ← gBand lti lenx
  let nok ← gNot ok
  let ackBad ← gBand sg.ack nok
  let one ← gCnst 1#32
  let rn ← gAdd sg.seq one
  let una ← gIte sg.ack sg.ackNum ep.sndUna
  let smss ← gNegotiate ep.rcvMss sg.mssSome sg.mssVal
  let bf ← gCnst (boolBv false)
  let base : SEp := { ep with
    irs := sg.seq, rcvNxt := rn, rcvWnd := ep.rcvBufCap, rcvUrg := bf, rcvUp := rn,
    sndUna := una, sndWnd := sg.window, sndWl1 := sg.seq, sndWl2 := sg.ackNum,
    sndMaxWnd := sg.window, sndMss := smss }
  let bt ← gCnst (boolBv true)
  let est ← gCnst (encState .Established)
  let epE : SEp := { base with state := est, synAcked := bt, ackNow := bt }
  let r678 ← gProcess678 epE sg bt
  let rEst ← gAddEst r678
  let sr ← gCnst (encState .SynReceived)
  let epS : SEp := { base with state := sr, passive := bf }
  let sa ← gMkCtrl epS epS.iss true false true true
  let rSr ← gResSeg epS sa
  let adv ← gSeqLt ep.iss una
  let rSynIn ← gIteRes adv rEst rSr
  let rnothing ← gResEp ep
  let rSyn ← gIteRes sg.syn rSynIn rnothing
  let crst ← gClosedWithSig false
  let rRstIn ← gIteRes sg.ack crst rnothing
  let rRst ← gIteRes sg.rst rRstIn rSyn
  let rrep ← gRstReply ep sg
  let rBadIn ← gIteRes sg.rst rnothing rrep
  gIteRes ackBad rBadIn rRst

theorem sp_handleSynSent {env o oe os ep sg rep rseg}
    (he : IsEp env oe ep rep := by assumption) (hs : IsSeg env os sg rseg := by assumption)
    (hle : oe ≤ o := by omega) (hls : os ≤ o := by omega) :
    Sp env o (gHandleSynSent ep sg) (fun r o1 => IsRes env o1 r (handleSynSent rep rseg)) := by
  have _ := he.iss; have _ := hs.ackNum; have _ := he.sndNxt; have _ := hs.ack
  have _ := hs.seq; have _ := he.sndUna; have _ := he.rcvMss; have _ := hs.mssSome; have _ := hs.mssVal
  have _ := hs.syn; have _ := hs.rst
  unfold gHandleSynSent
  sb sp_seqLt; sb sp_seqLe; sb sp_andB; sb sp_not; sb sp_andB
  sb (sp_cnst32 1)
  refine sp_bind sp_seqAdd fun rn _ _ hrn => ?_
  refine sp_bind sp_iteSeq fun una _ _ huna => ?_
  refine sp_bind sp_negotiate fun smss _ _ hsmss => ?_
  refine sp_bind (sp_cnstB false) fun bf obf _ hbf => ?_
  let rbase : Endpoint := { rep with
    irs := rseg.seq, rcvNxt := rseg.seq.add 1, rcvWnd := rep.rcvBufCap
    rcvUrg := false, rcvUp := rseg.seq.add 1
    sndUna := if rseg.ctl.ack then rseg.ackNum else rep.sndUna
    sndWnd := rseg.window, sndWl1 := rseg.seq, sndWl2 := rseg.ackNum
    sndMaxWnd := rseg.window
    sndMss := negotiateSndMss rep.rcvMss rseg.mss }
  have hbase : IsEp env obf { ep with
    irs := sg.seq, rcvNxt := rn, rcvWnd := ep.rcvBufCap, rcvUrg := bf, rcvUp := rn,
    sndUna := una, sndWnd := sg.window, sndWl1 := sg.seq, sndWl2 := sg.ackNum,
    sndMaxWnd := sg.window, sndMss := smss } rbase :=
  { (he.mono : IsEp env obf ep rep) with
    irs := is_mono hs.seq, rcvNxt := is_mono hrn, rcvWnd := is_mono he.rcvBufCap,
    rcvUrg := hbf, rcvUp := is_mono hrn, sndUna := is_mono huna,
    sndWnd := is_mono hs.window, sndWl1 := is_mono hs.seq, sndWl2 := is_mono hs.ackNum,
    sndMaxWnd := is_mono hs.window, sndMss := is_mono hsmss }
  refine sp_bind (sp_cnstB true) fun bt _ _ hbt => ?_
  refine sp_bind (sp_cnstSt .Established) fun est oest _ hest => ?_
  let sbase : SEp := { ep with
    irs := sg.seq, rcvNxt := rn, rcvWnd := ep.rcvBufCap, rcvUrg := bf, rcvUp := rn,
    sndUna := una, sndWnd := sg.window, sndWl1 := sg.seq, sndWl2 := sg.ackNum,
    sndMaxWnd := sg.window, sndMss := smss }
  have hepE : IsEp env oest { sbase with state := est, synAcked := bt, ackNow := bt }
      { rbase with state := .Established, synAcked := true, ackNow := true } :=
    { (hbase.mono : IsEp env oest sbase rbase) with state := hest, synAcked := is_mono hbt, ackNow := is_mono hbt }
  sb (sp_process678 (he := hepE))
  sb (sp_addEst (hno := process678_no_est _ _ _))
  refine sp_bind (sp_cnstSt .SynReceived) fun sr osr _ hsr => ?_
  have hepS : IsEp env osr { sbase with state := sr, passive := bf }
      { rbase with state := .SynReceived, passive := false } :=
    { (hbase.mono : IsEp env osr sbase rbase) with state := hsr, passive := is_mono hbf }
  sb (sp_mkCtrl true false true true (hep := hepS))
  sb (sp_resSeg (he := hepS))
  sb sp_seqLt; sb sp_iteRes; sb (sp_resEp (he := he)); sb sp_iteRes
  sb sp_closedReset; sb sp_iteRes; sb sp_iteRes; sb (sp_rstReply (he := he)); sb sp_iteRes
  refine sp_conseq_res sp_iteRes ?_
  unfold handleSynSent; rfl


def gAdvanceAck (ep : SEp) (an : S32) : WC SEp := do
  let delta ← gSub an ep.sndUna
  let nsa ← gNot ep.synAcked
  let z ← gCnst 0#32
  let dp ← gUlt z delta
  let scc ← gBand nsa dp
  let rem ← gSsub delta scc
  let dc ← gMin rem ep.sendLen
  let fc ← gUlt ep.sendLen rem
  let updf ← gSub ep.sndUp ep.sndUna
  let udlt ← gUlt delta updf
  let surg ← gBand ep.sndUrg udlt
  let sa' ← gBor ep.synAcked scc
  let nsl ← gSsub ep.sendLen dc
  let fa' ← gBor ep.finAcked fc
  pure { ep with sndUna := an, synAcked := sa', sendLen := nsl, finAcked := fa', sndUrg := surg }

theorem sp_advanceAck {env o oe oa ep an rep san}
    (he : IsEp env oe ep rep := by assumption) (ha : Is env oa an (encSeq san) := by assumption)
    (hle : oe ≤ o := by omega) (hla : oa ≤ o := by omega) :
    Sp env o (gAdvanceAck ep an) (fun r o1 => IsEp env o1 r (advanceAck rep san)) := by
  have _ := he.sndUna; have _ := he.synAcked; have _ := he.sendLen
  have _ := he.sndUp; have _ := he.sndUrg; have _ := he.finAcked
  unfold gAdvanceAck
  refine sp_bind sp_seqDiff fun _ _ _ hdf => ?_
  have _ := isN_of_u32 hdf
  sb sp_not; sb (sp_cnstN 0); sb sp_ultN
  refine sp_bind sp_andB fun _ _ _ hscc => ?_
  have _ := isN_of_bool hscc
  sb sp_ssubN; sb sp_minN; sb sp_ultN
  refine sp_bind sp_seqDiff fun _ _ _ hudf => ?_
  have _ := isN_of_u32 hudf
  sb sp_ultN
  refine sp_bind sp_andB fun _ _ _ hsurg => ?_
  refine sp_bind sp_orB fun _ _ _ hsa' => ?_
  refine sp_bind sp_ssubN fun _ _ _ hnsl => ?_
  refine sp_bind sp_orB fun _ _ _ hfa' => ?_
  have hbeq1 : ∀ b : Bool, ((if b then 1 else 0) == 1) = b := by intro b; cases b <;> rfl
  have hslen : (advanceAck rep san).sendBuf.length = rep.sendBuf.length -
      min ((diff san rep.sndUna).toNat - if (!rep.synAcked && decide (0 < (diff san rep.sndUna).toNat)) = true then 1 else 0) rep.sendBuf.length := by
    simp [advanceAck, List.length_drop]
  rw [← hslen] at hnsl
  have hle' : (advanceAck rep san).sendBuf.length ≤ bufCap := by
    have := he.sendLen_le; rw [hslen]; omega
  refine sp_pure { he.mono with
    sndUna := is_mono ha,
    synAcked := ?_,
    sendLen := isN_mono hnsl, sendLen_le := hle',
    finAcked := hfa', sndUrg := is_mono hsurg }
  · show Is env _ _ (boolBv (advanceAck rep san).synAcked)
    have hsae : (advanceAck rep san).synAcked =
        (rep.synAcked || (!rep.synAcked && decide (0 < (diff san rep.sndUna).toNat))) := by
      simp only [advanceAck, gt_iff_lt, hbeq1]
    rw [hsae]; exact is_mono hsa'

theorem sp_max16 {env o oa ob a b ua ub}
    (ha : Is env oa a (encU16 ua) := by assumption) (hb : Is env ob b (encU16 ub) := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gMax a b) (fun r o1 => Is env o1 r (encU16 (max ua ub))) := by
  unfold gMax; sb sp_lt16; sc sp_ite16
  congr 1
  have hdef : max ua ub = if ua ≤ ub then ub else ua := rfl
  rw [hdef]; simp only [decide_eq_true_eq]
  rcases Nat.lt_trichotomy ua.toNat ub.toNat with h | h | h
  · have hlt : ua < ub := h; have hle : ua ≤ ub := Nat.le_of_lt h; simp [hlt, hle]
  · have heq : ua = ub := UInt16.toNat_inj.mp h; subst heq; simp
  · have hlt : ¬ ua < ub := fun hc => Nat.lt_asymm h hc
    have hle : ¬ ua ≤ ub := fun hc => Nat.not_le_of_lt h hc
    simp [hlt, hle]

def gForceWnd (ep : SEp) (sg : SSeg) : WC SEp := do
  let mx ← gMax ep.sndMaxWnd sg.window
  pure { ep with sndWnd := sg.window, sndWl1 := sg.seq, sndWl2 := sg.ackNum, sndMaxWnd := mx }

theorem sp_forceWnd {env o oe os ep sg rep rseg}
    (he : IsEp env oe ep rep := by assumption) (hs : IsSeg env os sg rseg := by assumption)
    (hle : oe ≤ o := by omega) (hls : os ≤ o := by omega) :
    Sp env o (gForceWnd ep sg) (fun r o1 => IsEp env o1 r (forceWnd rep rseg)) := by
  have _ := he.sndMaxWnd; have _ := hs.window
  unfold gForceWnd
  refine sp_bind sp_max16 fun _ _ _ hmx => sp_pure { he.mono with
    sndWnd := is_mono hs.window, sndWl1 := is_mono hs.seq, sndWl2 := is_mono hs.ackNum, sndMaxWnd := hmx }

def gUpdateWnd (ep : SEp) (sg : SSeg) : WC SEp := do
  let lt1 ← gSeqLt ep.sndWl1 sg.seq
  let eq1 ← gBeq ep.sndWl1 sg.seq
  let le2 ← gSeqLe ep.sndWl2 sg.ackNum
  let rhs ← gBand eq1 le2
  let c ← gBor lt1 rhs
  let ep' ← gForceWnd ep sg
  gIteEp c ep' ep

theorem sp_updateWnd {env o oe os ep sg rep rseg}
    (he : IsEp env oe ep rep := by assumption) (hs : IsSeg env os sg rseg := by assumption)
    (hle : oe ≤ o := by omega) (hls : os ≤ o := by omega) :
    Sp env o (gUpdateWnd ep sg) (fun r o1 => IsEp env o1 r (updateWnd rep rseg)) := by
  have _ := he.sndWl1; have _ := hs.seq; have _ := he.sndWl2; have _ := hs.ackNum
  unfold gUpdateWnd
  sb sp_seqLt; sb sp_seqBeq; sb sp_seqLe; sb sp_andB; sb sp_orB; sb sp_forceWnd
  exact sp_iteEp

def gStAckNext (st cr fa : S32) : WC S32 := do
  let es ← gCnst (encState .Established)
  let fw1 ← gCnst (encState .FinWait1)
  let fw2 ← gCnst (encState .FinWait2)
  let tw ← gCnst (encState .TimeWait)
  let cl ← gCnst (encState .Closing)
  let rsr ← gIte cr fw1 es
  let rf1 ← gIte fa fw2 fw1
  let rcl ← gIte fa tw cl
  let isr ← gIsState st .SynReceived
  let if1 ← gIsState st .FinWait1
  let icl ← gIsState st .Closing
  let o1 ← gIte icl rcl st
  let o2 ← gIte if1 rf1 o1
  gIte isr rsr o2

theorem sp_stAckNext {env o ost ocr ofa st cr fa rst bcr bfa}
    (hs : Is env ost st (encState rst) := by assumption)
    (hc : Is env ocr cr (boolBv bcr) := by assumption)
    (hf : Is env ofa fa (boolBv bfa) := by assumption)
    (hls : ost ≤ o := by omega) (hlc : ocr ≤ o := by omega) (hlf : ofa ≤ o := by omega) :
    Sp env o (gStAckNext st cr fa) (fun r o1 => Is env o1 r (encState (stAckNext rst bcr bfa))) := by
  unfold gStAckNext
  sb (sp_cnstSt .Established); sb (sp_cnstSt .FinWait1); sb (sp_cnstSt .FinWait2)
  sb (sp_cnstSt .TimeWait); sb (sp_cnstSt .Closing)
  sb sp_iteSt; sb sp_iteSt; sb sp_iteSt
  sb (sp_isState .SynReceived); sb (sp_isState .FinWait1); sb (sp_isState .Closing)
  sb sp_iteSt; sb sp_iteSt; sc sp_iteSt
  cases rst <;> cases bcr <;> cases bfa <;> rfl

def gFinishAck (ep : SEp) (sg : SSeg) (acc sl : S32) : WC SRes := do
  let st1 ← gStAckNext ep.state ep.closeRequested ep.finAcked
  let ila ← gIsState st1 .LastAck
  let ccl ← gBand ila ep.finAcked
  let z ← gCnst 0#32
  let slz ← gBeq sl z
  let fa ← gNot slz
  let ep1 : SEp := { ep with state := st1 }
  let r678 ← gProcess678 ep1 sg fa
  let bt ← gCnst (boolBv true)
  let ep2 : SEp := { ep with state := st1, ackNow := bt }
  let rack ← gResEp ep2
  let rop ← gIteRes acc r678 rack
  let cep ← gClosedEp
  let rcl ← gResEp cep
  gIteRes ccl rcl rop

theorem sp_finishAck {env o oe os oac osl ep sg acc sl rep rseg bacc usl}
    (he : IsEp env oe ep rep := by assumption) (hs : IsSeg env os sg rseg := by assumption)
    (hac : Is env oac acc (boolBv bacc) := by assumption)
    (hsl : Is env osl sl (encU32 usl) := by assumption)
    (hle : oe ≤ o := by omega) (hls : os ≤ o := by omega)
    (hlac : oac ≤ o := by omega) (hlsl : osl ≤ o := by omega) :
    Sp env o (gFinishAck ep sg acc sl) (fun r o1 => IsRes env o1 r (finishAck rep rseg bacc usl)) := by
  have _ := he.state; have _ := he.closeRequested; have _ := he.finAcked
  unfold gFinishAck
  refine sp_bind sp_stAckNext fun st1 _ _ hst1 => ?_
  sb (sp_isState .LastAck); sb sp_andB; sb (sp_cnst32 0); sb sp_beq32
  refine sp_bind sp_not fun fa ofa _ hfa => ?_
  have hep1 : IsEp env ofa { ep with state := st1 }
      { rep with state := stAckNext rep.state rep.closeRequested rep.finAcked } :=
    { (he.mono : IsEp env ofa ep rep) with state := is_mono hst1 }
  sb (sp_process678 (he := hep1))
  refine sp_bind (sp_cnstB true) fun bt obt _ hbt => ?_
  have hep2 : IsEp env obt { ep with state := st1, ackNow := bt }
      { rep with state := stAckNext rep.state rep.closeRequested rep.finAcked, ackNow := true } :=
    { (he.mono : IsEp env obt ep rep) with state := is_mono hst1, ackNow := hbt }
  sb (sp_resEp (he := hep2)); sb sp_iteRes; sb sp_closedEp; sb sp_resEp
  refine sp_conseq_res sp_iteRes ?_
  unfold finishAck; rfl

theorem finishAck_no_est (ep seg acc sl) : .established ∉ (finishAck ep seg acc sl).signals := by
  unfold finishAck; dsimp only
  split
  · simp
  · split
    · exact process678_no_est _ _ _
    · simp

def gResAckNow (ep : SEp) : WC SRes := do
  let bt ← gCnst (boolBv true)
  gResEp { ep with ackNow := bt }

theorem sp_resAckNow {env o oe ep rep}
    (he : IsEp env oe ep rep := by assumption) (hle : oe ≤ o := by omega) :
    Sp env o (gResAckNow ep) (fun r o1 => IsRes env o1 r { ep := { rep with ackNow := true } }) := by
  unfold gResAckNow
  refine sp_bind (sp_cnstB true) fun bt obt _ hbt => ?_
  have he' : IsEp env obt { ep with ackNow := bt } { rep with ackNow := true } :=
    { (he.mono : IsEp env obt ep rep) with ackNow := hbt }
  exact sp_resEp (he := he')

def gProcessAckOn (ep : SEp) (sg : SSeg) (acc sl : S32) : WC SRes := do
  let anew ← gAckNew ep.sndUna sg.ackNum ep.sndNxt
  let eadv ← gAdvanceAck ep sg.ackNum
  let efw ← gForceWnd eadv sg
  let rfin1 ← gFinishAck efw sg acc sl
  let rest ← gAddEst rfin1
  let isr ← gIsState ep.state .SynReceived
  let rnok ← gIteRes isr rest rfin1
  let rrst ← gRstReply ep sg
  let rnsa ← gIteRes anew rnok rrst
  let ep1 ← gIteEp anew eadv ep
  let aval ← gAckValid ep1.sndUna sg.ackNum ep1.sndNxt
  let euw ← gUpdateWnd ep1 sg
  let ep2 ← gIteEp aval euw ep1
  let rfin2 ← gFinishAck ep2 sg acc sl
  let rack ← gResAckNow ep
  let a59 ← gAck5961 ep.sndUna sg.ackNum ep.sndNxt ep.sndMaxWnd
  let na59 ← gNot a59
  let rsa ← gIteRes na59 rack rfin2
  let nsa ← gNot ep.synAcked
  gIteRes nsa rnsa rsa

theorem sp_processAckOn {env o oe os oac osl ep sg acc sl rep rseg bacc usl}
    (he : IsEp env oe ep rep := by assumption) (hs : IsSeg env os sg rseg := by assumption)
    (hac : Is env oac acc (boolBv bacc) := by assumption)
    (hsl : Is env osl sl (encU32 usl) := by assumption)
    (hle : oe ≤ o := by omega) (hls : os ≤ o := by omega)
    (hlac : oac ≤ o := by omega) (hlsl : osl ≤ o := by omega) :
    Sp env o (gProcessAckOn ep sg acc sl) (fun r o1 => IsRes env o1 r (processAckOn rep rseg bacc usl)) := by
  have _ := he.sndUna; have _ := hs.ackNum; have _ := he.sndNxt; have _ := he.state
  have _ := he.sndMaxWnd; have _ := he.synAcked
  unfold gProcessAckOn
  sb sp_ackNew; sb sp_advanceAck; sb sp_forceWnd; sb sp_finishAck
  sb (sp_addEst (hno := finishAck_no_est _ _ _ _))
  sb (sp_isState .SynReceived); sb sp_iteRes; sb (sp_rstReply (he := he)); sb sp_iteRes
  refine sp_bind sp_iteEp fun _ _ _ hep1 => ?_
  have _ := hep1.sndUna; have _ := hep1.sndNxt
  sb sp_ackValid; sb (sp_updateWnd (he := hep1)); sb sp_iteEp; sb sp_finishAck
  sb (sp_resAckNow (he := he)); sb sp_ack5961; sb sp_not; sb sp_iteRes; sb sp_not
  refine sp_conseq_res sp_iteRes ?_
  unfold processAckOn; rfl

def gResChalAck (ep : SEp) : WC SRes := do
  let s ← gMkCtrl ep ep.sndNxt true false false false
  gResSeg ep s

theorem sp_resChalAck {env o oe ep rep}
    (he : IsEp env oe ep rep := by assumption) (hle : oe ≤ o := by omega) :
    Sp env o (gResChalAck ep) (fun r o1 => IsRes env o1 r { ep := rep, segs := [mkSeg rep rep.sndNxt { ack := true }] }) := by
  have _ := he.sndNxt
  unfold gResChalAck; sb (sp_mkCtrl true false false false); exact sp_resSeg

def gHandleOtherwise (ep : SEp) (sg : SSeg) : WC SRes := do
  let sl ← gSegLen sg
  let acc ← gSegAcceptable ep.rcvNxt ep.rcvWnd sg.seq sl
  let nacc ← gNot acc
  let nrst ← gNot sg.rst
  let es ← gEndSeq sg
  let df ← gSub ep.rcvNxt es
  let mx ← gCnst (encU32 65535)
  let dle ← gUle df mx
  let nsa ← gNot ep.synAcked
  let anew ← gAckNew ep.sndUna sg.ackNum ep.sndNxt
  let a59 ← gAck5961 ep.sndUna sg.ackNum ep.sndNxt ep.sndMaxWnd
  let ag ← gIte nsa anew a59
  let sv1 ← gBand nacc nrst
  let sv2 ← gBand sv1 sg.ack
  let sv3 ← gBand sv2 dle
  let salv ← gBand sv3 ag
  -- bad path:
  let rnothing ← gResEp ep
  let rack ← gResAckNow ep
  let rbad ← gIteRes sg.rst rnothing rack
  -- rst exact path:
  let btl ← gBackToListen ep
  let cref ← gClosedWithSig true
  let rsr_rst ← gIteRes ep.passive btl cref
  let crst ← gClosedWithSig false
  let cep ← gClosedEp
  let rcl ← gResEp cep
  let isr ← gIsState ep.state .SynReceived
  let rop ← gStateRcvOpen ep.state
  let icw ← gIsState ep.state .CloseWait
  let rrst_mid ← gBor rop icw
  let rex1 ← gIteRes rrst_mid crst rcl
  let rex ← gIteRes isr rsr_rst rex1
  let chal ← gResChalAck ep
  let seqrn ← gBeq sg.seq ep.rcvNxt
  let rrst ← gIteRes seqrn rex chal
  -- ack path:
  let rpao ← gProcessAckOn ep sg acc sl
  let nack ← gNot sg.ack
  let raok ← gIteRes nack rnothing rpao
  -- syn challenge:
  let sp_ ← gBand isr ep.passive
  let rsch ← gIteRes sp_ btl chal
  let asy ← gBand acc sg.syn
  let lers ← gSeqLe ep.rcvNxt sg.seq
  let syndo ← gBand asy lers
  let rnors ← gIteRes syndo rsch raok
  let rgood ← gIteRes sg.rst rrst rnors
  let nsalv ← gNot salv
  let rej ← gBand nacc nsalv
  gIteRes rej rbad rgood

theorem sp_ule32 {env o oa ob a b ua ub}
    (ha : Is env oa a (encU32 ua) := by assumption) (hb : Is env ob b (encU32 ub) := by assumption)
    (hla : oa ≤ o := by omega) (hlb : ob ≤ o := by omega) :
    Sp env o (gUle a b) (fun r o1 => Is env o1 r (boolBv (decide (ua ≤ ub)))) := sp_ule

theorem sp_handleOtherwise {env o oe os ep sg rep rseg}
    (he : IsEp env oe ep rep := by assumption) (hs : IsSeg env os sg rseg := by assumption)
    (hle : oe ≤ o := by omega) (hls : os ≤ o := by omega) :
    Sp env o (gHandleOtherwise ep sg) (fun r o1 => IsRes env o1 r (handleOtherwise rep rseg)) := by
  have _ := he.rcvNxt; have _ := he.rcvWnd; have _ := hs.seq; have _ := hs.rst
  have _ := he.synAcked; have _ := he.sndUna; have _ := hs.ackNum; have _ := he.sndNxt
  have _ := he.sndMaxWnd; have _ := hs.ack; have _ := he.passive; have _ := he.state; have _ := hs.syn
  unfold gHandleOtherwise
  sb sp_segLen; sb sp_segAcceptable; sb sp_not; sb sp_not; sb sp_endSeq; sb sp_seqDiff
  sb (sp_cnst32 65535); sb sp_ule32; sb sp_not; sb sp_ackNew; sb sp_ack5961; sb sp_iteB
  sb sp_andB; sb sp_andB; sb sp_andB; sb sp_andB
  sb (sp_resEp (he := he)); sb (sp_resAckNow (he := he)); sb sp_iteRes
  sb (sp_backToListen (he := he)); sb sp_closedRefused; sb sp_iteRes
  sb sp_closedReset; sb sp_closedEp; sb sp_resEp
  sb (sp_isState .SynReceived); sb sp_stateRcvOpen; sb (sp_isState .CloseWait); sb sp_orB
  sb sp_iteRes; sb sp_iteRes; sb (sp_resChalAck (he := he)); sb sp_seqBeq; sb sp_iteRes
  sb (sp_processAckOn (he := he)); sb sp_not; sb sp_iteRes
  sb sp_andB; sb sp_iteRes; sb sp_andB; sb sp_seqLe; sb sp_andB
  sb sp_iteRes; sb sp_iteRes; sb sp_not; sb sp_andB
  refine sp_conseq_res sp_iteRes ?_
  have hrst_match : (if (rep.state == .SynReceived) = true then
      if rep.passive = true then backToListen rep
      else { ep := closedEndpoint, signals := [Signal.connectionRefused] }
    else if (stateRcvOpen rep.state || rep.state == .CloseWait) = true then
      ({ ep := closedEndpoint, signals := [Signal.connectionReset] } : ProcessResult)
    else { ep := closedEndpoint }) =
    (match rep.state with
      | .SynReceived => if rep.passive then backToListen rep
                        else { ep := closedEndpoint, signals := [.connectionRefused] }
      | .Established | .FinWait1 | .FinWait2 | .CloseWait =>
        { ep := closedEndpoint, signals := [.connectionReset] }
      | _ => { ep := closedEndpoint }) := by cases rep.state <;> rfl
  unfold handleOtherwise; dsimp only
  rw [hrst_match]; rfl

def gHandleSegment (ep : SEp) (sg : SSeg) (iss : S32) : WC SRes := do
  -- `dataLen ≤ bufCap ≤ maxPayload` by pre so first check always false.
  let roth ← gHandleOtherwise ep sg
  let rss ← gHandleSynSent ep sg
  let rl ← gHandleListen ep sg iss
  let isS ← gIsState ep.state .SynSent
  let isL ← gIsState ep.state .Listen
  let isC ← gIsState ep.state .Closed
  let r1 ← gIteRes isS rss roth
  let r2 ← gIteRes isL rl r1
  let cm ← gConnMatch ep sg
  let ncm ← gNot cm
  let bad ← gBor isC ncm
  let rr ← gRstReply ep sg
  gIteRes bad rr r2

theorem sp_handleSegment {env o oe os oi ep sg iss rep rseg riss}
    (he : IsEp env oe ep rep := by assumption) (hs : IsSeg env os sg rseg := by assumption)
    (hi : Is env oi iss (encSeq riss) := by assumption)
    (hle : oe ≤ o := by omega) (hls : os ≤ o := by omega) (hli : oi ≤ o := by omega) :
    Sp env o (gHandleSegment ep sg iss) (fun r o1 => IsRes env o1 r (handleSegment rep rseg riss)) := by
  have _ := he.state
  unfold gHandleSegment
  sb sp_handleOtherwise; sb sp_handleSynSent; sb sp_handleListen
  sb (sp_isState .SynSent); sb (sp_isState .Listen); sb (sp_isState .Closed)
  sb sp_iteRes; sb sp_iteRes; sb sp_connMatch; sb sp_not; sb sp_orB; sb sp_rstReply
  refine sp_conseq_res sp_iteRes ?_
  have hnp : ¬ rseg.data.length > maxPayload := by
    have := hs.dataLen_le; unfold bufCap at this; unfold maxPayload; omega
  unfold handleSegment
  rw [ite_eq_right hnp]
  cases hst : rep.state <;> simp

end TcpImpl
