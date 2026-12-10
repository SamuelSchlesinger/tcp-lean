import TcpImpl.Compile.Local

set_option autoImplicit false

namespace TcpImpl
open Tcp SeqNum

def encErr : TcpError → BV
  | .doesNotExist => 1#32 | .alreadyExists => 2#32 | .remoteUnspecified => 3#32
  | .insufficientResources => 4#32 | .connectionClosing => 5#32 | .connectionRefused => 6#32
  | .connectionReset => 7#32 | .timedOut => 8#32 | .wouldBlock => 9#32 | .badParameter => 10#32

def encRU : TcpResult Unit → BV
  | .ok () => 0#32
  | .err e => encErr e

theorem sp_cnstRU {env o} (ru : TcpResult Unit) :
    Sp env o (gCnst (encRU ru)) (fun r o1 => Is env o1 r (encRU ru)) := sp_cnst

theorem sp_iteRU {env o oc ot of_ c t f bc rt rf} (hc : Is env oc c (boolBv bc) := by assumption)
    (ht : Is env ot t (encRU rt) := by assumption) (hf : Is env of_ f (encRU rf) := by assumption)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIte c t f) (fun r o1 => Is env o1 r (encRU (if bc then rt else rf))) := by
  sc sp_ite; cases bc <;> rfl

structure SCRes where
  res : SRes
  err : S32

def IsCRes (env : Nat → BV) (o : Nat) (sc : SCRes) (pr : ProcessResult × TcpResult Unit) : Prop :=
  IsRes env o sc.res pr.1 ∧ Is env o sc.err (encRU pr.2)

def gIteCRes (c : S32) (t f : SCRes) : WC SCRes := do
  let r ← gIteRes c t.res f.res; let e ← gIte c t.err f.err; pure ⟨r, e⟩

theorem sp_iteCRes {env o oc ot of_ c t f bc rt rf}
    (hc : Is env oc c (boolBv bc) := by assumption)
    (ht : IsCRes env ot t rt := by assumption) (hf : IsCRes env of_ f rf := by assumption)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIteCRes c t f) (fun r o1 => IsCRes env o1 r (if bc then rt else rf)) := by
  have _ := ht.1; have _ := ht.2; have _ := hf.1; have _ := hf.2
  unfold gIteCRes
  refine sp_bind sp_iteRes fun _ _ _ hr => ?_
  refine sp_bind sp_iteRU fun _ _ _ he => sp_pure ?_
  cases bc <;> exact ⟨hr.mono, he⟩

def gMkCRes (r : SRes) (ru : TcpResult Unit) : WC SCRes := do let e ← gCnst (encRU ru); pure ⟨r, e⟩
theorem sp_mkCRes {env o or_ r pr} (ru : TcpResult Unit)
    (hr : IsRes env or_ r pr := by assumption) (hlr : or_ ≤ o := by omega) :
    Sp env o (gMkCRes r ru) (fun sc o1 => IsCRes env o1 sc (pr, ru)) := by
  unfold gMkCRes
  refine sp_bind (sp_cnstRU ru) fun _ _ _ he => sp_pure ⟨hr.mono, he⟩

theorem sp_conseq_cres {env o m pr pr'} (hm : Sp env o m (fun r o1 => IsCRes env o1 r pr)) (heq : pr = pr') :
    Sp env o m (fun r o1 => IsCRes env o1 r pr') := heq ▸ hm

def gHandleAbort (ep : SEp) : WC SCRes := do
  let rnone ← gResEp ep
  let cdne ← gMkCRes rnone (.err .doesNotExist)
  let ce ← gClosedEp
  let rcl ← gResEp ce
  let cok0 ← gMkCRes rcl (.ok ())
  let rst ← gMkCtrl ep ep.sndNxt false true false false
  let rrs ← gResSeg ce rst
  let cok1 ← gMkCRes rrs (.ok ())
  let rop ← gStateRcvOpen ep.state
  let isr ← gIsState ep.state .SynReceived
  let icw ← gIsState ep.state .CloseWait
  let mid ← gOr3 rop isr icw
  let icl ← gIsState ep.state .Closed
  let cncl ← gIteCRes mid cok1 cok0
  gIteCRes icl cdne cncl

theorem sp_handleAbort {env o oe ep rep}
    (he : IsEp env oe ep rep := by assumption) (hle : oe ≤ o := by omega) :
    Sp env o (gHandleAbort ep) (fun r o1 => IsCRes env o1 r (handleAbort rep)) := by
  have _ := he.sndNxt; have _ := he.state
  unfold gHandleAbort
  sb sp_resEp; sb (sp_mkCRes (.err .doesNotExist))
  refine sp_bind sp_closedEp fun _ _ _ hce => ?_
  sb (sp_resEp (he := hce)); sb (sp_mkCRes (.ok ()))
  sb (sp_mkCtrl false true false false (hep := he)); sb (sp_resSeg (he := hce)); sb (sp_mkCRes (.ok ()))
  sb sp_stateRcvOpen; sb (sp_isState .SynReceived); sb (sp_isState .CloseWait); sb sp_or3
  sb (sp_isState .Closed); sb sp_iteCRes
  refine sp_conseq_cres sp_iteCRes ?_
  unfold handleAbort; cases rep.state <;> rfl

-- Close modeled via CRes too:
def closeRes (ep : Endpoint) : ProcessResult × TcpResult Unit :=
  let r := handleClose ep; ({ ep := r.1 }, r.2)

def gHandleClose (ep : SEp) : WC SCRes := do
  let rnone ← gResEp ep
  let cdne ← gMkCRes rnone (.err .doesNotExist)
  let cclg ← gMkCRes rnone (.err .connectionClosing)
  let ce ← gClosedEp; let rcl ← gResEp ce; let cokcl ← gMkCRes rcl (.ok ())
  let bt ← gCnst (boolBv true)
  let fw1 ← gCnst (encState .FinWait1)
  let la ← gCnst (encState .LastAck)
  let rfw1 ← gResEp { ep with state := fw1, closeRequested := bt }
  let cfw1 ← gMkCRes rfw1 (.ok ())
  let rq ← gResEp { ep with closeRequested := bt }
  let cq ← gMkCRes rq (.ok ())
  let rla ← gResEp { ep with state := la, closeRequested := bt }
  let cla ← gMkCRes rla (.ok ())
  let z ← gCnst (encNat 0)
  let emp ← gBeq ep.sendLen z
  let sr2 ← gIteCRes emp cfw1 cq
  let sr1 ← gIteCRes ep.closeRequested cclg sr2
  let icl ← gIsState ep.state .Closed
  let il ← gIsState ep.state .Listen
  let iss ← gIsState ep.state .SynSent
  let ilss ← gBor il iss
  let isr ← gIsState ep.state .SynReceived
  let ies ← gIsState ep.state .Established
  let icw ← gIsState ep.state .CloseWait
  let d4 ← gIteCRes icw cla cclg
  let d3 ← gIteCRes ies cfw1 d4
  let d2 ← gIteCRes isr sr1 d3
  let d1 ← gIteCRes ilss cokcl d2
  gIteCRes icl cdne d1

theorem sp_handleClose {env o oe ep rep}
    (he : IsEp env oe ep rep := by assumption) (hle : oe ≤ o := by omega) :
    Sp env o (gHandleClose ep) (fun r o1 => IsCRes env o1 r (closeRes rep)) := by
  have _ := he.sendLen; have _ := he.closeRequested; have _ := he.state
  unfold gHandleClose
  sb (sp_resEp (he := he)); sb (sp_mkCRes (.err .doesNotExist)); sb (sp_mkCRes (.err .connectionClosing))
  refine sp_bind sp_closedEp fun _ _ _ hce => ?_
  sb (sp_resEp (he := hce)); sb (sp_mkCRes (.ok ()))
  refine sp_bind (sp_cnstB true) fun bt obt _ hbt => ?_
  refine sp_bind (sp_cnstSt .FinWait1) fun fw1 of1 _ hfw1 => ?_
  refine sp_bind (sp_cnstSt .LastAck) fun la ola _ hla => ?_
  have hefw1 : IsEp env of1 { ep with state := fw1, closeRequested := bt }
      { rep with state := .FinWait1, closeRequested := true } :=
    { (he.mono : IsEp env of1 ep rep) with state := hfw1, closeRequested := is_mono hbt }
  have heq : IsEp env obt { ep with closeRequested := bt } { rep with closeRequested := true } :=
    { (he.mono : IsEp env obt ep rep) with closeRequested := hbt }
  have hela : IsEp env ola { ep with state := la, closeRequested := bt }
      { rep with state := .LastAck, closeRequested := true } :=
    { (he.mono : IsEp env ola ep rep) with state := hla, closeRequested := is_mono hbt }
  sb (sp_resEp (he := hefw1)); sb (sp_mkCRes (.ok ()))
  sb (sp_resEp (he := heq)); sb (sp_mkCRes (.ok ()))
  sb (sp_resEp (he := hela)); sb (sp_mkCRes (.ok ()))
  sb (sp_cnstN 0); sb sp_beqN; sb sp_iteCRes; sb sp_iteCRes
  sb (sp_isState .Closed); sb (sp_isState .Listen); sb (sp_isState .SynSent); sb sp_orB
  sb (sp_isState .SynReceived); sb (sp_isState .Established); sb (sp_isState .CloseWait)
  sb sp_iteCRes; sb sp_iteCRes; sb sp_iteCRes; sb sp_iteCRes
  refine sp_conseq_cres sp_iteCRes ?_
  have hem : (rep.sendBuf.length == 0) = rep.sendBuf.isEmpty := by cases rep.sendBuf <;> rfl
  rw [hem]
  unfold closeRes handleClose
  cases rep.state <;> try rfl
  cases rep.closeRequested <;> cases rep.sendBuf.isEmpty <;> rfl


def doQueue' (ep base : Endpoint) (segs : List Segment) (data : List UInt8) (urgent : Bool) :
    ProcessResult × TcpResult Unit :=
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

def gDoQueue (ep base : SEp) (sgs : SSegs) (dl urg : S32) : WC SCRes := do
  let rnone ← gResEp ep
  let ccc ← gMkCRes rnone (.err .connectionClosing)
  let cir ← gMkCRes rnone (.err .insufficientResources)
  let tot ← gAdd base.sendLen dl
  let oob ← gUlt base.sndBufCap tot
  -- clamp tot to 0 if oob to keep base' sendLen ≤ bufCap unconditionally:
  let z ← gCnst (encNat 0)
  let nsl ← gIte oob z tot
  let so ← gNot base.synAcked
  let soN ← gAdd so tot
  let up ← gAdd base.sndUna soN
  let de ← gBeq dl z
  let nde ← gNot de
  let ud ← gBand urg nde
  let surg ← gBor base.sndUrg ud
  let nup ← gIte ud up base.sndUp
  let si ← gNoSigs
  let rokp : SRes := ⟨{ base with sendLen := nsl, sndUrg := surg, sndUp := nup }, sgs, si⟩
  let cok ← gMkCRes rokp (.ok ())
  let r1 ← gIteCRes oob cir cok
  gIteCRes base.closeRequested ccc r1

theorem sp_doQueue {env o oe ob osg odl our ep base sgs dl urg rep rb rsegs bur}
    (data : List UInt8)
    (he : IsEp env oe ep rep := by assumption) (hb : IsEp env ob base rb := by assumption)
    (hsg : IsSegs env osg sgs rsegs := by assumption)
    (hdl : IsN env odl dl data.length := by assumption)
    (hur : Is env our urg (boolBv bur) := by assumption)
    (hdbnd : data.length ≤ bufCap)
    (hle : oe ≤ o := by omega) (hlb : ob ≤ o := by omega) (hlsg : osg ≤ o := by omega)
    (hldl : odl ≤ o := by omega) (hlur : our ≤ o := by omega) :
    Sp env o (gDoQueue ep base sgs dl urg) (fun r o1 => IsCRes env o1 r (doQueue' rep rb rsegs data bur)) := by
  have _ := hb.sendLen; have _ := hb.sndBufCap; have _ := hb.synAcked; have _ := hb.sndUna
  have _ := hb.sndUrg; have _ := hb.sndUp; have _ := hb.closeRequested
  have hsle := hb.sendLen_le; have hcaple := hb.sndBufCap_le
  unfold gDoQueue
  sb (sp_resEp (he := he)); sb (sp_mkCRes (.err .connectionClosing)); sb (sp_mkCRes (.err .insufficientResources))
  sb (sp_addN (hbnd := by unfold bufCap at *; omega))
  sb sp_ultN; sb (sp_cnstN 0)
  refine sp_bind sp_iteN fun nsl _ _ hnsl => ?_
  refine sp_bind sp_not fun so oso _ hso => ?_
  have _ := isN_of_bool hso
  have _ : (if (!rb.synAcked) = true then 1 else 0) ≤ 1 := by cases rb.synAcked <;> decide
  refine sp_bind (sp_addN (hbnd := by unfold bufCap at *; omega)) fun _ _ _ hson => ?_
  sb (sp_seqAdd (hb := is_ofNat32 hson))
  sb sp_beqN; sb sp_not; sb sp_andB
  refine sp_bind sp_orB fun surg _ _ hsurg => ?_
  refine sp_bind sp_iteSeq fun nup _ _ hnup => ?_
  refine sp_bind sp_noSigs fun si osi _ hsi => ?_
  -- Introduce a fake target sendBuf for unconditional IsRes: `if oob then [] else base ++ data`
  let nbuf := if decide (rb.sndBufCap < rb.sendBuf.length + data.length) = true then [] else rb.sendBuf ++ data
  have hnbl : nbuf.length = if decide (rb.sndBufCap < rb.sendBuf.length + data.length) = true then 0 else rb.sendBuf.length + data.length := by
    unfold nbuf; split <;> simp
  rw [← hnbl] at hnsl
  have hnbnd : nbuf.length ≤ bufCap := by
    rw [hnbl]; split <;> rename_i hc
    · exact Nat.zero_le _
    · rw [decide_eq_true_eq] at hc; omega
  let rbp : Endpoint := { rb with
    sendBuf := nbuf
    sndUrg := rb.sndUrg || (bur && !(data.length == 0))
    sndUp := if bur && !(data.length == 0) then
      rb.sndUna.addNat ((if (!rb.synAcked) = true then 1 else 0) + (rb.sendBuf.length + data.length))
      else rb.sndUp }
  have hbp : IsEp env osi { base with sendLen := nsl, sndUrg := surg, sndUp := nup } rbp :=
    { (hb.mono : IsEp env osi base rb) with
      sendLen := isN_mono hnsl, sendLen_le := hnbnd,
      sndUrg := is_mono hsurg, sndUp := is_mono hnup }
  have hres : IsRes env osi ⟨{ base with sendLen := nsl, sndUrg := surg, sndUp := nup }, sgs, si⟩
      { ep := rbp, segs := rsegs } := ⟨hbp, hsg.mono, hsi⟩
  sb (sp_mkCRes (.ok ()) (hr := hres)); sb sp_iteCRes
  refine sp_conseq_cres sp_iteCRes ?_
  have hem : (data.length == 0) = data.isEmpty := by cases data <;> rfl
  have hso_eq : (if (!rb.synAcked) = true then 1 else 0) = if rb.synAcked then 0 else 1 := by
    cases rb.synAcked <;> rfl
  unfold doQueue'; dsimp only [rbp]
  rw [hem, hso_eq]
  cases rb.closeRequested <;> simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hoob : rb.sndBufCap < rb.sendBuf.length + data.length
  · have hgt : rb.sendBuf.length + data.length > rb.sndBufCap := hoob
    simp [hoob]
  · have hng : ¬ rb.sendBuf.length + data.length > rb.sndBufCap := hoob
    simp [hoob, nbuf, List.length_append]

def gHandleSend (ep : SEp) (dl urg iss : S32) : WC SCRes := do
  let rnone ← gResEp ep
  let cdne ← gMkCRes rnone (.err .doesNotExist)
  let cru ← gMkCRes rnone (.err .remoteUnspecified)
  let cir ← gMkCRes rnone (.err .insufficientResources)
  let ccc ← gMkCRes rnone (.err .connectionClosing)
  let sst ← gCnst (encState .SynSent)
  let bf ← gCnst (boolBv false)
  let one ← gCnst 1#32
  let snxt ← gAdd iss one
  let ep' : SEp := { ep with
    state := sst, passive := bf, iss := iss, sndUna := iss,
    sndNxt := snxt, sndUrg := bf, sndUp := iss, synAcked := bf }
  let syn ← gMkCtrl ep' iss false false true true
  let osyn ← gOneSeg syn
  let ql ← gDoQueue ep ep' osyn dl urg
  let nsg ← gNoSegs
  let qe ← gDoQueue ep ep nsg dl urg
  let dlgt ← gUlt ep.sndBufCap dl
  let rl2 ← gIteCRes dlgt cir ql
  let nrs ← gNot ep.remoteSpecified
  let rl1 ← gIteCRes nrs cru rl2
  let icl ← gIsState ep.state .Closed
  let ili ← gIsState ep.state .Listen
  let iss_ ← gIsState ep.state .SynSent
  let isr ← gIsState ep.state .SynReceived
  let ies ← gIsState ep.state .Established
  let icw ← gIsState ep.state .CloseWait
  let qe3 ← gOr3 iss_ isr ies
  let qeb ← gBor qe3 icw
  let d2 ← gIteCRes qeb qe ccc
  let d1 ← gIteCRes ili rl1 d2
  gIteCRes icl cdne d1

theorem sp_handleSend {env o oe odl our oi ep dl urg iss rep bur riss} (data : List UInt8)
    (he : IsEp env oe ep rep := by assumption)
    (hdl : IsN env odl dl data.length := by assumption)
    (hur : Is env our urg (boolBv bur) := by assumption)
    (hi : Is env oi iss (encSeq riss) := by assumption)
    (hdbnd : data.length ≤ bufCap)
    (hle : oe ≤ o := by omega) (hldl : odl ≤ o := by omega)
    (hlur : our ≤ o := by omega) (hli : oi ≤ o := by omega) :
    Sp env o (gHandleSend ep dl urg iss) (fun r o1 => IsCRes env o1 r (handleSend rep data bur riss)) := by
  have _ := he.sndBufCap; have _ := he.remoteSpecified; have _ := he.state
  unfold gHandleSend
  sb (sp_resEp (he := he))
  sb (sp_mkCRes (.err .doesNotExist)); sb (sp_mkCRes (.err .remoteUnspecified))
  sb (sp_mkCRes (.err .insufficientResources)); sb (sp_mkCRes (.err .connectionClosing))
  refine sp_bind (sp_cnstSt .SynSent) fun sst _ _ hsst => ?_
  refine sp_bind (sp_cnstB false) fun bf _ _ hbf => ?_
  sb (sp_cnst32 1)
  refine sp_bind sp_seqAdd fun snxt osn _ hsnxt => ?_
  let rep' : Endpoint := { rep with
    state := .SynSent, passive := false
    iss := riss, sndUna := riss, sndNxt := riss.add 1
    sndUrg := false, sndUp := riss, synAcked := false }
  have hep' : IsEp env osn { ep with
    state := sst, passive := bf, iss := iss, sndUna := iss,
      sndNxt := snxt, sndUrg := bf, sndUp := iss, synAcked := bf } rep' :=
    { (he.mono : IsEp env osn ep rep) with
      state := is_mono hsst, passive := is_mono hbf, iss := is_mono hi, sndUna := is_mono hi,
      sndNxt := hsnxt, sndUrg := is_mono hbf, sndUp := is_mono hi, synAcked := is_mono hbf }
  sb (sp_mkCtrl false false true true (hep := hep')); sb sp_oneSeg
  sb (sp_doQueue data (he := he) (hb := hep') (hdbnd := hdbnd))
  sb sp_noSegs
  sb (sp_doQueue data (he := he) (hb := he) (hdbnd := hdbnd))
  sb sp_ultN; sb sp_iteCRes; sb sp_not; sb sp_iteCRes
  sb (sp_isState .Closed); sb (sp_isState .Listen); sb (sp_isState .SynSent)
  sb (sp_isState .SynReceived); sb (sp_isState .Established); sb (sp_isState .CloseWait)
  sb sp_or3; sb sp_orB; sb sp_iteCRes; sb sp_iteCRes
  refine sp_conseq_cres sp_iteCRes ?_
  unfold handleSend
  cases rep.state <;> try rfl
  simp only [decide_eq_true_eq]; rfl


structure SOpenArgs where
  la : S32
  lp : S32
  rmss : S32
  scap : S32
  rcap : S32
  nag : S32
  isAct : S32
  hasRem : S32
  ra : S32
  rp : S32

def modeActive : OpenMode → Bool | .Active _ => true | _ => false
def modeHasRem : OpenMode → Bool | .Active _ => true | .Passive o => o.isSome
def modeAddr : OpenMode → UInt32 | .Active r => r.addr | .Passive (some r) => r.addr | _ => 0
def modePort : OpenMode → UInt16 | .Active r => r.port | .Passive (some r) => r.port | _ => 0

structure IsOpenArgs (env : Nat → BV) (o : Nat) (sa : SOpenArgs) (cfg : OpenConfig) (mode : OpenMode) : Prop where
  la : Is env o sa.la (encU32 cfg.localAddr)
  lp : Is env o sa.lp (encU16 cfg.localPort)
  rmss : Is env o sa.rmss (encU16 cfg.rcvMss)
  scap : IsN env o sa.scap cfg.sndBufCap
  scap_le : cfg.sndBufCap ≤ bufCap
  rcap : Is env o sa.rcap (encU16 cfg.rcvBufCap)
  rcap_le : cfg.rcvBufCap.toNat ≤ bufCap
  nag : Is env o sa.nag (boolBv cfg.nagle)
  isAct : Is env o sa.isAct (boolBv (modeActive mode))
  hasRem : Is env o sa.hasRem (boolBv (modeHasRem mode))
  ra : Is env o sa.ra (encU32 (modeAddr mode))
  rp : Is env o sa.rp (encU16 (modePort mode))

def gHandleOpen (ep : SEp) (a : SOpenArgs) (iss : S32) : WC SCRes := do
  let rmss ← gClampMss a.rmss
  -- since scap ≤ bufCap ≤ maxSndBuf, scap is unchanged.
  let ce ← gClosedEp
  let sst ← gCnst (encState .SynSent)
  let bt ← gCnst (boolBv true)
  let one ← gCnst 1#32
  let snxt ← gAdd iss one
  let epA : SEp := { ce with
    state := sst, localAddr := a.la, localPort := a.lp, remoteAddr := a.ra, remotePort := a.rp,
    remoteSpecified := bt, remoteWasSpecified := bt,
    iss := iss, sndUna := iss, sndNxt := snxt, rcvWnd := a.rcap,
    rcvMss := rmss, nagle := a.nag, sndBufCap := a.scap, rcvBufCap := a.rcap }
  let syn ← gMkCtrl epA iss false false true true
  let rsa ← gResSeg epA syn
  let cact ← gMkCRes rsa (.ok ())
  let lst ← gCnst (encState .Listen)
  let epP : SEp := { ce with
    state := lst, localAddr := a.la, localPort := a.lp, remoteAddr := a.ra, remotePort := a.rp,
    remoteSpecified := a.hasRem, remoteWasSpecified := a.hasRem, passive := bt,
    rcvWnd := a.rcap, rcvMss := rmss, nagle := a.nag, sndBufCap := a.scap, rcvBufCap := a.rcap }
  let rpas ← gResEp epP
  let cpas ← gMkCRes rpas (.ok ())
  let rnone ← gResEp ep
  let cae ← gMkCRes rnone (.err .alreadyExists)
  let cbp ← gMkCRes rnone (.err .badParameter)
  let ccl ← gIteCRes a.isAct cact cpas
  let ea ← gBeq a.la ep.localAddr
  let ep_ ← gBeq a.lp ep.localPort
  let eap ← gBand ea ep_
  let clok ← gBand a.isAct eap
  let cli ← gIteCRes clok cact cae
  let icl ← gIsState ep.state .Closed
  let ili ← gIsState ep.state .Listen
  let d1 ← gIteCRes ili cli cae
  let d0 ← gIteCRes icl ccl d1
  let z ← gCnst 0#32
  let rz ← gBeq a.rcap z
  let sz ← gBeq a.scap z
  let bp ← gBor rz sz
  gIteCRes bp cbp d0

theorem sp_handleOpen {env o oe oa oi ep sa iss rep cfg mode riss}
    (he : IsEp env oe ep rep := by assumption)
    (ha : IsOpenArgs env oa sa cfg mode := by assumption)
    (hi : Is env oi iss (encSeq riss) := by assumption)
    (hle : oe ≤ o := by omega) (hla : oa ≤ o := by omega) (hli : oi ≤ o := by omega) :
    Sp env o (gHandleOpen ep sa iss) (fun r o1 => IsCRes env o1 r (handleOpen rep cfg mode riss)) := by
  have _ := ha.rmss; have _ := ha.isAct; have _ := ha.la; have _ := he.localAddr
  have _ := ha.lp; have _ := he.localPort; have _ := he.state; have _ := ha.rcap; have _ := ha.scap
  have hsc : min cfg.sndBufCap maxSndBuf = cfg.sndBufCap := by
    have := ha.scap_le; unfold bufCap at this; unfold maxSndBuf; omega
  unfold gHandleOpen
  refine sp_bind sp_clampMss fun rmss _ _ hrmss => ?_
  refine sp_bind sp_closedEp fun ce _ _ hce => ?_
  refine sp_bind (sp_cnstSt .SynSent) fun sst _ _ hsst => ?_
  refine sp_bind (sp_cnstB true) fun bt _ _ hbt => ?_
  sb (sp_cnst32 1)
  refine sp_bind sp_seqAdd fun snxt osn _ hsnxt => ?_
  let repA : Endpoint := {
    state := .SynSent
    localAddr := cfg.localAddr, localPort := cfg.localPort
    remoteAddr := modeAddr mode, remotePort := modePort mode
    remoteSpecified := true, remoteWasSpecified := true, passive := false
    iss := riss, sndUna := riss, sndNxt := riss.add 1
    rcvWnd := cfg.rcvBufCap
    rcvMss := clampMss cfg.rcvMss, sndMss := defaultMss, nagle := cfg.nagle
    sndBufCap := cfg.sndBufCap, rcvBufCap := cfg.rcvBufCap }
  have hepA : IsEp env osn { ce with
      state := sst, localAddr := sa.la, localPort := sa.lp, remoteAddr := sa.ra, remotePort := sa.rp,
      remoteSpecified := bt, remoteWasSpecified := bt,
      iss := iss, sndUna := iss, sndNxt := snxt, rcvWnd := sa.rcap,
      rcvMss := rmss, nagle := sa.nag, sndBufCap := sa.scap, rcvBufCap := sa.rcap } repA :=
    { (hce.mono : IsEp env osn ce closedEndpoint) with
      state := is_mono hsst, localAddr := is_mono ha.la, localPort := is_mono ha.lp,
      remoteAddr := is_mono ha.ra, remotePort := is_mono ha.rp,
      remoteSpecified := is_mono hbt, remoteWasSpecified := is_mono hbt,
      iss := is_mono hi, sndUna := is_mono hi, sndNxt := hsnxt, rcvWnd := is_mono ha.rcap,
      rcvMss := is_mono hrmss, nagle := is_mono ha.nag,
      sndBufCap := isN_mono ha.scap, sndBufCap_le := ha.scap_le,
      rcvBufCap := is_mono ha.rcap, rcvBufCap_le := ha.rcap_le }
  sb (sp_mkCtrl false false true true (hep := hepA)); sb (sp_resSeg (he := hepA)); sb (sp_mkCRes (.ok ()))
  refine sp_bind (sp_cnstSt .Listen) fun lst ol _ hlst => ?_
  let repP : Endpoint := {
    state := .Listen
    localAddr := cfg.localAddr, localPort := cfg.localPort
    remoteAddr := modeAddr mode, remotePort := modePort mode
    remoteSpecified := modeHasRem mode, remoteWasSpecified := modeHasRem mode, passive := true
    rcvWnd := cfg.rcvBufCap
    rcvMss := clampMss cfg.rcvMss, sndMss := defaultMss, nagle := cfg.nagle
    sndBufCap := cfg.sndBufCap, rcvBufCap := cfg.rcvBufCap }
  have hepP : IsEp env ol { ce with
      state := lst, localAddr := sa.la, localPort := sa.lp, remoteAddr := sa.ra, remotePort := sa.rp,
      remoteSpecified := sa.hasRem, remoteWasSpecified := sa.hasRem, passive := bt,
      rcvWnd := sa.rcap, rcvMss := rmss, nagle := sa.nag, sndBufCap := sa.scap, rcvBufCap := sa.rcap } repP :=
    { (hce.mono : IsEp env ol ce closedEndpoint) with
      state := hlst, localAddr := is_mono ha.la, localPort := is_mono ha.lp,
      remoteAddr := is_mono ha.ra, remotePort := is_mono ha.rp,
      remoteSpecified := is_mono ha.hasRem, remoteWasSpecified := is_mono ha.hasRem,
      passive := is_mono hbt, rcvWnd := is_mono ha.rcap,
      rcvMss := is_mono hrmss, nagle := is_mono ha.nag,
      sndBufCap := isN_mono ha.scap, sndBufCap_le := ha.scap_le,
      rcvBufCap := is_mono ha.rcap, rcvBufCap_le := ha.rcap_le }
  sb (sp_resEp (he := hepP)); sb (sp_mkCRes (.ok ()))
  sb (sp_resEp (he := he)); sb (sp_mkCRes (.err .alreadyExists)); sb (sp_mkCRes (.err .badParameter))
  sb sp_iteCRes; sb sp_beq32; sb sp_beq16; sb sp_andB; sb sp_andB; sb sp_iteCRes
  sb (sp_isState .Closed); sb (sp_isState .Listen); sb sp_iteCRes; sb sp_iteCRes
  refine sp_bind sp_cnst fun z oz _ hz => ?_
  have _ : Is env oz z (encU16 0) := hz
  have _ : IsN env oz z 0 := ⟨hz, by decide⟩
  sb sp_beq16; sb sp_beqN; sb sp_orB
  refine sp_conseq_cres sp_iteCRes ?_
  unfold handleOpen; dsimp only; rw [hsc]
  cases cfg.rcvBufCap == 0 <;> cases cfg.sndBufCap == 0 <;>
    simp only [Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rcases mode with r | orem
  · cases rep.state <;> rfl
  · cases orem <;> cases rep.state <;> rfl

end TcpImpl
