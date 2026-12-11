import TcpImpl.Compile.Ingress

set_option autoImplicit false

namespace TcpImpl
open Tcp SeqNum

def gStateCanOutput (st : S32) : WC S32 := do
  let a ← gIsState st .Closed; let b ← gIsState st .Listen; let c ← gIsState st .SynSent
  let bad ← gOr3 a b c; gNot bad

theorem sp_stateCanOutput {env o os st rst}
    (hs : Is env os st (encState rst) := by assumption) (hls : os ≤ o := by omega) :
    Sp env o (gStateCanOutput st) (fun r o1 => Is env o1 r (boolBv (stateCanOutput rst))) := by
  unfold gStateCanOutput
  sb (sp_isState .Closed); sb (sp_isState .Listen); sb (sp_isState .SynSent); sb sp_or3; sc sp_not
  cases rst <;> rfl

def gPollDataAmt (ep : SEp) (infl synOff : S32) : WC S32 := do
  let dsent ← gSsub infl synOff
  let unsent ← gSsub ep.sendLen dsent
  let usable ← gSsub ep.sndWnd infl
  let one ← gCnst (encNat 1)
  let mss ← gMax one ep.sndMss
  let canSend ← gMin unsent usable
  let ncr ← gNot ep.closeRequested
  let effN ← gBand ep.nagle ncr
  let z ← gCnst (encNat 0)
  let idle ← gBeq infl z
  let c1 ← gUle mss canSend
  let cuu ← gUle unsent usable
  let neff ← gNot effN
  let nok ← gBor neff idle
  let c2 ← gBand cuu nok
  let cs2 ← gAdd canSend canSend
  let cmax ← gUle ep.sndMaxWnd cs2
  let c3 ← gBand cmax nok
  let or1 ← gBor c1 c2
  let or2 ← gBor or1 c3
  let swsOk ← gBor or2 ep.swsOverride
  let csp ← gUlt z canSend
  let ok ← gBand csp swsOk
  let mcsm ← gMin canSend mss
  let usp ← gUlt z unsent
  let wz ← gBeq ep.sndWnd z
  let p1 ← gBand ep.swsOverride usp
  let p2 ← gBand p1 wz
  let p3 ← gBand p2 idle
  let b3 ← gIte p3 one z
  let b2 ← gIte ok mcsm b3
  let nsa ← gNot ep.synAcked
  gIte nsa z b2

theorem sp_pollDataAmt {env o oe oi oso ep infl synOff rep ni nso}
    (he : IsEp env oe ep rep := by assumption)
    (hi : IsN env oi infl ni := by assumption) (hso : IsN env oso synOff nso := by assumption)
    (hle : oe ≤ o := by omega) (hli : oi ≤ o := by omega) (hlso : oso ≤ o := by omega) :
    Sp env o (gPollDataAmt ep infl synOff) (fun r o1 => IsN env o1 r (pollDataAmt rep ni nso)) := by
  have _ := he.sendLen; have _ := isN_of_u16 he.sndWnd; have _ := isN_of_u16 he.sndMss
  have _ := he.closeRequested; have _ := he.nagle; have _ := isN_of_u16 he.sndMaxWnd
  have _ := he.swsOverride; have _ := he.synAcked
  have _ : rep.sendBuf.length ≤ bufCap := he.sendLen_le
  unfold gPollDataAmt
  sb sp_ssubN; sb sp_ssubN; sb sp_ssubN; sb (sp_cnstN 1); sb sp_maxN; sb sp_minN
  sb sp_not; sb sp_andB; sb (sp_cnstN 0); sb sp_beqN; sb sp_uleN; sb sp_uleN; sb sp_not
  sb sp_orB; sb sp_andB
  sb (sp_addN (hbnd := by unfold bufCap at *; omega))
  sb sp_uleN; sb sp_andB; sb sp_orB; sb sp_orB; sb sp_orB
  sb sp_ultN; sb sp_andB; sb sp_minN
  sb sp_ultN; sb sp_beqN; sb sp_andB; sb sp_andB; sb sp_andB
  sb sp_iteN; sb sp_iteN; sb sp_not
  refine sp_conseq sp_iteN fun _ _ _ hr => ?_
  have hcsm : ∀ x : Nat, x * 2 = x + x := fun x => by omega
  unfold pollDataAmt; dsimp only; rw [hcsm]; exact hr

-- poll as ProcessResult (none -> {ep}, some -> {ep', [seg]}).
def pollRes (ep : Endpoint) : ProcessResult :=
  match pollOutput ep with
  | some (ep', s) => ({ ep := ep', segs := [s] } : ProcessResult)
  | none => { ep }

def gPoll (ep : SEp) : WC SRes := do
  let co ← gStateCanOutput ep.state
  let infl ← gSub ep.sndNxt ep.sndUna
  let so ← gNot ep.synAcked
  let ilt ← gUlt infl so
  let nilt ← gNot ilt
  let go ← gBand co nilt
  let da ← gPollDataAmt ep infl so
  let nfina ← gNot ep.finAcked
  let z ← gCnst 0#32
  let dtz ← gBeq ep.sendLen z
  let sadz ← gBor ep.synAcked dtz
  let ida ← gAdd infl da
  let sdt ← gAdd so ep.sendLen
  let fp1 ← gBand ep.closeRequested nfina
  let fp2 ← gBand fp1 sadz
  let fpeq ← gBeq ida sdt
  let fp ← gBand fp2 fpeq
  let dap ← gUlt z da
  let snd ← gBor dap fp
  let ds ← gSsub infl so
  let dsa ← gAdd ds da
  let psheq ← gBeq dsa ep.sendLen
  let psh ← gBand dap psheq
  let bt ← gCnst (boolBv true)
  -- clamp da for mkSeg to ensure chunk len ≤ bufCap unconditionally and also ≤ 2^31: da from poll is already ≤ bufCap unconditionally due to min with usable/unsent ≤ sendLen ≤ bufCap OR =1 or =0.
  let seg1 ← gMkSeg ep ep.sndNxt bt psh z z fp da z z
  let adv ← gAdd da fp
  let nnx ← gAdd ep.sndNxt adv
  let ep1 : SEp := { ep with sndNxt := nnx, ackNow := z, swsOverride := z }
  let rsnd ← gResSeg ep1 seg1
  let seg2 ← gMkCtrl ep ep.sndNxt true false false false
  let ep2 : SEp := { ep with ackNow := z }
  let rack ← gResSeg ep2 seg2
  let rnone ← gResEp ep
  let ri2 ← gIteRes ep.ackNow rack rnone
  let ri1 ← gIteRes snd rsnd ri2
  gIteRes go ri1 rnone

theorem pollDataAmt_le {ep : Endpoint} {ni nso : Nat} (hle : ep.sendBuf.length ≤ bufCap) :
    pollDataAmt ep ni nso ≤ bufCap := by
  unfold pollDataAmt; dsimp only
  split
  · exact Nat.zero_le _
  · split
    · omega
    · split
      · unfold bufCap; omega
      · exact Nat.zero_le _



theorem pollDataAmt_le_unsent (ep : Endpoint) (ni nso : Nat) :
    pollDataAmt ep ni nso ≤ ep.sendBuf.length - (ni - nso) := by
  unfold pollDataAmt; dsimp only
  split
  · exact Nat.zero_le _
  · split
    · omega
    · split <;> rename_i hc
      · simp [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
      · exact Nat.zero_le _

theorem pollDataAmt_add_lt {ep : Endpoint} {ni nso : Nat}
    (hni : ni < 2 ^ 32) :
    ni + pollDataAmt ep ni nso < 2 ^ 32 := by
  have hwnd : ep.sndWnd.toNat < 65536 := ep.sndWnd.toNat_lt_size
  unfold pollDataAmt; dsimp only
  split
  · omega
  · split <;> rename_i hc
    · simp [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
    · split <;> rename_i hc2
      · simp [Bool.and_eq_true, beq_iff_eq] at hc2; omega
      · omega

theorem sp_poll {env o oe ep rep}
    (he : IsEp env oe ep rep := by assumption) (hle : oe ≤ o := by omega) :
    Sp env o (gPoll ep) (fun r o1 => IsRes env o1 r (pollRes rep)) := by
  have _ := he.state; have _ := he.sndNxt; have _ := he.sndUna; have _ := he.synAcked
  have _ := he.finAcked; have _ := he.sendLen; have _ := he.closeRequested; have _ := he.ackNow
  have hsndle := he.sendLen_le
  unfold gPoll
  sb sp_stateCanOutput
  let ni := (diff rep.sndNxt rep.sndUna).toNat
  let nso := if (!rep.synAcked) = true then 1 else 0
  let nda := pollDataAmt rep ni nso
  let bfp := rep.closeRequested && !rep.finAcked &&
    (rep.synAcked || rep.sendBuf.length == 0) && ni + nda == nso + rep.sendBuf.length
  refine sp_bind sp_seqDiff fun infl odff _ hdf => ?_
  have hinf : IsN env odff infl ni := isN_of_u32 hdf
  refine sp_bind sp_not fun so oso _ hso => ?_
  have hson : IsN env oso so nso := isN_of_bool hso
  have hsole : nso ≤ 1 := by unfold nso; cases rep.synAcked <;> decide
  sb sp_ultN; sb sp_not; sb sp_andB
  refine sp_bind sp_pollDataAmt fun da oda _ hda_ => ?_
  have hda : IsN env oda da nda := hda_; clear hda_
  have hdab : ni + nda < 2 ^ 32 := pollDataAmt_add_lt hinf.2
  have hdale : nda ≤ bufCap := pollDataAmt_le hsndle
  sb sp_not
  refine sp_bind (sp_cnstN 0) fun z ozn _ hzn => ?_
  have hz_b : Is env ozn z (boolBv false) := hzn.1
  have hz_16 : Is env ozn z (encU16 0) := hzn.1
  sb sp_beqN; sb sp_orB
  sb (sp_addN (hbnd := hdab))
  sb (sp_addN (hbnd := by unfold bufCap at hsndle; omega))
  sb sp_andB; sb sp_andB; sb sp_beqN
  refine sp_bind sp_andB fun fp ofp _ hfp_ => ?_
  have hfp : Is env ofp fp (boolBv bfp) := hfp_; clear hfp_
  have hfpn : IsN env ofp fp (if bfp then 1 else 0) := isN_of_bool hfp
  have hfple : (if bfp then 1 else 0) ≤ 1 := by cases bfp <;> decide
  sb sp_ultN; sb sp_orB; sb sp_ssubN
  sb (sp_addN (hbnd := by omega))
  sb sp_beqN; sb sp_andB
  refine sp_bind (sp_cnstB true) fun bt _ _ hbt => ?_
  let chunk := (rep.sendBuf.drop (ni - nso)).take nda
  have hclen : chunk.length = nda := by
    have := pollDataAmt_le_unsent rep ni nso
    simp [chunk, List.length_take, List.length_drop]; omega
  have hdac : IsN env oda da chunk.length := hclen ▸ hda
  have hcle : chunk.length ≤ bufCap := hclen ▸ hdale
  sb (sp_mkSeg chunk none (hdl := hdac) (hms := hz_b) (hmv := hz_16) (hdbnd := hcle))
  refine sp_bind (sp_addN (ha := hda) (hb := hfpn) (hbnd := by unfold bufCap at hdale; omega)) fun adv _ _ hadv => ?_
  refine sp_bind (sp_seqAdd (hb := is_ofNat32 hadv)) fun nnx onx _ hnnx => ?_
  have hep1 : IsEp env onx { ep with sndNxt := nnx, ackNow := z, swsOverride := z }
      { rep with sndNxt := rep.sndNxt.addNat (nda + if bfp then 1 else 0), ackNow := false, swsOverride := false } :=
    { (he.mono : IsEp env onx ep rep) with sndNxt := hnnx, ackNow := is_mono hz_b, swsOverride := is_mono hz_b }
  sb (sp_resSeg (he := hep1))
  refine sp_bind (sp_mkCtrl true false false false (hep := he)) fun seg2 o2 _ hsg2 => ?_
  have hep2 : IsEp env o2 { ep with ackNow := z } { rep with ackNow := false } :=
    { (he.mono : IsEp env o2 ep rep) with ackNow := is_mono hz_b }
  sb (sp_resSeg (he := hep2))
  sb (sp_resEp (he := he)); sb sp_iteRes; sb sp_iteRes
  refine sp_conseq_res sp_iteRes ?_
  have hso_eq : (if rep.synAcked = true then 0 else 1) = nso := by unfold nso; cases rep.synAcked <;> rfl
  unfold pollRes pollOutput; dsimp only
  rw [hso_eq]
  change _ = match (if (!stateCanOutput rep.state) = true then none
    else if ni < nso then none
    else if (decide (nda > 0) || bfp) = true then
      some ({ rep with sndNxt := rep.sndNxt.addNat (nda + if bfp = true then 1 else 0),
                       ackNow := false, swsOverride := false },
            mkSeg rep rep.sndNxt { ack := true, psh := decide (nda > 0) && ni - nso + nda == rep.sendBuf.length, fin := bfp } chunk)
    else if rep.ackNow = true then
      some ({ rep with ackNow := false }, mkSeg rep rep.sndNxt { ack := true })
    else none) with | some (ep', s) => ({ ep := ep', segs := [s] } : ProcessResult) | none => { ep := rep }
  have hgt : ∀ x : Nat, decide (x > 0) = decide (0 < x) := fun _ => rfl
  simp only [hgt]
  cases stateCanOutput rep.state <;> cases hd1 : decide (ni < nso) <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at hd1 ⊢ <;>
    simp only [hd1, ↓reduceIte]
  cases decide (0 < nda) <;> cases bfp <;> cases rep.ackNow <;> rfl


-- mkRetransmit compiled as SSegs:
def retxSegs (ep : Endpoint) : List Segment :=
  match mkRetransmit ep with | some s => [s] | none => []

def gRetransmit (ep : SEp) : WC SSegs := do
  let iss ← gIsState ep.state .SynSent
  let s1 ← gMkCtrl ep ep.iss false false true true
  let os1 ← gOneSeg s1
  let co ← gStateCanOutput ep.state
  let nco ← gNot co
  let none_ ← gNoSegs
  let nsa ← gNot ep.synAcked
  let s2 ← gMkCtrl ep ep.iss true false true true
  let os2 ← gOneSeg s2
  let infl ← gSub ep.sndNxt ep.sndUna
  let z ← gCnst (encNat 0)
  let iz ← gBeq infl z
  let one ← gCnst (encNat 1)
  let mss ← gMax one ep.sndMss
  let mid ← gMin infl ep.sendLen
  let da ← gMin mid mss
  let nfa ← gNot ep.finAcked
  let dadt ← gBeq da ep.sendLen
  let dt1 ← gAdd ep.sendLen one
  let idt1 ← gBeq infl dt1
  let fb1 ← gBand ep.closeRequested nfa
  let fb2 ← gBand fb1 dadt
  let fb ← gBand fb2 idt1
  let dap ← gUlt z da
  let psh ← gBand dap dadt
  let bt ← gCnst (boolBv true)
  let s3 ← gMkSeg ep ep.sndUna bt psh z z fb da z z
  let os3 ← gOneSeg s3
  let r3 ← gIteSegs iz none_ os3
  let r2 ← gIteSegs nsa os2 r3
  let r1 ← gIteSegs nco none_ r2
  gIteSegs iss os1 r1

theorem sp_retransmit {env o oe ep rep}
    (he : IsEp env oe ep rep := by assumption) (hle : oe ≤ o := by omega) :
    Sp env o (gRetransmit ep) (fun r o1 => IsSegs env o1 r (retxSegs rep)) := by
  have _ := he.state; have _ := he.iss; have _ := he.synAcked; have _ := he.sndNxt; have _ := he.sndUna
  have _ := isN_of_u16 he.sndMss; have _ := he.sendLen; have _ := he.finAcked; have _ := he.closeRequested
  have hsndle := he.sendLen_le
  unfold gRetransmit
  sb (sp_isState .SynSent); sb (sp_mkCtrl false false true true); sb sp_oneSeg
  sb sp_stateCanOutput; sb sp_not; sb sp_noSegs; sb sp_not
  sb (sp_mkCtrl true false true true); sb sp_oneSeg
  refine sp_bind sp_seqDiff fun _ _ _ hdf => ?_
  have _ := isN_of_u32 hdf
  refine sp_bind (sp_cnstN 0) fun z ozn _ hzn => ?_
  have hz_b : Is env ozn z (boolBv false) := hzn.1
  have hz_16 : Is env ozn z (encU16 0) := hzn.1
  sb sp_beqN; sb (sp_cnstN 1); sb sp_maxN; sb sp_minN
  refine sp_bind sp_minN fun da oda _ hda => ?_
  sb sp_not; sb sp_beqN
  sb (sp_addN (hbnd := by unfold bufCap at hsndle; omega))
  sb sp_beqN; sb sp_andB; sb sp_andB; sb sp_andB; sb sp_ultN; sb sp_andB; sb (sp_cnstB true)
  let nda := min (min (diff rep.sndNxt rep.sndUna).toNat rep.sendBuf.length) (max 1 rep.sndMss.toNat)
  let chunk := rep.sendBuf.take nda
  have hclen : chunk.length = nda := by simp [chunk, nda]
  have hdac : IsN env oda da chunk.length := hclen ▸ hda
  have hcle : chunk.length ≤ bufCap := by rw [hclen]; unfold nda; omega
  sb (sp_mkSeg chunk none (hdl := hdac) (hms := hz_b) (hmv := hz_16) (hdbnd := hcle))
  sb sp_oneSeg; sb sp_iteSegs; sb sp_iteSegs; sb sp_iteSegs
  refine sp_conseq sp_iteSegs fun _ _ _ hr => ?_
  refine (?_ : _ = retxSegs rep) ▸ hr
  unfold retxSegs mkRetransmit; dsimp only
  cases rep.state == .SynSent <;> simp only [Bool.false_eq_true, ↓reduceIte]
  cases stateCanOutput rep.state <;> cases rep.synAcked <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  cases (diff rep.sndNxt rep.sndUna).toNat == 0 <;> rfl

-- gDoRetx: match mkRetransmit.
def doRetx (ep : Endpoint) : ProcessResult :=
  match mkRetransmit ep with
  | some s => { ep := { ep with ackNow := false }, segs := [s] }
  | none => { ep }

def gDoRetx (ep : SEp) : WC SRes := do
  let ss ← gRetransmit ep
  let np ← gNot ss.present
  let nak ← gBand ep.ackNow np
  let si ← gNoSigs
  pure ⟨{ ep with ackNow := nak }, ss, si⟩

theorem sp_doRetx {env o oe ep rep}
    (he : IsEp env oe ep rep := by assumption) (hle : oe ≤ o := by omega) :
    Sp env o (gDoRetx ep) (fun r o1 => IsRes env o1 r (doRetx rep)) := by
  have _ := he.ackNow
  unfold gDoRetx
  refine sp_bind sp_retransmit fun ss oss _ hss => ?_
  rcases hss with ⟨bp, sg, hbp, hsg, heq⟩
  sb sp_not
  refine sp_bind sp_andB fun _ _ _ hnak => ?_
  refine sp_bind sp_noSigs fun _ _ _ hsi => ?_
  have hr := heq
  unfold doRetx; unfold retxSegs at hr
  cases hmr : mkRetransmit rep <;> rw [hmr] at hr <;> cases bp <;>
    simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hr ⊢
  · simp only [Bool.not_false, Bool.and_true] at hnak
    exact sp_pure ⟨{ he.mono with ackNow := is_mono hnak }, ⟨false, sg, is_mono hbp, hsg.mono, rfl⟩, hsi⟩
  · simp only [Bool.not_true, Bool.and_false] at hnak
    exact sp_pure ⟨{ he.mono with ackNow := is_mono hnak }, ⟨true, sg, is_mono hbp, hsg.mono, hr⟩, hsi⟩

def encTk : TimeoutKind → BV
  | .UserTimeout => 0#32 | .Retransmission => 1#32 | .Persist => 2#32 | .TimeWait => 3#32

theorem encTk_beq (a b : TimeoutKind) : (encTk a == encTk b) = (a == b) := by
  cases a <;> cases b <;> decide

def gIsTk (k : S32) (tk : TimeoutKind) : WC S32 := do let c ← gCnst (encTk tk); gBeq k c
theorem sp_isTk {env o ok k rtk} (tk : TimeoutKind)
    (hk : Is env ok k (encTk rtk) := by assumption) (hlk : ok ≤ o := by omega) :
    Sp env o (gIsTk k tk) (fun r o1 => Is env o1 r (boolBv (rtk == tk))) := by
  unfold gIsTk; sb sp_cnst; sc sp_beq; rw [encTk_beq]

def gHandleTimeout (ep : SEp) (k : S32) : WC SRes := do
  let rnone ← gResEp ep
  let ce ← gClosedEp
  let nsg ← gNoSegs
  let z ← gCnst (boolBv false)
  let bt ← gCnst (boolBv true)
  let rto : SRes := ⟨ce, nsg, ⟨z, z, z, bt, z, z⟩⟩
  let icl ← gIsState ep.state .Closed
  let rut ← gIteRes icl rnone rto
  let rretx ← gDoRetx ep
  -- persist:
  let co ← gStateCanOutput ep.state
  let nco ← gNot co
  let nsa ← gNot ep.synAcked
  let pbad ← gBor nco nsa
  let infl ← gSub ep.sndNxt ep.sndUna
  let ip ← gUlt z infl
  let wz ← gBeq ep.sndWnd z
  let pr1 ← gBand ip wz
  let ilt ← gUlt infl ep.sendLen
  let rsws ← gResEp { ep with swsOverride := bt }
  let rpi2 ← gIteRes ilt rsws rnone
  let rpi1 ← gIteRes pr1 rretx rpi2
  let rper ← gIteRes pbad rnone rpi1
  -- timewait:
  let rcl ← gResEp ce
  let itw ← gIsState ep.state .TimeWait
  let rtw ← gIteRes itw rcl rnone
  -- dispatch:
  let k0 ← gIsTk k .UserTimeout
  let k1 ← gIsTk k .Retransmission
  let k2 ← gIsTk k .Persist
  let d2 ← gIteRes k2 rper rtw
  let d1 ← gIteRes k1 rretx d2
  gIteRes k0 rut d1

theorem sp_handleTimeout {env o oe ok ep k rep rtk}
    (he : IsEp env oe ep rep := by assumption) (hk : Is env ok k (encTk rtk) := by assumption)
    (hle : oe ≤ o := by omega) (hlk : ok ≤ o := by omega) :
    Sp env o (gHandleTimeout ep k) (fun r o1 => IsRes env o1 r (handleTimeout rep rtk)) := by
  have _ := he.state; have _ := he.synAcked; have _ := he.sndNxt; have _ := he.sndUna
  have _ := he.sendLen; have _ := he.sndWnd
  unfold gHandleTimeout
  sb (sp_resEp (he := he))
  refine sp_bind sp_closedEp fun ce oce _ hce => ?_
  refine sp_bind sp_noSegs fun nsg _ _ hnsg => ?_
  refine sp_bind (sp_cnstB false) fun z oz _ hz => ?_
  refine sp_bind (sp_cnstB true) fun bt obt _ hbt => ?_
  have hrto : IsRes env obt ⟨ce, nsg, ⟨z, z, z, bt, z, z⟩⟩
      { ep := closedEndpoint, signals := [.timedOut] } :=
    ⟨hce.mono, hnsg.mono, false, false, false, true, false, false,
      is_mono hz, is_mono hz, is_mono hz, hbt, is_mono hz, is_mono hz, rfl⟩
  sb (sp_isState .Closed); sb sp_iteRes; sb (sp_doRetx (he := he))
  sb sp_stateCanOutput; sb sp_not; sb sp_not; sb sp_orB
  refine sp_bind sp_seqDiff fun _ _ _ hdf => ?_
  have _ := isN_of_u32 hdf
  have _ : IsN env oz z 0 := ⟨hz, by decide⟩
  have _ : Is env oz z (encU16 0) := hz
  sb sp_ultN; sb sp_beq16; sb sp_andB; sb sp_ultN
  have hesws : IsEp env obt { ep with swsOverride := bt } { rep with swsOverride := true } :=
    { (he.mono : IsEp env obt ep rep) with swsOverride := hbt }
  sb (sp_resEp (he := hesws)); sb sp_iteRes; sb sp_iteRes; sb sp_iteRes
  sb (sp_resEp (he := hce)); sb (sp_isState .TimeWait); sb sp_iteRes
  sb (sp_isTk .UserTimeout); sb (sp_isTk .Retransmission); sb (sp_isTk .Persist)
  sb sp_iteRes; sb sp_iteRes
  refine sp_conseq_res sp_iteRes ?_
  cases rtk <;> (try rfl)
  simp only [decide_eq_true_eq]; rfl

end TcpImpl
