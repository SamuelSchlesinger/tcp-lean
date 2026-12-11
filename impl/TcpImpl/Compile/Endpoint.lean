import TcpImpl.Compile.Basic

set_option autoImplicit false

namespace TcpImpl
open Tcp SeqNum

def bufCap : Nat := 2048

theorem isN_mono {env o o' x n} (h : IsN env o x n) (hle : o ≤ o' := by omega) : IsN env o' x n :=
  ⟨is_mono h.1 hle, h.2⟩

structure SEp where
  state : S32
  localAddr : S32
  localPort : S32
  remoteAddr : S32
  remotePort : S32
  remoteSpecified : S32
  remoteWasSpecified : S32
  passive : S32
  iss : S32
  sndUna : S32
  sndNxt : S32
  sndWnd : S32
  sndWl1 : S32
  sndWl2 : S32
  sndMaxWnd : S32
  sndUrg : S32
  sndUp : S32
  irs : S32
  rcvNxt : S32
  rcvWnd : S32
  rcvUrg : S32
  rcvUp : S32
  rcvMss : S32
  sndMss : S32
  nagle : S32
  sndBufCap : S32
  rcvBufCap : S32
  sendLen : S32
  recvLen : S32
  synAcked : S32
  closeRequested : S32
  finAcked : S32
  ackNow : S32
  swsOverride : S32

structure IsEp (env : Nat → BV) (o : Nat) (sep : SEp) (ep : Endpoint) : Prop where
  state : Is env o sep.state (encState ep.state)
  localAddr : Is env o sep.localAddr (encU32 ep.localAddr)
  localPort : Is env o sep.localPort (encU16 ep.localPort)
  remoteAddr : Is env o sep.remoteAddr (encU32 ep.remoteAddr)
  remotePort : Is env o sep.remotePort (encU16 ep.remotePort)
  remoteSpecified : Is env o sep.remoteSpecified (boolBv ep.remoteSpecified)
  remoteWasSpecified : Is env o sep.remoteWasSpecified (boolBv ep.remoteWasSpecified)
  passive : Is env o sep.passive (boolBv ep.passive)
  iss : Is env o sep.iss (encSeq ep.iss)
  sndUna : Is env o sep.sndUna (encSeq ep.sndUna)
  sndNxt : Is env o sep.sndNxt (encSeq ep.sndNxt)
  sndWnd : Is env o sep.sndWnd (encU16 ep.sndWnd)
  sndWl1 : Is env o sep.sndWl1 (encSeq ep.sndWl1)
  sndWl2 : Is env o sep.sndWl2 (encSeq ep.sndWl2)
  sndMaxWnd : Is env o sep.sndMaxWnd (encU16 ep.sndMaxWnd)
  sndUrg : Is env o sep.sndUrg (boolBv ep.sndUrg)
  sndUp : Is env o sep.sndUp (encSeq ep.sndUp)
  irs : Is env o sep.irs (encSeq ep.irs)
  rcvNxt : Is env o sep.rcvNxt (encSeq ep.rcvNxt)
  rcvWnd : Is env o sep.rcvWnd (encU16 ep.rcvWnd)
  rcvUrg : Is env o sep.rcvUrg (boolBv ep.rcvUrg)
  rcvUp : Is env o sep.rcvUp (encSeq ep.rcvUp)
  rcvMss : Is env o sep.rcvMss (encU16 ep.rcvMss)
  sndMss : Is env o sep.sndMss (encU16 ep.sndMss)
  nagle : Is env o sep.nagle (boolBv ep.nagle)
  sndBufCap : IsN env o sep.sndBufCap ep.sndBufCap
  sndBufCap_le : ep.sndBufCap ≤ bufCap
  rcvBufCap : Is env o sep.rcvBufCap (encU16 ep.rcvBufCap)
  rcvBufCap_le : (ep.rcvBufCap).toNat ≤ bufCap
  sendLen : IsN env o sep.sendLen ep.sendBuf.length
  sendLen_le : ep.sendBuf.length ≤ bufCap
  recvLen : IsN env o sep.recvLen ep.recvBuf.length
  recvLen_le : ep.recvBuf.length ≤ bufCap
  synAcked : Is env o sep.synAcked (boolBv ep.synAcked)
  closeRequested : Is env o sep.closeRequested (boolBv ep.closeRequested)
  finAcked : Is env o sep.finAcked (boolBv ep.finAcked)
  ackNow : Is env o sep.ackNow (boolBv ep.ackNow)
  swsOverride : Is env o sep.swsOverride (boolBv ep.swsOverride)

theorem IsEp.mono {env o o' sep ep} (h : IsEp env o sep ep) (hle : o ≤ o' := by omega) : IsEp env o' sep ep where
  state := is_mono h.state hle
  localAddr := is_mono h.localAddr hle
  localPort := is_mono h.localPort hle
  remoteAddr := is_mono h.remoteAddr hle
  remotePort := is_mono h.remotePort hle
  remoteSpecified := is_mono h.remoteSpecified hle
  remoteWasSpecified := is_mono h.remoteWasSpecified hle
  passive := is_mono h.passive hle
  iss := is_mono h.iss hle
  sndUna := is_mono h.sndUna hle
  sndNxt := is_mono h.sndNxt hle
  sndWnd := is_mono h.sndWnd hle
  sndWl1 := is_mono h.sndWl1 hle
  sndWl2 := is_mono h.sndWl2 hle
  sndMaxWnd := is_mono h.sndMaxWnd hle
  sndUrg := is_mono h.sndUrg hle
  sndUp := is_mono h.sndUp hle
  irs := is_mono h.irs hle
  rcvNxt := is_mono h.rcvNxt hle
  rcvWnd := is_mono h.rcvWnd hle
  rcvUrg := is_mono h.rcvUrg hle
  rcvUp := is_mono h.rcvUp hle
  rcvMss := is_mono h.rcvMss hle
  sndMss := is_mono h.sndMss hle
  nagle := is_mono h.nagle hle
  sndBufCap := isN_mono h.sndBufCap hle
  sndBufCap_le := h.sndBufCap_le
  rcvBufCap := is_mono h.rcvBufCap hle
  rcvBufCap_le := h.rcvBufCap_le
  sendLen := isN_mono h.sendLen hle
  sendLen_le := h.sendLen_le
  recvLen := isN_mono h.recvLen hle
  recvLen_le := h.recvLen_le
  synAcked := is_mono h.synAcked hle
  closeRequested := is_mono h.closeRequested hle
  finAcked := is_mono h.finAcked hle
  ackNow := is_mono h.ackNow hle
  swsOverride := is_mono h.swsOverride hle

def gIteEp (c : S32) (t f : SEp) : WC SEp := do
  let v_state ← gIte c t.state f.state
  let v_localAddr ← gIte c t.localAddr f.localAddr
  let v_localPort ← gIte c t.localPort f.localPort
  let v_remoteAddr ← gIte c t.remoteAddr f.remoteAddr
  let v_remotePort ← gIte c t.remotePort f.remotePort
  let v_remoteSpecified ← gIte c t.remoteSpecified f.remoteSpecified
  let v_remoteWasSpecified ← gIte c t.remoteWasSpecified f.remoteWasSpecified
  let v_passive ← gIte c t.passive f.passive
  let v_iss ← gIte c t.iss f.iss
  let v_sndUna ← gIte c t.sndUna f.sndUna
  let v_sndNxt ← gIte c t.sndNxt f.sndNxt
  let v_sndWnd ← gIte c t.sndWnd f.sndWnd
  let v_sndWl1 ← gIte c t.sndWl1 f.sndWl1
  let v_sndWl2 ← gIte c t.sndWl2 f.sndWl2
  let v_sndMaxWnd ← gIte c t.sndMaxWnd f.sndMaxWnd
  let v_sndUrg ← gIte c t.sndUrg f.sndUrg
  let v_sndUp ← gIte c t.sndUp f.sndUp
  let v_irs ← gIte c t.irs f.irs
  let v_rcvNxt ← gIte c t.rcvNxt f.rcvNxt
  let v_rcvWnd ← gIte c t.rcvWnd f.rcvWnd
  let v_rcvUrg ← gIte c t.rcvUrg f.rcvUrg
  let v_rcvUp ← gIte c t.rcvUp f.rcvUp
  let v_rcvMss ← gIte c t.rcvMss f.rcvMss
  let v_sndMss ← gIte c t.sndMss f.sndMss
  let v_nagle ← gIte c t.nagle f.nagle
  let v_sndBufCap ← gIte c t.sndBufCap f.sndBufCap
  let v_rcvBufCap ← gIte c t.rcvBufCap f.rcvBufCap
  let v_sendLen ← gIte c t.sendLen f.sendLen
  let v_recvLen ← gIte c t.recvLen f.recvLen
  let v_synAcked ← gIte c t.synAcked f.synAcked
  let v_closeRequested ← gIte c t.closeRequested f.closeRequested
  let v_finAcked ← gIte c t.finAcked f.finAcked
  let v_ackNow ← gIte c t.ackNow f.ackNow
  let v_swsOverride ← gIte c t.swsOverride f.swsOverride
  pure {
    state := v_state,
    localAddr := v_localAddr,
    localPort := v_localPort,
    remoteAddr := v_remoteAddr,
    remotePort := v_remotePort,
    remoteSpecified := v_remoteSpecified,
    remoteWasSpecified := v_remoteWasSpecified,
    passive := v_passive,
    iss := v_iss,
    sndUna := v_sndUna,
    sndNxt := v_sndNxt,
    sndWnd := v_sndWnd,
    sndWl1 := v_sndWl1,
    sndWl2 := v_sndWl2,
    sndMaxWnd := v_sndMaxWnd,
    sndUrg := v_sndUrg,
    sndUp := v_sndUp,
    irs := v_irs,
    rcvNxt := v_rcvNxt,
    rcvWnd := v_rcvWnd,
    rcvUrg := v_rcvUrg,
    rcvUp := v_rcvUp,
    rcvMss := v_rcvMss,
    sndMss := v_sndMss,
    nagle := v_nagle,
    sndBufCap := v_sndBufCap,
    rcvBufCap := v_rcvBufCap,
    sendLen := v_sendLen,
    recvLen := v_recvLen,
    synAcked := v_synAcked,
    closeRequested := v_closeRequested,
    finAcked := v_finAcked,
    ackNow := v_ackNow,
    swsOverride := v_swsOverride }

theorem sp_ite_true {env o oc ot of_ c t f vt vf}
    (hc : Is env oc c (boolBv true)) (ht : Is env ot t vt) (hf : Is env of_ f vf)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIte c t f) (fun r o1 => Is env o1 r vt) := sp_ite hc ht hf

theorem sp_ite_false {env o oc ot of_ c t f vt vf}
    (hc : Is env oc c (boolBv false)) (ht : Is env ot t vt) (hf : Is env of_ f vf)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIte c t f) (fun r o1 => Is env o1 r vf) := sp_ite hc ht hf

theorem sp_iteN_true {env o oc ot of_ c t f nt nf}
    (hc : Is env oc c (boolBv true)) (ht : IsN env ot t nt) (hf : IsN env of_ f nf)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIte c t f) (fun r o1 => IsN env o1 r nt) := sp_iteN hc ht hf

theorem sp_iteN_false {env o oc ot of_ c t f nt nf}
    (hc : Is env oc c (boolBv false)) (ht : IsN env ot t nt) (hf : IsN env of_ f nf)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIte c t f) (fun r o1 => IsN env o1 r nf) := sp_iteN hc ht hf


theorem IsEp.set_state {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encState ep.state)) : IsEp env o { sep with state := v } ep := { h with state := hv }
theorem IsEp.set_localAddr {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encU32 ep.localAddr)) : IsEp env o { sep with localAddr := v } ep := { h with localAddr := hv }
theorem IsEp.set_localPort {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encU16 ep.localPort)) : IsEp env o { sep with localPort := v } ep := { h with localPort := hv }
theorem IsEp.set_remoteAddr {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encU32 ep.remoteAddr)) : IsEp env o { sep with remoteAddr := v } ep := { h with remoteAddr := hv }
theorem IsEp.set_remotePort {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encU16 ep.remotePort)) : IsEp env o { sep with remotePort := v } ep := { h with remotePort := hv }
theorem IsEp.set_remoteSpecified {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (boolBv ep.remoteSpecified)) : IsEp env o { sep with remoteSpecified := v } ep := { h with remoteSpecified := hv }
theorem IsEp.set_remoteWasSpecified {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (boolBv ep.remoteWasSpecified)) : IsEp env o { sep with remoteWasSpecified := v } ep := { h with remoteWasSpecified := hv }
theorem IsEp.set_passive {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (boolBv ep.passive)) : IsEp env o { sep with passive := v } ep := { h with passive := hv }
theorem IsEp.set_iss {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encSeq ep.iss)) : IsEp env o { sep with iss := v } ep := { h with iss := hv }
theorem IsEp.set_sndUna {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encSeq ep.sndUna)) : IsEp env o { sep with sndUna := v } ep := { h with sndUna := hv }
theorem IsEp.set_sndNxt {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encSeq ep.sndNxt)) : IsEp env o { sep with sndNxt := v } ep := { h with sndNxt := hv }
theorem IsEp.set_sndWnd {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encU16 ep.sndWnd)) : IsEp env o { sep with sndWnd := v } ep := { h with sndWnd := hv }
theorem IsEp.set_sndWl1 {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encSeq ep.sndWl1)) : IsEp env o { sep with sndWl1 := v } ep := { h with sndWl1 := hv }
theorem IsEp.set_sndWl2 {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encSeq ep.sndWl2)) : IsEp env o { sep with sndWl2 := v } ep := { h with sndWl2 := hv }
theorem IsEp.set_sndMaxWnd {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encU16 ep.sndMaxWnd)) : IsEp env o { sep with sndMaxWnd := v } ep := { h with sndMaxWnd := hv }
theorem IsEp.set_sndUrg {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (boolBv ep.sndUrg)) : IsEp env o { sep with sndUrg := v } ep := { h with sndUrg := hv }
theorem IsEp.set_sndUp {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encSeq ep.sndUp)) : IsEp env o { sep with sndUp := v } ep := { h with sndUp := hv }
theorem IsEp.set_irs {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encSeq ep.irs)) : IsEp env o { sep with irs := v } ep := { h with irs := hv }
theorem IsEp.set_rcvNxt {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encSeq ep.rcvNxt)) : IsEp env o { sep with rcvNxt := v } ep := { h with rcvNxt := hv }
theorem IsEp.set_rcvWnd {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encU16 ep.rcvWnd)) : IsEp env o { sep with rcvWnd := v } ep := { h with rcvWnd := hv }
theorem IsEp.set_rcvUrg {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (boolBv ep.rcvUrg)) : IsEp env o { sep with rcvUrg := v } ep := { h with rcvUrg := hv }
theorem IsEp.set_rcvUp {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encSeq ep.rcvUp)) : IsEp env o { sep with rcvUp := v } ep := { h with rcvUp := hv }
theorem IsEp.set_rcvMss {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encU16 ep.rcvMss)) : IsEp env o { sep with rcvMss := v } ep := { h with rcvMss := hv }
theorem IsEp.set_sndMss {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encU16 ep.sndMss)) : IsEp env o { sep with sndMss := v } ep := { h with sndMss := hv }
theorem IsEp.set_nagle {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (boolBv ep.nagle)) : IsEp env o { sep with nagle := v } ep := { h with nagle := hv }
theorem IsEp.set_sndBufCap {env o sep ep v} (h : IsEp env o sep ep) (hv : IsN env o v ep.sndBufCap) : IsEp env o { sep with sndBufCap := v } ep := { h with sndBufCap := hv }
theorem IsEp.set_rcvBufCap {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (encU16 ep.rcvBufCap)) : IsEp env o { sep with rcvBufCap := v } ep := { h with rcvBufCap := hv }
theorem IsEp.set_sendLen {env o sep ep v} (h : IsEp env o sep ep) (hv : IsN env o v ep.sendBuf.length) : IsEp env o { sep with sendLen := v } ep := { h with sendLen := hv }
theorem IsEp.set_recvLen {env o sep ep v} (h : IsEp env o sep ep) (hv : IsN env o v ep.recvBuf.length) : IsEp env o { sep with recvLen := v } ep := { h with recvLen := hv }
theorem IsEp.set_synAcked {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (boolBv ep.synAcked)) : IsEp env o { sep with synAcked := v } ep := { h with synAcked := hv }
theorem IsEp.set_closeRequested {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (boolBv ep.closeRequested)) : IsEp env o { sep with closeRequested := v } ep := { h with closeRequested := hv }
theorem IsEp.set_finAcked {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (boolBv ep.finAcked)) : IsEp env o { sep with finAcked := v } ep := { h with finAcked := hv }
theorem IsEp.set_ackNow {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (boolBv ep.ackNow)) : IsEp env o { sep with ackNow := v } ep := { h with ackNow := hv }
theorem IsEp.set_swsOverride {env o sep ep v} (h : IsEp env o sep ep) (hv : Is env o v (boolBv ep.swsOverride)) : IsEp env o { sep with swsOverride := v } ep := { h with swsOverride := hv }

theorem sp_iteEp {env o oc ot of_ c t f bc et ef}
    (hc : Is env oc c (boolBv bc) := by assumption)
    (ht : IsEp env ot t et := by assumption) (hf : IsEp env of_ f ef := by assumption)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIteEp c t f) (fun r o1 => IsEp env o1 r (if bc then et else ef)) := by
  have hc := is_mono hc hlc; have ht := ht.mono hlt; have hf := hf.mono hlf
  clear hlc hlt hlf
  unfold gIteEp
  cases bc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hacc := hf
    refine sp_bind (sp_ite_false hc ht.state hf.state (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_state hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.localAddr hf.localAddr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_localAddr hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.localPort hf.localPort (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_localPort hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.remoteAddr hf.remoteAddr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_remoteAddr hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.remotePort hf.remotePort (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_remotePort hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.remoteSpecified hf.remoteSpecified (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_remoteSpecified hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.remoteWasSpecified hf.remoteWasSpecified (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_remoteWasSpecified hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.passive hf.passive (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_passive hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.iss hf.iss (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_iss hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.sndUna hf.sndUna (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndUna hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.sndNxt hf.sndNxt (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndNxt hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.sndWnd hf.sndWnd (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndWnd hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.sndWl1 hf.sndWl1 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndWl1 hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.sndWl2 hf.sndWl2 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndWl2 hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.sndMaxWnd hf.sndMaxWnd (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndMaxWnd hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.sndUrg hf.sndUrg (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndUrg hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.sndUp hf.sndUp (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndUp hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.irs hf.irs (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_irs hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.rcvNxt hf.rcvNxt (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_rcvNxt hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.rcvWnd hf.rcvWnd (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_rcvWnd hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.rcvUrg hf.rcvUrg (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_rcvUrg hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.rcvUp hf.rcvUp (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_rcvUp hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.rcvMss hf.rcvMss (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_rcvMss hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.sndMss hf.sndMss (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndMss hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.nagle hf.nagle (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_nagle hv; clear hv ho
    refine sp_bind (sp_iteN_false hc ht.sndBufCap hf.sndBufCap (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndBufCap hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.rcvBufCap hf.rcvBufCap (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_rcvBufCap hv; clear hv ho
    refine sp_bind (sp_iteN_false hc ht.sendLen hf.sendLen (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sendLen hv; clear hv ho
    refine sp_bind (sp_iteN_false hc ht.recvLen hf.recvLen (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_recvLen hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.synAcked hf.synAcked (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_synAcked hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.closeRequested hf.closeRequested (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_closeRequested hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.finAcked hf.finAcked (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_finAcked hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.ackNow hf.ackNow (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_ackNow hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.swsOverride hf.swsOverride (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_swsOverride hv; clear hv ho
    exact sp_pure hacc
  · simp only [↓reduceIte]
    have hacc := ht
    refine sp_bind (sp_ite_true hc ht.state hf.state (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_state hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.localAddr hf.localAddr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_localAddr hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.localPort hf.localPort (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_localPort hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.remoteAddr hf.remoteAddr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_remoteAddr hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.remotePort hf.remotePort (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_remotePort hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.remoteSpecified hf.remoteSpecified (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_remoteSpecified hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.remoteWasSpecified hf.remoteWasSpecified (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_remoteWasSpecified hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.passive hf.passive (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_passive hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.iss hf.iss (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_iss hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.sndUna hf.sndUna (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndUna hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.sndNxt hf.sndNxt (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndNxt hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.sndWnd hf.sndWnd (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndWnd hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.sndWl1 hf.sndWl1 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndWl1 hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.sndWl2 hf.sndWl2 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndWl2 hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.sndMaxWnd hf.sndMaxWnd (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndMaxWnd hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.sndUrg hf.sndUrg (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndUrg hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.sndUp hf.sndUp (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndUp hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.irs hf.irs (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_irs hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.rcvNxt hf.rcvNxt (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_rcvNxt hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.rcvWnd hf.rcvWnd (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_rcvWnd hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.rcvUrg hf.rcvUrg (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_rcvUrg hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.rcvUp hf.rcvUp (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_rcvUp hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.rcvMss hf.rcvMss (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_rcvMss hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.sndMss hf.sndMss (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndMss hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.nagle hf.nagle (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_nagle hv; clear hv ho
    refine sp_bind (sp_iteN_true hc ht.sndBufCap hf.sndBufCap (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sndBufCap hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.rcvBufCap hf.rcvBufCap (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_rcvBufCap hv; clear hv ho
    refine sp_bind (sp_iteN_true hc ht.sendLen hf.sendLen (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_sendLen hv; clear hv ho
    refine sp_bind (sp_iteN_true hc ht.recvLen hf.recvLen (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_recvLen hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.synAcked hf.synAcked (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_synAcked hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.closeRequested hf.closeRequested (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_closeRequested hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.finAcked hf.finAcked (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_finAcked hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.ackNow hf.ackNow (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_ackNow hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.swsOverride hf.swsOverride (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_swsOverride hv; clear hv ho
    exact sp_pure hacc

def gClosedEp : WC SEp := do
  let z ← gCnst 0#32
  let rm ← gCnst (encU16 1460)
  let sm ← gCnst (encU16 defaultMss)
  let tr ← gCnst (boolBv true)
  pure {
    state := z, localAddr := z, localPort := z, remoteAddr := z, remotePort := z,
    remoteSpecified := z, remoteWasSpecified := z, passive := z,
    iss := z, sndUna := z, sndNxt := z, sndWnd := z, sndWl1 := z, sndWl2 := z,
    sndMaxWnd := z, sndUrg := z, sndUp := z, irs := z, rcvNxt := z, rcvWnd := z,
    rcvUrg := z, rcvUp := z, rcvMss := rm, sndMss := sm, nagle := tr,
    sndBufCap := z, rcvBufCap := z, sendLen := z, recvLen := z,
    synAcked := z, closeRequested := z, finAcked := z, ackNow := z, swsOverride := z }

theorem sp_closedEp {env o} :
    Sp env o gClosedEp (fun r o1 => IsEp env o1 r closedEndpoint) := by
  unfold gClosedEp
  refine sp_bind sp_cnst fun z _ ho1 hz => ?_
  refine sp_bind sp_cnst fun rm _ ho2 hrm => ?_
  refine sp_bind sp_cnst fun sm _ ho3 hsm => ?_
  refine sp_bind sp_cnst fun tr of4 ho4 htr => ?_
  have hz' : Is env of4 z 0#32 := is_mono hz
  have hzn : IsN env _ z 0 := ⟨hz', by decide⟩
  refine sp_pure ?_
  refine {
    state := hz', localAddr := hz', localPort := hz', remoteAddr := hz', remotePort := hz',
    remoteSpecified := hz', remoteWasSpecified := hz', passive := hz',
    iss := hz', sndUna := hz', sndNxt := hz', sndWnd := hz', sndWl1 := hz', sndWl2 := hz',
    sndMaxWnd := hz', sndUrg := hz', sndUp := hz', irs := hz', rcvNxt := hz', rcvWnd := hz',
    rcvUrg := hz', rcvUp := hz', rcvMss := is_mono hrm, sndMss := is_mono hsm, nagle := htr,
    sndBufCap := hzn, sndBufCap_le := Nat.zero_le _,
    rcvBufCap := hz', rcvBufCap_le := Nat.zero_le _,
    sendLen := hzn, sendLen_le := Nat.zero_le _,
    recvLen := hzn, recvLen_le := Nat.zero_le _,
    synAcked := hz', closeRequested := hz', finAcked := hz', ackNow := hz', swsOverride := hz' }

structure SSeg where
  srcAddr : S32
  dstAddr : S32
  srcPort : S32
  dstPort : S32
  seq : S32
  ackNum : S32
  cwr : S32
  ece : S32
  urg : S32
  ack : S32
  psh : S32
  rst : S32
  syn : S32
  fin : S32
  window : S32
  urgPtr : S32
  mssSome : S32
  mssVal : S32
  dataLen : S32

structure IsSeg (env : Nat → BV) (o : Nat) (sseg : SSeg) (seg : Segment) : Prop where
  srcAddr : Is env o sseg.srcAddr (encU32 seg.srcAddr)
  dstAddr : Is env o sseg.dstAddr (encU32 seg.dstAddr)
  srcPort : Is env o sseg.srcPort (encU16 seg.srcPort)
  dstPort : Is env o sseg.dstPort (encU16 seg.dstPort)
  seq : Is env o sseg.seq (encSeq seg.seq)
  ackNum : Is env o sseg.ackNum (encSeq seg.ackNum)
  cwr : Is env o sseg.cwr (boolBv seg.ctl.cwr)
  ece : Is env o sseg.ece (boolBv seg.ctl.ece)
  urg : Is env o sseg.urg (boolBv seg.ctl.urg)
  ack : Is env o sseg.ack (boolBv seg.ctl.ack)
  psh : Is env o sseg.psh (boolBv seg.ctl.psh)
  rst : Is env o sseg.rst (boolBv seg.ctl.rst)
  syn : Is env o sseg.syn (boolBv seg.ctl.syn)
  fin : Is env o sseg.fin (boolBv seg.ctl.fin)
  window : Is env o sseg.window (encU16 seg.window)
  urgPtr : Is env o sseg.urgPtr (encU16 seg.urgPtr)
  mssSome : Is env o sseg.mssSome (boolBv seg.mss.isSome)
  mssVal : Is env o sseg.mssVal (encU16 (seg.mss.getD 0))
  dataLen : IsN env o sseg.dataLen seg.data.length
  dataLen_le : seg.data.length ≤ bufCap

theorem IsSeg.mono {env o o' ss sg} (h : IsSeg env o ss sg) (hle : o ≤ o' := by omega) : IsSeg env o' ss sg where
  srcAddr := is_mono h.srcAddr hle
  dstAddr := is_mono h.dstAddr hle
  srcPort := is_mono h.srcPort hle
  dstPort := is_mono h.dstPort hle
  seq := is_mono h.seq hle
  ackNum := is_mono h.ackNum hle
  cwr := is_mono h.cwr hle
  ece := is_mono h.ece hle
  urg := is_mono h.urg hle
  ack := is_mono h.ack hle
  psh := is_mono h.psh hle
  rst := is_mono h.rst hle
  syn := is_mono h.syn hle
  fin := is_mono h.fin hle
  window := is_mono h.window hle
  urgPtr := is_mono h.urgPtr hle
  mssSome := is_mono h.mssSome hle
  mssVal := is_mono h.mssVal hle
  dataLen := isN_mono h.dataLen hle
  dataLen_le := h.dataLen_le

def gIteSeg (c : S32) (t f : SSeg) : WC SSeg := do
  let v_srcAddr ← gIte c t.srcAddr f.srcAddr
  let v_dstAddr ← gIte c t.dstAddr f.dstAddr
  let v_srcPort ← gIte c t.srcPort f.srcPort
  let v_dstPort ← gIte c t.dstPort f.dstPort
  let v_seq ← gIte c t.seq f.seq
  let v_ackNum ← gIte c t.ackNum f.ackNum
  let v_cwr ← gIte c t.cwr f.cwr
  let v_ece ← gIte c t.ece f.ece
  let v_urg ← gIte c t.urg f.urg
  let v_ack ← gIte c t.ack f.ack
  let v_psh ← gIte c t.psh f.psh
  let v_rst ← gIte c t.rst f.rst
  let v_syn ← gIte c t.syn f.syn
  let v_fin ← gIte c t.fin f.fin
  let v_window ← gIte c t.window f.window
  let v_urgPtr ← gIte c t.urgPtr f.urgPtr
  let v_mssSome ← gIte c t.mssSome f.mssSome
  let v_mssVal ← gIte c t.mssVal f.mssVal
  let v_dataLen ← gIte c t.dataLen f.dataLen
  pure {
    srcAddr := v_srcAddr,
    dstAddr := v_dstAddr,
    srcPort := v_srcPort,
    dstPort := v_dstPort,
    seq := v_seq,
    ackNum := v_ackNum,
    cwr := v_cwr,
    ece := v_ece,
    urg := v_urg,
    ack := v_ack,
    psh := v_psh,
    rst := v_rst,
    syn := v_syn,
    fin := v_fin,
    window := v_window,
    urgPtr := v_urgPtr,
    mssSome := v_mssSome,
    mssVal := v_mssVal,
    dataLen := v_dataLen }
theorem IsSeg.set_srcAddr {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (encU32 seg.srcAddr)) : IsSeg env o { sseg with srcAddr := v } seg := { h with srcAddr := hv }
theorem IsSeg.set_dstAddr {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (encU32 seg.dstAddr)) : IsSeg env o { sseg with dstAddr := v } seg := { h with dstAddr := hv }
theorem IsSeg.set_srcPort {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (encU16 seg.srcPort)) : IsSeg env o { sseg with srcPort := v } seg := { h with srcPort := hv }
theorem IsSeg.set_dstPort {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (encU16 seg.dstPort)) : IsSeg env o { sseg with dstPort := v } seg := { h with dstPort := hv }
theorem IsSeg.set_seq {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (encSeq seg.seq)) : IsSeg env o { sseg with seq := v } seg := { h with seq := hv }
theorem IsSeg.set_ackNum {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (encSeq seg.ackNum)) : IsSeg env o { sseg with ackNum := v } seg := { h with ackNum := hv }
theorem IsSeg.set_cwr {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (boolBv seg.ctl.cwr)) : IsSeg env o { sseg with cwr := v } seg := { h with cwr := hv }
theorem IsSeg.set_ece {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (boolBv seg.ctl.ece)) : IsSeg env o { sseg with ece := v } seg := { h with ece := hv }
theorem IsSeg.set_urg {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (boolBv seg.ctl.urg)) : IsSeg env o { sseg with urg := v } seg := { h with urg := hv }
theorem IsSeg.set_ack {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (boolBv seg.ctl.ack)) : IsSeg env o { sseg with ack := v } seg := { h with ack := hv }
theorem IsSeg.set_psh {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (boolBv seg.ctl.psh)) : IsSeg env o { sseg with psh := v } seg := { h with psh := hv }
theorem IsSeg.set_rst {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (boolBv seg.ctl.rst)) : IsSeg env o { sseg with rst := v } seg := { h with rst := hv }
theorem IsSeg.set_syn {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (boolBv seg.ctl.syn)) : IsSeg env o { sseg with syn := v } seg := { h with syn := hv }
theorem IsSeg.set_fin {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (boolBv seg.ctl.fin)) : IsSeg env o { sseg with fin := v } seg := { h with fin := hv }
theorem IsSeg.set_window {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (encU16 seg.window)) : IsSeg env o { sseg with window := v } seg := { h with window := hv }
theorem IsSeg.set_urgPtr {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (encU16 seg.urgPtr)) : IsSeg env o { sseg with urgPtr := v } seg := { h with urgPtr := hv }
theorem IsSeg.set_mssSome {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (boolBv seg.mss.isSome)) : IsSeg env o { sseg with mssSome := v } seg := { h with mssSome := hv }
theorem IsSeg.set_mssVal {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : Is env o v (encU16 (seg.mss.getD 0))) : IsSeg env o { sseg with mssVal := v } seg := { h with mssVal := hv }
theorem IsSeg.set_dataLen {env o sseg seg v} (h : IsSeg env o sseg seg) (hv : IsN env o v seg.data.length) : IsSeg env o { sseg with dataLen := v } seg := { h with dataLen := hv }

theorem sp_iteSeg {env o oc ot of_ c t f bc et ef}
    (hc : Is env oc c (boolBv bc) := by assumption)
    (ht : IsSeg env ot t et := by assumption) (hf : IsSeg env of_ f ef := by assumption)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIteSeg c t f) (fun r o1 => IsSeg env o1 r (if bc then et else ef)) := by
  have hc := is_mono hc hlc; have ht := ht.mono hlt; have hf := hf.mono hlf
  clear hlc hlt hlf
  unfold gIteSeg
  cases bc
  · simp only [Bool.false_eq_true, ↓reduceIte]; have hacc := hf
    refine sp_bind (sp_ite_false hc ht.srcAddr hf.srcAddr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_srcAddr hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.dstAddr hf.dstAddr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_dstAddr hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.srcPort hf.srcPort (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_srcPort hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.dstPort hf.dstPort (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_dstPort hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.seq hf.seq (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_seq hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.ackNum hf.ackNum (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_ackNum hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.cwr hf.cwr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_cwr hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.ece hf.ece (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_ece hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.urg hf.urg (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_urg hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.ack hf.ack (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_ack hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.psh hf.psh (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_psh hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.rst hf.rst (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_rst hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.syn hf.syn (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_syn hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.fin hf.fin (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_fin hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.window hf.window (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_window hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.urgPtr hf.urgPtr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_urgPtr hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.mssSome hf.mssSome (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_mssSome hv; clear hv ho
    refine sp_bind (sp_ite_false hc ht.mssVal hf.mssVal (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_mssVal hv; clear hv ho
    refine sp_bind (sp_iteN_false hc ht.dataLen hf.dataLen (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_dataLen hv; clear hv ho
    exact sp_pure hacc
  · simp only [↓reduceIte]; have hacc := ht
    refine sp_bind (sp_ite_true hc ht.srcAddr hf.srcAddr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_srcAddr hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.dstAddr hf.dstAddr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_dstAddr hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.srcPort hf.srcPort (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_srcPort hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.dstPort hf.dstPort (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_dstPort hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.seq hf.seq (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_seq hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.ackNum hf.ackNum (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_ackNum hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.cwr hf.cwr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_cwr hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.ece hf.ece (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_ece hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.urg hf.urg (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_urg hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.ack hf.ack (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_ack hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.psh hf.psh (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_psh hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.rst hf.rst (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_rst hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.syn hf.syn (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_syn hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.fin hf.fin (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_fin hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.window hf.window (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_window hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.urgPtr hf.urgPtr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_urgPtr hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.mssSome hf.mssSome (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_mssSome hv; clear hv ho
    refine sp_bind (sp_ite_true hc ht.mssVal hf.mssVal (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_mssVal hv; clear hv ho
    refine sp_bind (sp_iteN_true hc ht.dataLen hf.dataLen (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) fun _ _ ho hv => ?_
    have hc := is_mono hc ho; have ht := ht.mono ho; have hf := hf.mono ho; have hacc := (hacc.mono ho).set_dataLen hv; clear hv ho
    exact sp_pure hacc

def gEmptySeg : WC SSeg := do
  let z ← gCnst 0#32
  pure {
    srcAddr := z, dstAddr := z, srcPort := z, dstPort := z, seq := z, ackNum := z,
    cwr := z, ece := z, urg := z, ack := z, psh := z, rst := z, syn := z, fin := z,
    window := z, urgPtr := z, mssSome := z, mssVal := z, dataLen := z }

theorem sp_emptySeg {env o} : Sp env o gEmptySeg (fun r o1 => IsSeg env o1 r {}) := by
  unfold gEmptySeg
  refine sp_bind sp_cnst fun z _ _ hz => sp_pure {
    srcAddr := hz, dstAddr := hz, srcPort := hz, dstPort := hz, seq := hz, ackNum := hz,
    cwr := hz, ece := hz, urg := hz, ack := hz, psh := hz, rst := hz, syn := hz, fin := hz,
    window := hz, urgPtr := hz, mssSome := hz, mssVal := hz,
    dataLen := ⟨hz, (by decide)⟩, dataLen_le := Nat.zero_le _ }

-- Optional/singleton seg list and results:
structure SSegs where
  present : S32
  seg : SSeg

def IsSegs (env : Nat → BV) (o : Nat) (ss : SSegs) (ls : List Segment) : Prop :=
  ∃ b sg, Is env o ss.present (boolBv b) ∧ IsSeg env o ss.seg sg ∧ ls = (if b then [sg] else [])

theorem IsSegs.mono {env o o' ss ls} (h : IsSegs env o ss ls) (hle : o ≤ o' := by omega) :
    IsSegs env o' ss ls := by
  rcases h with ⟨b, sg, hb, hs, he⟩; exact ⟨b, sg, is_mono hb hle, hs.mono hle, he⟩

def gIteSegs (c : S32) (t f : SSegs) : WC SSegs := do
  let p ← gIte c t.present f.present
  let s ← gIteSeg c t.seg f.seg
  pure ⟨p, s⟩

theorem sp_iteSegs {env o oc ot of_ c t f bc lt_ lf}
    (hc : Is env oc c (boolBv bc) := by assumption)
    (ht : IsSegs env ot t lt_ := by assumption) (hf : IsSegs env of_ f lf := by assumption)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIteSegs c t f) (fun r o1 => IsSegs env o1 r (if bc then lt_ else lf)) := by
  rcases ht with ⟨bt, sgt, hbt, hst, het⟩
  rcases hf with ⟨bf, sgf, hbf, hsf, hef⟩
  unfold gIteSegs
  refine sp_bind sp_iteB fun p _ _ hp => ?_
  refine sp_bind sp_iteSeg fun s _ _ hs => ?_
  refine sp_pure ⟨_, _, is_mono hp, hs, ?_⟩
  cases bc <;> simp [het, hef]

def gNoSegs : WC SSegs := do let b ← gCnst (boolBv false); let s ← gEmptySeg; pure ⟨b, s⟩
theorem sp_noSegs {env o} : Sp env o gNoSegs (fun r o1 => IsSegs env o1 r []) := by
  unfold gNoSegs
  refine sp_bind sp_cnst fun b _ _ hb => ?_
  refine sp_bind sp_emptySeg fun s _ _ hs => sp_pure ⟨false, {}, is_mono hb, hs, rfl⟩

def gOneSeg (s : SSeg) : WC SSegs := do let b ← gCnst (boolBv true); pure ⟨b, s⟩
theorem sp_oneSeg {env o os s sg} (hs : IsSeg env os s sg := by assumption) (hls : os ≤ o := by omega) :
    Sp env o (gOneSeg s) (fun r o1 => IsSegs env o1 r [sg]) := by
  unfold gOneSeg
  refine sp_bind sp_cnst fun b _ _ hb => sp_pure ⟨true, sg, hb, hs.mono, rfl⟩

-- Canonical signal decoding order: established, refused, reset, timedOut, urgent, closing.
def decodeSigs (est ref rst tim urg cls : Bool) : List Signal :=
  (if est then [.established] else []) ++
  (if ref then [.connectionRefused] else []) ++
  (if rst then [.connectionReset] else []) ++
  (if tim then [.timedOut] else []) ++
  (if urg then [.urgentData] else []) ++
  (if cls then [.connectionClosing] else [])

structure SSigs where
  est : S32
  ref : S32
  rst : S32
  tim : S32
  urg : S32
  cls : S32

def IsSigs (env : Nat → BV) (o : Nat) (ss : SSigs) (ls : List Signal) : Prop :=
  ∃ be brf brs bt bu bc,
    Is env o ss.est (boolBv be) ∧ Is env o ss.ref (boolBv brf) ∧ Is env o ss.rst (boolBv brs) ∧
    Is env o ss.tim (boolBv bt) ∧ Is env o ss.urg (boolBv bu) ∧ Is env o ss.cls (boolBv bc) ∧
    ls = decodeSigs be brf brs bt bu bc

theorem IsSigs.mono {env o o' ss ls} (h : IsSigs env o ss ls) (hle : o ≤ o' := by omega) :
    IsSigs env o' ss ls := by
  rcases h with ⟨be, brf, brs, bt, bu, bc, h1, h2, h3, h4, h5, h6, he⟩
  exact ⟨be, brf, brs, bt, bu, bc, is_mono h1 hle, is_mono h2 hle, is_mono h3 hle,
    is_mono h4 hle, is_mono h5 hle, is_mono h6 hle, he⟩

def gIteSigs (c : S32) (t f : SSigs) : WC SSigs := do
  let e ← gIte c t.est f.est; let rf ← gIte c t.ref f.ref; let rs ← gIte c t.rst f.rst
  let ti ← gIte c t.tim f.tim; let u ← gIte c t.urg f.urg; let cl ← gIte c t.cls f.cls
  pure ⟨e, rf, rs, ti, u, cl⟩

theorem sp_iteSigs {env o oc ot of_ c t f bc lt_ lf}
    (hc : Is env oc c (boolBv bc) := by assumption)
    (ht : IsSigs env ot t lt_ := by assumption) (hf : IsSigs env of_ f lf := by assumption)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIteSigs c t f) (fun r o1 => IsSigs env o1 r (if bc then lt_ else lf)) := by
  rcases ht with ⟨_, _, _, _, _, _, ht1, ht2, ht3, ht4, ht5, ht6, het⟩
  rcases hf with ⟨_, _, _, _, _, _, hf1, hf2, hf3, hf4, hf5, hf6, hef⟩
  unfold gIteSigs
  refine sp_bind sp_iteB fun _ _ _ h1 => ?_
  refine sp_bind sp_iteB fun _ _ _ h2 => ?_
  refine sp_bind sp_iteB fun _ _ _ h3 => ?_
  refine sp_bind sp_iteB fun _ _ _ h4 => ?_
  refine sp_bind sp_iteB fun _ _ _ h5 => ?_
  refine sp_bind sp_iteB fun _ _ _ h6 => ?_
  refine sp_pure ⟨_, _, _, _, _, _, is_mono h1, is_mono h2, is_mono h3, is_mono h4, is_mono h5, h6, ?_⟩
  cases bc <;> simp [het, hef]

def gNoSigs : WC SSigs := do let z ← gCnst 0#32; pure ⟨z, z, z, z, z, z⟩
theorem sp_noSigs {env o} : Sp env o gNoSigs (fun r o1 => IsSigs env o1 r []) := by
  unfold gNoSigs
  refine sp_bind (sp_cnstB false) fun z _ _ hz =>
    sp_pure ⟨false, false, false, false, false, false, hz, hz, hz, hz, hz, hz, rfl⟩

structure SRes where
  ep : SEp
  segs : SSegs
  sigs : SSigs

structure IsRes (env : Nat → BV) (o : Nat) (sr : SRes) (pr : ProcessResult) : Prop where
  ep : IsEp env o sr.ep pr.ep
  segs : IsSegs env o sr.segs pr.segs
  sigs : IsSigs env o sr.sigs pr.signals

theorem IsRes.mono {env o o' sr pr} (h : IsRes env o sr pr) (hle : o ≤ o' := by omega) :
    IsRes env o' sr pr := ⟨h.ep.mono hle, h.segs.mono hle, h.sigs.mono hle⟩

def gIteRes (c : S32) (t f : SRes) : WC SRes := do
  let e ← gIteEp c t.ep f.ep
  let sg ← gIteSegs c t.segs f.segs
  let si ← gIteSigs c t.sigs f.sigs
  pure ⟨e, sg, si⟩

theorem sp_iteRes {env o oc ot of_ c t f bc rt rf}
    (hc : Is env oc c (boolBv bc) := by assumption)
    (ht : IsRes env ot t rt := by assumption) (hf : IsRes env of_ f rf := by assumption)
    (hlc : oc ≤ o := by omega) (hlt : ot ≤ o := by omega) (hlf : of_ ≤ o := by omega) :
    Sp env o (gIteRes c t f) (fun r o1 => IsRes env o1 r (if bc then rt else rf)) := by
  have hte := ht.ep; have hts := ht.segs; have hti := ht.sigs
  have hfe := hf.ep; have hfs := hf.segs; have hfi := hf.sigs
  unfold gIteRes
  refine sp_bind sp_iteEp fun _ _ _ he => ?_
  refine sp_bind sp_iteSegs fun _ _ _ hs => ?_
  refine sp_bind sp_iteSigs fun _ _ _ hi => ?_
  refine sp_pure ?_
  cases bc <;> exact ⟨he.mono, hs.mono, hi⟩

def gResEp (e : SEp) : WC SRes := do
  let sg ← gNoSegs; let si ← gNoSigs; pure ⟨e, sg, si⟩

theorem sp_resEp {env o oe e ep} (he : IsEp env oe e ep := by assumption) (hle : oe ≤ o := by omega) :
    Sp env o (gResEp e) (fun r o1 => IsRes env o1 r { ep }) := by
  unfold gResEp
  refine sp_bind sp_noSegs fun _ _ _ hs => ?_
  refine sp_bind sp_noSigs fun _ _ _ hi => sp_pure ⟨he.mono, hs.mono, hi⟩


def gNegotiate (rmss mSome mVal : S32) : WC S32 := do
  let dm ← gCnst (encU16 defaultMss)
  let remote ← gIte mSome mVal dm
  let mn ← gMin remote rmss
  gClampMss mn

theorem sp_negotiate {env o or_ os ov rmss mSome mVal ur opt}
    (hr : Is env or_ rmss (encU16 ur) := by assumption)
    (hs : Is env os mSome (boolBv opt.isSome) := by assumption)
    (hv : Is env ov mVal (encU16 (opt.getD 0)) := by assumption)
    (hlr : or_ ≤ o := by omega) (hls : os ≤ o := by omega) (hlv : ov ≤ o := by omega) :
    Sp env o (gNegotiate rmss mSome mVal) (fun r o1 => Is env o1 r (encU16 (negotiateSndMss ur opt))) := by
  unfold gNegotiate
  sb (sp_cnst16 defaultMss); sb sp_ite16; sb sp_min16; sc sp_clampMss
  cases opt <;> rfl

-- gUrgPtr: given `d := diff up seq` as encU32, compute `if d > 65535 then 65535 else d.toUInt16`.
def gUrgClamp (d : S32) : WC S32 := do
  let mx ← gCnst 65535#32
  let c ← gUlt mx d
  gIte c mx d

theorem sp_urgClamp {env o od d ud}
    (hd : Is env od d (encU32 ud) := by assumption) (hld : od ≤ o := by omega) :
    Sp env o (gUrgClamp d) (fun r o1 => Is env o1 r (encU16 (if ud > 65535 then 65535 else ud.toUInt16))) := by
  have hdn := isN_of_u32 hd; clear hd
  unfold gUrgClamp
  refine sp_bind (sp_cnstN 65535) fun _ _ _ hmx => ?_; sb sp_ultN; sc (sp_iteNat (ht := hmx.1) (hf := hdn.1))
  simp only [decide_eq_true_eq]
  have hgt_iff : 65535 < ud.toNat ↔ ud > 65535 := Iff.rfl
  by_cases hgt : 65535 < ud.toNat
  · have hgt' : ud > 65535 := hgt
    simp [hgt, hgt', encNat, encU16]
  · have hng : ¬ ud > 65535 := hgt
    simp only [hgt, hng, ↓reduceIte]
    have : ud.toUInt16.toNat = ud.toNat := by
      change ud.toNat % 65536 = ud.toNat
      exact Nat.mod_eq_of_lt (by omega)
    simp [encNat, encU16, this]

-- `ctl.cwr = false ∧ ctl.ece = false` assumed by all mkSeg callers via s32 params:
def gMkSeg (ep : SEp) (seq ack psh rst syn fin dl mSome mVal : S32) : WC SSeg := do
  let z ← gCnst 0#32
  let ackN ← gIte ack ep.rcvNxt z
  let w ← gIte rst z ep.rcvWnd
  let nr ← gNot rst
  let ns ← gNot syn
  let de ← gBeq dl z
  let nde ← gNot de
  let ltup ← gSeqLt seq ep.sndUp
  let a1 ← gBand nr ns
  let a2 ← gBand a1 nde
  let a3 ← gBand a2 ep.sndUrg
  let ua ← gBand a3 ltup
  let df ← gSub ep.sndUp seq
  let upc ← gUrgClamp df
  let up ← gIte ua upc z
  pure {
    srcAddr := ep.localAddr, dstAddr := ep.remoteAddr,
    srcPort := ep.localPort, dstPort := ep.remotePort,
    seq := seq, ackNum := ackN,
    cwr := z, ece := z, urg := ua, ack := ack, psh := psh, rst := rst, syn := syn, fin := fin,
    window := w, urgPtr := up, mssSome := mSome, mssVal := mVal, dataLen := dl }

theorem sp_mkSeg {env o oe osq oa op_ or_ osy ofn odl oms omv
      sep seq ack psh rst syn fin dl mSome mVal ep sseq ba bp br bs bf}
    (data : List UInt8) (mss : Option UInt16)
    (hep : IsEp env oe sep ep := by assumption)
    (hsq : Is env osq seq (encSeq sseq) := by assumption)
    (hack : Is env oa ack (boolBv ba) := by assumption)
    (hpsh : Is env op_ psh (boolBv bp) := by assumption)
    (hrst : Is env or_ rst (boolBv br) := by assumption)
    (hsyn : Is env osy syn (boolBv bs) := by assumption)
    (hfin : Is env ofn fin (boolBv bf) := by assumption)
    (hdl : IsN env odl dl data.length := by assumption)
    (hms : Is env oms mSome (boolBv mss.isSome) := by assumption)
    (hmv : Is env omv mVal (encU16 (mss.getD 0)) := by assumption)
    (hdbnd : data.length ≤ bufCap)
    (hle : oe ≤ o := by omega) (hlsq : osq ≤ o := by omega) (hla : oa ≤ o := by omega)
    (hlp : op_ ≤ o := by omega) (hlr : or_ ≤ o := by omega) (hlsy : osy ≤ o := by omega)
    (hlfn : ofn ≤ o := by omega) (hldl : odl ≤ o := by omega) (hlms : oms ≤ o := by omega)
    (hlmv : omv ≤ o := by omega) :
    Sp env o (gMkSeg sep seq ack psh rst syn fin dl mSome mVal)
      (fun r o1 => IsSeg env o1 r
        (mkSeg ep sseq { ack := ba, psh := bp, rst := br, syn := bs, fin := bf } data mss)) := by
  have hep := hep.mono hle; have hsq := is_mono hsq hlsq; have hack := is_mono hack hla
  have hpsh := is_mono hpsh hlp; have hrst := is_mono hrst hlr; have hsyn := is_mono hsyn hlsy
  have hfin := is_mono hfin hlfn; have hdl := isN_mono hdl hldl
  have hms := is_mono hms hlms; have hmv := is_mono hmv hlmv
  clear hle hlsq hla hlp hlr hlsy hlfn hldl hlms hlmv
  have hrn := hep.rcvNxt; have hrw := hep.rcvWnd; have hsu := hep.sndUp; have hsurg := hep.sndUrg
  unfold gMkSeg
  refine sp_bind sp_cnst fun z oz hoz hz => ?_
  have hz_seq : Is env oz z (encSeq ⟨0⟩) := hz
  have hz_16 : Is env oz z (encU16 0) := hz
  have hz_n : IsN env oz z 0 := ⟨hz, by decide⟩
  have hz_b : Is env oz z (boolBv false) := hz
  refine sp_bind sp_iteSeq fun _ _ _ hackN => ?_
  refine sp_bind sp_ite16 fun _ _ _ hw_ => ?_
  sb sp_not; sb sp_not; sb sp_beqN; sb sp_not; sb sp_seqLt
  sb sp_andB; sb sp_andB; sb sp_andB
  refine sp_bind sp_andB fun _ _ _ hua => ?_
  sb sp_seqDiff; sb sp_urgClamp
  refine sp_bind sp_ite16 fun _ _ _ hup => ?_
  have hbeq_empty : (data.length == 0) = data.isEmpty := by cases data <;> rfl
  rw [hbeq_empty] at hua hup
  exact sp_pure {
    srcAddr := is_mono hep.localAddr, dstAddr := is_mono hep.remoteAddr,
    srcPort := is_mono hep.localPort, dstPort := is_mono hep.remotePort,
    seq := is_mono hsq, ackNum := is_mono hackN,
    cwr := is_mono hz_b, ece := is_mono hz_b, urg := is_mono hua,
    ack := is_mono hack, psh := is_mono hpsh, rst := is_mono hrst,
    syn := is_mono hsyn, fin := is_mono hfin,
    window := is_mono hw_, urgPtr := hup,
    mssSome := is_mono hms, mssVal := is_mono hmv,
    dataLen := isN_mono hdl, dataLen_le := hdbnd }


def gMkCtrl (ep : SEp) (seq : S32) (ack rst syn : Bool) (withMss : Bool) : WC SSeg := do
  let z ← gCnst 0#32
  let t ← gCnst 1#32
  let pick (b : Bool) : S32 := if b then t else z
  gMkSeg ep seq (pick ack) z (pick rst) (pick syn) z z (pick withMss) (if withMss then ep.rcvMss else z)

theorem sp_mkCtrl {env o oe os sep seq ep sseq} (ack rst syn withMss : Bool)
    (hep : IsEp env oe sep ep := by assumption)
    (hsq : Is env os seq (encSeq sseq) := by assumption)
    (hle : oe ≤ o := by omega) (hls : os ≤ o := by omega) :
    Sp env o (gMkCtrl sep seq ack rst syn withMss)
      (fun r o1 => IsSeg env o1 r
        (mkSeg ep sseq { ack := ack, rst := rst, syn := syn } []
          (if withMss then some ep.rcvMss else none))) := by
  unfold gMkCtrl
  refine sp_bind (sp_cnstB false) fun z oz hoz hz => ?_
  refine sp_bind (sp_cnstB true) fun t ot hot ht => ?_
  have hpick : ∀ b : Bool, Is env ot (if b then t else z) (boolBv b) := by
    intro b; cases b
    · exact is_mono hz
    · exact ht
  have hz_n : IsN env ot z ([] : List UInt8).length := ⟨is_mono hz, by decide⟩
  have hz_b : Is env ot z (boolBv false) := is_mono hz
  have hms : Is env ot (if withMss then t else z)
      (boolBv (if withMss then some ep.rcvMss else (none : Option UInt16)).isSome) := by
    cases withMss
    · exact is_mono hz
    · exact ht
  have hmv : Is env ot (if withMss then sep.rcvMss else z)
      (encU16 ((if withMss then some ep.rcvMss else (none : Option UInt16)).getD 0)) := by
    cases withMss
    · exact is_mono hz
    · exact is_mono hep.rcvMss
  exact sp_mkSeg [] _ hep hsq (hpick ack) hz_b (hpick rst) (hpick syn) hz_b hz_n hms hmv (Nat.zero_le _)

-- Bool 0/1 to nat add for len: since `boolBv b = encNat (if b then 1 else 0)`.
theorem isN_of_bool {env o x b} (h : Is env o x (boolBv b)) :
    IsN env o x (if b then 1 else 0) := by
  cases b <;> exact ⟨h, by decide⟩

def gSegLen (sg : SSeg) : WC S32 := do
  let a ← gAdd sg.dataLen sg.syn
  gAdd a sg.fin

theorem sp_segLen {env o os sg seg} (hs : IsSeg env os sg seg := by assumption) (hls : os ≤ o := by omega) :
    Sp env o (gSegLen sg) (fun r o1 => Is env o1 r (encU32 seg.len)) := by
  have hdl := hs.dataLen
  have hsy := isN_of_bool hs.syn
  have hfn := isN_of_bool hs.fin
  have hle := hs.dataLen_le
  have hb1 : (if seg.ctl.syn then 1 else 0) ≤ 1 := by cases seg.ctl.syn <;> decide
  have hb2 : (if seg.ctl.fin then 1 else 0) ≤ 1 := by cases seg.ctl.fin <;> decide
  unfold gSegLen
  refine sp_bind (sp_addN (hbnd := by unfold bufCap at hle; omega)) fun _ _ _ ha => ?_
  refine sp_conseq (sp_addN (hbnd := by unfold bufCap at hle; omega)) fun _ _ _ hb => is_ofNat32 hb

def gEndSeq (sg : SSeg) : WC S32 := do let ln ← gSegLen sg; gAdd sg.seq ln
theorem sp_endSeq {env o os sg seg} (hs : IsSeg env os sg seg := by assumption) (hls : os ≤ o := by omega) :
    Sp env o (gEndSeq sg) (fun r o1 => Is env o1 r (encSeq seg.endSeq)) := by
  have _ := hs.seq
  unfold gEndSeq; sb sp_segLen; exact sp_seqAdd

def gSegUp (sg : SSeg) : WC S32 := gAdd sg.seq sg.urgPtr
theorem sp_segUp {env o os sg seg} (hs : IsSeg env os sg seg := by assumption) (hls : os ≤ o := by omega) :
    Sp env o (gSegUp sg) (fun r o1 => Is env o1 r (encSeq seg.up)) := by
  have _ := hs.seq; have _ := is_u16_to32 hs.urgPtr
  exact sp_seqAdd

def gRstReply (ep : SEp) (sg : SSeg) : WC SRes := do
  let z ← gCnst 0#32
  let t ← gCnst 1#32
  let es ← gEndSeq sg
  let sq ← gIte sg.ack sg.ackNum z
  let an ← gIte sg.ack z es
  let nack ← gNot sg.ack
  let pres ← gNot sg.rst
  let s : SSeg := {
    srcAddr := sg.dstAddr, dstAddr := sg.srcAddr,
    srcPort := sg.dstPort, dstPort := sg.srcPort,
    seq := sq, ackNum := an,
    cwr := z, ece := z, urg := z, ack := nack, psh := z, rst := t, syn := z, fin := z,
    window := z, urgPtr := z, mssSome := z, mssVal := z, dataLen := z }
  let si ← gNoSigs
  pure ⟨ep, ⟨pres, s⟩, si⟩

theorem sp_rstReply {env o oe os ep sg rep rseg}
    (he : IsEp env oe ep rep := by assumption) (hs : IsSeg env os sg rseg := by assumption)
    (hle : oe ≤ o := by omega) (hls : os ≤ o := by omega) :
    Sp env o (gRstReply ep sg) (fun r o1 => IsRes env o1 r (rstReply rep rseg)) := by
  have hack := hs.ack; have han := hs.ackNum; have hrst := hs.rst
  unfold gRstReply
  refine sp_bind sp_cnst fun z oz hoz hz => ?_
  have hz_seq : Is env oz z (encSeq ⟨0⟩) := hz
  refine sp_bind (sp_cnstB true) fun t _ _ ht => ?_
  sb sp_endSeq
  refine sp_bind sp_iteSeq fun _ _ _ hsq => ?_
  refine sp_bind sp_iteSeq fun _ _ _ hak => ?_
  refine sp_bind sp_not fun _ _ _ hna => ?_
  refine sp_bind sp_not fun _ _ _ hpr => ?_
  refine sp_bind sp_noSigs fun _ of_ _ hsi => ?_
  have hz' : Is env of_ z 0#32 := is_mono hz
  refine sp_pure ⟨?_, ⟨!rseg.ctl.rst,
    { srcAddr := rseg.dstAddr, dstAddr := rseg.srcAddr,
      srcPort := rseg.dstPort, dstPort := rseg.srcPort,
      seq := if rseg.ctl.ack then rseg.ackNum else ⟨0⟩,
      ackNum := if rseg.ctl.ack then ⟨0⟩ else rseg.endSeq,
      ctl := { ack := !rseg.ctl.ack, rst := true } },
    is_mono hpr,
    { srcAddr := is_mono hs.dstAddr, dstAddr := is_mono hs.srcAddr,
      srcPort := is_mono hs.dstPort, dstPort := is_mono hs.srcPort,
      seq := is_mono hsq, ackNum := is_mono hak,
      cwr := hz', ece := hz', urg := hz', ack := is_mono hna, psh := hz', rst := is_mono ht, syn := hz', fin := hz',
      window := hz', urgPtr := hz', mssSome := hz', mssVal := hz',
      dataLen := ⟨hz', show 0 < 2 ^ 32 by decide⟩, dataLen_le := Nat.zero_le _ }, ?_⟩, ?_⟩
  · have : (rstReply rep rseg).ep = rep := by
      unfold rstReply mkClosedRst
      cases rseg.ctl.rst <;> cases rseg.ctl.ack <;> rfl
    rw [this]; exact he.mono
  · unfold rstReply mkClosedRst
    cases rseg.ctl.rst <;> cases rseg.ctl.ack <;> rfl
  · have : (rstReply rep rseg).signals = [] := by
      unfold rstReply mkClosedRst
      cases rseg.ctl.rst <;> cases rseg.ctl.ack <;> rfl
    rw [this]; exact hsi

-- Prepend established when output known to not have established yet:
def gAddEst (sr : SRes) : WC SRes := do
  let t ← gCnst (boolBv true)
  pure { sr with sigs := { sr.sigs with est := t } }

theorem sp_addEst {env o os sr pr} (hs : IsRes env os sr pr := by assumption)
    (hno : .established ∉ pr.signals) (hls : os ≤ o := by omega) :
    Sp env o (gAddEst sr) (fun r o1 => IsRes env o1 r { pr with signals := .established :: pr.signals }) := by
  unfold gAddEst
  refine sp_bind (sp_cnstB true) fun t _ _ ht => sp_pure ⟨hs.ep.mono, hs.segs.mono, ?_⟩
  rcases hs.sigs with ⟨be, brf, brs, bt, bu, bc, _, h2, h3, h4, h5, h6, he⟩
  have hbef : be = false := by
    cases be
    · rfl
    · exfalso; apply hno; rw [he]; simp [decodeSigs]
  subst hbef
  refine ⟨true, brf, brs, bt, bu, bc, ht, is_mono h2, is_mono h3, is_mono h4, is_mono h5, is_mono h6, ?_⟩
  show Signal.established :: pr.signals = _
  rw [he]; rfl

end TcpImpl
