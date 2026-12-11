import TcpImpl.Compile.WrapSimple

set_option autoImplicit false

namespace TcpImpl
open Tcp SeqNum

theorem memHas_take {mem base bs n} (h : MemHas mem base bs) : MemHas mem base (bs.take n) := by
  intro i hi
  have hilt : i < bs.length := by simp at hi; omega
  rw [h i hilt]; congr 1; rw [List.getElem_take]

def gWrapTimeout : WC (List S32) := do
  let res ← gHandleTimeout inEp ⟨34⟩
  let z ← gCnst (encNat 0)
  let outB ← gCnst (encNat 6144)
  gAssemble res [z, z, z] [z, outB, inEp.sendLen, z, z, z]

def timeoutCd (ep : Endpoint) : CopyDesc := { so1 := 0, dn1 := 6144, ln1 := ep.sendBuf.length }

theorem sp_wrapTimeout {env rep tk} (he : IsEp env nin inEp rep) (hk : Is env nin ⟨34⟩ (encTk tk)) :
    Sp env nin gWrapTimeout (fun outs o1 =>
      AllIs env o1 outs (outVals (handleTimeout rep tk) [0#32, 0#32, 0#32] (timeoutCd rep).vals) ∧
      ResOk (handleTimeout rep tk)) := by
  unfold gWrapTimeout
  refine sp_bind sp_handleTimeout fun res _ _ hres => ?_
  refine sp_bind (sp_cnstN 0) fun z _ _ hzn => ?_
  refine sp_bind (sp_cnstN 6144) fun outB oob _ hob => ?_
  have hr : IsRes env oob res (handleTimeout rep tk) := hres.mono
  have hz : Is env oob z 0#32 := is_mono hzn.1
  exact sp_assemble hr ⟨hz, hz, hz, trivial⟩
    ⟨hz, hob.1, is_mono he.sendLen.1, hz, hz, hz, trivial⟩ (Nat.le_refl _)

theorem mkRetx_data {ep s} (h : mkRetransmit ep = some s) :
    ∃ n, s.data = ep.sendBuf.take n := by
  unfold mkRetransmit at h; dsimp only at h
  split at h
  · cases h; exact ⟨0, rfl⟩
  · split at h
    · cases h
    · split at h
      · cases h; exact ⟨0, rfl⟩
      · split at h
        · cases h
        · cases h; exact ⟨_, rfl⟩

def timeoutCode : List UOp := compileTop gWrapTimeout
set_option maxRecDepth 200000 in
theorem timeoutCode_n1 : nin ≤ timeoutCode.length := by decide +kernel
set_option maxRecDepth 200000 in
theorem timeoutCode_n2 : timeoutCode.length + nin ≤ nregs := by decide +kernel

theorem tcp_timeout_subroutine_ok (entry cbase : BitVec 64) :
    Specs.Dsl.subroutine_ok (tcpExecLoaded entry cbase timeoutCode) entry
      (tcpExecDslSpec (γ := Endpoint × TimeoutKind) cbase
        (fun g st => EncodesEp st g.1 ∧ st.regs 34 = encTk g.2)
        (fun g st' => EncodesRes st' (handleTimeout g.1 g.2))) := by
  refine tcp_exec_subroutine_ok (compileTop_wf _) timeoutCode_n1 timeoutCode_n2 ?_
  rintro ⟨rep, tk⟩ st ⟨henc, htk⟩
  dsimp only at henc htk ⊢
  have hsle := henc.2.1.sendLen_le
  have h2048 : 0 + rep.sendBuf.length ≤ 2048 := by unfold bufCap at hsle; omega
  have hcdok : (timeoutCd rep).ok := by
    unfold CopyDesc.ok CopyOk timeoutCd; dsimp only; unfold memSz
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hap : (timeoutCd rep).apply st.mem = doCopy 0 6144 rep.sendBuf.length st.mem := rfl
  have hmem : EpMem ((timeoutCd rep).apply st.mem) (handleTimeout rep tk).ep := by
    rw [hap]
    refine mem_keep_or_empty (copyOut_frame_ep h2048 henc.2.1 henc.2.2) ?_ ?_ <;>
      (cases tk <;> unfold handleTimeout <;> dsimp only <;>
        repeat (first | exact Or.inl rfl | exact Or.inr rfl | split))
  have hcp : MemHas ((timeoutCd rep).apply st.mem) 6144 rep.sendBuf := by
    rw [hap]
    have hc := memHas_copy (sbase := 0) (dbase := 6144) (off := 0) (ln := rep.sendBuf.length)
      (Or.inr (by omega)) (by omega) henc.2.2.1
    simpa using hc
  have hsgs : ∀ s ∈ (handleTimeout rep tk).segs, MemHas ((timeoutCd rep).apply st.mem) 6144 s.data := by
    intro s hs
    have hex : ∃ n, s.data = rep.sendBuf.take n := by
      cases tk <;> unfold handleTimeout at hs <;> dsimp only at hs
      · split at hs <;> cases hs
      · cases hm : mkRetransmit rep <;> rw [hm] at hs <;> simp at hs
        subst hs; exact mkRetx_data hm
      · split at hs
        · cases hs
        · split at hs
          · cases hm : mkRetransmit rep <;> rw [hm] at hs <;> simp at hs
            subst hs; exact mkRetx_data hm
          · split at hs <;> cases hs
      · split at hs <;> cases hs
    rcases hex with ⟨n, hn⟩; rw [hn]; exact memHas_take hcp
  have he : IsEp (execCode st.regs nin timeoutCode) nin inEp rep := isEp_in henc.1 henc.2.1
  have hk : Is (execCode st.regs nin timeoutCode) nin ⟨34⟩ (encTk tk) := is_exec_in (by decide) htk
  have hres := href_gen rfl hcdok (sp_wrapTimeout he hk) hmem hsgs
  exact ⟨hres.1, hres.2.1⟩


-- Inputs for send: dl at 34, urg at 35, iss at 36, data at mem 4096.
def gWrapSend : WC (List S32) := do
  let cr ← gHandleSend inEp ⟨34⟩ ⟨35⟩ ⟨36⟩
  let z ← gCnst (encNat 0)
  let inB ← gCnst (encNat 4096)
  let ln ← gSsub cr.res.ep.sendLen inEp.sendLen
  gAssemble cr.res [cr.err, z, z] [inB, inEp.sendLen, ln, z, z, z]

def sendCd (ep : Endpoint) (pr : ProcessResult) : CopyDesc :=
  { so1 := 4096, dn1 := ep.sendBuf.length, ln1 := pr.ep.sendBuf.length - ep.sendBuf.length }

theorem sp_wrapSend {env rep data bur riss}
    (he : IsEp env nin inEp rep)
    (hdl : IsN env nin ⟨34⟩ data.length)
    (hur : Is env nin ⟨35⟩ (boolBv bur))
    (hi : Is env nin ⟨36⟩ (encSeq riss))
    (hdbnd : data.length ≤ bufCap) :
    let pr := handleSend rep data bur riss
    Sp env nin gWrapSend (fun outs o1 =>
      AllIs env o1 outs (outVals pr.1 [encRU pr.2, 0#32, 0#32] (sendCd rep pr.1).vals) ∧ ResOk pr.1) := by
  dsimp only
  have _ := he.sendLen
  unfold gWrapSend
  refine sp_bind (sp_handleSend data (hdbnd := hdbnd)) fun cr _ _ hcr => ?_
  have _ := hcr.1.ep.sendLen
  refine sp_bind (sp_cnstN 0) fun z _ _ hzn => ?_
  refine sp_bind (sp_cnstN 4096) fun inB _ _ hib => ?_
  refine sp_bind sp_ssubN fun ln oln _ hln => ?_
  have hr : IsRes env oln cr.res _ := hcr.1.mono
  have her : Is env oln cr.err _ := is_mono hcr.2
  have hz : Is env oln z 0#32 := is_mono hzn.1
  exact sp_assemble hr ⟨her, hz, hz, trivial⟩
    ⟨is_mono hib.1, is_mono he.sendLen.1, hln.1, hz, hz, hz, trivial⟩ (Nat.le_refl _)

theorem send_shape (ep : Endpoint) (data : List UInt8) (urg : Bool) (iss : SeqNum) :
    let pr := (handleSend ep data urg iss).1
    (pr.ep.sendBuf = ep.sendBuf ∨
      (pr.ep.sendBuf = ep.sendBuf ++ data ∧ ep.sendBuf.length + data.length ≤ ep.sndBufCap)) ∧
    pr.ep.recvBuf = ep.recvBuf ∧
    ∀ s ∈ pr.segs, s.data = [] := by
  dsimp only; unfold handleSend; dsimp only
  cases ep.state <;> dsimp only <;>
    repeat (first
      | refine ⟨Or.inl rfl, rfl, by intro s hs; cases hs⟩
      | (refine ⟨Or.inr ⟨rfl, by omega⟩, rfl, ?_⟩
         first
         | (intro s hs; cases hs; done)
         | (intro s hs; simp at hs; subst hs; rfl))
      | split)

def sendCode : List UOp := compileTop gWrapSend
set_option maxRecDepth 200000 in
theorem sendCode_n1 : nin ≤ sendCode.length := by decide +kernel
set_option maxRecDepth 200000 in
theorem sendCode_n2 : sendCode.length + nin ≤ nregs := by decide +kernel

structure SendGhost where
  ep : Endpoint
  data : List UInt8
  urg : Bool
  iss : SeqNum

theorem tcp_send_subroutine_ok (entry cbase : BitVec 64) :
    Specs.Dsl.subroutine_ok (tcpExecLoaded entry cbase sendCode) entry
      (tcpExecDslSpec (γ := SendGhost) cbase
        (fun g st => EncodesEp st g.ep ∧ g.data.length ≤ bufCap ∧ MemHas st.mem 4096 g.data ∧
          st.regs 34 = encNat g.data.length ∧ st.regs 35 = boolBv g.urg ∧ st.regs 36 = encSeq g.iss)
        (fun g st' => EncodesCRes st' (handleSend g.ep g.data g.urg g.iss))) := by
  refine tcp_exec_subroutine_ok (compileTop_wf _) sendCode_n1 sendCode_n2 ?_
  rintro ⟨rep, data, urg, riss⟩ st ⟨henc, hdbnd, hdm, hd34, hu35, hi36⟩
  dsimp only at *
  let pr := handleSend rep data urg riss
  have ⟨hss, hrs, hsgs0⟩ := send_shape rep data urg riss
  have hsle := henc.2.1.sendLen_le
  have hcaple := henc.2.1.sndBufCap_le
  have hnew_le : pr.1.ep.sendBuf.length ≤ bufCap := by
    rcases hss with heq | ⟨heq, hfit⟩
    · rw [show pr.1.ep.sendBuf = _ from heq]; exact hsle
    · rw [show pr.1.ep.sendBuf = _ from heq, List.length_append]; omega
  have hln_le : (sendCd rep pr.1).ln1 ≤ bufCap := by
    unfold sendCd; dsimp only; omega
  have hdln_le : rep.sendBuf.length + (sendCd rep pr.1).ln1 ≤ 2048 := by
    unfold sendCd; dsimp only; unfold bufCap at *; omega
  have hcdok : (sendCd rep pr.1).ok := by
    refine ⟨⟨?_, ?_⟩, ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
    · show 4096 + (sendCd rep pr.1).ln1 ≤ memSz; unfold bufCap at hln_le; unfold memSz; omega
    · show rep.sendBuf.length + (sendCd rep pr.1).ln1 ≤ memSz; unfold memSz; omega
  have hap : (sendCd rep pr.1).apply st.mem = doCopy 4096 rep.sendBuf.length (sendCd rep pr.1).ln1 st.mem := rfl
  have hmem : EpMem ((sendCd rep pr.1).apply st.mem) pr.1.ep := by
    rw [hap]
    have hnd : rep.sendBuf.length ≤ 4096 ∨ 4096 + (sendCd rep pr.1).ln1 ≤ rep.sendBuf.length :=
      Or.inl (by omega)
    refine ⟨?_, ?_⟩
    · rcases hss with heq | ⟨heq, _⟩
      · have hln0 : (sendCd rep pr.1).ln1 = 0 := by
          unfold sendCd; dsimp only; rw [show pr.1.ep.sendBuf = _ from heq]; omega
        rw [hln0, memHas_zero, show pr.1.ep.sendBuf = _ from heq]; exact henc.2.2.1
      · have hlneq : (sendCd rep pr.1).ln1 = data.length := by
          unfold sendCd; dsimp only; rw [show pr.1.ep.sendBuf = _ from heq, List.length_append]; omega
        rw [hlneq, show pr.1.ep.sendBuf = _ from heq]
        have happ := memHas_append (sbase := 4096) (dbase := 0) (off := 0) (ln := data.length)
          (Or.inl (by omega)) (by omega) hdm henc.2.2.1
        simpa using happ
    · rw [show pr.1.ep.recvBuf = _ from hrs]
      exact memHas_frame hnd (Or.inr hdln_le) henc.2.2.2
  have hsgs : ∀ s ∈ pr.1.segs, MemHas ((sendCd rep pr.1).apply st.mem) 6144 s.data := by
    intro s hs; rw [hsgs0 s hs]; exact memHas_nil
  have he := isEp_in (cs := sendCode) henc.1 henc.2.1
  have hdl : IsN (execCode st.regs nin sendCode) nin ⟨34⟩ data.length :=
    ⟨is_exec_in (by decide) hd34, bufCap_lt32 hdbnd⟩
  have hur : Is (execCode st.regs nin sendCode) nin ⟨35⟩ (boolBv urg) := is_exec_in (by decide) hu35
  have his : Is (execCode st.regs nin sendCode) nin ⟨36⟩ (encSeq riss) := is_exec_in (by decide) hi36
  have hres := href_gen rfl hcdok (sp_wrapSend he hdl hur his hdbnd) hmem hsgs
  refine ⟨hres.1, hres.2.1, holdsIdx_getD' hres.2.2.2 (by decide) (by simp) rfl⟩

end TcpImpl
