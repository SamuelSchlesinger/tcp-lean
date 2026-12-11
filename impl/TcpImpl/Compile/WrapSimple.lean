import TcpImpl.Compile.Top
import TcpImpl.Bridge

set_option autoImplicit false

namespace TcpImpl
open Tcp SeqNum

def gWrapNoCopy (body : WC SCRes) : WC (List S32) := do
  let cr ← body
  let z ← gCnst 0#32
  gAssemble cr.res [cr.err, z, z] [z, z, z, z, z, z]

def noCopyOut (pr : ProcessResult × TcpResult Unit) : List BV :=
  outVals pr.1 [encRU pr.2, 0#32, 0#32] [0#32, 0#32, 0#32, 0#32, 0#32, 0#32]

theorem noCopyOut_len (pr : ProcessResult × TcpResult Unit) : (noCopyOut pr).length = nin :=
  outVals_len rfl rfl

theorem sp_wrapNoCopy {env body pr}
    (hbody : Sp env nin body (fun r o1 => IsCRes env o1 r pr)) :
    Sp env nin (gWrapNoCopy body) (fun outs o1 => AllIs env o1 outs (noCopyOut pr) ∧ ResOk pr.1) := by
  unfold gWrapNoCopy
  refine sp_bind hbody fun cr _ _ hcr => ?_
  refine sp_bind sp_cnst fun z oz _ hz => ?_
  have hr : IsRes env oz cr.res pr.1 := hcr.1.mono
  have her : Is env oz cr.err (encRU pr.2) := is_mono hcr.2
  exact sp_assemble hr ⟨her, hz, hz, trivial⟩ ⟨hz, hz, hz, hz, hz, hz, trivial⟩ (Nat.le_refl _)

def EncodesRes (st : VState) (pr : ProcessResult) : Prop :=
  EncodesEp st pr.ep ∧ HoldsIdx st.regs 34 (segsVals pr.segs) ∧ HoldsIdx st.regs 54 (sigsVals pr.signals) ∧
  (∀ s ∈ pr.segs, MemHas st.mem 6144 s.data) ∧ ResOk pr

def EncodesCRes (st : VState) (pr : ProcessResult × TcpResult Unit) : Prop :=
  EncodesRes st pr.1 ∧ st.regs 60 = encRU pr.2

theorem zero_toNat32 : (0#32 : BV).toNat = 0 := rfl

theorem href_noCopy (body : WC SCRes) (pr : ProcessResult × TcpResult Unit) (st : VState)
    (hbody : Sp (execCode st.regs nin (compileTop (gWrapNoCopy body))) nin body
      (fun r o1 => IsCRes (execCode st.regs nin (compileTop (gWrapNoCopy body))) o1 r pr))
    (hmem : EpMem st.mem pr.1.ep)
    (hnd : ∀ s ∈ pr.1.segs, s.data = []) :
    let cs := compileTop (gWrapNoCopy body)
    CopiesOk (writeback cs.length (execCode st.regs nin cs)) ∧ EncodesCRes (execVm cs st) pr := by
  dsimp only
  let cs := compileTop (gWrapNoCopy body)
  have ⟨hhold, hrok⟩ := compileTop_holds_and (noCopyOut_len pr) (sp_wrapNoCopy hbody)
  have ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩ := outVals_copies rfl hhold
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · rw [hc0, hc2, zero_toNat32]; exact Nat.zero_le _
  · rw [hc1, hc2, zero_toNat32]; exact Nat.zero_le _
  · rw [hc3, hc5, zero_toNat32]; exact Nat.zero_le _
  · rw [hc4, hc5, zero_toNat32]; exact Nat.zero_le _
  · have hm : (execVm cs st).mem = st.mem := by
      show doCopy _ _ _ (doCopy _ _ _ st.mem) = st.mem
      rw [hc2, hc5, zero_toNat32, memHas_zero, memHas_zero]
    have hr : (execVm cs st).regs = writeback cs.length (execCode st.regs nin cs) := rfl
    refine ⟨⟨⟨hr ▸ outVals_ep hhold, hrok.1, hm ▸ hmem⟩,
      hr ▸ outVals_segs hhold, hr ▸ outVals_sigs hhold, fun s hs => ?_, hrok⟩, ?_⟩
    · rw [hnd s hs]; exact memHas_nil
    · rw [hr]
      exact holdsIdx_getD' (outVals_extra hhold) (by decide) (by simp) rfl

def abortCode : List UOp := compileTop (gWrapNoCopy (gHandleAbort inEp))

set_option maxRecDepth 200000 in
theorem abortCode_n1 : nin ≤ abortCode.length := by decide +kernel
set_option maxRecDepth 200000 in
theorem abortCode_n2 : abortCode.length + nin ≤ nregs := by decide +kernel

theorem mem_keep_or_empty {mem : Nat → BitVec 8} {old new : Endpoint} (hm : EpMem mem old)
    (hs : new.sendBuf = old.sendBuf ∨ new.sendBuf = [])
    (hr : new.recvBuf = old.recvBuf ∨ new.recvBuf = []) : EpMem mem new := by
  refine ⟨?_, ?_⟩
  · rcases hs with h | h <;> rw [h]
    · exact hm.1
    · exact memHas_nil
  · rcases hr with h | h <;> rw [h]
    · exact hm.2
    · exact memHas_nil

theorem tcp_abort_subroutine_ok (entry cbase : BitVec 64) :
    Specs.Dsl.subroutine_ok (tcpExecLoaded entry cbase abortCode) entry
      (tcpExecDslSpec (γ := Endpoint) cbase
        (fun ep st => EncodesEp st ep)
        (fun ep st' => EncodesCRes st' (handleAbort ep))) := by
  refine tcp_exec_subroutine_ok (compileTop_wf _) abortCode_n1 abortCode_n2 fun rep st henc => ?_
  have _ : IsEp (execCode st.regs nin abortCode) nin inEp rep := isEp_in henc.1 henc.2.1
  refine href_noCopy _ (handleAbort rep) st sp_handleAbort ?_ ?_
  · refine mem_keep_or_empty henc.2.2 ?_ ?_ <;>
      (unfold handleAbort; cases rep.state <;> first | exact Or.inl rfl | exact Or.inr rfl)
  · intro s hs; unfold handleAbort at hs
    revert hs; cases rep.state <;> intro hs <;> simp at hs <;> subst hs <;> rfl



def closeCode : List UOp := compileTop (gWrapNoCopy (gHandleClose inEp))

set_option maxRecDepth 200000 in
theorem closeCode_n1 : nin ≤ closeCode.length := by decide +kernel
set_option maxRecDepth 200000 in
theorem closeCode_n2 : closeCode.length + nin ≤ nregs := by decide +kernel

theorem tcp_close_subroutine_ok (entry cbase : BitVec 64) :
    Specs.Dsl.subroutine_ok (tcpExecLoaded entry cbase closeCode) entry
      (tcpExecDslSpec (γ := Endpoint) cbase
        (fun ep st => EncodesEp st ep)
        (fun ep st' => EncodesCRes st' (closeRes ep))) := by
  refine tcp_exec_subroutine_ok (compileTop_wf _) closeCode_n1 closeCode_n2 fun rep st henc => ?_
  have _ : IsEp (execCode st.regs nin closeCode) nin inEp rep := isEp_in henc.1 henc.2.1
  refine href_noCopy _ (closeRes rep) st sp_handleClose ?_ (by intro s hs; cases hs)
  refine mem_keep_or_empty henc.2.2 ?_ ?_ <;>
    (unfold closeRes handleClose; cases rep.state <;>
      repeat (first | exact Or.inl rfl | exact Or.inr rfl | split))

-- open inputs: cfg/mode packed starting at 34 (10 words), iss at 44.
def inOpenArgs : SOpenArgs where
  la := ⟨34⟩; lp := ⟨35⟩; rmss := ⟨36⟩; scap := ⟨37⟩; rcap := ⟨38⟩
  nag := ⟨39⟩; isAct := ⟨40⟩; hasRem := ⟨41⟩; ra := ⟨42⟩; rp := ⟨43⟩

def openVals (cfg : OpenConfig) (mode : OpenMode) (iss : SeqNum) : List BV := [
  encU32 cfg.localAddr, encU16 cfg.localPort, encU16 cfg.rcvMss, encNat cfg.sndBufCap,
  encU16 cfg.rcvBufCap, boolBv cfg.nagle, boolBv (modeActive mode), boolBv (modeHasRem mode),
  encU32 (modeAddr mode), encU16 (modePort mode), encSeq iss]

theorem openVals_len (cfg mode iss) : (openVals cfg mode iss).length = 11 := rfl

structure SmallCfg (cfg : OpenConfig) : Prop where
  scap_le : cfg.sndBufCap ≤ bufCap
  rcap_le : cfg.rcvBufCap.toNat ≤ bufCap

theorem isOpen_in {regs cs cfg mode iss} (hh : HoldsIdx regs 34 (openVals cfg mode iss)) (hsc : SmallCfg cfg) :
    IsOpenArgs (execCode regs nin cs) nin inOpenArgs cfg mode ∧
    Is (execCode regs nin cs) nin ⟨44⟩ (encSeq iss) := by
  refine ⟨⟨?_, ?_, ?_, ⟨?_, bufCap_lt32 hsc.scap_le⟩, hsc.scap_le, ?_, hsc.rcap_le, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    exact is_exec_in (by decide) (holdsIdx_getD' hh (by decide) (by rw [openVals_len]; decide) rfl)

def openCode : List UOp := compileTop (gWrapNoCopy (gHandleOpen inEp inOpenArgs ⟨44⟩))

set_option maxRecDepth 200000 in
theorem openCode_n1 : nin ≤ openCode.length := by decide +kernel
set_option maxRecDepth 200000 in
theorem openCode_n2 : openCode.length + nin ≤ nregs := by decide +kernel

structure OpenGhost where
  ep : Endpoint
  cfg : OpenConfig
  mode : OpenMode
  iss : SeqNum

theorem tcp_open_subroutine_ok (entry cbase : BitVec 64) :
    Specs.Dsl.subroutine_ok (tcpExecLoaded entry cbase openCode) entry
      (tcpExecDslSpec (γ := OpenGhost) cbase
        (fun g st => EncodesEp st g.ep ∧ HoldsIdx st.regs 34 (openVals g.cfg g.mode g.iss) ∧ SmallCfg g.cfg)
        (fun g st' => EncodesCRes st' (handleOpen g.ep g.cfg g.mode g.iss))) := by
  refine tcp_exec_subroutine_ok (compileTop_wf _) openCode_n1 openCode_n2 ?_
  rintro ⟨rep, cfg, mode, riss⟩ st ⟨henc, hho, hsc⟩
  have _ : IsEp (execCode st.regs nin openCode) nin inEp rep := isEp_in henc.1 henc.2.1
  have ⟨_, _⟩ := isOpen_in (cs := openCode) hho hsc
  refine href_noCopy _ (handleOpen rep cfg mode riss) st sp_handleOpen ?_ ?_
  · refine mem_keep_or_empty henc.2.2 ?_ ?_ <;>
      (unfold handleOpen; dsimp only
       split
       · exact Or.inl rfl
       · cases rep.state <;> cases mode <;>
           repeat (first | exact Or.inl rfl | exact Or.inr rfl | split))
  · intro s hs; unfold handleOpen at hs; dsimp only at hs
    split at hs
    · cases hs
    · revert hs; cases rep.state <;> cases mode <;> intro hs <;> dsimp only at hs <;> (try split at hs) <;>
        simp at hs <;> subst hs <;> rfl


theorem encNat_toNat_mem {n : Nat} (hn : n ≤ memSz) : (encNat n).toNat = n := by
  simp [encNat, Nat.mod_eq_of_lt (by unfold memSz at hn; omega : n < 2 ^ 32)]

structure CopyDesc where
  so1 : Nat := 0
  dn1 : Nat := 0
  ln1 : Nat := 0
  so2 : Nat := 0
  dn2 : Nat := 0
  ln2 : Nat := 0

def CopyDesc.ok (cd : CopyDesc) : Prop := CopyOk cd.so1 cd.dn1 cd.ln1 ∧ CopyOk cd.so2 cd.dn2 cd.ln2

def CopyDesc.vals (cd : CopyDesc) : List BV :=
  [encNat cd.so1, encNat cd.dn1, encNat cd.ln1, encNat cd.so2, encNat cd.dn2, encNat cd.ln2]

def CopyDesc.apply (cd : CopyDesc) (mem : Nat → BitVec 8) : Nat → BitVec 8 :=
  doCopy cd.so2 cd.dn2 cd.ln2 (doCopy cd.so1 cd.dn1 cd.ln1 mem)

theorem href_gen {body : WC (List S32)} {pr : ProcessResult} {vex : List BV} {cd : CopyDesc} {st : VState}
    (hve : vex.length = 3) (hok : cd.ok)
    (hsp : Sp (execCode st.regs nin (compileTop body)) nin body
      (fun outs o1 => AllIs (execCode st.regs nin (compileTop body)) o1 outs (outVals pr vex cd.vals) ∧ ResOk pr))
    (hmem : EpMem (cd.apply st.mem) pr.ep)
    (hsgs : ∀ s ∈ pr.segs, MemHas (cd.apply st.mem) 6144 s.data) :
    let cs := compileTop body
    CopiesOk (writeback cs.length (execCode st.regs nin cs)) ∧
      EncodesRes (execVm cs st) pr ∧ (execVm cs st).mem = cd.apply st.mem ∧ HoldsIdx (execVm cs st).regs 60 vex := by
  dsimp only
  let cs := compileTop body
  have ⟨hhold, hrok⟩ := compileTop_holds_and (outVals_len hve rfl) hsp
  have ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩ := outVals_copies hve hhold
  have hb0 := hok.1.1; have hb1 := hok.1.2; have hb2 := hok.2.1; have hb3 := hok.2.2
  have hn0 := encNat_toNat_mem (by omega : cd.so1 ≤ memSz)
  have hn1 := encNat_toNat_mem (by omega : cd.dn1 ≤ memSz)
  have hn2 := encNat_toNat_mem (by omega : cd.ln1 ≤ memSz)
  have hn3 := encNat_toNat_mem (by omega : cd.so2 ≤ memSz)
  have hn4 := encNat_toNat_mem (by omega : cd.dn2 ≤ memSz)
  have hn5 := encNat_toNat_mem (by omega : cd.ln2 ≤ memSz)
  have hm : (execVm cs st).mem = cd.apply st.mem := by
    show doCopy _ _ _ (doCopy _ _ _ st.mem) = cd.apply st.mem
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hn0, hn1, hn2, hn3, hn4, hn5]; rfl
  refine ⟨?_, ?_, hm, outVals_extra hhold⟩
  · unfold CopiesOk; rw [hc0, hc1, hc2, hc3, hc4, hc5, hn0, hn1, hn2, hn3, hn4, hn5]; exact hok
  · have hr : (execVm cs st).regs = writeback cs.length (execCode st.regs nin cs) := rfl
    exact ⟨⟨hr ▸ outVals_ep hhold, hrok.1, hm ▸ hmem⟩,
      hr ▸ outVals_segs hhold, hr ▸ outVals_sigs hhold, hm ▸ hsgs, hrok⟩


def gWrapPoll : WC (List S32) := do
  let res ← gPoll inEp
  let infl ← gSub inEp.sndNxt inEp.sndUna
  let so ← gNot inEp.synAcked
  let ds ← gSsub infl so
  let off ← gMin ds inEp.sendLen
  let z ← gCnst 0#32
  let ln ← gIte res.segs.present res.segs.seg.dataLen z
  let outB ← gCnst (encNat 6144)
  gAssemble res [z, z, z] [off, outB, ln, z, z, z]

def pollCd (ep : Endpoint) : CopyDesc :=
  let ds := (diff ep.sndNxt ep.sndUna).toNat - if (!ep.synAcked) = true then 1 else 0
  let off := min ds ep.sendBuf.length
  let ln := match (pollRes ep).segs with | [s] => s.data.length | _ => 0
  { so1 := off, dn1 := 6144, ln1 := ln }

theorem sp_wrapPoll {env rep} (he : IsEp env nin inEp rep) :
    Sp env nin gWrapPoll (fun outs o1 =>
      AllIs env o1 outs (outVals (pollRes rep) [0#32, 0#32, 0#32] (pollCd rep).vals) ∧ ResOk (pollRes rep)) := by
  have _ := he.sndNxt; have _ := he.sndUna; have _ := he.synAcked; have _ := he.sendLen
  unfold gWrapPoll
  refine sp_bind sp_poll fun res _ _ hres => ?_
  refine sp_bind sp_seqDiff fun _ _ _ hdf => ?_
  have _ := isN_of_u32 hdf
  refine sp_bind sp_not fun _ _ _ hso => ?_
  have _ := isN_of_bool hso
  sb sp_ssubN
  refine sp_bind sp_minN fun off _ _ hoff => ?_
  refine sp_bind (sp_cnstN 0) fun z oz _ hzn => ?_
  rcases hres.segs with ⟨bp, sg, hbp, hsg, heqs⟩
  have _ := hsg.dataLen
  refine sp_bind sp_iteN fun ln _ _ hln => ?_
  refine sp_bind (sp_cnstN 6144) fun outB oob _ hob => ?_
  have hln_eq : (if bp = true then sg.data.length else 0) = (pollCd rep).ln1 := by
    unfold pollCd; dsimp only; rw [heqs]; cases bp <;> rfl
  rw [hln_eq] at hln
  have hr : IsRes env oob res (pollRes rep) := hres.mono
  have hz : Is env oob z 0#32 := is_mono hzn.1
  exact sp_assemble hr ⟨hz, hz, hz, trivial⟩
    ⟨is_mono hoff.1, hob.1, is_mono hln.1, hz, hz, hz, trivial⟩ (Nat.le_refl _)

theorem mkSeg_data (ep seq ctl data mss) : (mkSeg ep seq ctl data mss).data = data := rfl

theorem poll_shape (ep : Endpoint) :
    let ni := (diff ep.sndNxt ep.sndUna).toNat
    let nso := if ep.synAcked then 0 else 1
    let da := pollDataAmt ep ni nso
    (pollRes ep).ep.sendBuf = ep.sendBuf ∧ (pollRes ep).ep.recvBuf = ep.recvBuf ∧
    ((pollRes ep).segs = [] ∨
     (∃ s, (pollRes ep).segs = [s] ∧ s.data = []) ∨
     (∃ s, (pollRes ep).segs = [s] ∧ s.data = (ep.sendBuf.drop (ni - nso)).take da)) := by
  unfold pollRes
  cases ho : pollOutput ep
  · refine ⟨rfl, rfl, Or.inl rfl⟩
  · unfold pollOutput at ho; dsimp only at ho ⊢
    generalize (if ep.synAcked = true then 0 else 1) = nso at ho ⊢
    split at ho
    · cases ho
    · split at ho
      · cases ho
      · split at ho
        · cases ho; exact ⟨rfl, rfl, Or.inr (Or.inr ⟨_, rfl, rfl⟩)⟩
        · split at ho
          · cases ho; exact ⟨rfl, rfl, Or.inr (Or.inl ⟨_, rfl, rfl⟩)⟩
          · cases ho

theorem poll_cd_props (ep : Endpoint) :
    (pollCd ep).so1 + (pollCd ep).ln1 ≤ ep.sendBuf.length ∧
    ∀ s ∈ (pollRes ep).segs, s.data = (ep.sendBuf.drop (pollCd ep).so1).take (pollCd ep).ln1 := by
  have hso_eq : (if (!ep.synAcked) = true then 1 else 0) = if ep.synAcked then 0 else 1 := by
    cases ep.synAcked <;> rfl
  have huns := pollDataAmt_le_unsent ep (diff ep.sndNxt ep.sndUna).toNat (if ep.synAcked then 0 else 1)
  have hsh := (poll_shape ep).2.2
  unfold pollCd; dsimp only at hsh ⊢; rw [hso_eq]
  rcases hsh with he | ⟨s0, he, hd⟩ | ⟨s0, he, hd⟩
  · simp [he]; omega
  · refine ⟨by simp [he, hd]; omega, fun s hs => ?_⟩
    rw [he] at hs ⊢; simp at hs; subst hs; simp [hd]
  · have hlen : s0.data.length = pollDataAmt ep (diff ep.sndNxt ep.sndUna).toNat (if ep.synAcked then 0 else 1) := by
      rw [hd]; simp [List.length_take, List.length_drop]; omega
    refine ⟨by simp [he, hlen]; omega, fun s hs => ?_⟩
    rw [he] at hs ⊢; simp at hs; subst hs; simp only [hlen]
    rw [hd]
    generalize (diff ep.sndNxt ep.sndUna).toNat - (if ep.synAcked = true then 0 else 1) = ds at huns ⊢
    generalize pollDataAmt ep _ _ = da at huns ⊢
    by_cases hle : ds ≤ ep.sendBuf.length
    · have : min ds ep.sendBuf.length = ds := by omega
      rw [this]
    · have : da = 0 := by omega
      simp [this]

theorem copyOut_frame_ep {so ln : Nat} {mem : Nat → BitVec 8} {ep : Endpoint}
    (hso : so + ln ≤ 2048) (hsm : SmallEp ep) (hm : EpMem mem ep) :
    EpMem (doCopy so 6144 ln mem) ep := by
  have hsl := hsm.sendLen_le; have hrl := hsm.recvLen_le; unfold bufCap at hsl hrl
  refine ⟨memHas_frame (Or.inr (by omega)) (Or.inl (by omega)) hm.1,
          memHas_frame (Or.inr (by omega)) (Or.inl (by omega)) hm.2⟩

def pollCode : List UOp := compileTop gWrapPoll
set_option maxRecDepth 200000 in
theorem pollCode_n1 : nin ≤ pollCode.length := by decide +kernel
set_option maxRecDepth 200000 in
theorem pollCode_n2 : pollCode.length + nin ≤ nregs := by decide +kernel

theorem tcp_poll_subroutine_ok (entry cbase : BitVec 64) :
    Specs.Dsl.subroutine_ok (tcpExecLoaded entry cbase pollCode) entry
      (tcpExecDslSpec (γ := Endpoint) cbase
        (fun ep st => EncodesEp st ep)
        (fun ep st' => EncodesRes st' (pollRes ep))) := by
  refine tcp_exec_subroutine_ok (compileTop_wf _) pollCode_n1 pollCode_n2 fun rep st henc => ?_
  have ⟨hsoln, hsd⟩ := poll_cd_props rep
  have hsle := henc.2.1.sendLen_le
  have h2048 : (pollCd rep).so1 + (pollCd rep).ln1 ≤ 2048 := by unfold bufCap at hsle; omega
  have hcdok : (pollCd rep).ok := by
    refine ⟨⟨?_, ?_⟩, ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
    · show (pollCd rep).so1 + (pollCd rep).ln1 ≤ memSz; unfold memSz; omega
    · show 6144 + (pollCd rep).ln1 ≤ memSz; unfold memSz; omega
  have hap : (pollCd rep).apply st.mem = doCopy (pollCd rep).so1 6144 (pollCd rep).ln1 st.mem := rfl
  have hmem : EpMem ((pollCd rep).apply st.mem) (pollRes rep).ep := by
    rw [hap]
    exact mem_keep_or_empty (copyOut_frame_ep h2048 henc.2.1 henc.2.2)
      (Or.inl (poll_shape rep).1) (Or.inl (poll_shape rep).2.1)
  have hsgs : ∀ s ∈ (pollRes rep).segs, MemHas ((pollCd rep).apply st.mem) 6144 s.data := by
    intro s hs; rw [hsd s hs, hap]
    have hcp := memHas_copy (sbase := 0) (dbase := 6144) (off := (pollCd rep).so1) (ln := (pollCd rep).ln1)
      (Or.inr (by omega)) hsoln henc.2.2.1
    rw [Nat.zero_add] at hcp; exact hcp
  have hres := href_gen rfl hcdok (sp_wrapPoll (isEp_in henc.1 henc.2.1)) hmem hsgs
  exact ⟨hres.1, hres.2.1⟩

end TcpImpl
