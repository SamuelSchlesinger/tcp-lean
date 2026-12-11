import TcpImpl.Compile.WrapRecv

set_option autoImplicit false

namespace TcpImpl
open Tcp SeqNum

def dsOf (seg : Segment) : SeqNum := seg.seq.add (if seg.ctl.syn then 1 else 0)

def rawSkip (ep : Endpoint) (seg : Segment) : Nat :=
  if ep.state == .SynSent then 0 else (diff ep.rcvNxt (dsOf seg)).toNat

def segSkip (ep : Endpoint) (seg : Segment) : Nat := min (rawSkip ep seg) seg.data.length

structure BufOk (sb rb : List UInt8) (seg : Segment) (sk : Nat) (pr : ProcessResult) : Prop where
  snd : ∃ k, pr.ep.sendBuf = sb.drop k
  rcv : pr.ep.recvBuf = [] ∨
    ∃ tk, tk ≤ seg.data.length - sk ∧ pr.ep.recvBuf = rb ++ (seg.data.drop sk).take tk
  out : ∀ s ∈ pr.segs, s.data = []

theorem bufOk_unchanged {ep : Endpoint} {seg : Segment} {sk} : BufOk ep.sendBuf ep.recvBuf seg sk { ep } :=
  ⟨⟨0, rfl⟩, Or.inr ⟨0, Nat.zero_le _, by simp⟩, by intro s hs; cases hs⟩

theorem bufOk_closed {sb rb seg sk sigs} :
    BufOk sb rb seg sk { ep := closedEndpoint, signals := sigs } :=
  ⟨⟨sb.length, by simp [closedEndpoint]⟩, Or.inl rfl, by intro s hs; cases hs⟩

theorem bufOk_rstReply {ep : Endpoint} {seg : Segment} {sk} : BufOk ep.sendBuf ep.recvBuf seg sk (rstReply ep seg) := by
  unfold rstReply mkClosedRst
  cases seg.ctl.rst <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases seg.ctl.ack <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      (refine ⟨⟨0, rfl⟩, Or.inr ⟨0, Nat.zero_le _, by simp⟩, ?_⟩; intro s hs; simp at hs; subst hs; rfl)
  · exact bufOk_unchanged

theorem bufOk_btl {ep : Endpoint} {seg : Segment} {sk} : BufOk ep.sendBuf ep.recvBuf seg sk (backToListen ep) := by
  unfold backToListen; dsimp only
  split
  · exact bufOk_closed
  · exact ⟨⟨ep.sendBuf.length, by simp⟩, Or.inl rfl, by intro s hs; cases hs⟩

theorem bufOk_chal {ep : Endpoint} {seg : Segment} {sk} :
    BufOk ep.sendBuf ep.recvBuf seg sk { ep, segs := [mkSeg ep ep.sndNxt { ack := true }] } := by
  refine ⟨⟨0, rfl⟩, Or.inr ⟨0, Nat.zero_le _, by simp⟩, ?_⟩
  intro s hs; simp at hs; subst hs; rfl

theorem bufOk_acknow {sb rb seg sk} {ep' : Endpoint}
    (hs : ∃ k, ep'.sendBuf = sb.drop k) (hr : ep'.recvBuf = rb) :
    BufOk sb rb seg sk { ep := { ep' with ackNow := true } } :=
  ⟨hs, Or.inr ⟨0, Nat.zero_le _, by simp [hr]⟩, by intro s hs; cases hs⟩

-- 678:
theorem urg_bufs (ep seg) :
    (stepUrg ep seg).1.sendBuf = ep.sendBuf ∧ (stepUrg ep seg).1.recvBuf = ep.recvBuf ∧
    (stepUrg ep seg).1.rcvNxt = ep.rcvNxt := by
  rw [stepUrg_eq]; exact ⟨rfl, rfl, rfl⟩

theorem bufOk_678 {sb rb} {ep : Endpoint} {seg : Segment} {fa sk}
    (hsb : ∃ k, ep.sendBuf = sb.drop k) (hrb : ep.recvBuf = rb)
    (hsk : sk = min (diff ep.rcvNxt (dsOf seg)).toNat seg.data.length) :
    BufOk sb rb seg sk (process678 ep seg fa) := by
  unfold process678
  have ⟨hus, hur, hun⟩ := urg_bufs ep seg
  -- do not destruct, just have and use eqs:
  have hst := stepText_eq (stepUrg ep seg).1 seg fa
  have hsf := stepFin_eq (stepText (stepUrg ep seg).1 seg fa).1 seg
    (stepText (stepUrg ep seg).1 seg fa).2 (stepUrg ep seg).2
  change BufOk sb rb seg sk (stepFin (stepText (stepUrg ep seg).1 seg fa).1 seg
    (stepText (stepUrg ep seg).1 seg fa).2 (stepUrg ep seg).2)
  rw [hsf]
  refine ⟨?_, ?_, by intro s hs; cases hs⟩
  · show ∃ k, (stepText (stepUrg ep seg).1 seg fa).1.sendBuf = sb.drop k
    rw [hst]; dsimp only
    generalize (if seg.ctl.syn = true then (1:UInt32) else 0) = soff
    split <;> rw [hus] <;> exact hsb
  · show (stepText (stepUrg ep seg).1 seg fa).1.recvBuf = [] ∨ _
    rw [hst]; dsimp only; simp only [hun, hur]
    have hdso : seg.seq.add (if seg.ctl.syn = true then 1 else 0) = dsOf seg := rfl
    rw [hdso]
    split <;> rename_i hdo
    · right
      have hir : inRange (dsOf seg) ep.rcvNxt (UInt32.ofNat seg.data.length) = true := by
        simp only [Bool.and_eq_true] at hdo; exact hdo.1.2
      have hsklt : (diff ep.rcvNxt (dsOf seg)).toNat < seg.data.length := by
        unfold inRange at hir; unfold diff
        rw [decide_eq_true_eq] at hir
        have hlt32 : (ep.rcvNxt.val - (dsOf seg).val).toNat < (UInt32.ofNat seg.data.length).toNat := hir
        have : (UInt32.ofNat seg.data.length).toNat ≤ seg.data.length := Nat.mod_le _ _
        omega
      have hskeq : sk = (diff ep.rcvNxt (dsOf seg)).toNat := by rw [hsk]; omega
      rw [hrb, hskeq]; dsimp only; exact ⟨_, by omega, rfl⟩
    · exact Or.inr ⟨0, Nat.zero_le _, by simp [hur, hrb]⟩

theorem advance_snd {sb : List UInt8} {ep : Endpoint} {an} (h : ∃ k, ep.sendBuf = sb.drop k) :
    ∃ k, (advanceAck ep an).sendBuf = sb.drop k := by
  rcases h with ⟨k, hk⟩
  unfold advanceAck; dsimp only; rw [hk, List.drop_drop]; exact ⟨_, rfl⟩

theorem advance_rcv (ep an) :
    (advanceAck ep an).recvBuf = ep.recvBuf ∧ (advanceAck ep an).rcvNxt = ep.rcvNxt := ⟨rfl, rfl⟩

theorem forceWnd_bufs (ep sg) :
    (forceWnd ep sg).sendBuf = ep.sendBuf ∧ (forceWnd ep sg).recvBuf = ep.recvBuf ∧
    (forceWnd ep sg).rcvNxt = ep.rcvNxt := ⟨rfl, rfl, rfl⟩

theorem updateWnd_bufs (ep sg) :
    (updateWnd ep sg).sendBuf = ep.sendBuf ∧ (updateWnd ep sg).recvBuf = ep.recvBuf ∧
    (updateWnd ep sg).rcvNxt = ep.rcvNxt := by
  unfold updateWnd; split <;> exact ⟨rfl, rfl, rfl⟩

theorem bufOk_finishAck {sb rb} {ep1 : Endpoint} {seg : Segment} {acc sl sk}
    (hsb : ∃ k, ep1.sendBuf = sb.drop k) (hrb : ep1.recvBuf = rb)
    (hsk : sk = min (diff ep1.rcvNxt (dsOf seg)).toNat seg.data.length) :
    BufOk sb rb seg sk (finishAck ep1 seg acc sl) := by
  unfold finishAck; dsimp only
  split
  · exact bufOk_closed
  · split
    · exact bufOk_678 (ep := { ep1 with state := _ }) hsb hrb hsk
    · exact bufOk_acknow (ep' := { ep1 with state := _ }) hsb hrb

theorem bufOk_addSig {sb rb seg sk pr} (h : BufOk sb rb seg sk pr) :
    BufOk sb rb seg sk { pr with signals := .established :: pr.signals } := ⟨h.1, h.2, h.3⟩

theorem bufOk_processAckOn {ep : Endpoint} {seg : Segment} {acc sl sk}
    (hsk : sk = min (diff ep.rcvNxt (dsOf seg)).toNat seg.data.length) :
    BufOk ep.sendBuf ep.recvBuf seg sk (processAckOn ep seg acc sl) := by
  unfold processAckOn; dsimp only
  split
  · split
    · have hf : BufOk ep.sendBuf ep.recvBuf seg sk
          (finishAck (forceWnd (advanceAck ep seg.ackNum) seg) seg acc sl) :=
        bufOk_finishAck (ep1 := forceWnd (advanceAck ep seg.ackNum) seg) (advance_snd ⟨0, rfl⟩) rfl hsk
      split
      · exact bufOk_addSig hf
      · exact hf
    · exact bufOk_rstReply
  · split
    · exact bufOk_acknow ⟨0, rfl⟩ rfl
    · have hb1 : ∃ k, (if ackNew ep.sndUna seg.ackNum ep.sndNxt = true then advanceAck ep seg.ackNum else ep).sendBuf = ep.sendBuf.drop k := by
        split
        · exact advance_snd ⟨0, rfl⟩
        · exact ⟨0, rfl⟩
      have hr1 : (if ackNew ep.sndUna seg.ackNum ep.sndNxt = true then advanceAck ep seg.ackNum else ep).recvBuf = ep.recvBuf := by
        split <;> rfl
      have hn1 : (if ackNew ep.sndUna seg.ackNum ep.sndNxt = true then advanceAck ep seg.ackNum else ep).rcvNxt = ep.rcvNxt := by
        split <;> rfl
      generalize (if ackNew ep.sndUna seg.ackNum ep.sndNxt = true then advanceAck ep seg.ackNum else ep) = ep1 at hb1 hr1 hn1 ⊢
      refine bufOk_finishAck ?_ ?_ ?_
      · split
        · rw [(updateWnd_bufs _ _).1]; exact hb1
        · exact hb1
      · split
        · rw [(updateWnd_bufs _ _).2.1]; exact hr1
        · exact hr1
      · split
        · rw [(updateWnd_bufs _ _).2.2, hn1]; exact hsk
        · rw [hn1]; exact hsk

theorem bufOk_otherwise {ep : Endpoint} {seg : Segment} {sk}
    (hsk : sk = min (diff ep.rcvNxt (dsOf seg)).toNat seg.data.length) :
    BufOk ep.sendBuf ep.recvBuf seg sk (handleOtherwise ep seg) := by
  unfold handleOtherwise; dsimp only
  generalize segmentAcceptable ep.rcvNxt ep.rcvWnd seg.seq seg.len = acc
  generalize (if (!ep.synAcked) = true then ackNew ep.sndUna seg.ackNum ep.sndNxt else ackIn5961Range ep.sndUna seg.ackNum ep.sndNxt ep.sndMaxWnd) = ag
  split
  · split
    · exact bufOk_unchanged
    · exact bufOk_acknow ⟨0, rfl⟩ rfl
  · split
    · split
      · cases ep.state <;> dsimp only <;>
          repeat (first | exact bufOk_closed | exact bufOk_btl | split)
      · exact bufOk_chal
    · split
      · split
        · exact bufOk_btl
        · exact bufOk_chal
      · split
        · exact bufOk_unchanged
        · exact bufOk_processAckOn hsk

theorem bufOk_listen {ep seg iss sk} :
    BufOk ep.sendBuf ep.recvBuf seg sk (handleListen ep seg iss) := by
  unfold handleListen; dsimp only
  split
  · exact bufOk_unchanged
  · split
    · exact bufOk_rstReply
    · split
      · refine ⟨⟨ep.sendBuf.length, by simp⟩, Or.inl rfl, ?_⟩
        intro s hs; simp at hs; subst hs; rfl
      · exact bufOk_unchanged

theorem bufOk_synSent {ep seg} :
    BufOk ep.sendBuf ep.recvBuf seg 0 (handleSynSent ep seg) := by
  unfold handleSynSent; dsimp only
  split
  · split
    · exact bufOk_unchanged
    · exact bufOk_rstReply
  · split
    · split
      · exact bufOk_closed
      · exact bufOk_unchanged
    · split <;> rename_i hsyn
      · generalize (if seg.ctl.ack = true then seg.ackNum else ep.sndUna) = una
        split
        · refine bufOk_addSig (bufOk_678 (ep := _) ⟨0, rfl⟩ rfl ?_)
          show 0 = min (diff (seg.seq.add 1) (dsOf seg)).toNat seg.data.length
          unfold dsOf; simp [hsyn]
        · refine ⟨⟨0, rfl⟩, Or.inr ⟨0, Nat.zero_le _, by simp⟩, ?_⟩
          intro s hs; simp at hs; subst hs; rfl
      · exact bufOk_unchanged

theorem bufOk_handleSegment (ep : Endpoint) (seg : Segment) (iss : SeqNum) :
    BufOk ep.sendBuf ep.recvBuf seg (segSkip ep seg) (handleSegment ep seg iss) := by
  unfold handleSegment
  split
  · exact bufOk_unchanged
  · split
    · exact bufOk_rstReply
    · cases hst : ep.state <;> dsimp only
      · exact bufOk_rstReply
      · exact bufOk_listen
      · have hsk : segSkip ep seg = 0 := by simp [segSkip, rawSkip, hst]
        rw [hsk]; exact bufOk_synSent
      all_goals (exact bufOk_otherwise (by simp [segSkip, rawSkip, hst]))


def gWrapSeg : WC (List S32) := do
  let res ← gHandleSegment inEp inSeg ⟨53⟩
  let z ← gCnst (encNat 0)
  let sdrop ← gSsub inEp.sendLen res.ep.sendLen
  -- copy 1: so = sdrop, dn = 0, ln = new sendLen.
  let ds ← gAdd inSeg.seq inSeg.syn
  let raw ← gSub inEp.rcvNxt ds
  let iss_ ← gIsState inEp.state .SynSent
  let rs ← gIte iss_ z raw
  let sk ← gMin rs inSeg.dataLen
  let inB ← gCnst (encNat 4096)
  let so2 ← gAdd inB sk
  let recvB ← gCnst (encNat 2048)
  let dn2 ← gAdd recvB inEp.recvLen
  let tk ← gSsub res.ep.recvLen inEp.recvLen
  gAssemble res [z, z, z] [sdrop, z, res.ep.sendLen, so2, dn2, tk]

def segCd (ep : Endpoint) (seg : Segment) (pr : ProcessResult) : CopyDesc :=
  { so1 := ep.sendBuf.length - pr.ep.sendBuf.length, dn1 := 0, ln1 := pr.ep.sendBuf.length,
    so2 := 4096 + segSkip ep seg, dn2 := 2048 + ep.recvBuf.length,
    ln2 := pr.ep.recvBuf.length - ep.recvBuf.length }

theorem sp_wrapSeg {env rep rseg riss}
    (he : IsEp env nin inEp rep) (hs : IsSeg env nin inSeg rseg)
    (hi : Is env nin ⟨53⟩ (encSeq riss)) :
    let pr := handleSegment rep rseg riss
    Sp env nin gWrapSeg (fun outs o1 =>
      AllIs env o1 outs (outVals pr [0#32, 0#32, 0#32] (segCd rep rseg pr).vals) ∧ ResOk pr) := by
  dsimp only
  have _ := he.sendLen; have _ := hs.seq; have _ := is32_of_bool hs.syn; have _ := he.rcvNxt
  have _ := he.state; have _ := hs.dataLen; have _ := he.recvLen
  have hdlle := hs.dataLen_le; have hrlle := he.recvLen_le
  unfold gWrapSeg
  refine sp_bind sp_handleSegment fun res _ _ hres => ?_
  have _ := hres.ep.sendLen; have _ := hres.ep.recvLen
  refine sp_bind (sp_cnstN 0) fun z _ _ hzn => ?_
  refine sp_bind sp_ssubN fun sdrop _ _ hsd => ?_
  sb sp_seqAdd
  refine sp_bind sp_seqDiff fun _ _ _ hdf => ?_
  have _ := isN_of_u32 hdf
  sb (sp_isState .SynSent); sb sp_iteN
  refine sp_bind sp_minN fun sk osk _ hsk_ => ?_
  have hsk : IsN env osk sk (segSkip rep rseg) := hsk_; clear hsk_
  have hskle : segSkip rep rseg ≤ bufCap := by unfold segSkip; omega
  sb (sp_cnstN 4096)
  refine sp_bind (sp_addN (hbnd := by unfold bufCap at hskle; omega)) fun so2 _ _ hso2 => ?_
  sb (sp_cnstN 2048)
  refine sp_bind (sp_addN (hbnd := by unfold bufCap at hrlle; omega)) fun dn2 _ _ hdn2 => ?_
  refine sp_bind sp_ssubN fun tk otk _ htk => ?_
  have hr : IsRes env otk res _ := hres.mono
  have hz : Is env otk z 0#32 := is_mono hzn.1
  exact sp_assemble hr ⟨hz, hz, hz, trivial⟩
    ⟨is_mono hsd.1, hz, is_mono hres.ep.sendLen.1, is_mono hso2.1, is_mono hdn2.1, htk.1, trivial⟩
    (Nat.le_refl _)

def segCode : List UOp := compileTop gWrapSeg
set_option maxRecDepth 200000 in
theorem segCode_n1 : nin ≤ segCode.length := by decide +kernel
set_option maxRecDepth 200000 in
theorem segCode_n2 : segCode.length + nin ≤ nregs := by decide +kernel

structure SegGhost where
  ep : Endpoint
  seg : Segment
  iss : SeqNum

theorem tcp_handle_segment_subroutine_ok (entry cbase : BitVec 64) :
    Specs.Dsl.subroutine_ok (tcpExecLoaded entry cbase segCode) entry
      (tcpExecDslSpec (γ := SegGhost) cbase
        (fun g st => EncodesEp st g.ep ∧ g.seg.data.length ≤ bufCap ∧ MemHas st.mem 4096 g.seg.data ∧
          HoldsIdx st.regs 34 (segVals g.seg) ∧ st.regs 53 = encSeq g.iss)
        (fun g st' => EncodesRes st' (handleSegment g.ep g.seg g.iss))) := by
  refine tcp_exec_subroutine_ok (compileTop_wf _) segCode_n1 segCode_n2 ?_
  rintro ⟨rep, rseg, riss⟩ st ⟨henc, hslle, hdm, hhseg, hi53⟩
  dsimp only at *
  let pr := handleSegment rep rseg riss
  -- get SmallEp pr.ep from sp execution:
  have he := isEp_in (cs := segCode) henc.1 henc.2.1
  have hsi := isSeg_in (cs := segCode) hhseg hslle
  have hii : Is (execCode st.regs nin segCode) nin ⟨53⟩ (encSeq riss) := is_exec_in (by decide) hi53
  have hsp := sp_wrapSeg he hsi hii
  have hrok : ResOk pr := (compileTop_holds_and (outVals_len rfl rfl) hsp).2
  have hsle := henc.2.1.sendLen_le
  have hrlle := henc.2.1.recvLen_le
  have hnsl := hrok.1.sendLen_le
  have hnrl := hrok.1.recvLen_le
  have hskle : segSkip rep rseg ≤ rseg.data.length := Nat.min_le_right _ _
  have ⟨hsnd, hrcv, hout⟩ := bufOk_handleSegment rep rseg riss
  change ∀ s ∈ pr.segs, s.data = [] at hout
  have hsoln2 : segSkip rep rseg + (pr.ep.recvBuf.length - rep.recvBuf.length) ≤ rseg.data.length := by
    rcases hrcv with hr0 | ⟨tk, htkle, heqr⟩
    · rw [show pr.ep.recvBuf = _ from hr0]; simp; omega
    · have : pr.ep.recvBuf.length = rep.recvBuf.length + tk := by
        rw [show pr.ep.recvBuf = _ from heqr]; simp [List.length_append, List.length_take, List.length_drop]; omega
      omega
  have hcdok : (segCd rep rseg pr).ok := by
    unfold CopyDesc.ok CopyOk segCd; dsimp only; unfold memSz
    unfold bufCap at hsle hrlle hnsl hnrl hslle
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hnd1 : 0 ≤ rep.sendBuf.length - pr.ep.sendBuf.length ∨
      rep.sendBuf.length - pr.ep.sendBuf.length + pr.ep.sendBuf.length ≤ 0 := Or.inl (Nat.zero_le _)
  have hdisj1 : 0 + pr.ep.sendBuf.length ≤ 2048 := by unfold bufCap at hnsl; omega
  let m1 := doCopy (rep.sendBuf.length - pr.ep.sendBuf.length) 0 pr.ep.sendBuf.length st.mem
  have hm1_r : MemHas m1 2048 rep.recvBuf := memHas_frame hnd1 (Or.inr hdisj1) henc.2.2.2
  have hm1_i : MemHas m1 4096 rseg.data := memHas_frame hnd1 (Or.inr (by omega)) hdm
  have hm1_s : MemHas m1 0 pr.ep.sendBuf := by
    rcases hsnd with ⟨k, hk⟩
    change pr.ep.sendBuf = rep.sendBuf.drop k at hk
    by_cases hkle : k ≤ rep.sendBuf.length
    · have hll : pr.ep.sendBuf.length = rep.sendBuf.length - k := by rw [hk, List.length_drop]
      have hss : rep.sendBuf.length - pr.ep.sendBuf.length = k := by omega
      unfold m1; rw [hss, hll, hk]
      have hc := memHas_copy (sbase := 0) (dbase := 0) (off := k) (ln := rep.sendBuf.length - k)
        (Or.inl (Nat.zero_le _)) (by omega) henc.2.2.1
      rw [Nat.zero_add] at hc
      have htk : (rep.sendBuf.drop k).take (rep.sendBuf.length - k) = rep.sendBuf.drop k :=
        List.take_of_length_le (by rw [List.length_drop]; omega)
      rw [htk] at hc; exact hc
    · have hem : pr.ep.sendBuf = [] := by rw [hk]; exact List.drop_eq_nil_of_le (by omega)
      rw [hem]; exact memHas_nil
  have hmem : EpMem ((segCd rep rseg pr).apply st.mem) pr.ep := by
    have hap : (segCd rep rseg pr).apply st.mem =
        doCopy (4096 + segSkip rep rseg) (2048 + rep.recvBuf.length)
          (pr.ep.recvBuf.length - rep.recvBuf.length) m1 := rfl
    rw [hap]
    have hnd2 : 2048 + rep.recvBuf.length ≤ 4096 + segSkip rep rseg ∨
        4096 + segSkip rep rseg + (pr.ep.recvBuf.length - rep.recvBuf.length) ≤ 2048 + rep.recvBuf.length := by
      left; unfold bufCap at hrlle; omega
    refine ⟨memHas_frame hnd2 (Or.inl (by unfold bufCap at hnsl; omega)) hm1_s, ?_⟩
    rcases hrcv with hr0 | ⟨tk, htkle, heqr⟩
    · rw [show pr.ep.recvBuf = _ from hr0]; exact memHas_nil
    · have hrll : pr.ep.recvBuf.length = rep.recvBuf.length + tk := by
        rw [show pr.ep.recvBuf = _ from heqr]; simp [List.length_append, List.length_take, List.length_drop]; omega
      have hsub : pr.ep.recvBuf.length - rep.recvBuf.length = tk := by omega
      rw [hsub, show pr.ep.recvBuf = _ from heqr]
      exact memHas_append (Or.inl (by unfold bufCap at hrlle; omega)) (by omega) hm1_i hm1_r
  have hsgs : ∀ s ∈ pr.segs, MemHas ((segCd rep rseg pr).apply st.mem) 6144 s.data := by
    intro s hs; rw [hout s hs]; exact memHas_nil
  have hres := href_gen rfl hcdok hsp hmem hsgs
  exact ⟨hres.1, hres.2.1⟩


end TcpImpl
