/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

public import VerifiedLibraries.Mallocng.Proofs.ReallocMremapA

/-!
# `__libc_realloc` `MMAP_SC` Shared Commit Block (`ReallocMremapB`)

Verifies `libc_reallocAtom` `+0x35c .. +0x3d0 -> +0x294` (`step_realloc_mremap_commit_35c`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 3. Shared Commit Block `+0x35c .. +0x3d0 -> +0x294` -/

private theorem step_realloc_mremap_slack_398 {onExit : ProcessOutcome → Prop}
    {ctx R398 : SepProp} {Post : BitVec 64 → SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb1 : MachineRegs}
    {newPtr pEndNew newEndAll : BitVec 64} {newRemSlack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hf1 : ReallocFrame rb0 rb1)
    (hx20 : rb1.x20 = newPtr)
    (hx21 : rb1.x21 = BitVec.ofNat 64 newRemSlack)
    (hx26 : rb1.x26 = newEndAll)
    (hnr_pos : 1 ≤ newRemSlack) (hnr_lt : newRemSlack < 4096)
    (hpEndNew_sub : newEndAll - BitVec.ofNat 64 newRemSlack = pEndNew)
    (_hpEndNew_bnd1 : pEndNew.toNat + 1 ≤ 2 ^ 64)
    (_hse_ge5 : 5 ≤ newEndAll.toNat)
    (_hse_al4 : (newEndAll - 4#64).toNat % 4 = 0)
    (_hse_bnd4 : (newEndAll - 4#64).toNat + 4 ≤ 2 ^ 64)
    (_hse_bnd5 : (newEndAll - 5#64).toNat + 1 ≤ 2 ^ 64)
    (hjoin_3b8 : ∀ rb2 : MachineRegs,
      ReallocFrame rb0 rb2 → rb2.x20 = newPtr →
      BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb2.x24 + 0#32)) =
        Pure.ibHdrByte 0 newRemSlack →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x3b8#64)
        (ctx ∗ regsOwn rb2 ∗ activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗ R398) Post) :
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x398#64)
      (ctx ∗ regsOwn rb1 ∗ ptsToUninit pEndNew newRemSlack ∗ R398) Post := by
  have htr_nr : BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack) = BitVec.ofNat 32 newRemSlack := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have haddr_strb : newEndAll +
      BitVec.signExtend 64 (BitVec.truncate 32 0#64 - BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) = pEndNew := by
    change newEndAll + ((0#32 - BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)).signExtend 64) = pEndNew
    rw [htr_nr, neg32_sxtw_mremap hnr_pos hnr_lt, hpEndNew_sub]
  have htoInt_nr : (BitVec.ofNat 32 newRemSlack).toInt = ((newRemSlack : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp [Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32), show 2 * newRemSlack < 2 ^ 32 by omega]
  have hu_split : ptsToUninit pEndNew newRemSlack =
      (ptsToUninit pEndNew 1 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) := by
    conv => lhs; rw [show newRemSlack = 1 + (newRemSlack - 1) by omega]
    rw [ptsToUninit_add (by omega)]
  have hregs1 : regsOwn rb1 = regsOwn {
      rb1 with x20 := newPtr, x21 := BitVec.ofNat 64 newRemSlack, x26 := newEndAll } := by
    congr 1; rw [AtomSep.MachineRegs.eta_eq rb1, hx20, hx21, hx26]
  rw [hregs1, hu_split]; sym_steps 3; rw [← haddr_strb]; sym_step; rw [haddr_strb]
  sym_branch hble4
  · -- `b.le 0x3b8` taken (`1 ≤ newRemSlack ≤ 4`):
    have hnr4 : newRemSlack ≤ 4 := by
      have hsle : (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)).sle 4#32 = true := hble4
      rw [htr_nr, BitVec.sle_eq_decide, decide_eq_true_iff, htoInt_nr] at hsle
      change (((newRemSlack : Nat) : Int) ≤ 4) at hsle; omega
    refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
    have hf2 : ReallocFrame rb0 rb2 :=
      ReallocFrame.of_simd_eq hf1 (by rw [hrb2]; exact hf1.sp_eq)
        (by rw [hrb2]; exact hf1.x27_eq) (by rw [hrb2]; exact hf1.x28_eq) (by rw [hrb2])
    have hsuf_eq : (ptsTo pEndNew .full [0#8] ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) =
        activeSlotSuffixSep pEndNew newEndAll newRemSlack := by
      unfold activeSlotSuffixSep; simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), hnr4]
    have hw24 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb2.x24 + 0#32)) =
        Pure.ibHdrByte 0 newRemSlack := by
      rw [hrb2, htr_nr]
      simpa [BitVec.truncate, BitVec.zeroExtend] using ubfiz32_mremap_le4 hnr_pos hnr4
    refine Reaches.mono_pre ?_ (hjoin_3b8 rb2 hf2 (by rw [hrb2]) hw24)
    rw [← hsuf_eq]; sep_frame
  · -- `b.le 0x3b8` not taken (`5 ≤ newRemSlack < 4096`):
    have hnr5_ge : 5 ≤ newRemSlack := by
      have hnsle : (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)).sle 4#32 = false := hble4
      rw [htr_nr, BitVec.sle_eq_decide, decide_eq_false_iff_not, htoInt_nr] at hnsle
      change ¬(((newRemSlack : Nat) : Int) ≤ 4) at hnsle; omega
    have hsplit5_join : ∀ v : BitVec 32,
        (ptsTo (newEndAll - 5#64) .full [0#8] ∗ ptsTo (newEndAll - 4#64) .full (leBytes32 v)) =
        ptsTo (newEndAll - 5#64) .full ([0#8] ++ leBytes32 v) := by
      intro v
      have hsub4 : newEndAll - 4#64 = (newEndAll - 5#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length := by
        dsimp only [List.length]; exact (sub5_add1_eq_sub4 newEndAll).symm
      rw [hsub4]; exact (ptsTo_append (by simp)).symm
    have hw24_ge5 : BitVec.truncate 8 (BitVec.zeroExtend 64 (0xa0#32 + 0#32)) =
        Pure.ibHdrByte 0 newRemSlack := by
      unfold Pure.ibHdrByte Pure.ibHdrTag5
      simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), show ¬(newRemSlack ≤ 4) by omega]
    by_cases hnr_eq5 : newRemSlack = 5
    · have hp5 : pEndNew = newEndAll - 5#64 := by rw [← hpEndNew_sub, hnr_eq5]
      have hu4 : ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) = ptsToUninit (newEndAll - 4#64) 4 := by
        rw [hp5, sub5_add1_eq_sub4 newEndAll, hnr_eq5]
      rw [hu4, hp5]; sym_steps 3
      refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
      have hf2 : ReallocFrame rb0 rb2 :=
        ReallocFrame.of_simd_eq hf1 (by rw [hrb2]; exact hf1.sp_eq)
          (by rw [hrb2]; exact hf1.x27_eq) (by rw [hrb2]; exact hf1.x28_eq) (by rw [hrb2])
      have hsuf_eq : ptsTo (newEndAll - 5#64) .full ([0#8] ++ leBytes32 (BitVec.ofNat 32 5)) =
          activeSlotSuffixSep pEndNew newEndAll 5 := by unfold activeSlotSuffixSep; simp
      refine Reaches.mono_pre ?_ (hjoin_3b8 rb2 hf2 (by rw [hrb2]) (by rw [hrb2]; exact hw24_ge5))
      rw [htr_nr, hnr_eq5, ← hsuf_eq, ← hsplit5_join]; sep_frame
    · have hu6 : ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) =
          (ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
           ptsToUninit (newEndAll - 5#64) 1 ∗ ptsToUninit (newEndAll - 4#64) 4) := by
        conv => lhs; rw [show newRemSlack - 1 = (newRemSlack - 6) + (1 + 4) by omega]
        rw [ptsToUninit_add (by omega), ptsToUninit_add (by decide)]
        have ha_s5 : (pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6) = newEndAll - 5#64 := by
          rw [← hpEndNew_sub]; exact sub_add1_add_sub6_eq_sub5 (by omega)
        change (ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
          (ptsToUninit ((pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6)) 1 ∗
           ptsToUninit (((pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6)) + 1#64) 4)) = _
        rw [ha_s5, sub5_add1_eq_sub4 newEndAll]
      rw [hu6]; sym_steps 3
      refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
      have hf2 : ReallocFrame rb0 rb2 :=
        ReallocFrame.of_simd_eq hf1 (by rw [hrb2]; exact hf1.sp_eq)
          (by rw [hrb2]; exact hf1.x27_eq) (by rw [hrb2]; exact hf1.x28_eq) (by rw [hrb2])
      have hsuf_eq :
          (ptsTo pEndNew .full [0#8] ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
            ptsTo (newEndAll - 5#64) .full ([0#8] ++ leBytes32 (BitVec.ofNat 32 newRemSlack))) =
          activeSlotSuffixSep pEndNew newEndAll newRemSlack := by
        unfold activeSlotSuffixSep
        simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), show ¬(newRemSlack ≤ 4) by omega, beq_false_of_ne hnr_eq5]
      refine Reaches.mono_pre ?_ (hjoin_3b8 rb2 hf2 (by rw [hrb2]) (by rw [hrb2]; exact hw24_ge5))
      rw [htr_nr, ← hsuf_eq, ← hsplit5_join]; sep_frame

theorem step_realloc_mremap_commit_35c_p_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : HeapStatePred} {γ : GName} {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {physRem slotsRem physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos allocId oldReq newReq off newPages : Nat}
    {ptr newBase : BitVec 64} {activeByte : BitVec 8}
    {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32))
    (hnew_pg : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off))
    (haddr_min : Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat)
    (haddr_pg : newBase.toNat % 4096 = 0)
    (haddr_va : newBase.toNat + newPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (haddr_ne_neg1 : newBase ≠ -1#64)
    (hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) + physRem + physExtra ≤ maxHeapPhysInit vg)
    (hP_mono : P.ShiftMono)
    (hP_next : P (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      physRem physExtra slotsRem slotsExtra)
    (hb_phys : physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq ≤ physRem)
    (hb_slots : slotsAvail - Pure.reallocSlotsCost newReq ≤ slotsRem)
    (hlen_bs : bs.length ≤ oldReq) (hle_grow : oldReq ≤ newReq)
    (hnewReq_rb0 : rb0.x1.toNat = newReq)
    (hf : ReallocFrame rb0 rb)
    (hx0 : rb.x0 = newBase)
    (hx20 : rb.x20 = BitVec.ofNat 64 (16 * off))
    (hx21 : rb.x21 = BitVec.ofNat 64 newReq)
    (hx22 : rb.x22 = (st.groups[gPos]'hgPos).metaAddr)
    (hx24 : rb.x24 = 0#64)
    (hx25 : rb.x25 = BitVec.ofNat 64 (newReq + 4115 + 16 * off))
    (hx26 : rb.x26 = BitVec.ofNat 64 (newPages * 4096)) :
    let sp' := rb0.sp - 0x50#64
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let newLen := newPages * 4096
    let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x35c#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
        mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newLen - (16 + 16 * off + bs.length)) ∗
        anonRange newBase newLen ∗
        vmaTokenAt vg newBase newLen ∗
        groupMetaOnlySep g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        physMem (physRem + physExtra) ∗ vaSlotsAt vg (slotsRem + slotsExtra))
      (reallocGrowGenRetPost (MallocngHeapPAt vg P γ pl) γ rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g remSlack newLen newPtr
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx0 hsl
  obtain ⟨hlast0, hmp_old_pos, _⟩ := hgw.2.2.2.2.2.2.2.2.2.1 hsc63
  have hva_lim : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hnewLen_ge := Pure.mmapAllocPageBytes_ge newReq (16 * off)
  have hnewLen_sl := Pure.mmapAllocPageBytes_slack_lt_page newReq (16 * off)
  rw [← hnew_pg] at hnewLen_ge hnewLen_sl
  have hnp_pos : 0 < newPages := by omega
  have hnp_lt52 : newPages < 2 ^ 52 := by omega
  have hcap0 : 4096 * st.metaAreas.length +
      ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 - g.mapPages * 4096) ≤
        Pure.MAX_HEAP_PHYS_INIT := by
    have := maxHeapPhysInit_le_gib64 vg
    dsimp only [g]; omega
  have ⟨hinv', htbl', hma_len', hphys_sum'⟩ :=
    Pure.mremapResize_inv hinv hgPos hidx0 hsl hsc63 hnew_pg haddr_min haddr_pg haddr_va hcap0
  let g' := Pure.mremapResizeGroup g newBase newPages allocId newReq off
  let st' := Pure.mremapResizeState st gPos newBase newPages allocId newReq off
  let newInfo : Pure.BlockInfo := {
    ptr := g'.slotAddr 0 + BitVec.ofNat 64 (16 * off)
    reqSize := newReq
    groupId := g.groupId
    slotIdx := 0
    offUnits := off
    sc := Pure.MMAP_SC
    mapPages := newPages
  }
  have hnewPtr_eq : g'.slotAddr 0 + BitVec.ofNat 64 (16 * off) = newPtr := by
    unfold Pure.GroupDesc.slotAddr; dsimp only [g', Pure.mremapResizeGroup, newPtr]; simp
  have hstr_new : g'.stride = newLen - 16 := by
    unfold Pure.GroupDesc.stride; dsimp only [g', Pure.mremapResizeGroup, newLen]
    rw [hsc63]; exact Pure.groupStride_mmap
  let newMaxReq := (newLen - 20) - 16 * off
  let newRemSlack := newMaxReq - newReq
  have hnr_eq : newRemSlack = (g'.stride - 4) - (16 * off + newReq) := by omega
  have hnr_lt : newRemSlack < 4096 := by omega
  let newEndAll := newBase + BitVec.ofNat 64 (newLen - 4)
  let pEndNew := newPtr + BitVec.ofNat 64 newReq
  have hslotEnd_eq : g'.slotEndAddr 0 = newEndAll := by
    unfold Pure.GroupDesc.slotEndAddr
    rw [hstr_new]; dsimp only [g', Pure.mremapResizeGroup, newEndAll]
    congr 2; omega
  have hpEndNew_add : pEndNew + BitVec.ofNat 64 newRemSlack = newEndAll := by
    dsimp only [pEndNew, newPtr, newEndAll]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  have hpEndNew_sub : newEndAll - BitVec.ofNat 64 newRemSlack = pEndNew := by
    rw [← hpEndNew_add, BitVec.add_sub_cancel]
  -- Split `ptsToUninit (newPtr + bs.length) (newLen - (16 + 16 * off + bs.length))` into 4 pieces:
  have huninit_split :
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newLen - (16 + 16 * off + bs.length)) =
      (ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
       ptsToUninit pEndNew newRemSlack ∗
       ptsToUninit newEndAll 1 ∗
       ptsToUninit (newEndAll + 1#64) 3) := by
    have hlen_sum : newLen - (16 + 16 * off + bs.length) =
        (newReq - bs.length) + (newRemSlack + (1 + 3)) := by omega
    have ha1 : (newPtr + BitVec.ofNat 64 bs.length) + BitVec.ofNat 64 (newReq - bs.length) = pEndNew := by
      dsimp only [pEndNew]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bs.length + (newReq - bs.length) = newReq by omega]
    conv => lhs; rw [hlen_sum]
    rw [ptsToUninit_add (by omega), ha1, ptsToUninit_add (by omega), hpEndNew_add, ptsToUninit_add (by decide)]
  -- Update ghost table upfront:
  have hghost_upd :
      (ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ⊢
        |==> (ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo)) := by
    rw [htbl']; exact ghostNatMap_update (γ := γ) (Pure.encodeBlockInfo info) (Pure.encodeBlockInfo newInfo)
  -- Alignment & bounds for `[g.metaAddr .. +40)` and `[newBase .. +newLen)`:
  obtain ⟨ma, hma_mem, k, hk_lt, hmeta_eq⟩ := hgw.2.2.1
  obtain ⟨_, hb_al, _, hb_va, hcarv⟩ := (inv_metaAreas_wf hinv) ma hma_mem
  have hnslots : Pure.META_AREA_NSLOTS = 101 := rfl
  have hk_le : k < 101 := by omega
  have hmeta_tn : g.metaAddr.toNat = ma.base.toNat + 24 + 40 * k := by
    rw [hmeta_eq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 24 + 40 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ma.base.toNat + (24 + 40 * k) < 2 ^ 64)]; omega
  have hmeta_al8 : g.metaAddr.toNat % 8 = 0 := by omega
  have hmeta_bnd : g.metaAddr.toNat + 40 ≤ 2 ^ 64 := by omega
  have hmeta16_al8 : (g.metaAddr + 16#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 16 < 2 ^ 64)]; omega
  have hmeta16_bnd : (g.metaAddr + 16#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 16 < 2 ^ 64)]; omega
  have hmeta32_al8 : (g.metaAddr + 32#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 32 < 2 ^ 64)]; omega
  have hmeta32_bnd : (g.metaAddr + 32#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 32 < 2 ^ 64)]; omega
  have hnewPtr_tn : newPtr.toNat = newBase.toNat + 16 + 16 * off := by
    dsimp only [newPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newBase.toNat + (16 + 16 * off) < 2 ^ 64)]; omega
  have hnewEnd_tn : newEndAll.toNat = newBase.toNat + newLen - 4 := by
    dsimp only [newEndAll]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : newLen - 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newBase.toNat + (newLen - 4) < 2 ^ 64)]; omega
  have hnewEnd_bnd1 : newEndAll.toNat + 1 ≤ 2 ^ 64 := by omega
  have hp3_bnd : (newPtr - 3#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 3 ≤ newPtr.toNat; omega)), BitVec.toNat_ofNat]; omega
  let RestCommit : SepProp :=
    mremapCommitRestAt vg γ pl rb0 st gPos allocId newReq off newPages newBase activeByte bs
      retiredIds physRem physExtra slotsRem slotsExtra hgPos
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗
      ptsToUninit newEndAll 1 ∗
      ptsToUninit pEndNew newRemSlack ∗
      RestCommit) ?_ ?_
  · unfold mmapPrefixAt groupMetaOnlySep
    rw [show (newBase + 16#64 + BitVec.ofNat 64 (16 * off)) = newPtr from rfl,
      ibHeaderBytes0_split newPtr remSlack off, huninit_split]
    dsimp only [RestCommit]; unfold mremapCommitRestAt mremapJoinG12At mremapJoinH10At; dsimp only
    let R0 : SepProp :=
      ctx ∗ regsOwn rb ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗
      ptsToUninit newEndAll 1 ∗ ptsToUninit pEndNew newRemSlack ∗
      reallocStackFullSep rb0 sp' ∗ ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      mremapJoinG12At vg g newBase newPtr newEndAll activeByte off newLen ∗
      mremapJoinH10At vg γ pl st gPos retiredIds physRem physExtra slotsRem slotsExtra
    refine Entails.trans (show _ ⊢
      (ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ∗ R0 by
      dsimp only [R0, sp', newLen, newPtr, newEndAll]; unfold mremapJoinG12At mremapJoinH10At; sep_frame) ?_
    refine Entails.trans (bupd_left_mr hghost_upd) (bupd_mono ?_)
    dsimp only [R0, sp', g, g', st', newInfo, newLen, newPtr, newEndAll]; unfold mremapJoinG12At mremapJoinH10At; sep_frame
  · have hjoin_3b8 : ∀ rb2 : MachineRegs,
        ReallocFrame rb0 rb2 →
        rb2.x20 = newPtr →
        BitVec.truncate 8
          (BitVec.zeroExtend 64 (BitVec.truncate 32 rb2.x24 + 0#32)) = Pure.ibHdrByte 0 newRemSlack →
        Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x3b8#64)
          (ctx ∗ regsOwn rb2 ∗
            ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
            ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc newPages) ∗
            ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗
            ptsToU8 newEndAll .full 0#8 ∗
            activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗
            RestCommit)
          (reallocGrowGenRetPost (MallocngHeapPAt vg P γ pl) γ rb0 ptr bs oldReq physAvail slotsAvail) :=
      fun rb2 hf2 hx20_2 hw24 =>
        step_realloc_mremap_join_3b8_p_at hcode hsp0 hsp_bound hinv hgPos hidx0 hsl hsc63 hact_byte
          hnew_pg haddr_min haddr_pg haddr_va hcap_new hP_mono hP_next hb_phys hb_slots hnewReq_rb0 hf2 hx20_2 hw24
    -- Now step `+0x35c .. +0x3b8`:
    have hregs0 : regsOwn rb = regsOwn {
        rb with
        x0 := newBase, x20 := BitVec.ofNat 64 (16 * off),
        x21 := BitVec.ofNat 64 newReq, x22 := g.metaAddr, x24 := 0#64,
        x25 := BitVec.ofNat 64 (newReq + 4115 + 16 * off), x26 := BitVec.ofNat 64 newLen } := by
      congr 1; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx20, hx21, hx22, hx24, hx25, hx26]
    rw [hregs0]
    sym_step
    sym_branch hcmn1
    · -- `cmn x0, #1; b.eq 0x260` taken (`newBase + 1 = 0`, contradicting `newBase ≠ -1#64`):
      exfalso; apply haddr_ne_neg1
      have : newBase + 1#64 = 0#64 := by simpa using hcmn1
      bv_omega
    · -- `0x364 .. 0x394` (13 instructions):
      have h32_sub : ∀ a b : BitVec 32, (a + b) - a = b := by bv_omega
      have hlsr25 : BitVec.ofNat 64 (newReq + 4115 + 16 * off) >>> 12 = BitVec.ofNat 64 newPages := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : newReq + 4115 + 16 * off < 2 ^ 64), Nat.shiftRight_eq_div_pow]
        have hdiv : (newReq + 4115 + 16 * off) / 4096 = newPages := by
          have : newPages * 4096 = ((newReq + 16 * off + 20 + 4095) / 4096) * 4096 := hnew_pg
          omega
        rw [hdiv, Nat.mod_eq_of_lt (by omega : newPages < 2 ^ 64)]
      have hsub26 : BitVec.ofNat 64 newLen - 0x14#64 = BitVec.ofNat 64 (newLen - 20) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp [Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64)]; omega))]
        simp [Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64), Nat.mod_eq_of_lt (by omega : newLen - 20 < 2 ^ 64)]
      have hsub_max : BitVec.ofNat 64 (newLen - 20) - BitVec.ofNat 64 (16 * off) = BitVec.ofNat 64 newMaxReq := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp [Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : newLen - 20 < 2 ^ 64)]; omega))]
        simp [newMaxReq, Nat.mod_eq_of_lt (by omega : newLen - 20 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : (newLen - 20) - 16 * off < 2 ^ 64)]
      have hend_addr : newBase + BitVec.ofNat 64 (16 + (newLen - 20)) = newEndAll := by
        dsimp only [newEndAll]; congr 2; omega
      have hend_bnd1' : (newBase + BitVec.ofNat 64 (16 + (newLen - 20))).toNat + 1 ≤ 2 ^ 64 := by
        rw [hend_addr]; exact hnewEnd_bnd1
      have hdiff_32 : BitVec.truncate 32 (BitVec.ofNat 64 newMaxReq) -
          BitVec.truncate 32 (BitVec.ofNat 64 newReq) = BitVec.ofNat 32 newRemSlack := by
        have : newMaxReq = newReq + newRemSlack := by omega
        have ht1 : BitVec.truncate 32 (BitVec.ofNat 64 (newReq + newRemSlack)) =
            BitVec.ofNat 32 (newReq + newRemSlack) := by apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
        have ht2 : BitVec.truncate 32 (BitVec.ofNat 64 newReq) = BitVec.ofNat 32 newReq := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
        rw [this, ht1, ht2, BitVec.ofNat_add]; exact h32_sub _ _
      have hsub_w21 : BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.ofNat 64 newMaxReq) - BitVec.truncate 32 (BitVec.ofNat 64 newReq)) =
          BitVec.ofNat 64 newRemSlack := by
        apply BitVec.eq_of_toNat_eq
        dsimp only [BitVec.zeroExtend]
        rw [hdiff_32, BitVec.toNat_setWidth]; simp [Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 64)]
      have hubfm25 :
          (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true
           then (BitVec.ofNat 64 (newReq + 4115 + 16 * off)) >>> 12
           else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true
           then (BitVec.ofNat 64 (newReq + 4115 + 16 * off)).sshiftRight 12
           else (BitVec.ofNat 64 (newReq + 4115 + 16 * off)) >>> 12 &&&
             BitVec.ofNat 64 (Nat.shiftLeft 1 52 - 1)) = BitVec.ofNat 64 newPages := hlsr25
      have hbfi2 :
          (if (BitfieldOp.BFM == BitfieldOp.UBFM && decide True) = true then
             BitVec.ofNat 64 newPages <<< 12
           else
             Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages &&&
               ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 52 - 1) <<< 12) |||
               (BitVec.ofNat 64 newPages &&& BitVec.ofNat 64 (Nat.shiftLeft 1 52 - 1)) <<< 12) =
          Pure.packMetaFlags g.lastIdx g.freeable g.sc newPages := by
        have hop : (BitfieldOp.BFM == BitfieldOp.UBFM && decide True) = false := by decide
        have hsh52 : Nat.shiftLeft 1 52 - 1 = 2 ^ 52 - 1 := by
          change (1 <<< 52) - 1 = 2 ^ 52 - 1; rw [Nat.shiftLeft_eq, Nat.one_mul]
        rw [hop]; simp only [Bool.false_eq_true, ↓reduceIte, hsh52]
        have hm1 : ~~~(BitVec.ofNat 64 (2 ^ 52 - 1) <<< 12) = ~~~0xfffffffffffff000#64 := by
          have hrhs : (~~~0xfffffffffffff000#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 12 - 1) := rfl
          rw [hrhs]; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
            Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
          by_cases hi12 : i < 12
          · simp [hi12]
          · simp [hi12, show i - 12 < 64 by omega, show i - 12 < 52 by omega]
        have hm2 : (BitVec.ofNat 64 newPages &&& BitVec.ofNat 64 (2 ^ 52 - 1)) =
            ((BitVec.ofNat 64 newPages).extractLsb' 0 52).zeroExtend 64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.zeroExtend,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', Nat.zero_add,
            Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
          by_cases hi52 : i < 52 <;> simp [hi52]
        rw [hm1, hm2]; exact bfi_packMetaFlags_pages hnp_lt52
      have hx20_add : newBase + BitVec.ofNat 64 (16 + 16 * off) = newPtr := by
        dsimp only [newPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      sym_steps 8
      rw [hsub26, hubfm25, hsub_max, hbfi2]
      rw [← hend_addr]
      sym_steps 4
      rw [hend_addr, hsub_w21, hx20_add]
      sym_branch hbeq0
      · -- `newRemSlack = 0` (`0x394: b.eq 0x3b8` taken, `x24 = 0#64`):
        have hnr0 : newRemSlack = 0 := by
          have heq32 : BitVec.truncate 32 (BitVec.ofNat 64 newMaxReq) =
              BitVec.truncate 32 (BitVec.ofNat 64 newReq) := by simpa using hbeq0
          have hb : BitVec.ofNat 32 newRemSlack = 0#32 := by rw [← hdiff_32, heq32, BitVec.sub_self]
          have := congrArg BitVec.toNat hb
          simp [Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32)] at this; exact this
        refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
        have hf2 : ReallocFrame rb0 rb2 :=
          ReallocFrame.of_simd_eq hf (by rw [hrb2]; exact hf.sp_eq)
            (by rw [hrb2]; exact hf.x27_eq) (by rw [hrb2]; exact hf.x28_eq) (by rw [hrb2])
        have hsuf0 : ptsToUninit pEndNew newRemSlack = activeSlotSuffixSep pEndNew newEndAll newRemSlack := by
          rw [hnr0]; unfold activeSlotSuffixSep; simp
        rw [hsuf0]
        refine Reaches.mono_pre (by dsimp only [ptsToU8]; sep_frame) (hjoin_3b8 rb2 hf2 (by rw [hrb2]) ?_)
        rw [hrb2, hnr0]; unfold Pure.ibHdrByte Pure.ibHdrTag5; simp
      · -- `1 ≤ newRemSlack < 4096`:
        have hnr_pos : 1 ≤ newRemSlack :=
          Classical.byContradiction fun h0 => by
            have heq : newMaxReq = newReq := by omega
            have htrue : (BitVec.truncate 32 (BitVec.ofNat 64 newMaxReq) ==
                BitVec.truncate 32 (BitVec.ofNat 64 newReq)) = true := by simp [heq]
            rw [htrue] at hbeq0; exact Bool.noConfusion hbeq0
        have hpEndNew_bnd1 : pEndNew.toNat + 1 ≤ 2 ^ 64 := by
          have : pEndNew.toNat = newPtr.toNat + newReq := by
            dsimp only [pEndNew]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : newPtr.toNat + newReq < 2 ^ 64)]
          omega
        have hnl_mod4 : newLen % 4 = 0 := by dsimp only [newLen]; omega
        have hse_al4 : (newEndAll - 4#64).toNat % 4 = 0 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ newEndAll.toNat; omega)),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hnewEnd_tn]; omega
        have hse_bnd4 : (newEndAll - 4#64).toNat + 4 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ newEndAll.toNat; omega)), BitVec.toNat_ofNat]; omega
        have hse_bnd5 : (newEndAll - 5#64).toNat + 1 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 5 ≤ newEndAll.toNat; omega)), BitVec.toNat_ofNat]; omega
        refine reaches_bind_regs_realloc fun rb1 hrb1 => ?_
        have hf1 : ReallocFrame rb0 rb1 :=
          ReallocFrame.of_simd_eq hf (by rw [hrb1]; exact hf.sp_eq)
            (by rw [hrb1]; exact hf.x27_eq) (by rw [hrb1]; exact hf.x28_eq) (by rw [hrb1])
        let R398 : SepProp :=
          ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc newPages) ∗
          ptsToU8 (newPtr - 3#64) .full (Pure.ibHdrByte 0 remSlack) ∗
          ptsToU8 newEndAll .full 0#8 ∗ RestCommit
        refine Reaches.mono_pre (by dsimp only [R398, ptsToU8]; sep_frame)
          (step_realloc_mremap_slack_398 (R398 := R398) hcode hf1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
            hnr_pos hnr_lt hpEndNew_sub hpEndNew_bnd1 (by omega) hse_al4 hse_bnd4 hse_bnd5
            fun rb2 hf2 hx20_2 hw24 =>
              Reaches.mono_pre (by dsimp only [R398]; sep_frame) (hjoin_3b8 rb2 hf2 hx20_2 hw24))

theorem step_realloc_mremap_commit_35c_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {physRem slotsRem physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos allocId oldReq newReq off newPages : Nat}
    {ptr newBase : BitVec 64} {activeByte : BitVec 8}
    {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32))
    (hnew_pg : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off))
    (haddr_min : Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat)
    (haddr_pg : newBase.toNat % 4096 = 0)
    (haddr_va : newBase.toNat + newPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (haddr_ne_neg1 : newBase ≠ -1#64)
    (hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) + physRem + physExtra ≤ maxHeapPhysInit vg)
    (hb_phys : physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq ≤ physRem)
    (hb_slots : slotsAvail - Pure.reallocSlotsCost newReq ≤ slotsRem)
    (hlen_bs : bs.length ≤ oldReq) (hle_grow : oldReq ≤ newReq)
    (hnewReq_rb0 : rb0.x1.toNat = newReq)
    (hf : ReallocFrame rb0 rb)
    (hx0 : rb.x0 = newBase)
    (hx20 : rb.x20 = BitVec.ofNat 64 (16 * off))
    (hx21 : rb.x21 = BitVec.ofNat 64 newReq)
    (hx22 : rb.x22 = (st.groups[gPos]'hgPos).metaAddr)
    (hx24 : rb.x24 = 0#64)
    (hx25 : rb.x25 = BitVec.ofNat 64 (newReq + 4115 + 16 * off))
    (hx26 : rb.x26 = BitVec.ofNat 64 (newPages * 4096)) :
    let sp' := rb0.sp - 0x50#64
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let newLen := newPages * 4096
    let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x35c#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
        mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newLen - (16 + 16 * off + bs.length)) ∗
        anonRange newBase newLen ∗
        vmaTokenAt vg newBase newLen ∗
        groupMetaOnlySep g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        physMem (physRem + physExtra) ∗ vaSlotsAt vg (slotsRem + slotsExtra))
      (reallocGrowRetPostAt vg γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g remSlack newLen newPtr
  unfold reallocGrowRetPostAt
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact step_realloc_mremap_commit_35c_p_at hcode hsp0 hsp_bound hinv hgPos hidx0 hsl hsc63 hact_byte
    hnew_pg haddr_min haddr_pg haddr_va haddr_ne_neg1 hcap_new
    HeapStatePred.shiftMono_true trivial hb_phys hb_slots hlen_bs hle_grow hnewReq_rb0 hf
    hx0 hx20 hx21 hx22 hx24 hx25 hx26

theorem step_realloc_mremap_commit_35c_p {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : HeapStatePred} {γ : GName} {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {physRem slotsRem physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos allocId oldReq newReq off newPages : Nat}
    {ptr newBase : BitVec 64} {activeByte : BitVec 8}
    {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32))
    (hnew_pg : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off))
    (haddr_min : Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat)
    (haddr_pg : newBase.toNat % 4096 = 0)
    (haddr_va : newBase.toNat + newPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (haddr_ne_neg1 : newBase ≠ -1#64)
    (hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) + physRem + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hP_mono : P.ShiftMono)
    (hP_next : P (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      physRem physExtra slotsRem slotsExtra)
    (hb_phys : physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq ≤ physRem)
    (hb_slots : slotsAvail - Pure.reallocSlotsCost newReq ≤ slotsRem)
    (hlen_bs : bs.length ≤ oldReq) (hle_grow : oldReq ≤ newReq)
    (hnewReq_rb0 : rb0.x1.toNat = newReq)
    (hf : ReallocFrame rb0 rb)
    (hx0 : rb.x0 = newBase)
    (hx20 : rb.x20 = BitVec.ofNat 64 (16 * off))
    (hx21 : rb.x21 = BitVec.ofNat 64 newReq)
    (hx22 : rb.x22 = (st.groups[gPos]'hgPos).metaAddr)
    (hx24 : rb.x24 = 0#64)
    (hx25 : rb.x25 = BitVec.ofNat 64 (newReq + 4115 + 16 * off))
    (hx26 : rb.x26 = BitVec.ofNat 64 (newPages * 4096)) :
    let sp' := rb0.sp - 0x50#64
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let newLen := newPages * 4096
    let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x35c#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
        mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newLen - (16 + 16 * off + bs.length)) ∗
        anonRange newBase newLen ∗
        vmaToken newBase newLen ∗
        groupMetaOnlySep g ∗
        sepList groupSep (Pure.eraseAt st.groups gPos) ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        physMem (physRem + physExtra) ∗ vaSlots (slotsRem + slotsExtra))
      (reallocGrowGenRetPost (MallocngHeapP P γ pl) γ rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g remSlack newLen newPtr
  simpa only [vmaTokenAt_gib64, groupSepAt_gib64, vaSlotsAt_gib64, MallocngHeapPAt_gib64] using
    step_realloc_mremap_commit_35c_p_at (vg := .gib64) hcode hsp0 hsp_bound hinv hgPos hidx0 hsl
      hsc63 hact_byte hnew_pg haddr_min haddr_pg haddr_va haddr_ne_neg1 hcap_new
      hP_mono hP_next hb_phys hb_slots hlen_bs hle_grow hnewReq_rb0 hf
      hx0 hx20 hx21 hx22 hx24 hx25 hx26

theorem step_realloc_mremap_commit_35c {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {physRem slotsRem physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos allocId oldReq newReq off newPages : Nat}
    {ptr newBase : BitVec 64} {activeByte : BitVec 8}
    {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32))
    (hnew_pg : newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off))
    (haddr_min : Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat)
    (haddr_pg : newBase.toNat % 4096 = 0)
    (haddr_va : newBase.toNat + newPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (haddr_ne_neg1 : newBase ≠ -1#64)
    (hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map Pure.GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) + physRem + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hb_phys : physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq ≤ physRem)
    (hb_slots : slotsAvail - Pure.reallocSlotsCost newReq ≤ slotsRem)
    (hlen_bs : bs.length ≤ oldReq) (hle_grow : oldReq ≤ newReq)
    (hnewReq_rb0 : rb0.x1.toNat = newReq)
    (hf : ReallocFrame rb0 rb)
    (hx0 : rb.x0 = newBase)
    (hx20 : rb.x20 = BitVec.ofNat 64 (16 * off))
    (hx21 : rb.x21 = BitVec.ofNat 64 newReq)
    (hx22 : rb.x22 = (st.groups[gPos]'hgPos).metaAddr)
    (hx24 : rb.x24 = 0#64)
    (hx25 : rb.x25 = BitVec.ofNat 64 (newReq + 4115 + 16 * off))
    (hx26 : rb.x26 = BitVec.ofNat 64 (newPages * 4096)) :
    let sp' := rb0.sp - 0x50#64
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let newLen := newPages * 4096
    let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x35c#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
        mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newLen - (16 + 16 * off + bs.length)) ∗
        anonRange newBase newLen ∗
        vmaToken newBase newLen ∗
        groupMetaOnlySep g ∗
        sepList groupSep (Pure.eraseAt st.groups gPos) ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        physMem (physRem + physExtra) ∗ vaSlots (slotsRem + slotsExtra))
      (reallocGrowRetPost γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g remSlack newLen newPtr
  unfold reallocGrowRetPost
  rw [← MallocngHeapP_true_fn_eq γ pl]
  exact step_realloc_mremap_commit_35c_p hcode hsp0 hsp_bound hinv hgPos hidx0 hsl hsc63 hact_byte
    hnew_pg haddr_min haddr_pg haddr_va haddr_ne_neg1 hcap_new
    HeapStatePred.shiftMono_true trivial hb_phys hb_slots hlen_bs hle_grow hnewReq_rb0 hf
    hx0 hx20 hx21 hx22 hx24 hx25 hx26

end VerifiedLibraries.Mallocng

end
