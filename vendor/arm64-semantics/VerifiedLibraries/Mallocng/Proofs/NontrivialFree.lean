/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNested

/-! # Top-Level `nontrivial_free` Entry & Recursive Induction (`NontrivialFree`) -/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Pure Bitfield & Non-All-Free Group Lemmas -/

private theorem packMetaFlags_lo8_ubfx5_nf {lastIdx : Nat} (freeable : Bool) (sc mapPages : Nat)
    (hlast : lastIdx < 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 8 (Pure.packMetaFlags lastIdx freeable sc mapPages)) &&&
      BitVec.ofNat 64 (Nat.shiftLeft 1 5 - 1) = BitVec.ofNat 64 lastIdx := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hlast]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.truncate]
  by_cases hi5 : i < 5
  · have h31 : (BitVec.ofNat 64 (Nat.shiftLeft 1 5 - 1)).getLsbD i = true := by revert hi5; decide +revert
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable <;> (revert hi5; decide +revert)
    simp only [show i < 64 by omega, show i < 8 by omega, h31, hfr, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show i < 6 by omega, show i < 12 by omega, decide_true,
      Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.or_false]
  · have hp5 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)
    have h31 := getLsbD_ofNat_false_nf (w := 64) (Nat.lt_of_lt_of_le (by decide : Nat.shiftLeft 1 5 - 1 < 2 ^ 5) hp5)
    have hli := getLsbD_ofNat_false_nf (w := 64) (Nat.lt_of_lt_of_le (show lastIdx < 2 ^ 5 by omega) hp5)
    simp only [h31, hli, Bool.and_false]

private theorem bv32_zero_of_lt2_lsb0 {m : BitVec 32} (hlt : m.toNat < 2) (hb0 : m.getLsbD 0 = false) :
    m = 0#32 := by
  have hm_or : m.toNat = 0 ∨ m.toNat = 1 := by omega
  rcases hm_or with h0 | h1
  · exact BitVec.eq_of_toNat_eq h0
  · exfalso
    have hm1 : m = 1#32 := BitVec.eq_of_toNat_eq h1
    rw [hm1] at hb0
    exact Bool.noConfusion hb0

/-- When a vacated slot does not make its group all-free, the group is multi-slot (`lastIdx ≠ 0`),
    has `sc < 48` and `sizeClassStride sc ≤ stride`, and if `(freedMask ||| availMask) ≠ 0#32`
    then it already resides in `activeRings[sc]`. -/
private theorem non_allfree_vacated_facts {st : Pure.MallocngState} {gPos idx : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hnall : (1#32 <<< idx) + ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) ≠
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx) :
    let g := st.groups[gPos]'hvac.1
    g.sc < 48 ∧ Pure.sizeClassStride g.sc ≤ g.stride ∧
    ((g.freedMask ||| g.availMask) ≠ 0#32 →
      ∀ hsc : g.sc < st.activeRings.length, g.groupId ∈ st.activeRings[g.sc]'hsc) := by
  obtain ⟨hgPos, hidx, hdr3, req, off, hsl, hinv_w⟩ := hvac
  dsimp only
  let g := st.groups[gPos]'hgPos
  let gw : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  let stw : Pure.MallocngState := { st with groups := st.groups.set gPos gw, nextAllocId := st.nextAllocId + 1 }
  have hinv_stw : Pure.MallocngStateInv stw := by
    rwa [← show Pure.withDummyUserAlloc st gPos idx req off = stw by
      simp [Pure.withDummyUserAlloc, hgPos, g, gw, stw]]
  have hgw_mem : gw ∈ stw.groups :=
    List.mem_of_getElem (i := gPos) (h := by simp [stw, hgPos]) (by simp [stw])
  have hgw : Pure.GroupWf stw gw := inv_groups_wf hinv_stw gw hgw_mem
  obtain ⟨_, _, _, _, _, hidx_le_act, hact_le_last, _, _, hav_i, hfm_i, _⟩ :=
    Pure.VacatedSlotState.groupWf_wit ⟨hgPos, hidx, hdr3, req, off, hsl, hinv_w⟩
  change idx ≤ g.activeIdx at hidx_le_act
  change g.activeIdx ≤ g.lastIdx at hact_le_last
  change g.availMask.getLsbD idx = false at hav_i
  change g.freedMask.getLsbD idx = false at hfm_i
  have hlast_ne0 : g.lastIdx ≠ 0 := fun hlast0 => by
    have hidx0 : idx = 0 := by omega
    have hav_lt2 : g.availMask.toNat < 2 := by
      have h := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [gw] at h; rw [hlast0] at h; exact h
    have hfm_lt2 : g.freedMask.toNat < 2 := by
      have h := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [gw] at h; rw [hlast0] at h; exact h
    rw [hidx0] at hav_i hfm_i
    have hav0 := bv32_zero_of_lt2_lsb0 hav_lt2 hav_i
    have hfm0 := bv32_zero_of_lt2_lsb0 hfm_lt2 hfm_i
    apply hnall
    change (1#32 <<< idx) + (g.freedMask ||| g.availMask) = Pure.fullSlotMask32 g.lastIdx
    rw [hidx0, hlast0, hav0, hfm0]
    rfl
  have hsc_or : g.sc < 48 ∨ g.sc = Pure.MMAP_SC := hgw.2.2.2.2.2.2.2.2.1
  have hmmap_imp : g.sc = Pure.MMAP_SC → g.lastIdx = 0 := fun hm => (hgw.2.2.2.2.2.2.2.2.2.1 hm).1
  have hsc48 : g.sc < 48 := by
    rcases hsc_or with h48 | hm
    · exact h48
    · exact absurd (hmmap_imp hm) hlast_ne0
  have hstride_eq : g.stride = Pure.sizeClassStride g.sc :=
    Pure.groupStride_multi_slot hsc48 (Or.inl hlast_ne0)
  refine ⟨hsc48, by rw [hstride_eq]; exact Nat.le_refl _, fun hnz hsc => ?_⟩
  exact Classical.byContradiction fun hnot_in => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, horph⟩, _, _⟩ := hinv_stw
    have ho := horph gw hgw_mem (Or.inr fun hsc_w => by
      dsimp only [stw, gw] at hsc_w ⊢; exact hnot_in)
    obtain ⟨hav0, hfm0⟩ := ho.2.2 hsc48
    dsimp only [gw] at hav0 hfm0
    apply hnz
    rw [hav0, hfm0]
    rfl

/-! ## 2. Entry Prologue & 3-Way Dispatch (`+0x00 .. +0x58`) -/

/-- Steps `nontrivial_free` entry `+0x00 .. +0x58`: allocates the 32-byte stack frame,
    loads `availMask`, `freedMask`, and `flags`, and dispatches to:
    - `+0x68` (`nontrivialFree_allfree_68`) when all slots are free,
    - `+0x474` (`nontrivialFreeRec_llsc_474`) when `(freedMask | availMask) != 0`,
    - `+0x424` (`nontrivialFreeRec_queue_424`) when `freedMask == 0 && availMask == 0`. -/
theorem step_nontrivialFree_entry {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 : MachineRegs} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget stackRem : Nat}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : stackRem + 32 ≤ rb0.sp.toNat)
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hsc0_st : ∀ gx ∈ st.groups, gx.sc = 0 → gx.activeIdx = gx.lastIdx)
    (hlast0_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)))
    (hsc48_stride_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.stride < 2 ^ 31)
    (hx0 : rb0.x0 = (st.groups[gPos]'hvac.1).metaAddr)
    (hx1 : rb0.x1.truncate 32 = BitVec.ofNat 32 idx)
    (h_nested_304 : ∀ (rb1 : MachineRegs) (stMid1 : Pure.MallocngState),
      NontrivialFreeCalleeSaved rb0 rb1 → rb1.x19 = (st.groups[gPos]'hvac.1).metaAddr →
      NestedCollapseCtx st stMid1 (st.groups[gPos]'hvac.1) →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x304#64)
        (ctx ∗ regsOwn rb1 ∗ nontrivialFreeStackSep rb0 stackRem ∗
          groupSepAt vg { (st.groups[gPos]'hvac.1) with prevMeta := 0#64, nextMeta := 0#64 } ∗
          allocMetaStateSepAt vg pl stMid1 physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid1.groups)
        (nontrivialFreeRecPostAt vg pl rb0 st
          (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem)) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id)
      (ctx ∗ regsOwn rb0 ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (stackRem + 32) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (nontrivialFreeRecPostAt vg pl rb0 st
        (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem) := by
  have hlim64 : USER_VA_LIMIT < 2 ^ 64 := by decide
  have h64 : rb0.sp.toNat < 2 ^ 64 := rb0.sp.isLt
  let g := st.groups[gPos]'hvac.1
  let spSub := rb0.sp - 0x20#64
  have hsp_tn : spSub.toNat = rb0.sp.toNat - 32 := by
    dsimp only [spSub]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp
  have hal_sp0 : spSub.toNat % 8 = 0 ∧ spSub.toNat + 16 ≤ 2 ^ 64 := ⟨by omega, by omega⟩
  have hal_sp16 : (spSub + 16#64).toNat % 8 = 0 ∧ (spSub + 16#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, hsp_tn, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : rb0.sp.toNat - 32 + 16 < 2 ^ 64)]
    exact ⟨by omega, by omega⟩
  have hstack_in : ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (stackRem + 32) =
      (ptsToUninit spSub 16 ∗ ptsToUninit (spSub + 16#64) 16 ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) stackRem) := by
    have hs1 : (rb0.sp - BitVec.ofNat 64 (stackRem + 32)).toNat = rb0.sp.toNat - (stackRem + 32) := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt (by omega : stackRem + 32 < 2 ^ 64)]; omega)]
      simp [Nat.mod_eq_of_lt (by omega : stackRem + 32 < 2 ^ 64)]
    have hadd_sp : (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) + BitVec.ofNat 64 stackRem = spSub := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hs1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : stackRem < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rb0.sp.toNat - (stackRem + 32) + stackRem < 2 ^ 64), hsp_tn]
      omega
    have hm0 := ptsToUninit_add (addr := rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (m := stackRem) (n := 32) (by omega)
    rw [hadd_sp] at hm0
    have hm1 := ptsToUninit_add (addr := spSub) (m := 16) (n := 16) (by omega)
    rw [hm0, hm1]
    ac_rfl
  -- Group metadata bounds & `groupSep g` field split:
  obtain ⟨_, hm_al, hm_lim⟩ := vacated_metaAddr_props hvac
  change g.metaAddr.toNat % 8 = 0 at hm_al
  change g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT at hm_lim
  obtain ⟨_, _, _, _, hm28_al4, hm28_b4⟩ := metaAddr_off_bounds hm_al hm_lim
  obtain ⟨_, ⟨hm32_al8, hm32_b8⟩⟩ := meta_off16_32_align hm_al hm_lim
  have hm24_al4 : (g.metaAddr + 24#64).toNat % 4 = 0 ∧ (g.metaAddr + 24#64).toNat + 4 ≤ 2 ^ 64 := by
    have ht : (g.metaAddr + 24#64).toNat = g.metaAddr.toNat + 24 := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change g.metaAddr.toNat + 24 < 2 ^ 64; omega)
    rw [ht]; exact ⟨by omega, by omega⟩
  have hm32_b1 : (g.metaAddr + 32#64).toNat + 1 ≤ 2 ^ 64 := by omega
  have hm32_al2 : (g.metaAddr + 32#64).toNat % 2 = 0 ∧ (g.metaAddr + 32#64).toNat + 2 ≤ 2 ^ 64 :=
    ⟨by omega, by omega⟩
  obtain ⟨_, _, _, _, _, hidx_le_act, hact_le_last, hlast32, _, _, _, _⟩ := Pure.VacatedSlotState.groupWf_wit hvac
  change idx ≤ g.activeIdx at hidx_le_act
  change g.activeIdx ≤ g.lastIdx at hact_le_last
  change g.lastIdx < 32 at hlast32
  have hidx32 : idx < 32 := by omega
  have hsc64 : g.sc < 64 := by
    obtain ⟨hgPos, hidx, _, req, off, _, hinv_w⟩ := hvac
    let stw := Pure.withDummyUserAlloc st gPos idx req off
    have hgPos_w : gPos < stw.groups.length := by simp [stw, Pure.withDummyUserAlloc, hgPos]
    have hgw := inv_groups_wf hinv_w _ (List.getElem_mem hgPos_w)
    have hsc_or : (stw.groups[gPos]'hgPos_w).sc < 48 ∨ (stw.groups[gPos]'hgPos_w).sc = Pure.MMAP_SC :=
      hgw.2.2.2.2.2.2.2.2.1
    have hsc_eq : (stw.groups[gPos]'hgPos_w).sc = g.sc := by simp [stw, Pure.withDummyUserAlloc, hgPos, g]
    rw [hsc_eq] at hsc_or
    unfold Pure.MMAP_SC at hsc_or
    omega
  let gFlags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  obtain ⟨hsp_g, _⟩ := sepList_pos_split (groupSepAt vg) st.groups hvac.1 g
  obtain ⟨GRest, hg_sep⟩ : ∃ GRest : SepProp, groupSepAt vg g =
      (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
       ptsToU64 (g.metaAddr + 32#64) .full gFlags ∗ GRest) := by
    obtain ⟨MRest, hm_sep⟩ : ∃ R : SepProp, groupMetaOnlySep g =
        (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
         ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
         ptsToU64 (g.metaAddr + 32#64) .full gFlags ∗ R) :=
      ⟨ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr,
        by unfold groupMetaOnlySep; dsimp only [gFlags]; ac_rfl⟩
    refine ⟨MRest ∗ groupHdrOnlySep g ∗ sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g, ?_⟩
    rw [groupSepAt_eq_parts (vg := vg) g, hm_sep]; ac_rfl
  obtain ⟨hg_fl8, hg_fl16⟩ := ptsToU64_lo8_lo16_eq (g.metaAddr + 32#64) gFlags
  dsimp only [gFlags] at hg_fl8 hg_fl16
  -- Step `+0x00 .. +0x18`:
  have hspSub_al : spSub.toNat % 16 = 0 := by omega
  have hspSub_add_al : (rb0.sp + 18446744073709551584#64).toNat % 16 = 0 := by
    rw [show rb0.sp + 18446744073709551584#64 = spSub by dsimp only [spSub]; rw [BitVec.sub_eq_add_neg]; rfl]
    exact hspSub_al
  have hrb0_eta : rb0 = { etaRegs rb0 with x0 := g.metaAddr } := by
    have hx0' : rb0.x0 = g.metaAddr := hx0
    dsimp only [etaRegs]
    conv => lhs; rw [MachineRegs.eta_eq rb0, hx0', AtomSep.SimdRegs.eta_eq rb0.simd]
  rw [← BitVec.add_zero (pl.atomAddr nontrivial_freeAtom.id), hstack_in, hsp_g,
      show st.groups[gPos]'hvac.1 = g from rfl, hg_sep, hrb0_eta]
  dsimp only [etaRegs, spSub]
  unfold ptsToU64 ptsToU16 at hg_fl16
  unfold ptsToU64 at hg_fl8
  unfold ptsToU64 ptsToU32
  sym_steps 7
  have hx1_mod : (BitVec.truncate 32 rb0.x1).toNat % 32 = idx := by
    rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt hidx32]
  have hlsl_idx : BitVec.truncate 32 1#64 <<< ((BitVec.truncate 32 rb0.x1).toNat % 32) = 1#32 <<< idx := by
    rw [hx1_mod]; rfl
  rw [hlsl_idx]
  -- Step `+0x1c .. +0x28`:
  rw [hg_fl8]
  sym_steps 4
  rw [packMetaFlags_lo8_and1f_nf g.freeable g.sc g.mapPages hlast32]
  refine reaches_recombine_mem hg_fl8 (by sep_frame; exact Entails.refl _) ?_
  -- Step `+0x2c .. +0x48`:
  rw [hg_fl16]
  sym_steps 2
  rw [packMetaFlags_lo8_ubfx5_nf g.freeable g.sc g.mapPages hlast32]
  sym_steps 2
  have hlast_mod : (BitVec.truncate 32 (BitVec.ofNat 64 g.lastIdx)).toNat % 32 = g.lastIdx :=
    (by decide : ∀ k : Fin 32, (BitVec.truncate 32 (BitVec.ofNat 64 k.val)).toNat % 32 = k.val) ⟨g.lastIdx, hlast32⟩
  have hlsl_last : BitVec.truncate 32 2#64 <<< ((BitVec.truncate 32 (BitVec.ofNat 64 g.lastIdx)).toNat % 32) =
      2#32 <<< BitVec.ofNat 32 g.lastIdx := by
    rw [hlast_mod]
    exact (by decide : ∀ k : Fin 32, (2#32 <<< k.val) = (2#32 <<< BitVec.ofNat 32 k.val)) ⟨g.lastIdx, hlast32⟩
  rw [hlsl_last]
  sym_steps 3
  rw [packMetaFlags_lo16_ubfx6_nf g.lastIdx g.freeable g.mapPages hsc64]
  refine reaches_recombine_mem hg_fl16 (by sep_frame; exact Entails.refl _) ?_
  -- Refold `nontrivialFreeStackSep rb0 stackRem` and `sepList groupSep st.groups` once before `cmp / b.eq`:
  have hrefold_entry : ∀ rbF : MachineRegs,
      (ctx ∗ regsOwn rbF ∗
        ptsTo (g.metaAddr + 32#64) .full (leBytes64 gFlags) ∗
        ptsTo spSub .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (spSub + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) stackRem ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
        ptsTo (g.metaAddr + 24#64) .full (leBytes32 g.availMask) ∗
        ptsTo (g.metaAddr + 28#64) .full (leBytes32 g.freedMask) ∗
        GRest ∗ sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ⊢
      (ctx ∗ regsOwn rbF ∗ nontrivialFreeStackSep rb0 stackRem ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) := by
    intro rbF
    rw [ptsTo_pair64 spSub .full rb0.x29 rb0.x30,
        ptsTo_pair64 (spSub + 16#64) .full rb0.x19 rb0.x20,
        show (spSub + 16#64) + 8#64 = spSub + 24#64 by rw [BitVec.add_assoc]; rfl,
        hsp_g, show st.groups[gPos]'hvac.1 = g from rfl, hg_sep]
    unfold nontrivialFreeStackSep ptsToU64 ptsToU32
    dsimp only [spSub]
    sep_frame
  sym_step -- `0x48: cmp w4, w2`
  sym_branch hall_br
  · -- Branch 1: `0x4c: b.eq 0x68` taken (all slots free)
    have hall : (1#32 <<< idx) + (g.freedMask ||| g.availMask) = Pure.fullSlotMask32 g.lastIdx := by
      unfold Pure.fullSlotMask32
      simpa using hall_br
    refine reaches_with_regs_u ?_; intro rb1
    have hcs1 : NontrivialFreeCalleeSaved rb0 rb1 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (AtomSep.SimdRegs.eta_eq rb0.simd).symm⟩
    refine Reaches.mono_pre (by sep_frame) (Reaches.mono_pre (hrefold_entry rb1) ?_)
    exact nontrivialFree_allfree_68 hpl hcode hsc_ro hsp_al hsp_bound hcs1 hvac hall
      hsc0_st hlast0_st hsc48_stride_st
      rfl rfl rfl rfl h_nested_304
  · -- Non-all-free (`0x50: cbnz w3, 0x474`):
    have hnall : (1#32 <<< idx) + (g.freedMask ||| g.availMask) ≠ Pure.fullSlotMask32 g.lastIdx := by
      intro heq; unfold Pure.fullSlotMask32 at heq
      simp [heq] at hall_br
    obtain ⟨hsc48, hstride, hin_ring_fn⟩ := non_allfree_vacated_facts hvac hnall
    change g.sc < 48 at hsc48
    change Pure.sizeClassStride g.sc ≤ g.stride at hstride
    sym_branch hcbnz
    · -- Branch 2: `0x50: cbnz w3, 0x474` taken (`freedMask ||| availMask ≠ 0#32`)
      have hnz : (g.freedMask ||| g.availMask) ≠ 0#32 := by
        intro hz; simp [hz] at hcbnz
      refine reaches_with_regs_u ?_; intro rb1
      have hcs1 : NontrivialFreeCalleeSaved rb0 rb1 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (AtomSep.SimdRegs.eta_eq rb0.simd).symm⟩
      refine Reaches.mono_pre (by sep_frame) (Reaches.mono_pre (hrefold_entry rb1) ?_)
      exact nontrivialFreeRec_llsc_474 hcode hsp_al hsp_bound hcs1 hvac hlast0_st
        ⟨hsc48, hstride, hin_ring_fn hnz⟩ (Or.inl hnall) rfl rfl
    · -- Branch 3: `0x50: cbnz w3` not taken (`freedMask = 0#32 ∧ availMask = 0#32`) -> `0x54..0x58 -> +0x424`
      have hz_or : (g.freedMask ||| g.availMask) = 0#32 :=
        Classical.byContradiction fun hnz => by
          simp [hnz] at hcbnz
      have hav0 : g.availMask = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h := congrArg (fun v => BitVec.getLsbD v i) hz_or
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h
        rw [BitVec.getLsbD_zero]; exact h.2
      have hfm0 : g.freedMask = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h := congrArg (fun v => BitVec.getLsbD v i) hz_or
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h
        rw [BitVec.getLsbD_zero]; exact h.1
      sym_step -- `0x54: cmp w0, #47`
      sym_branch hle_br
      · -- `0x58: b.le 0x424` taken!
        refine reaches_with_regs_u ?_; intro rb1
        have hcs1 : NontrivialFreeCalleeSaved rb0 rb1 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (AtomSep.SimdRegs.eta_eq rb0.simd).symm⟩
        refine Reaches.mono_pre (by sep_frame) (Reaches.mono_pre (hrefold_entry rb1) ?_)
        exact nontrivialFreeRec_queue_424 hpl hcode hsp_al hsp_bound hcs1 hvac hlast0_st
          hnall hsc48 hstride hav0 hfm0 rfl rfl rfl
      · -- Unreachable fallthrough (`g.sc < 48` contradicts `!(w0 <=s 47)`):
        have ht : (BitVec.truncate 32 (BitVec.ofNat 64 g.sc)).sle (BitVec.truncate 32 47#64) = true :=
          (by decide : ∀ k : Fin 48,
            (BitVec.truncate 32 (BitVec.ofNat 64 k.val)).sle (BitVec.truncate 32 47#64) = true) ⟨g.sc, hsc48⟩
        exact Bool.noConfusion (ht.symm.trans hle_br)

/-! ## 3. Recursive Induction & Top-Level `nontrivial_free` Contracts -/

/-- Fuel-inductive proof of `nontrivial_free` across arbitrary nested-group collapse chains
    (`48 - g.sc ≤ fuel`, decreasing strictly along `g.sc < pg.sc < 48`). -/
theorem nontrivial_free_rec_fuel {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    {physBudget slotsBudget : Nat} :
    ∀ (fuel : Nat) (rb0 : MachineRegs) (st : Pure.MallocngState) (gPos idx stackRem : Nat)
      (hvac : Pure.VacatedSlotState st gPos idx),
      48 - (st.groups[gPos]'hvac.1).sc ≤ fuel →
      rb0.sp.toNat % 16 = 0 →
      stackRem + 32 ≤ rb0.sp.toNat →
      nontrivialFreeStackNeed (st.groups[gPos]'hvac.1).sc ≤ stackRem + 32 →
      (∀ gx ∈ st.groups, gx.sc = 0 → gx.activeIdx = gx.lastIdx) →
      (∀ gx ∈ st.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1))) →
      (∀ gx ∈ st.groups, gx.sc < 48 → gx.stride < 2 ^ 31) →
      rb0.x0 = (st.groups[gPos]'hvac.1).metaAddr →
      rb0.x1.truncate 32 = BitVec.ofNat 32 idx →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id)
        (ctx ∗ regsOwn rb0 ∗
          ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (stackRem + 32) ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
        (nontrivialFreeRecPostAt vg pl rb0 st
          (st.groups[gPos]'hvac.1)
          physBudget slotsBudget stackRem)
  | 0, rb0, st, gPos, idx, stackRem, hvac, hfuel, hsp_al, hsp_bnd, _,
      hsc0, hlast0, hstr, hx0, hx1 =>
      step_nontrivialFree_entry (vg := vg) hpl hcode hsc_ro hsp_al hsp_bnd hvac hsc0 hlast0 hstr
        hx0 hx1 fun _ _ _ _ hctx => absurd hctx.hsc48 (by omega)
  | fuel + 1, rb0, st, gPos, idx, stackRem, hvac, hfuel, hsp_al, hsp_bnd, hneed,
      hsc0, hlast0, hstr, hx0, hx1 =>
      step_nontrivialFree_entry (vg := vg) hpl hcode hsc_ro hsp_al hsp_bnd hvac hsc0 hlast0 hstr
        hx0 hx1 fun rb1 stMid1 hcs1 hx19_1 hctx =>
          nontrivialFree_nested_304 (vg := vg) hpl hcode hsc_ro hsp_al hsp_bnd hneed hcs1 hx19_1 hctx
            fun rbCall stRec pPos pidx stackRem' hvacRec hlt hpg48 hspC hspBC hneedC
                hsc0C hlast0C hstrC hx0C hx1C =>
              nontrivial_free_rec_fuel (vg := vg) hpl hcode hsc_ro fuel rbCall stRec pPos pidx stackRem' hvacRec
                (by omega) hspC hspBC hneedC hsc0C hlast0C hstrC hx0C hx1C

private theorem vacatedSlotState_extra {st : Pure.MallocngState} {gPos idx : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx) :
    (∀ gx ∈ st.groups, gx.sc = 0 → gx.activeIdx = gx.lastIdx) ∧
    (∀ gx ∈ st.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages →
      (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1))) ∧
    (∀ gx ∈ st.groups, gx.sc < 48 → gx.stride < 2 ^ 31) := by
  obtain ⟨hgPos, _, _, req, off, _, hinv_w⟩ := hvac
  unfold Pure.withDummyUserAlloc at hinv_w
  rw [List.getElem?_eq_getElem hgPos] at hinv_w
  dsimp only at hinv_w
  let g0 := st.groups[gPos]'hgPos
  let gw : Pure.GroupDesc := { g0 with slots := g0.slots.set idx (.userAlloc st.nextAllocId req off) }
  let stw : Pure.MallocngState := { st with nextAllocId := st.nextAllocId + 1, groups := st.groups.set gPos gw }
  change Pure.MallocngStateInv stw at hinv_w
  have hmem_map : ∀ gx ∈ st.groups, ∃ gy ∈ stw.groups,
      gy.sc = gx.sc ∧ gy.activeIdx = gx.activeIdx ∧ gy.lastIdx = gx.lastIdx ∧
      gy.mapPages = gx.mapPages ∧ gy.stride = gx.stride := by
    intro gx hgx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
    have hi_w : i < stw.groups.length := by dsimp only [stw]; rw [List.length_set]; exact hi
    refine ⟨stw.groups[i]'hi_w, List.getElem_mem hi_w, ?_⟩
    dsimp only [stw]
    by_cases heq : i = gPos
    · subst heq; rw [List.getElem_set_self]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [List.getElem_set_ne (Ne.symm heq)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun gx hgx h0 => ?_, fun gx hgx h48 hl0 hmp => ?_, fun gx hgx h48 => ?_⟩
  · obtain ⟨gy, hgy, h1, h2, h3, _, _⟩ := hmem_map gx hgx
    rw [← h2, ← h3]; exact hinv_w.sc0_active_eq_last gy hgy (h1.trans h0)
  · obtain ⟨gy, hgy, h1, _, h3, h4, _⟩ := hmem_map gx hgx
    rw [← h1, ← h4]; exact hinv_w.single_mmap_sc_ge28 gy hgy (h1 ▸ h48) (h3.trans hl0) (h4 ▸ hmp)
  · obtain ⟨gy, hgy, h1, _, _, _, h5⟩ := hmem_map gx hgx
    rw [← h5]; exact hinv_w.stride_lt_2pow31 gy hgy (h1 ▸ h48)

/-- Strengthened recursive contract (`nontrivialFreeRecPost`, preserving `stOut.metaAreas = st.metaAreas`)
    for `nontrivial_free(g.metaAddr, idx)` at `pl.atomAddr nontrivial_freeAtom.id`. -/
theorem nontrivial_free_rec_ok {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 : MachineRegs} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget stackRem : Nat}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : stackRem + 32 ≤ rb0.sp.toNat)
    (hneed : nontrivialFreeStackNeed (st.groups[gPos]'hvac.1).sc ≤ stackRem + 32)
    (hx0 : rb0.x0 = (st.groups[gPos]'hvac.1).metaAddr)
    (hx1 : rb0.x1.truncate 32 = BitVec.ofNat 32 idx) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id)
      (ctx ∗ regsOwn rb0 ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (stackRem + 32) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (nontrivialFreeRecPostAt vg pl rb0 st
        (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem) := by
  obtain ⟨hsc0_st, hlast0_st, hsc48_stride_st⟩ := vacatedSlotState_extra hvac
  exact nontrivial_free_rec_fuel (vg := vg) hpl hcode hsc_ro (48 - (st.groups[gPos]'hvac.1).sc)
    rb0 st gPos idx stackRem hvac (Nat.le_refl _) hsp_al hsp_bound hneed
    hsc0_st hlast0_st hsc48_stride_st hx0 hx1

/-- Top-level `nontrivialFreeRetPost` contract for `nontrivial_free(g.metaAddr, idx)` at
    `pl.atomAddr nontrivial_freeAtom.id`. -/
theorem nontrivial_free_ok {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 : MachineRegs} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget stackRem : Nat}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : stackRem + 32 ≤ rb0.sp.toNat)
    (hneed : nontrivialFreeStackNeed (st.groups[gPos]'hvac.1).sc ≤ stackRem + 32)
    (hx0 : rb0.x0 = (st.groups[gPos]'hvac.1).metaAddr)
    (hx1 : rb0.x1.truncate 32 = BitVec.ofNat 32 idx) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id)
      (ctx ∗ regsOwn rb0 ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (stackRem + 32) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (nontrivialFreeRetPostAt vg pl rb0 st
        (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem) :=
  Reaches.mono_post (nontrivialFreeRecPost_to_retPost (vg := vg) pl rb0 st _ physBudget slotsBudget stackRem)
    (nontrivial_free_rec_ok (vg := vg) hpl hcode hsc_ro hvac hsp_al hsp_bound hneed hx0 hx1)

/-- Symbol-addressed `nontrivial_free` contract at `pl.symAddr "nontrivial_free"` for any
    `stackRem ≥ 1536` (`1568` bytes total stack, sufficient for all size classes `sc`). -/
theorem nontrivial_free_sym_ok {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 : MachineRegs} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget stackRem : Nat}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : stackRem + 32 ≤ rb0.sp.toNat)
    (hrem : 1536 ≤ stackRem)
    (hx0 : rb0.x0 = (st.groups[gPos]'hvac.1).metaAddr)
    (hx1 : rb0.x1.truncate 32 = BitVec.ofNat 32 idx) :
    Reaches onExit (pl.symAddr "nontrivial_free")
      (ctx ∗ regsOwn rb0 ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (stackRem + 32) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (nontrivialFreeRetPostAt vg pl rb0 st
        (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem) := by
  rw [hpl.sym_nontrivial_free]
  have h1568 := nontrivialFreeStackNeed_le_1568 (st.groups[gPos]'hvac.1).sc
  exact nontrivial_free_ok (vg := vg) hpl hcode hsc_ro hvac hsp_al hsp_bound (by omega) hx0 hx1

end VerifiedLibraries.Mallocng

end
