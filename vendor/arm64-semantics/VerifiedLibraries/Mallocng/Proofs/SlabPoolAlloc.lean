/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.SlabPoolBase
public import VerifiedLibraries.Mallocng.Proofs.Calloc
import VerifiedLibraries.Mallocng.Proofs.CallocMmap

/-!
# `.gib2` `SlabPool` & `CompactSlabPool` `malloc`, `free`, & `calloc` Contracts (`SlabPoolAlloc`)

Proves `SlabPoolBounds`-parametric C allocator contracts over `SlabPool` and `CompactSlabPool`:
1. `__libc_malloc_impl` / `malloc` for `.perm`, `.struct`, and `.temp` allocations on `SlabPool`,
2. `__libc_free` / `free` for non-`.temp` and `.temp` (ghost-retiring) blocks on `SlabPool`,
3. Zero-filled `calloc(nmemb, sz)` (`1 ≤ nmemb * sz ≤ CALLOC_ALLZEROP_ZERO_MAX`) on `SlabPool`,
4. `malloc` (`.perm`, `.struct`, `.temp`) and `free` contracts on `CompactSlabPool`.

Zero `RustStd` imports.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. `SlabPool` `malloc` Contracts -/

/-- Unified pure precondition across `.perm`, `.struct`, and `.temp` `SlabPool` allocations. -/
@[expose] def SlabAllocReqOk (b : SlabPoolBudget) (k : SlabBlockKind) (req : Nat) : Prop :=
  1 ≤ req ∧
  (b.BudgetBounds → (b.recordAlloc k req).BudgetBounds) ∧
  ((req ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
   (req ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240))

theorem SlabAllocReqOk.le_regime1 {b : SlabPoolBudget} {k : SlabBlockKind} {req : Nat}
    (h : SlabAllocReqOk b k req) : req ≤ Pure.SLAB_REGIME1_MAX_REQ := by
  rcases h.2.2 with ⟨hr, _, _⟩ | ⟨hr, _, _⟩
  · exact hr
  · unfold Pure.SLAB_REGIME1_MAX_REQ; omega

theorem libc_malloc_slabPool_kind_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (k : SlabBlockKind) (b : SlabPoolBudget)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocCustomSpec 4880
        (fun req => ⌜SlabAllocReqOk b k req⌝ ∗ SlabPool cfg γ γTemp pl b)
        (fun req ptr =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗
          SlabBlock γ γTemp k ptr req ∗
          SlabPool cfg γ γTemp pl (b.recordAlloc k req))) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mallocCustomSpec]
  let req := rb0.x0.toNat
  refine Reaches.assert_pure (φ := SlabAllocReqOk b k req) (by sep_frame)
    fun hreq_ok => ?_
  obtain ⟨hreq1, hb_step, hreg⟩ := hreq_ok
  rw [SlabPool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun tempTable => ?_
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        0 + pe ≤ maxHeapPhysInit .gib2 ∧
      SlabPoolStatePred cfg b tempTable st 0 pe 0 se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hbOut := hb_step hP.budget_bounds
  have hreg_p :
      (req ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
      (req ≤ Pure.SLAB_REGIME2_MAX_REQ ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240) :=
    hreg.imp id fun ⟨hr, hc, hm⟩ => ⟨by unfold Pure.SLAB_REGIME2_MAX_REQ; omega, hc, hm⟩
  obtain ⟨hreq_1g, hreq_hi, _, hm_p, hm_s, hrc_p, hrc_s⟩ :=
    (slabPoolStateInv_pre_call_headroom_of_cfg hcfg hP).1 req hreg_p
  have hP_open := hP.of_budget_sum_le (pa2 := pe) (pe2 := 0) (sa2 := se) (se2 := 0)
    (by omega) (by omega)
  apply slab_reaches_abi_bupd_post
  by_cases hlt : req < Pure.MMAP_THRESHOLD
  · have hopen := AbiCallOk.frame (ghostNatMapAuth γTemp tempTable)
      (libc_malloc_impl_slotted_id_open_ok_at (vg := .gib2) (γ := γ) hpl deps hctx
        st retiredIds pe se 4880 false (by decide)) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [AbiSpec.frame, mallocImplSlottedOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      simp only [Nat.zero_add]
      have hp_in : 1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
          Pure.mallocPhysCost req ≤ pe ∧ Pure.mallocSlotsCost req ≤ se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            pe ≤ maxHeapPhysInit .gib2 ∧
          metaShiftGuardAt .gib2 st 25 :=
        ⟨hreq1, hlt, hinv, by omega, by omega, by omega, trivial⟩
      sep_frame
    · intro _
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [AbiSpec.frame, mallocImplSlottedOpenIdSpecAt]
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun allocId => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun st'' => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun physRem => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun slotsRem => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
      obtain ⟨hinv'', hcap'', _, _, haid_ge, hna_out,
        sc, gPos, stMid, hgPos, off, haid_mid, hsc48, hchoice, hpostOk, hextra, _, _, hstOut⟩ := hstep
      have hP'' := (Pure.SlabPoolStateInv_alloc_slotted
        k hP_open hbOut hreq1 hlt hsc48 hchoice hinv'' haid_ge hna_out
        haid_mid hgPos hpostOk hextra.1 hextra.2.2.2.2.2.2.2.2.2 hstOut).rebudget_zero
      simp only [Nat.add_zero] at hP''
      refine Entails.trans ?_ (bupd_frame_l _ _)
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
      exact finish_slabPool_malloc_post (retiredIds := retiredIds) (ptr := rb'.x0)
        hP hreq_hi haid_ge hinv'' hcap'' hP''
  · have hge : Pure.MMAP_THRESHOLD ≤ req := Nat.le_of_not_lt hlt
    have hopen := AbiCallOk.frame (ghostNatMapAuth γTemp tempTable)
      (libc_malloc_impl_mmap_id_open_ok_at (vg := .gib2) (γ := γ) hpl deps hctx
        st retiredIds pe se 4880 false (by decide)) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [AbiSpec.frame, mallocImplMmapOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      simp only [Nat.zero_add]
      have hmmap_cap : maxMmapSlotReqAt .gib2 = 2 ^ 31 - 4096 := rfl
      have hp_in : Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ maxMmapSlotReqAt .gib2 ∧
          Pure.MallocngStateInv st ∧ Pure.mallocPhysCost req ≤ pe ∧
          Pure.mallocSlotsCost req ≤ se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            pe ≤ maxHeapPhysInit .gib2 ∧
          metaShiftGuardAt .gib2 st 0 :=
        ⟨hge, by omega, hinv, by omega, by omega, by omega, trivial⟩
      sep_frame
    · intro _
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [AbiSpec.frame, mallocImplMmapOpenIdSpecAt]
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun st' => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun newG => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun physRem => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun slotsRem => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
      obtain ⟨_, hpool', _, _, _, _⟩ := Mmap63OpenStepAt.poolStructInv hP_open.pool_inv hstep
      obtain ⟨hinv', hcap', _, _, _, hna_out, hsc63, _, hmp_eq, hpb_eq, ⟨off, hsl⟩, hgrps, _, _, hout⟩ := hstep
      have hpg_eq : Process.pageAlignUp (req + 20) = Arm64.pageAlignUp (req + 20) := rfl
      have hcost_p : Pure.mallocPhysCost req = Arm64.pageAlignUp (req + 20) + 16384 := by
        unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
      have hcost_s : Pure.mallocSlotsCost req = 12 := by
        unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]
      have hmp_pos : 0 < newG.mapPages := by
        rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
      have hma_cases :
          (st'.metaAreas.length = st.metaAreas.length ∧
            physRem = pe - Process.pageAlignUp (req + 20) ∧ slotsRem = se - 2) ∨
          (st.freeMetaRing = [] ∧ st.availMetaCount = 0 ∧
            st'.metaAreas.length = st.metaAreas.length + 1 ∧
            pe - Process.pageAlignUp (req + 20) - 4096 ≤ physRem ∧ se - 4 ≤ slotsRem) := by
        rw [hpg_eq]
        rcases hout with ⟨_, hma, _, hrp, hrs⟩ | ⟨_, hfmr, havc, hma, _, _, hrp, _, hrs, _⟩
        · exact Or.inl ⟨hma, hrp, hrs⟩
        · exact Or.inr ⟨hfmr, havc, hma, hrp, hrs⟩
      have hP' := (Pure.SlabPoolStateInv_alloc_mmap63
        k hP_open hbOut hge (by rw [hpg_eq]; omega) (by omega) hinv' hpool'
        hna_out hsc63 hmp_pos (hpg_eq ▸ hpb_eq) hsl hgrps hma_cases).rebudget_zero
      simp only [Nat.add_zero] at hP'
      refine Entails.trans ?_ (bupd_frame_l _ _)
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
      exact finish_slabPool_malloc_post (retiredIds := retiredIds) (ptr := rb'.x0)
        hP hreq_hi (Nat.le_refl _) hinv' hcap' hP'

theorem malloc_slabPool_kind_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (k : SlabBlockKind) (b : SlabPoolBudget)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocCustomSpec 4880
        (fun req => ⌜SlabAllocReqOk b k req⌝ ∗ SlabPool cfg γ γTemp pl b)
        (fun req ptr =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗
          SlabBlock γ γTemp k ptr req ∗
          SlabPool cfg γ γTemp pl (b.recordAlloc k req))) :=
  malloc_wrap_sym_ok hpl (Entails.trans hctx (sepConj_elim_left _ _))
    (libc_malloc_slabPool_kind_sym_ok hpl deps hctx k b hcfg)

/-! ## 2. `SlabPool` `free` Contracts (`.perm`, `.struct`, `.temp`) -/

theorem libc_free_slabPool_nonTemp_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    {k : SlabBlockKind} (hk : k = .perm ∨ k = .struct)
    (ptr : BitVec 64) (req : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeCustomSpec 1680
        (fun p => ⌜p = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ⌝ ∗
          ptsToUninit ptr req ∗ SlabBlock γ γTemp k ptr req ∗ SlabPool cfg γ γTemp pl b)
        (fun _ => SlabPool cfg γ γTemp pl (b.recordFree k req))) := by
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hdeps_ctx : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans (Entails.trans hctx (by unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame))
      need_locks_zero_of_libcCtx
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [freeCustomSpec]
  have hblk_m : SlabBlock γ γTemp k ptr req ⊢ ⌜ptr ≠ 0#64⌝ ∗ MallocngBlock γ ptr req :=
    Entails.trans (slabBlock_nonnull_bounds γ γTemp k ptr req)
      (pure_sepConj_elim_left fun ⟨hnz, _, _, _⟩ =>
        pure_sepConj_intro_left hnz (slabBlock_to_m_block γ γTemp k ptr req))
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono hblk_m Entails.rfl)))))) ?_
  refine Reaches.assert_pure (φ := rb0.x0 = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ)
    (by sep_frame) fun ⟨hx0, _, _⟩ => ?_
  refine Reaches.assert_pure (φ := ptr ≠ 0#64) (by sep_frame) fun hptr_nz => ?_
  rw [SlabPool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun tempTable => ?_
  have hstep := AbiCallOk.frame (ghostNatMapAuth γTemp tempTable)
    (libc_free_block_pq_sym_ok_at (vg := .gib2)
      (P := SlabPoolStatePred cfg b tempTable)
      (Q := SlabPoolStatePred cfg (b.recordFree k req) tempTable)
      (γ := γ) hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx ptr req 0 0
      (fun st st2 pe se gPos idx allocId off unmapPages hgPos hidx _hinv _hcap hP hsl _hptr hpost => by
        simpa [SlabPoolStatePred] using Pure.SlabPoolStateInv_free_nonTemp
          k hk hP hgPos hidx hsl hpost.inv (hpost.pool_inv hP.pool_inv)
          hpost.allocTable_eq hpost.meta_next.1 hpost.phys_sum hpost.mapped_count_eq
          hpost.mmap_and_refund.2 (groupsSubPreserved_to_pure hpost.vac_counts_sub.2)))
    rb0 1680 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hstep)
  · dsimp only [AbiSpec.frame, freeBlockStepSpec, freeBlockBudgetSpec]
    have hp_in : rb0.x0 = ptr ∧ ptr ≠ 0#64 := ⟨hx0, hptr_nz⟩
    sep_frame
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [AbiSpec.frame, freeBlockStepSpec, freeBlockBudgetSpec]
    rw [SlabPool_eq_exists_heap]
    refine Entails.trans
      (sepConj_mono
        (MallocngHeapPAt_mono (SlabPoolStatePred_shiftMono cfg _ _) (Nat.zero_le _) (Nat.zero_le _))
        Entails.rfl) ?_
    refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
    exact sepExists_intro (fun t => ghostNatMapAuth γTemp t ∗
      MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordFree k req) t) γ pl 0 0) tempTable

theorem free_slabPool_nonTemp_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    {k : SlabBlockKind} (hk : k = .perm ∨ k = .struct)
    (ptr : BitVec 64) (req : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeCustomSpec 1680
        (fun p => ⌜p = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ⌝ ∗
          ptsToUninit ptr req ∗ SlabBlock γ γTemp k ptr req ∗ SlabPool cfg γ γTemp pl b)
        (fun _ => SlabPool cfg γ γTemp pl (b.recordFree k req))) := by
  have hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  exact free_wrap_sym_ok hpl hcode_wrap
    (libc_free_slabPool_nonTemp_sym_ok hpl deps hctx hk ptr req b)

theorem libc_free_slabPool_temp_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (req : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeCustomSpec 1680
        (fun p => ⌜p = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ⌝ ∗
          ptsToUninit ptr req ∗ SlabBlock γ γTemp .temp ptr req ∗ SlabPool cfg γ γTemp pl b)
        (fun _ => SlabPool cfg γ γTemp pl (b.recordFree .temp req))) := by
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hdeps_ctx : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans (Entails.trans hctx (by unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame))
      need_locks_zero_of_libcCtx
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [freeCustomSpec]
  refine Reaches.assert_pure (φ := rb0.x0 = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ)
    (by sep_frame) fun ⟨hx0, _, _⟩ => ?_
  conv => lhs; rw [SlabBlock_temp]; unfold MallocngBlockWithId; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun allocId₀ => Reaches.exists_left fun info => ?_
  refine Reaches.assert_pure
    (φ := ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
      info.ptr = ptr ∧ info.reqSize = req)
    (by sep_frame) fun ⟨hptr_nz, hptr_al, hptr_64, hinfo_ptr, hinfo_req⟩ => ?_
  rw [SlabPool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun tempTable => ?_
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        0 + pe ≤ maxHeapPhysInit .gib2 ∧
      SlabPoolStatePred cfg b tempTable st 0 pe 0 se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  refine Reaches.assert_pure (φ := st.allocTable allocId₀ = some (Pure.encodeBlockInfo info))
    (by
      refine Entails.trans
        (stepPull_free (A := ghostNatMapAuth γ st.allocTable)
          (B := ghostNatMapFrag γ allocId₀ .full (Pure.encodeBlockInfo info))
          (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl)) ?_
      exact Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
        (Entails.trans (sepConj_elim_left _ _) ghostNatMap_lookup))
    fun htbl₀ => ?_
  refine Reaches.assert_pure (φ := tempTable allocId₀ = some [1#8])
    (by
      refine Entails.trans
        (stepPull_free (A := ghostNatMapAuth γTemp tempTable)
          (B := ghostNatMapFrag γTemp allocId₀ .full [1#8])
          (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl)) ?_
      exact Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
        (Entails.trans (sepConj_elim_left _ _) ghostNatMap_lookup))
    fun htemp₀ => ?_
  have hreq_lt : info.reqSize < 2 ^ 64 := by
    have : ptr.toNat ≠ 0 := fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
    rw [hinfo_req]; omega
  obtain ⟨gPos₀, idx₀, hgPos₀, hidx₀, off₀, _, hsl_raw, hptr_raw, _⟩ :=
    Pure.lookupUserAlloc hinv hreq_lt htbl₀
  have hsl₀ : (st.groups[gPos₀]'hgPos₀).slots[idx₀]'hidx₀ = .userAlloc allocId₀ req off₀ := by
    rwa [hinfo_req] at hsl_raw
  have hptr₀ : ptr = (st.groups[gPos₀]'hgPos₀).slotAddr idx₀ + BitVec.ofNat 64 (16 * off₀) := by
    rwa [hinfo_ptr] at hptr_raw
  refine Reaches.assert_pure
    (φ := ∀ (gPos idx allocId off : Nat) (hgPos : gPos < st.groups.length)
      (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      allocId = allocId₀)
    (by
      refine Entails.trans (show _ ⊢ sepList (groupSepAt .gib2) st.groups by sep_frame) ?_
      refine slab_entails_pure_forall fun gPos => slab_entails_pure_forall fun idx =>
        slab_entails_pure_forall fun allocId => slab_entails_pure_forall fun off =>
        slab_entails_pure_forall fun hgPos => slab_entails_pure_forall fun hidx =>
        slab_entails_pure_forall fun hsl => slab_entails_pure_forall fun hptr_eq => ?_
      exact userAlloc_allocId_eq_of_groupsSep hgPos hidx hsl hptr_eq hgPos₀ hidx₀ hsl₀ hptr₀)
    fun huniq => ?_
  have hmk_blk : ghostNatMapFrag γ allocId₀ .full (Pure.encodeBlockInfo info) ⊢
      MallocngBlock γ ptr req := by
    unfold MallocngBlock
    refine Entails.trans ?_ (sepExists_intro _ allocId₀)
    refine Entails.trans ?_ (sepExists_intro _ info)
    exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_64, hinfo_ptr, hinfo_req⟩ Entails.rfl
  apply slab_reaches_abi_bupd_post
  have hopen := AbiCallOk.frame
    (ghostNatMapAuth γTemp tempTable ∗ ghostNatMapFrag γTemp allocId₀ .full [1#8])
    (libc_free_block_open_ok_at (vg := .gib2) (γ := γ) hpl deps hcode_lf hcode_nf
      hsc_ro hnl0 hdeps_ctx ptr req st retiredIds pe se 1680 (by decide))
    rb0 1680 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [AbiSpec.frame, freeBlockOpenSpecAt]
    unfold allocMetaStateSepAt
    simp only [Nat.zero_add]
    have hp_in : rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st := ⟨hx0, hptr_nz, hinv⟩
    refine Entails.trans
      (stepPull_free (A := ghostNatMapFrag γ allocId₀ .full (Pure.encodeBlockInfo info))
        (B := emp) (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl)) ?_
    refine Entails.trans (sepConj_mono hmk_blk Entails.rfl) ?_
    sep_frame
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [AbiSpec.frame, freeBlockOpenSpecAt]
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun allocId => ?_
    unfold freeBlockOpenPostSepAt
    simp only [sepExists_sepConj_left]
    refine sepExists_elim fun gPos => sepExists_elim fun idx => sepExists_elim fun off =>
      sepExists_elim fun hgPos => sepExists_elim fun hidx =>
      sepExists_elim fun st2 => sepExists_elim fun unmapPages => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hsl, hptr_eq, hpost⟩ => ?_
    have haid : allocId = allocId₀ := huniq gPos idx allocId off hgPos hidx hsl hptr_eq
    subst haid
    have href_le : Pure.freePhysRefund req ≤ unmapPages * 4096 := hpost.mmap_and_refund.2
    have hP2 := (Pure.SlabPoolStateInv_free_temp
      hP htemp₀ hgPos hidx hsl hpost.inv (hpost.pool_inv hP.pool_inv) hpost.allocTable_eq
      hpost.meta_next.1 hpost.phys_sum hpost.mapped_count_eq href_le
      (groupsSubPreserved_to_pure hpost.vac_counts_sub.2)).rebudget_zero
    have hpe_eq : 0 + Pure.freePhysRefund req +
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req)) = pe + unmapPages * 4096 := by
      omega
    have hse_eq : 0 + (se + (if 0 < unmapPages then 2 else 0)) =
        se + (if 0 < unmapPages then 2 else 0) := Nat.zero_add _
    rw [hpe_eq, hse_eq] at hP2
    let tOut := Pure.tempTableRetire tempTable allocId
    have hheap : (ghostNatMapAuth γ st2.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) (allocId :: retiredIds) ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        allocMetaStateSepAt .gib2 pl st2 (pe + unmapPages * 4096)
          (se + (if 0 < unmapPages then 2 else 0)) ∗
        sepList (groupSepAt .gib2) st2.groups) ⊢
        MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordFree .temp req) tOut) γ pl 0 0 := by
      unfold allocMetaStateSepAt MallocngHeapPAt
      refine Entails.trans ?_ (sepExists_intro _ st2)
      refine Entails.trans ?_ (sepExists_intro _ (pe + unmapPages * 4096))
      refine Entails.trans ?_ (sepExists_intro _ (se + (if 0 < unmapPages then 2 else 0)))
      refine Entails.trans ?_ (sepExists_intro _ (allocId :: retiredIds))
      simp only [Nat.zero_add]
      have := hpost.meta_next.1; have := hpost.phys_sum
      exact pure_sepConj_intro_left ⟨hpost.inv, by omega, by simpa [SlabPoolStatePred] using hP2⟩
        (by sep_frame)
    refine Entails.trans
      (sepConj_mono hheap (Entails.trans (ghostNatMap_update [1#8] []) (bupd_mono (sepConj_elim_left _ _)))) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
    have ht_eq : (fun k' => if k' = allocId then some [] else tempTable k') = tOut := rfl
    rw [ht_eq, SlabPool_eq_exists_heap]
    refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
    exact sepExists_intro (fun t => ghostNatMapAuth γTemp t ∗
      MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordFree .temp req) t) γ pl 0 0) tOut

theorem free_slabPool_temp_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (req : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeCustomSpec 1680
        (fun p => ⌜p = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ⌝ ∗
          ptsToUninit ptr req ∗ SlabBlock γ γTemp .temp ptr req ∗ SlabPool cfg γ γTemp pl b)
        (fun _ => SlabPool cfg γ γTemp pl (b.recordFree .temp req))) := by
  have hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  exact free_wrap_sym_ok hpl hcode_wrap
    (libc_free_slabPool_temp_sym_ok hpl deps hctx ptr req b)

theorem libc_free_slabPool_kind_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (k : SlabBlockKind) (ptr : BitVec 64) (req : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeCustomSpec 1680
        (fun p => ⌜p = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ⌝ ∗
          ptsToUninit ptr req ∗ SlabBlock γ γTemp k ptr req ∗ SlabPool cfg γ γTemp pl b)
        (fun _ => SlabPool cfg γ γTemp pl (b.recordFree k req))) := by
  cases k with
  | perm => exact libc_free_slabPool_nonTemp_sym_ok hpl deps hctx (Or.inl rfl) ptr req b
  | struct => exact libc_free_slabPool_nonTemp_sym_ok hpl deps hctx (Or.inr rfl) ptr req b
  | temp => exact libc_free_slabPool_temp_sym_ok hpl deps hctx ptr req b

theorem free_slabPool_kind_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (k : SlabBlockKind) (ptr : BitVec 64) (req : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeCustomSpec 1680
        (fun p => ⌜p = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ⌝ ∗
          ptsToUninit ptr req ∗ SlabBlock γ γTemp k ptr req ∗ SlabPool cfg γ γTemp pl b)
        (fun _ => SlabPool cfg γ γTemp pl (b.recordFree k req))) := by
  cases k with
  | perm => exact free_slabPool_nonTemp_sym_ok hpl deps hctx (Or.inl rfl) ptr req b
  | struct => exact free_slabPool_nonTemp_sym_ok hpl deps hctx (Or.inr rfl) ptr req b
  | temp => exact free_slabPool_temp_sym_ok hpl deps hctx ptr req b

/-! ## 3. `SlabPool` Zero-Filled `calloc` Contracts (Full-Range & Legacy `≤ 10,908` B) -/

private theorem finish_slabPool_calloc_post {cfg : Pure.SlabPoolBounds}
    {γ γTemp : GName} {pl : LinkPlacement}
    {b : SlabPoolBudget} {k : SlabBlockKind} {total allocId physRem slotsRem : Nat}
    {tempTable : Nat → Option (List (BitVec 8))} {st st'' : Pure.MallocngState}
    {retiredIds : List Nat} {pe se : Nat} {ptr : BitVec 64}
    (hP : SlabPoolStatePred cfg b tempTable st 0 pe 0 se)
    (hreq_hi : total ≤ Pure.MAX_MALLOC_REQ)
    (haid_ge : st.nextAllocId ≤ allocId)
    (hinv'' : Pure.MallocngStateInv st'')
    (hcap'' : 4096 * st''.metaAreas.length + (st''.groups.map Pure.GroupDesc.physBytes).sum +
      physRem ≤ maxHeapPhysInit .gib2)
    (hP'' : Pure.SlabPoolStateInv cfg (b.recordAlloc k total)
      (Pure.tempTableAlloc tempTable k allocId) st'' 0 physRem 0 slotsRem) :
    ((ptsTo ptr .full (List.replicate total 0#8) ∗
      MallocngBlockWithId γ allocId ptr total ∗
      mmapOpenHeapSepAt .gib2 γ pl st'' retiredIds physRem slotsRem) ∗
      ghostNatMapAuth γTemp tempTable) ⊢
    |==> (ptsTo ptr .full (List.replicate total 0#8) ∗
      SlabBlock γ γTemp k ptr total ∗
      SlabPool cfg γ γTemp pl (b.recordAlloc k total)) := by
  let tOut := Pure.tempTableAlloc tempTable k allocId
  have hheap : mmapOpenHeapSepAt .gib2 γ pl st'' retiredIds physRem slotsRem ⊢
      MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordAlloc k total) tOut) γ pl 0 0 := by
    have hp0 : 0 + physRem = physRem := Nat.zero_add _
    have hs0 : 0 + slotsRem = slotsRem := Nat.zero_add _
    rw [← hp0, ← hs0]
    exact mmapOpenHeapSepAt_to_heapPAt hinv'' (by omega) hP''
  cases k with
  | perm =>
    have ht_eq : tOut = tempTable := rfl
    refine Entails.trans ?_ (bupd_intro _)
    rw [SlabPool_eq_exists_heap]
    refine Entails.trans
      (sepConj_mono (sepConj_mono_right _ (sepConj_mono MallocngBlockWithId_to_block hheap)) Entails.rfl) ?_
    have hblk : MallocngBlock γ ptr total ⊢ SlabBlock γ γTemp .perm ptr total :=
      pure_sepConj_intro_left hreq_hi Entails.rfl
    refine Entails.trans
      (sepConj_mono (sepConj_mono_right _ (sepConj_mono hblk Entails.rfl)) Entails.rfl) ?_
    rw [ht_eq]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo ptr .full (List.replicate total 0#8) ∗ SlabBlock γ γTemp .perm ptr total ∗
      (ghostNatMapAuth γTemp tempTable ∗
        MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordAlloc .perm total) tempTable) γ pl 0 0)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _
      (sepExists_intro (fun t => ghostNatMapAuth γTemp t ∗
        MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordAlloc .perm total) t) γ pl 0 0) tempTable))
  | struct =>
    have ht_eq : tOut = tempTable := rfl
    refine Entails.trans ?_ (bupd_intro _)
    rw [SlabPool_eq_exists_heap]
    refine Entails.trans
      (sepConj_mono (sepConj_mono_right _ (sepConj_mono MallocngBlockWithId_to_block hheap)) Entails.rfl) ?_
    have hblk : MallocngBlock γ ptr total ⊢ SlabBlock γ γTemp .struct ptr total :=
      pure_sepConj_intro_left hreq_hi Entails.rfl
    refine Entails.trans
      (sepConj_mono (sepConj_mono_right _ (sepConj_mono hblk Entails.rfl)) Entails.rfl) ?_
    rw [ht_eq]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo ptr .full (List.replicate total 0#8) ∗ SlabBlock γ γTemp .struct ptr total ∗
      (ghostNatMapAuth γTemp tempTable ∗
        MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordAlloc .struct total) tempTable) γ pl 0 0)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _
      (sepExists_intro (fun t => ghostNatMapAuth γTemp t ∗
        MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordAlloc .struct total) t) γ pl 0 0) tempTable))
  | temp =>
    have hfresh : tempTable allocId = none := hP.tempTable_none_of_ge_nextAllocId haid_ge
    refine Entails.trans
      (sepConj_mono (sepConj_mono_right _ (sepConj_mono_right _ hheap))
        (ghostNatMap_insert [1#8] hfresh)) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
    have ht_eq : (fun k' => if k' = allocId then some [1#8] else tempTable k') = tOut := rfl
    rw [ht_eq, SlabPool_eq_exists_heap]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo ptr .full (List.replicate total 0#8) ∗
      (MallocngBlockWithId γ allocId ptr total ∗ ghostNatMapFrag γTemp allocId .full [1#8]) ∗
      (ghostNatMapAuth γTemp tOut ∗
        MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordAlloc .temp total) tOut) γ pl 0 0)) ?_
    refine sepConj_mono_right _ (sepConj_mono ?_
      (sepExists_intro (fun t => ghostNatMapAuth γTemp t ∗
        MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordAlloc .temp total) t) γ pl 0 0) tOut))
    unfold SlabBlock
    dsimp only []
    exact pure_sepConj_intro_left hreq_hi
      (sepExists_intro (fun aid =>
        MallocngBlockWithId γ aid ptr total ∗ ghostNatMapFrag γTemp aid .full [1#8]) allocId)

/-- Full-range zero-filled `calloc(nmemb, sz)` over `SlabPool cfg` for all `SlabAllocReqOk b k (nmemb * sz)`
    when linked with strong `malloc_allzeropAtom`. -/
theorem calloc_slabPool_zeroed_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl_m : MallocngPlacement pl) (hpl_ext : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx_m : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (k : SlabBlockKind) (b : SlabPoolBudget)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (slabCallocCustomSpec 4928
        (fun nmemb sz =>
          let total := nmemb * sz
          ⌜SlabAllocReqOk b k total⌝ ∗
          SlabPool cfg γ γTemp pl b)
        (fun nmemb sz ptr =>
          let total := nmemb * sz
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + total ≤ USER_VA_LIMIT ∧ ptr.toNat + total ≤ 2 ^ 64⌝ ∗
          ptsTo ptr .full (List.replicate total 0#8) ∗
          SlabBlock γ γTemp k ptr total ∗
          SlabPool cfg γ γTemp pl (b.recordAlloc k total))) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [slabCallocCustomSpec]
  let total := rb0.x0.toNat * rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := SlabAllocReqOk b k total)
    (by sep_frame) fun ⟨hreq1, hb_step, hreg⟩ => ?_
  rw [SlabPool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun tempTable => ?_
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        0 + pe ≤ maxHeapPhysInit .gib2 ∧
      SlabPoolStatePred cfg b tempTable st 0 pe 0 se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hbOut := hb_step hP.budget_bounds
  have hreg_p :
      (total ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
      (total ≤ Pure.SLAB_REGIME2_MAX_REQ ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240) :=
    hreg.imp id fun ⟨hr, hc, hm⟩ => ⟨by unfold Pure.SLAB_REGIME2_MAX_REQ; omega, hc, hm⟩
  obtain ⟨_, hreq_hi, hle_slot, hm_p, hm_s, hrc_p, hrc_s⟩ :=
    (slabPoolStateInv_pre_call_headroom_of_cfg hcfg hP).1 total hreg_p
  have hP_open := hP.of_budget_sum_le (pa2 := pe) (pe2 := 0) (sa2 := se) (se2 := 0)
    (by omega) (by omega)
  apply slab_reaches_abi_bupd_post
  by_cases hlt_thr : total < Pure.MMAP_THRESHOLD
  · have hopen := AbiCallOk.frame (ghostNatMapAuth γTemp tempTable)
      (calloc_slotted_open_id_sym_ok_at (vg := .gib2) (γ := γ)
        hpl_m hpl_ext deps hctx_m hcode_calloc hcode_allzerop hmemset st retiredIds pe se)
      rb0 4928 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [AbiSpec.frame, callocSlottedOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      simp only [Nat.zero_add]
      have hp_in : 1 ≤ total ∧ total < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
          Pure.mallocPhysCost total ≤ pe ∧ Pure.mallocSlotsCost total ≤ se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            pe ≤ maxHeapPhysInit .gib2 ∧
          metaShiftGuardAt .gib2 st 25 :=
        ⟨hreq1, hlt_thr, hinv, by omega, by omega, by omega, trivial⟩
      sep_frame
    · intro _
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [AbiSpec.frame, callocSlottedOpenIdSpecAt, callocOpenIdSpecAt]
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun allocId => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun st'' => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun physRem => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun slotsRem => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64, hstep⟩ => ?_
      obtain ⟨hinv'', hcap'', _, _, haid_ge, hna_out,
        sc, gPos, stMid, hgPos, off, haid_mid, hsc48, hchoice, hpostOk, hextra, _, _, hstOut⟩ := hstep
      have hP'' := (Pure.SlabPoolStateInv_alloc_slotted
        k hP_open hbOut hreq1 hlt_thr hsc48 hchoice hinv'' haid_ge hna_out
        haid_mid hgPos hpostOk hextra.1 hextra.2.2.2.2.2.2.2.2.2 hstOut).rebudget_zero
      simp only [Nat.add_zero] at hP''
      refine Entails.trans ?_ (bupd_frame_l _ _)
      refine pure_sepConj_intro_left ⟨hnz, h16, hva, h64⟩ ?_
      exact finish_slabPool_calloc_post (retiredIds := retiredIds) (ptr := rb'.x0)
        hP hreq_hi haid_ge hinv'' hcap'' hP''
  · have hge : Pure.MMAP_THRESHOLD ≤ total := Nat.le_of_not_lt hlt_thr
    have hopen := AbiCallOk.frame (ghostNatMapAuth γTemp tempTable)
      (calloc_mmap63_open_id_sym_ok_at (vg := .gib2) (γ := γ)
        hpl_m hpl_ext deps hctx_m hcode_calloc hcode_allzerop st retiredIds pe se)
      rb0 4928 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [AbiSpec.frame, callocMmap63OpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      simp only [Nat.zero_add]
      have hmax_b : total ≤ maxMmapSlotReqAtBudget .gib2 se := by
        rw [maxMmapSlotReqAtBudget_gib2]
        omega
      have hp_in : Pure.MMAP_THRESHOLD ≤ total ∧ total ≤ maxMmapSlotReqAtBudget .gib2 se ∧
          Pure.MallocngStateInv st ∧ Pure.mallocPhysCost total ≤ pe ∧
          Pure.mallocSlotsCost total ≤ se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            pe ≤ maxHeapPhysInit .gib2 ∧
          metaShiftGuardAt .gib2 st 0 :=
        ⟨hge, hmax_b, hinv, by omega, by omega, by omega, trivial⟩
      sep_frame
    · intro _
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [AbiSpec.frame, callocMmap63OpenIdSpecAt]
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun st' => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun newG => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun physRem => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun slotsRem => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64, hstep⟩ => ?_
      obtain ⟨_, hpool', _, _, _, _⟩ := Mmap63OpenStepAt.poolStructInv hP_open.pool_inv hstep
      obtain ⟨hinv', hcap', _, _, _, hna_out, hsc63, _, hmp_eq, hpb_eq, ⟨off, hsl⟩, hgrps, _, _, hout⟩ := hstep
      have hpg_eq : Process.pageAlignUp (total + 20) = Arm64.pageAlignUp (total + 20) := rfl
      have hcost_p : Pure.mallocPhysCost total = Arm64.pageAlignUp (total + 20) + 16384 := by
        unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
      have hcost_s : Pure.mallocSlotsCost total = 12 := by
        unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]
      have hmp_pos : 0 < newG.mapPages := by
        rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
      have hma_cases :
          (st'.metaAreas.length = st.metaAreas.length ∧
            physRem = pe - Process.pageAlignUp (total + 20) ∧ slotsRem = se - 2) ∨
          (st.freeMetaRing = [] ∧ st.availMetaCount = 0 ∧
            st'.metaAreas.length = st.metaAreas.length + 1 ∧
            pe - Process.pageAlignUp (total + 20) - 4096 ≤ physRem ∧ se - 4 ≤ slotsRem) := by
        rw [hpg_eq]
        rcases hout with ⟨_, hma, _, hrp, hrs⟩ | ⟨_, hfmr, havc, hma, _, _, hrp, _, hrs, _⟩
        · exact Or.inl ⟨hma, hrp, hrs⟩
        · exact Or.inr ⟨hfmr, havc, hma, hrp, hrs⟩
      have hP' := (Pure.SlabPoolStateInv_alloc_mmap63
        k hP_open hbOut hge (by rw [hpg_eq]; omega) (by omega) hinv' hpool'
        hna_out hsc63 hmp_pos (hpg_eq ▸ hpb_eq) hsl hgrps hma_cases).rebudget_zero
      simp only [Nat.add_zero] at hP'
      refine Entails.trans ?_ (bupd_frame_l _ _)
      refine pure_sepConj_intro_left ⟨hnz, h16, hva, h64⟩ ?_
      exact finish_slabPool_calloc_post (retiredIds := retiredIds) (ptr := rb'.x0)
        hP hreq_hi (Nat.le_refl _) hinv' hcap' hP'

/-- Zero-filled `calloc(nmemb, sz)` over `SlabPool cfg` for `1 ≤ nmemb * sz ≤ CALLOC_ALLZEROP_ZERO_MAX`
    (`10,908` B) when linked with strong `malloc_allzeropAtom`. -/
theorem calloc_slabPool_zeroed_le10908_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl_m : MallocngPlacement pl) (hpl_ext : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx_m : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (k : SlabBlockKind) (b : SlabPoolBudget)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (slabCallocCustomSpec 4928
        (fun nmemb sz =>
          let total := nmemb * sz
          ⌜total ≤ CALLOC_ALLZEROP_ZERO_MAX ∧ SlabAllocReqOk b k total⌝ ∗
          SlabPool cfg γ γTemp pl b)
        (fun nmemb sz ptr =>
          let total := nmemb * sz
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + total ≤ USER_VA_LIMIT ∧ ptr.toNat + total ≤ 2 ^ 64⌝ ∗
          ptsTo ptr .full (List.replicate total 0#8) ∗
          SlabBlock γ γTemp k ptr total ∗
          SlabPool cfg γ γTemp pl (b.recordAlloc k total))) := by
  have hfull := calloc_slabPool_zeroed_sym_ok (γ := γ) (γTemp := γTemp)
    hpl_m hpl_ext deps hctx_m hcode_calloc hcode_allzerop hmemset k b hcfg
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.mono_pre ?_ (hfull rb0 4928 hsp0 (Nat.le_refl _))
  dsimp only [slabCallocCustomSpec]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact pure_sepConj_elim_left fun ⟨_, hok⟩ => pure_sepConj_intro_left hok Entails.rfl

/-! ## 4. `CompactSlabPool` C Contracts (`malloc` & `free`) -/

theorem malloc_compactSlabPool_perm_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (cb : CompactSlabPoolBudget)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocCustomSpec 4880
        (fun req =>
          ⌜1 ≤ req ∧ req ≤ 16 * (2 ^ 20) ∧
            cb.permCount + 1 ≤ 4 ∧
            cb.mmapPhysCapSum ≤ 200000000 ∧
            cb.mmapCount ≤ 120⌝ ∗
          CompactSlabPool cfg γ γTemp pl cb)
        (fun req ptr =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗
          SlabBlock γ γTemp .perm ptr req ∗
          CompactSlabPool cfg γ γTemp pl (cb.recordPerm req))) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mallocCustomSpec]
  rw [CompactSlabPool_eq_exists]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun bs => Reaches.exists_left fun bmp =>
    Reaches.exists_left fun bmc => Reaches.exists_left fun b => ?_
  refine Reaches.assert_pure
    (φ := (1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ 16 * (2 ^ 20) ∧
      cb.permCount + 1 ≤ 4 ∧ cb.mmapPhysCapSum ≤ 200000000 ∧ cb.mmapCount ≤ 120) ∧
      CompactSlabBudgetWitness bs bmp bmc cb b)
    (by sep_frame)
    fun ⟨⟨h1, hreq16, hpc4, hcap200, hcnt120⟩, hw⟩ => ?_
  rcases hw with ⟨hbs, hbmp, hbmc, hpc, hps, hpw, hsc, hsw, hmp, hmc, htu⟩
  let req := rb0.x0.toNat
  have hst_req := pureMaxSlottedStride_le_mul req
  have hwt_req := pureMaxSlottedWeight_le_mul req
  have hsl_le1 : Pure.pureSlottedCountCost req ≤ 1 := by
    unfold Pure.pureSlottedCountCost; split <;> omega
  have hperm' : (b.recordPerm req).PermValid := by
    unfold Pure.PurePoolBudget.PermValid Pure.PurePoolBudget.recordPerm; dsimp only []; omega
  have hreg : req ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240 :=
    ⟨by omega, by omega, by omega⟩
  have hok : SlabAllocReqOk b .perm req :=
    ⟨h1, fun hb => Pure.PurePoolBudget.BudgetBounds_recordPerm hb hperm' (Or.inr hreg), Or.inr hreg⟩
  have hw' : CompactSlabBudgetWitness bs bmp bmc (cb.recordPerm req) (b.recordPerm req) := by
    unfold CompactSlabBudgetWitness CompactSlabPoolBudget.recordPerm Pure.PurePoolBudget.recordPerm
    dsimp only []
    exact ⟨hbs, hbmp, hbmc, by omega, by omega, by omega, hsc, hsw, by omega, by omega, htu⟩
  have hcall := malloc_slabPool_kind_sym_ok (cfg := cfg) (γ := γ) (γTemp := γTemp)
    hpl deps hctx .perm b hcfg rb0 4880 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · dsimp only [mallocCustomSpec]
    have hp_in : SlabAllocReqOk b .perm rb0.x0.toNat := hok
    sep_frame
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [mallocCustomSpec]
    rw [CompactSlabPool_eq_exists]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine Entails.trans ?_ (sepExists_intro _ bmp)
    refine Entails.trans ?_ (sepExists_intro _ bmc)
    refine Entails.trans ?_ (sepExists_intro _ (b.recordPerm req))
    exact pure_sepConj_intro_left hw' Entails.rfl

theorem malloc_compactSlabPool_struct_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (cb : CompactSlabPoolBudget)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocCustomSpec 4880
        (fun req =>
          ⌜1 ≤ req ∧ req ≤ 4 * (2 ^ 20) ∧
            cb.structCount + 1 ≤ 8 ∧
            cb.mmapPhysCapSum ≤ 200000000 ∧
            cb.mmapCount ≤ 120⌝ ∗
          CompactSlabPool cfg γ γTemp pl cb)
        (fun req ptr =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗
          SlabBlock γ γTemp .struct ptr req ∗
          CompactSlabPool cfg γ γTemp pl (cb.recordStruct req))) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mallocCustomSpec]
  rw [CompactSlabPool_eq_exists]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun bs => Reaches.exists_left fun bmp =>
    Reaches.exists_left fun bmc => Reaches.exists_left fun b => ?_
  refine Reaches.assert_pure
    (φ := (1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ 4 * (2 ^ 20) ∧
      cb.structCount + 1 ≤ 8 ∧ cb.mmapPhysCapSum ≤ 200000000 ∧ cb.mmapCount ≤ 120) ∧
      CompactSlabBudgetWitness bs bmp bmc cb b)
    (by sep_frame)
    fun ⟨⟨h1, hreq4, hsc8, hcap200, hcnt120⟩, hw⟩ => ?_
  rcases hw with ⟨hbs, hbmp, hbmc, hpc, hps, hpw, hsc, hsw, hmp, hmc, htu⟩
  let req := rb0.x0.toNat
  have hwt_req := pureMaxSlottedWeight_le_mul req
  have hsl_le1 : Pure.pureSlottedCountCost req ≤ 1 := by
    unfold Pure.pureSlottedCountCost; split <;> omega
  have hstr' : (b.recordStructAlloc req).StructValid := by
    unfold Pure.PurePoolBudget.StructValid Pure.PurePoolBudget.recordStructAlloc; dsimp only []; omega
  have hreg : req ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240 :=
    ⟨by omega, by omega, by omega⟩
  have hok : SlabAllocReqOk b .struct req :=
    ⟨h1, fun hb => Pure.PurePoolBudget.BudgetBounds_recordStructAlloc hb hstr' (Or.inr hreg),
      Or.inr hreg⟩
  have hw' : CompactSlabBudgetWitness bs bmp bmc (cb.recordStruct req) (b.recordStructAlloc req) := by
    unfold CompactSlabBudgetWitness CompactSlabPoolBudget.recordStruct Pure.PurePoolBudget.recordStructAlloc
    dsimp only []
    exact ⟨hbs, hbmp, hbmc, hpc, hps, hpw, by omega, by omega, by omega, by omega, htu⟩
  have hcall := malloc_slabPool_kind_sym_ok (cfg := cfg) (γ := γ) (γTemp := γTemp)
    hpl deps hctx .struct b hcfg rb0 4880 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · dsimp only [mallocCustomSpec]
    have hp_in : SlabAllocReqOk b .struct rb0.x0.toNat := hok
    sep_frame
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [mallocCustomSpec]
    rw [CompactSlabPool_eq_exists]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine Entails.trans ?_ (sepExists_intro _ bmp)
    refine Entails.trans ?_ (sepExists_intro _ bmc)
    refine Entails.trans ?_ (sepExists_intro _ (b.recordStructAlloc req))
    exact pure_sepConj_intro_left hw' Entails.rfl

theorem malloc_compactSlabPool_temp_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (cb : CompactSlabPoolBudget)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocCustomSpec 4880
        (fun req =>
          ⌜1 ≤ req ∧ req ≤ 32 * (2 ^ 20) + 8 ∧
            cb.tempUsed + 1 ≤ Pure.MAX_TEMP_USED ∧
            cb.mmapPhysCapSum ≤ 200000000 ∧
            cb.mmapCount ≤ 120⌝ ∗
          CompactSlabPool cfg γ γTemp pl cb)
        (fun req ptr =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗
          SlabBlock γ γTemp .temp ptr req ∗
          CompactSlabPool cfg γ γTemp pl (cb.recordTemp req))) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mallocCustomSpec]
  rw [CompactSlabPool_eq_exists]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun bs => Reaches.exists_left fun bmp =>
    Reaches.exists_left fun bmc => Reaches.exists_left fun b => ?_
  refine Reaches.assert_pure
    (φ := (1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ 32 * (2 ^ 20) + 8 ∧
      cb.tempUsed + 1 ≤ Pure.MAX_TEMP_USED ∧ cb.mmapPhysCapSum ≤ 200000000 ∧ cb.mmapCount ≤ 120) ∧
      CompactSlabBudgetWitness bs bmp bmc cb b)
    (by sep_frame)
    fun ⟨⟨h1, hreq32, htmp_max, hcap200, hcnt120⟩, hw⟩ => ?_
  rcases hw with ⟨hbs, hbmp, hbmc, hpc, hps, hpw, hsc, hsw, hmp, hmc, htu⟩
  let req := rb0.x0.toNat
  have hreg : req ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240 :=
    ⟨by omega, by omega, by omega⟩
  have hok : SlabAllocReqOk b .temp req :=
    ⟨h1, fun hb => Pure.PurePoolBudget.BudgetBounds_recordTempAlloc hb (by omega) (Or.inr hreg),
      Or.inr hreg⟩
  have hw' : CompactSlabBudgetWitness bs bmp bmc (cb.recordTemp req) (b.recordTempAlloc req) := by
    unfold CompactSlabBudgetWitness CompactSlabPoolBudget.recordTemp Pure.PurePoolBudget.recordTempAlloc
    dsimp only []
    exact ⟨hbs, hbmp, hbmc, hpc, hps, hpw, hsc, hsw, by omega, by omega, by omega⟩
  have hcall := malloc_slabPool_kind_sym_ok (cfg := cfg) (γ := γ) (γTemp := γTemp)
    hpl deps hctx .temp b hcfg rb0 4880 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · dsimp only [mallocCustomSpec]
    have hp_in : SlabAllocReqOk b .temp rb0.x0.toNat := hok
    sep_frame
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [mallocCustomSpec]
    rw [CompactSlabPool_eq_exists]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine Entails.trans ?_ (sepExists_intro _ bmp)
    refine Entails.trans ?_ (sepExists_intro _ bmc)
    refine Entails.trans ?_ (sepExists_intro _ (b.recordTempAlloc req))
    exact pure_sepConj_intro_left hw' Entails.rfl

theorem free_compactSlabPool_kind_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (k : SlabBlockKind) (ptr : BitVec 64) (req : Nat) (cb : CompactSlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeCustomSpec 1680
        (fun p => ⌜p = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ⌝ ∗
          ptsToUninit ptr req ∗ SlabBlock γ γTemp k ptr req ∗ CompactSlabPool cfg γ γTemp pl cb)
        (fun _ => CompactSlabPool cfg γ γTemp pl (cb.recordFree k req))) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [freeCustomSpec]
  rw [CompactSlabPool_eq_exists]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun bs => Reaches.exists_left fun bmp =>
    Reaches.exists_left fun bmc => Reaches.exists_left fun b => ?_
  refine Reaches.assert_pure
    (φ := (rb0.x0 = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ) ∧
      CompactSlabBudgetWitness bs bmp bmc cb b)
    (by sep_frame)
    fun ⟨⟨hx0, h1, hmax⟩, hw⟩ => ?_
  rcases hw with ⟨hbs, hbmp, hbmc, hpc, hps, hpw, hsc, hsw, hmp, hmc, htu⟩
  have hw' : CompactSlabBudgetWitness bs bmp bmc (cb.recordFree k req) (b.recordFree k req) := by
    unfold CompactSlabBudgetWitness CompactSlabPoolBudget.recordFree Pure.PurePoolBudget.recordFree
    dsimp only []
    exact ⟨hbs, hbmp, hbmc, hpc, hps, hpw, hsc, hsw, by omega, by omega, by rw [htu]⟩
  have hcall := free_slabPool_kind_sym_ok (cfg := cfg) (γ := γ) (γTemp := γTemp)
    hpl deps hctx k ptr req b rb0 1680 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · dsimp only [freeCustomSpec]
    have hp_in : rb0.x0 = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ := ⟨hx0, h1, hmax⟩
    sep_frame
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [freeCustomSpec]
    rw [CompactSlabPool_eq_exists]
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine Entails.trans ?_ (sepExists_intro _ bmp)
    refine Entails.trans ?_ (sepExists_intro _ bmc)
    refine Entails.trans ?_ (sepExists_intro _ (b.recordFree k req))
    exact pure_sepConj_intro_left hw' Entails.rfl

end VerifiedLibraries.Mallocng

end
