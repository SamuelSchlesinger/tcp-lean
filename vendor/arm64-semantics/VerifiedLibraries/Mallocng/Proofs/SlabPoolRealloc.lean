/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.SlabPoolBase
public import VerifiedLibraries.Mallocng.Proofs.Realloc

/-!
# `.gib2` `SlabPool` `.struct` Growth `realloc` Contracts (`SlabPoolRealloc`)

Proves `SlabPoolBounds`-parametric `__libc_realloc` and `realloc` growth contracts over
`SlabPool` for `.struct` allocations across all three `mallocng` paths (in-place slack growth,
`sc = 63` `mremap`, and `malloc + memcpy + free` fallback).

Zero `RustStd` imports.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

private theorem slab_realloc_wrap_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {spec : AbiSpec}
    (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx spec) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx spec := by
  rw [hpl.sym_realloc]
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hpc : pl.atomAddr reallocAtom.id = pl.atomAddr reallocAtom.id + BitVec.ofNat 64 0 := by
    simp
  have htgt : pl.callTarget reallocAtom.id 0 (.sym "__libc_realloc" false) =
      pl.symAddr "__libc_realloc" := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hpl.ven_realloc]; rfl
  have hrel : relocSiteAt reallocAtom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym "__libc_realloc" false, addend := 0 } := by
    decide
  rw [hpc]
  refine step_atom_tail_jump26 hcode_wrap hrel (by decide) (by decide) (by rfl)
    (by decide) (by decide) hsp (Nat.le_refl _) ?_
  rw [htgt]
  exact hok

/-- Pure precondition for `.struct` growth `realloc(ptr, newReq)` on `SlabPool`. -/
@[expose] def SlabReallocGrowStructReqOk (b : SlabPoolBudget) (ptr : BitVec 64)
    (bs : List (BitVec 8)) (oldReq : Nat) (p : BitVec 64) (newReq : Nat) : Prop :=
  p = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ newReq ∧
  (b.recordStructRealloc oldReq newReq).StructValid ∧
  ((newReq ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
   (newReq ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240))

theorem libc_realloc_slabPool_grow_struct_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (b : SlabPoolBudget)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocCustomSpec 4960
        (fun p newReq =>
          ⌜SlabReallocGrowStructReqOk b ptr bs oldReq p newReq⌝ ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          SlabBlock γ γTemp .struct ptr oldReq ∗
          SlabPool cfg γ γTemp pl b)
        (fun _ newReq newPtr =>
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          SlabBlock γ γTemp .struct newPtr newReq ∗
          SlabPool cfg γ γTemp pl (b.recordStructRealloc oldReq newReq))) := by
  have hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hdeps_ctx : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans (Entails.trans hctx (by unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame))
      need_locks_zero_of_libcCtx
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [reallocCustomSpec]
  let newReq := rb0.x1.toNat
  refine Reaches.assert_pure (φ := SlabReallocGrowStructReqOk b ptr bs oldReq rb0.x0 newReq)
    (by sep_frame) fun ⟨hx0, hptr_nz, hbs_le, hold1, hle, hstr', hreg⟩ => ?_
  conv => lhs; rw [SlabBlock_struct]
  rw [SlabPool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun tempTable => ?_
  refine Reaches.assert_pure
    (φ := b.BudgetBounds ∧ newReq ≤ 2 ^ 30 ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mmapAllocPageBytes newReq 4080 ≤ VaGranularity.gib2.slotBytes)
    (by
      refine Entails.trans
        (show _ ⊢ MallocngHeapPAt .gib2 (SlabPoolStatePred cfg b tempTable) γ pl 0 0 by sep_frame) ?_
      unfold MallocngHeapPAt
      refine sepExists_elim fun st => sepExists_elim fun pe =>
        sepExists_elim fun se => sepExists_elim fun _ => ?_
      refine pure_sepConj_elim_left fun ⟨_, _, hP⟩ => ?_
      have hreg_p :
          (newReq ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
          (newReq ≤ Pure.SLAB_REGIME2_MAX_REQ ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240) :=
        hreg.imp id fun ⟨hr, hc, hm⟩ => ⟨by unfold Pure.SLAB_REGIME2_MAX_REQ; omega, hc, hm⟩
      obtain ⟨h1g, hmax, hslb, _, _, _, _⟩ :=
        (slabPoolStateInv_pre_call_headroom_of_cfg hcfg hP).1 newReq hreg_p
      exact pure_intro ⟨hP.budget_bounds, h1g, hmax, hslb⟩)
    fun ⟨hb, hnew_1g, hnew_max, hslot_bytes⟩ => ?_
  obtain ⟨hbAlloc, hbRealloc⟩ :=
    Pure.PurePoolBudget.BudgetBounds_recordStructRealloc (oldReq := oldReq) hb hstr' hreg
  let pa0 := Pure.reallocPhysCost newReq
  let sa0 := Pure.reallocSlotsCost newReq
  let P := SlabPoolStatePred cfg b tempTable
  let Q := SlabPoolStatePred cfg (b.recordStructAlloc newReq) tempTable
  let R := SlabPoolStatePred cfg (b.recordStructRealloc oldReq newReq) tempTable
  have h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocReqStepSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngHeapPAt .gib2 Q γ pl)
        (MallocngBlock γ) newReq pa0 sa0 4880) := by
    have hmmap_cap : maxMmapSlotReqAt .gib2 = 2 ^ 31 - 4096 := rfl
    refine libc_malloc_impl_req_id_pq_sym_ok hpl deps hctx newReq pa0 sa0 ?_ ?_ (by omega)
    · intro st st'' allocId pe se physRem slotsRem hreq1 hlt hpcost hscost _ _ hP hstep
      obtain ⟨hinv'', _, _, _, haid_ge, hna_out,
        sc, gPos, stMid, hgPos, off, haid_mid, hsc48, hchoice, hpostOk, hextra, _, _, hstOut⟩ := hstep
      have ⟨hpb_rem, hsb_rem, _⟩ := hextra.2.2.2.2.2.2
      have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost hreq1 hlt hsc48 hchoice.to_or
      have hneed_s := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc newReq hlt
      have hP_open := hP.of_budget_sum_le (pa2 := pa0 + pe) (pe2 := 0) (sa2 := sa0 + se) (se2 := 0)
        (by omega) (by omega)
      have hQ0 := Pure.SlabPoolStateInv_alloc_slotted
        .struct hP_open (by simpa using hbAlloc) hreq1 hlt hsc48 hchoice hinv'' haid_ge hna_out
        haid_mid hgPos hpostOk hextra.1 hextra.2.2.2.2.2.2.2.2.2 hstOut
      exact hQ0.of_budget_sum_le (by omega) (by omega)
    · intro st st' newG pe se physRem slotsRem hge _ hpcost hscost _ _ hP hstep
      obtain ⟨_, hpool', _, _, _, _⟩ := Mmap63OpenStepAt.poolStructInv hP.pool_inv hstep
      obtain ⟨hinv', _, _, _, _, hna_out, hsc63, _, hmp_eq, hpb_eq, ⟨off, hsl⟩, hgrps, _, _, hout⟩ := hstep
      have hpg_eq : Process.pageAlignUp (newReq + 20) = Arm64.pageAlignUp (newReq + 20) := rfl
      have hcost_p : Pure.mallocPhysCost newReq = Arm64.pageAlignUp (newReq + 20) + 16384 := by
        unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
      have hcost_s : Pure.mallocSlotsCost newReq = 12 := by
        unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]
      have hmp_pos : 0 < newG.mapPages := by
        rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
      have hma_cases :
          (st'.metaAreas.length = st.metaAreas.length ∧
            physRem = (pa0 + pe) - Process.pageAlignUp (newReq + 20) ∧ slotsRem = (sa0 + se) - 2) ∨
          (st.freeMetaRing = [] ∧ st.availMetaCount = 0 ∧
            st'.metaAreas.length = st.metaAreas.length + 1 ∧
            (pa0 + pe) - Process.pageAlignUp (newReq + 20) - 4096 ≤ physRem ∧ (sa0 + se) - 4 ≤ slotsRem) := by
        rw [hpg_eq]
        rcases hout with ⟨_, hma, _, hrp, hrs⟩ | ⟨_, hfmr, havc, hma, _, _, hrp, _, hrs, _⟩
        · exact Or.inl ⟨hma, hrp, hrs⟩
        · exact Or.inr ⟨hfmr, havc, hma, hrp, hrs⟩
      have hP_open := hP.of_budget_sum_le (pa2 := pa0 + pe) (pe2 := 0) (sa2 := sa0 + se) (se2 := 0)
        (by omega) (by omega)
      have hQ0 := Pure.SlabPoolStateInv_alloc_mmap63
        .struct hP_open (by simpa using hbAlloc) hge (by rw [hpg_eq]; omega) (by omega)
        hinv' hpool' hna_out hsc63 hmp_pos (hpg_eq ▸ hpb_eq) hsl hgrps hma_cases
      have hrem_le : pa0 - Pure.mallocPhysCost newReq ≤ physRem ∧
          sa0 - Pure.mallocSlotsCost newReq ≤ slotsRem := by
        rcases hout with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, hpb_lo, _, hsb_lo, _⟩ <;> omega
      exact hQ0.of_budget_sum_le (by omega) (by omega)
  have h_free : AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt .gib2 Q γ pl) (MallocngHeapPAt .gib2 R γ pl)
        (MallocngBlock γ) ptr oldReq
        (pa0 - Pure.mallocPhysCost newReq) (sa0 - Pure.mallocSlotsCost newReq) 1680) :=
    libc_free_block_pq_sym_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx ptr oldReq
      (pa0 - Pure.mallocPhysCost newReq) (sa0 - Pure.mallocSlotsCost newReq)
      (fun st st2 pe se gPos idx allocId off unmapPages hgPos hidx _ _ hQ hsl _ hpost => by
        simpa [R, SlabPoolStatePred] using
          Pure.SlabPoolStateInv_free_nonTemp
            .struct (Or.inr rfl) hQ hgPos hidx hsl hpost.inv (hpost.pool_inv hQ.pool_inv)
            hpost.allocTable_eq hpost.meta_next.1 hpost.phys_sum hpost.mapped_count_eq
            hpost.mmap_and_refund.2 (groupsSubPreserved_to_pure hpost.vac_counts_sub.2))
  have hPR_inplace : ReallocInplaceReqStepAt .gib2 P R ptr oldReq newReq pa0 sa0 := by
    intro st pe se allocId _ gPos idx off hgPos hidx _ _ hP _ _ _ _ hsl hsc48 hle' hfit h131 _ _
    have hlt_thr : newReq < Pure.MMAP_THRESHOLD := by change newReq < 131052; omega
    simpa [R, SlabPoolStatePred] using
      Pure.SlabPoolStateInv_realloc_in_place
        hP hbRealloc hgPos hidx hsl hsc48 hle' hfit hlt_thr
  have hPR_mremap : ReallocMremapReqStepAt .gib2 P R ptr oldReq newReq pa0 sa0 := by
    intro st pe se allocId _ gPos off hgPos hidx0 newBase newPages _ hcap hP _ _ _ _ hsl0 hsc63
      hmp_le hnp_eq _ hthr _ _ hpa_ge _ hmin hal hva
    simpa [R, SlabPoolStatePred] using
      Pure.SlabPoolStateInv_realloc_mremap
        hP hbRealloc (by rw [maxHeapPhysInit_gib2] at hcap; exact hcap)
        hgPos hidx0 hsl0 hsc63 hmp_le hnp_eq hthr hpa_ge hmin hal hva
  have hcall := AbiCallOk.frame (ghostNatMapAuth γTemp tempTable)
    (libc_realloc_grow_req_pqr_sym_ok_at (vg := .gib2) (P := P) (Q := Q) (R := R) (γ := γ)
      hpl deps (SlabPoolStatePred_shiftMono cfg _ _) hcode_lr hsc_ro hdeb_ro hdeps_ctx
      ptr bs oldReq newReq pa0 sa0 h_malloc h_free hPR_inplace hPR_mremap)
    rb0 4960 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · have hrebud : MallocngHeapPAt .gib2 P γ pl 0 0 ⊢ MallocngHeapPAt .gib2 P γ pl pa0 sa0 :=
      MallocngHeapPAt_rebudget fun st pe1 se1 _ hP => by
        have hreg_p :
            (newReq ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
            (newReq ≤ Pure.SLAB_REGIME2_MAX_REQ ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240) :=
          hreg.imp id fun ⟨hr, hc, hm⟩ => ⟨by unfold Pure.SLAB_REGIME2_MAX_REQ; omega, hc, hm⟩
        obtain ⟨_, _, _, _, _, hrc_p, hrc_s⟩ :=
          (slabPoolStateInv_pre_call_headroom_of_cfg hcfg hP).1 newReq hreg_p
        exact ⟨pe1 - pa0, se1 - sa0, by dsimp only [pa0]; omega, by dsimp only [sa0]; omega,
          hP.of_budget_sum_le (by dsimp only [pa0]; omega) (by dsimp only [sa0]; omega)⟩
    dsimp only [AbiSpec.frame, reallocGrowReqStepSpecAt]
    have hp_in : rb0.x0 = ptr ∧ rb0.x1.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
        oldReq ≤ newReq ∧ 1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
        Pure.mmapAllocPageBytes newReq 4080 ≤ VaGranularity.gib2.slotBytes ∧
        Pure.reallocPhysCost newReq ≤ pa0 ∧ Pure.reallocSlotsCost newReq ≤ sa0 :=
      ⟨hx0, rfl, hptr_nz, hbs_le, hle, by omega, hnew_max, hslot_bytes, Nat.le_refl _, Nat.le_refl _⟩
    refine Entails.trans
      (stepPull_free (A := MallocngHeapPAt .gib2 P γ pl 0 0) (B := emp)
        (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl)) ?_
    refine Entails.trans (sepConj_mono hrebud Entails.rfl) ?_
    sep_frame
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [AbiSpec.frame, reallocGrowReqStepSpecAt, reallocGrowSpec]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hnz', hal', hva', h64'⟩ => ?_
    refine pure_sepConj_intro_left ⟨hnz', hal', hva', h64'⟩ ?_
    have hblk' : MallocngBlock γ rb'.x0 newReq ⊢ SlabBlock γ γTemp .struct rb'.x0 newReq := by
      rw [SlabBlock_struct]
      exact pure_sepConj_intro_left hnew_max Entails.rfl
    have hheap' : MallocngHeapPAt .gib2 R γ pl
        (pa0 - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
        (sa0 - Pure.reallocSlotsCost newReq) ⊢ MallocngHeapPAt .gib2 R γ pl 0 0 :=
      MallocngHeapPAt_mono (SlabPoolStatePred_shiftMono cfg _ _) (Nat.zero_le _) (Nat.zero_le _)
    rw [SlabPool_eq_exists_heap]
    refine Entails.trans
      (sepConj_mono
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono hblk' hheap')))
        Entails.rfl) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo rb'.x0 .full bs ∗
      ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      SlabBlock γ γTemp .struct rb'.x0 newReq ∗
      (ghostNatMapAuth γTemp tempTable ∗ MallocngHeapPAt .gib2 R γ pl 0 0)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepExists_intro (fun t => ghostNatMapAuth γTemp t ∗
        MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordStructRealloc oldReq newReq) t) γ pl 0 0)
        tempTable)))

theorem realloc_slabPool_grow_struct_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (b : SlabPoolBudget)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocCustomSpec 4960
        (fun p newReq =>
          ⌜SlabReallocGrowStructReqOk b ptr bs oldReq p newReq⌝ ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          SlabBlock γ γTemp .struct ptr oldReq ∗
          SlabPool cfg γ γTemp pl b)
        (fun _ newReq newPtr =>
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          SlabBlock γ γTemp .struct newPtr newReq ∗
          SlabPool cfg γ γTemp pl (b.recordStructRealloc oldReq newReq))) :=
  slab_realloc_wrap_sym_ok hpl
    (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame))
    (libc_realloc_slabPool_grow_struct_sym_ok hpl deps hctx ptr bs oldReq b hcfg)

end VerifiedLibraries.Mallocng

end
