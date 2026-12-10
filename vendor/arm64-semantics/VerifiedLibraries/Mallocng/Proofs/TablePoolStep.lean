/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.TablePoolBase

/-!
# `MallocngHeapP` Step Wrappers & Pure Transition Lemmas (`TablePoolStep`)

Bridges open-state `mallocng` contracts (`libc_malloc_impl_slotted_open_ok`,
`libc_malloc_impl_mmap_open_ok`, `libc_free_block_open_ok`, `step_free_null_0`) to
predicate-parameterized `MallocngHeapP P → MallocngHeapP Q` symbol contracts, and proves pure
preservation of `CommonStructWf`, `swissSurplus`, `smallSpent`, `mappedGroupCount`,
`PoolSmallGroupWf`, and `PoolTierCountsOk` across all `malloc`, `free`, and `realloc` transitions.

Zero `RustStd` imports.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. Generic `AbiCallOk` Combinators & Open-Heap Conversions -/

theorem abiCallOk_frame_left {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} (F : SepProp) {spec : AbiSpec}
    (hok : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => F ∗ spec.pre rb
        post := fun rb rb' => F ∗ spec.post rb rb' } := by
  refine AbiCallOk.conseq (spec := spec.frame F) (Nat.le_refl _)
    (fun _ => Entails.of_eq (sepConj_comm _ _))
    (fun _ _ => Entails.of_eq (sepConj_comm _ _))
    (AbiCallOk.frame F hok)

theorem abiCallOk_exists_pre {α : Type} {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {stackNeed : Nat}
    {pre : α → MachineRegs → SepProp} {post : MachineRegs → MachineRegs → SepProp}
    (hok : ∀ a : α, AbiCallOk onExit entry ctx ⟨stackNeed, pre a, post⟩) :
    AbiCallOk onExit entry ctx ⟨stackNeed, fun rb => ∃ₛ a : α, pre a rb, post⟩ := by
  intro rb stackProvided hsp hle
  dsimp only
  conv => lhs; simp only [sepExists_sepConj_right]
  exact Reaches.exists_left fun a => hok a rb stackProvided hsp hle

theorem abiCallOk_pure_pre {φ : MachineRegs → Prop} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {stackNeed : Nat}
    {pre : MachineRegs → SepProp} {post : MachineRegs → MachineRegs → SepProp}
    (hok : ∀ rb, φ rb → AbiCallOk onExit entry ctx ⟨stackNeed, pre, post⟩) :
    AbiCallOk onExit entry ctx ⟨stackNeed, fun rb => ⌜φ rb⌝ ∗ pre rb, post⟩ := by
  intro rb stackProvided hsp hle
  dsimp only
  refine Reaches.assert_pure (φ := φ rb) (by sep_frame) fun hφ => ?_
  refine Reaches.mono_pre (by sep_frame) (hok rb hφ rb stackProvided hsp hle)

theorem mmapOpenHeapSep_to_heapP {Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {physAvail physExtra slotsAvail slotsExtra : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hQ : Q st physAvail physExtra slotsAvail slotsExtra) :
    mmapOpenHeapSep γ pl st retiredIds (physAvail + physExtra) (slotsAvail + slotsExtra) ⊢
      MallocngHeapP Q γ pl physAvail slotsAvail := by
  unfold mmapOpenHeapSep allocMetaStateSep MallocngHeapP
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ physExtra)
  refine Entails.trans ?_ (sepExists_intro _ slotsExtra)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  exact pure_sepConj_intro_left ⟨hinv, hcap, hQ⟩ (by sep_frame)

/-! ## 2. Symbol-Level `P → Q` Contracts Over `MallocngHeapP` -/

/-- Symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` stepping `MallocngHeapP P → MallocngHeapP Q`
    (`fastSmall = false`, `fastOnly = false`, `stackNeed := 4880`). -/
theorem libc_malloc_impl_pq_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail →
      Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ Pure.MAX_HEAP_PHYS_INIT →
      P st physAvail pe slotsAvail se →
      SlottedOpenStep false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req)
        (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req)
        (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      Pure.mallocPhysCost req ≤ physAvail →
      Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ Pure.MAX_HEAP_PHYS_INIT →
      P st physAvail pe slotsAvail se →
      Mmap63OpenStep false req (physAvail + pe) (slotsAvail + se) st st' newG physRem slotsRem →
      Q st' (physAvail - Pure.mallocPhysCost req)
        (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req)
        (slotsRem - (slotsAvail - Pure.mallocSlotsCost req))) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocStepSpec (MallocngHeapP P γ pl) (MallocngHeapP Q γ pl)
        (MallocngBlock γ) physAvail slotsAvail 4880) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [mallocStepSpec, mallocNonOomSpec]
  refine Reaches.assert_pure
    (φ := 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mallocPhysCost rb0.x0.toNat ≤ physAvail ∧
      Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsAvail)
    (by sep_frame) fun ⟨hreq1, hreq_hi, hpcost, hscost⟩ => ?_
  conv => lhs; unfold MallocngHeapP; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ Pure.MAX_HEAP_PHYS_INIT ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  by_cases hlt : rb0.x0.toNat < Pure.MMAP_THRESHOLD
  · have hopen := libc_malloc_impl_slotted_open_ok (γ := γ) hpl deps hctx st retiredIds
      (physAvail + pe) (slotsAvail + se) 4880 false (by decide) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [mallocImplSlottedOpenSpec]
      unfold mmapOpenHeapSep allocMetaStateSep
      have hp_in : 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat < Pure.MMAP_THRESHOLD ∧
          Pure.MallocngStateInv st ∧
          Pure.mallocPhysCost rb0.x0.toNat ≤ physAvail + pe ∧
          Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsAvail + se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            (physAvail + pe) ≤ Pure.MAX_HEAP_PHYS_INIT :=
        ⟨hreq1, hlt, hinv, by omega, by omega, by omega⟩
      sep_frame
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [mallocImplSlottedOpenSpec]
      refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
      have ⟨hinv'', hcap'', _, _, sc, _, _, _, _, hsc48, hchoice, _, hextra, _, _, _⟩ := hstep
      have ⟨hpb_rem, hsb_rem, _⟩ := hextra.2.2.2.2.2.2
      have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost hreq1 hlt hsc48 hchoice.to_or
      have hneed_s := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc rb0.x0.toNat hlt
      let pa' := physAvail - Pure.mallocPhysCost rb0.x0.toNat
      let sa' := slotsAvail - Pure.mallocSlotsCost rb0.x0.toNat
      have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
      have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
      have hQ'' := hslot st st'' pe se rb0.x0.toNat physRem slotsRem hreq1 hlt
        hpcost hscost hinv hcap hP hstep
      have hfold : mmapOpenHeapSep γ pl st'' retiredIds physRem slotsRem ⊢
          MallocngHeapP Q γ pl pa' sa' := by
        rw [← hp_eq, ← hs_eq]
        exact mmapOpenHeapSep_to_heapP hinv'' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap'') hQ''
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ hfold)
  · have hge : Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat := Nat.le_of_not_lt hlt
    have hopen := libc_malloc_impl_mmap_open_ok (γ := γ) hpl deps hctx st retiredIds
      (physAvail + pe) (slotsAvail + se) 4880 false (by decide) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [mallocImplMmapOpenSpec]
      unfold mmapOpenHeapSep allocMetaStateSep
      have hp_in : Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ Pure.MAX_MALLOC_REQ ∧
          Pure.MallocngStateInv st ∧
          Pure.mallocPhysCost rb0.x0.toNat ≤ physAvail + pe ∧
          Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsAvail + se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            (physAvail + pe) ≤ Pure.MAX_HEAP_PHYS_INIT :=
        ⟨hge, hreq_hi, hinv, by omega, by omega, by omega⟩
      sep_frame
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [mallocImplMmapOpenSpec]
      refine sepExists_elim fun st' => sepExists_elim fun newG =>
        sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
      have ⟨hinv', hcap', _, _, _, _, _, _, _, _, _, _, _, _, hout⟩ := hstep
      have hcost_p : Pure.mallocPhysCost rb0.x0.toNat = Arm64.pageAlignUp (rb0.x0.toNat + 20) + 16384 := by
        unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
      have hcost_s : Pure.mallocSlotsCost rb0.x0.toNat = 12 := by
        unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]
      have hrem_le : physAvail - Pure.mallocPhysCost rb0.x0.toNat ≤ physRem ∧
          slotsAvail - Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsRem := by
        rcases hout with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, hpb_lo, _, hsb_lo, _⟩ <;> omega
      let pa' := physAvail - Pure.mallocPhysCost rb0.x0.toNat
      let sa' := slotsAvail - Pure.mallocSlotsCost rb0.x0.toNat
      have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
      have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
      have hQ' := hmmap st st' newG pe se rb0.x0.toNat physRem slotsRem hge hreq_hi
        hpcost hscost hinv hcap hP hstep
      have hfold : mmapOpenHeapSep γ pl st' retiredIds physRem slotsRem ⊢
          MallocngHeapP Q γ pl pa' sa' := by
        rw [← hp_eq, ← hs_eq]
        exact mmapOpenHeapSep_to_heapP hinv' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap') hQ'
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ hfold)

/-- Symbol-level `malloc(req)` stepping `MallocngHeapP P → MallocngHeapP Q`. -/
theorem malloc_pq_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail →
      Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ Pure.MAX_HEAP_PHYS_INIT →
      P st physAvail pe slotsAvail se →
      SlottedOpenStep false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req)
        (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req)
        (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      Pure.mallocPhysCost req ≤ physAvail →
      Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ Pure.MAX_HEAP_PHYS_INIT →
      P st physAvail pe slotsAvail se →
      Mmap63OpenStep false req (physAvail + pe) (slotsAvail + se) st st' newG physRem slotsRem →
      Q st' (physAvail - Pure.mallocPhysCost req)
        (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req)
        (slotsRem - (slotsAvail - Pure.mallocSlotsCost req))) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocStepSpec (MallocngHeapP P γ pl) (MallocngHeapP Q γ pl)
        (MallocngBlock γ) physAvail slotsAvail 4880) := by
  have hcode_wrap : ctx ⊢ CodeAtomLoaded mallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  exact malloc_wrap_sym_ok hpl hcode_wrap
    (libc_malloc_impl_pq_sym_ok hpl deps hctx physAvail slotsAvail hslot hmmap)

/-- Symbol-level `__libc_free(ptr)` on a non-null block stepping `MallocngHeapP P → MallocngHeapP Q`. -/
theorem libc_free_block_pq_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hfree : ∀ (st st' : Pure.MallocngState) (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ Pure.MAX_HEAP_PHYS_INIT →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      FreeBlockOpenPost st gPos idx allocId req off st' unmapPages →
      Q st' (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then 2 else 0))) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapP P γ pl) (MallocngHeapP Q γ pl)
        (MallocngBlock γ) ptr req physAvail slotsAvail 1680) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]
  refine Reaches.assert_pure (φ := rb0.x0 = ptr ∧ ptr ≠ 0#64) (by sep_frame)
    fun ⟨hx0, hptr_nz⟩ => ?_
  conv => lhs; unfold MallocngHeapP; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ Pure.MAX_HEAP_PHYS_INIT ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hopen := libc_free_block_open_ok (γ := γ) hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
    ptr req st retiredIds (physAvail + pe) (slotsAvail + se) 1680 (by decide) rb0 1680 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [freeBlockOpenSpec]
    unfold allocMetaStateSep
    have hp_in : rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st := ⟨hx0, hptr_nz, hinv⟩
    sep_frame
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [freeBlockOpenSpec]
    refine sepExists_elim fun allocId => ?_
    unfold freeBlockOpenPostSep
    refine sepExists_elim fun gPos => sepExists_elim fun idx => sepExists_elim fun off =>
      sepExists_elim fun hgPos => sepExists_elim fun hidx =>
      sepExists_elim fun st' => sepExists_elim fun unmapPages => ?_
    refine pure_sepConj_elim_left fun ⟨hsl, _hptr, hpost⟩ => ?_
    have href_le : Pure.freePhysRefund req ≤ unmapPages * 4096 := hpost.mmap_and_refund.2
    let pe' := pe + (unmapPages * 4096 - Pure.freePhysRefund req)
    let se' := se + (if 0 < unmapPages then 2 else 0)
    have hp_eq : (physAvail + pe) + unmapPages * 4096 = (physAvail + Pure.freePhysRefund req) + pe' := by
      dsimp only [pe']; omega
    have hs_eq : (slotsAvail + se) + (if 0 < unmapPages then 2 else 0) = slotsAvail + se' := by
      dsimp only [se']; omega
    have hcap' : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        (physAvail + Pure.freePhysRefund req) + pe' ≤ Pure.MAX_HEAP_PHYS_INIT := by
      have := hpost.meta_next.1
      have := hpost.phys_sum
      dsimp only [pe']; omega
    have hQ' := hfree st st' pe se gPos idx allocId off unmapPages hgPos hidx hinv hcap hP hsl hpost
    rw [hp_eq, hs_eq]
    simp only [allocMetaStateSepAt_gib64, groupSepAt_gib64]
    unfold allocMetaStateSep MallocngHeapP
    refine Entails.trans ?_ (sepExists_intro _ st')
    refine Entails.trans ?_ (sepExists_intro _ pe')
    refine Entails.trans ?_ (sepExists_intro _ se')
    refine Entails.trans ?_ (sepExists_intro _ (allocId :: retiredIds))
    exact pure_sepConj_intro_left ⟨hpost.inv, hcap', hQ'⟩ (by sep_frame)

/-- Symbol-level `__libc_free(NULL)` over `MallocngHeapP P`. -/
theorem libc_free_null_p_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeNullBudgetSpec (MallocngHeapP P γ pl) physAvail slotsAvail 1680) := by
  rw [hpl.sym_libc_free]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [freeNullBudgetSpec]
  refine Reaches.assert_pure (φ := rb0.x0 = 0#64) (by sep_frame) fun hx0 => ?_
  refine Reaches.mono_pre (by sep_frame) (step_free_null_0 hcode_lf hsp0 hx0)

/-- Unified `__libc_free(p)` (`freeBudgetSpec`) over `MallocngHeapP P`. -/
theorem libc_free_p_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat)
    (hfree : ∀ (req : Nat) (st st' : Pure.MallocngState) (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ Pure.MAX_HEAP_PHYS_INIT →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      FreeBlockOpenPost st gPos idx allocId req off st' unmapPages →
      P st' (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then 2 else 0))) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBudgetSpec (MallocngHeapP P γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [freeBudgetSpec]
  have hpre_or :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
        (MallocngHeapP P γ pl physAvail slotsAvail ∗
          ((⌜rb0.x0 = 0#64 ∧ refund = 0⌝) ∨ₛ
            (∃ₛ req, ⌜rb0.x0 ≠ 0#64 ∧ refund = Pure.freePhysRefund req⌝ ∗
              ptsToUninit rb0.x0 req ∗ MallocngBlock γ rb0.x0 req)))) ⊢
      ((⌜rb0.x0 = 0#64 ∧ refund = 0⌝ ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗ MallocngHeapP P γ pl physAvail slotsAvail)) ∨ₛ
        ((∃ₛ req, ⌜rb0.x0 ≠ 0#64 ∧ refund = Pure.freePhysRefund req⌝ ∗
            ptsToUninit rb0.x0 req ∗ MallocngBlock γ rb0.x0 req) ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗ MallocngHeapP P γ pl physAvail slotsAvail))) := by
    rw [← sepOr_sepConj_left]
    sep_perm
  refine Reaches.mono_pre hpre_or (Reaches.or_left ?_ ?_)
  · refine Reaches.assert_pure (φ := rb0.x0 = 0#64 ∧ refund = 0) (by sep_frame)
      fun ⟨hx0, href0⟩ => ?_
    subst href0; rw [Nat.add_zero]
    have hnull := libc_free_null_p_sym_ok (onExit := onExit) (P := P) (γ := γ)
      hpl hcode_lf physAvail slotsAvail rb0 1680 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ hnull
    dsimp only [freeNullBudgetSpec]; sep_frame
  · simp only [sepExists_sepConj_left]
    refine Reaches.exists_left fun req => ?_
    refine Reaches.assert_pure (φ := rb0.x0 ≠ 0#64 ∧ refund = Pure.freePhysRefund req) (by sep_frame)
      fun ⟨hne, href⟩ => ?_
    subst href
    have hblk := libc_free_block_pq_sym_ok (P := P) (Q := P) (γ := γ)
      hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx rb0.x0 req physAvail slotsAvail
      (hfree req) rb0 1680 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ hblk
    dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]
    have hp : rb0.x0 = rb0.x0 ∧ rb0.x0 ≠ 0#64 := ⟨rfl, hne⟩
    sep_frame

/-- Unified `free(p)` (`freeBudgetSpec`) over `MallocngHeapP P`. -/
theorem free_p_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat)
    (hfree : ∀ (req : Nat) (st st' : Pure.MallocngState) (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ Pure.MAX_HEAP_PHYS_INIT →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      FreeBlockOpenPost st gPos idx allocId req off st' unmapPages →
      P st' (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then 2 else 0))) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBudgetSpec (MallocngHeapP P γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_p_sym_ok hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx refund physAvail slotsAvail hfree)

/-! ## 3. Pool-Mode (`fastSmall = true` / `fastOnly = true`) `malloc` & `free` Step Wrappers -/

/-- Pool-mode `malloc(req)` contract (`pa = 0, sa = 0` on `MallocngHeapP`) stepping `P → Q rb0.x0.toNat`. -/
def mallocPoolStepSpec (γ : GName) (pl : LinkPlacement)
    (reqPre : Nat → Prop) (P : HeapStatePred) (Q : Nat → HeapStatePred)
    (stackNeed : Nat := 4880) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜reqPre rb.x0.toNat⌝ ∗ MallocngHeapP P γ pl 0 0
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    MallocngBlock γ ptr req ∗
    MallocngHeapP (Q req) γ pl 0 0

/-- Symbol-level `malloc(req)` for `mallocPoolStepSpec`, routing `< MMAP_THRESHOLD` through
    `libc_malloc_impl_slotted_open_ok` (`fastSmall = true`) and `≥ MMAP_THRESHOLD` through
    `libc_malloc_impl_mmap_open_ok` (`fastOnly = true`). -/
theorem malloc_pool_step_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {reqPre : Nat → Prop} {P : HeapStatePred} {Q : Nat → HeapStatePred}
    {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hreq_bounds : ∀ req, reqPre req → 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ)
    (hslot_pre : ∀ (st : Pure.MallocngState) (pe se req sc : Nat),
      reqPre req → req < Pure.MMAP_THRESHOLD →
      Pure.MallocngStateInv st →
      P st 0 pe 0 se →
      SlottedSizeClassChoice req sc →
      AllocSlotFastSmallPre sc req st pe se)
    (hslot_post : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      reqPre req → req < Pure.MMAP_THRESHOLD →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤
        Pure.MAX_HEAP_PHYS_INIT →
      P st 0 pe 0 se →
      SlottedOpenStep true req pe se st st'' physRem slotsRem →
      Q req st'' 0 physRem 0 slotsRem)
    (hmmap_pre : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      reqPre req → Pure.MMAP_THRESHOLD ≤ req →
      Pure.MallocngStateInv st →
      P st 0 pe 0 se →
      (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
        Arm64.pageAlignUp (req + 20) ≤ pe ∧ 2 ≤ se)
    (hmmap_post : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      reqPre req → Pure.MMAP_THRESHOLD ≤ req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤
        Pure.MAX_HEAP_PHYS_INIT →
      P st 0 pe 0 se →
      Mmap63OpenStep true req pe se st st' newG physRem slotsRem →
      Q req st' 0 physRem 0 slotsRem) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocPoolStepSpec γ pl reqPre P Q 4880) := by
  have hcode_wrap : ctx ⊢ CodeAtomLoaded mallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  refine malloc_wrap_sym_ok hpl hcode_wrap ?_
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [mallocPoolStepSpec]
  refine Reaches.assert_pure (φ := reqPre rb0.x0.toNat) (by sep_frame) fun hrpre => ?_
  obtain ⟨hreq1, hreq_hi⟩ := hreq_bounds rb0.x0.toNat hrpre
  conv => lhs; unfold MallocngHeapP; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        0 + pe ≤ Pure.MAX_HEAP_PHYS_INIT ∧
      P st 0 pe 0 se)
    (by sep_frame) fun ⟨hinv, hcap0, hP⟩ => ?_
  have hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤
      Pure.MAX_HEAP_PHYS_INIT := by omega
  by_cases hlt : rb0.x0.toNat < Pure.MMAP_THRESHOLD
  · have hopen := libc_malloc_impl_slotted_open_ok (γ := γ) hpl deps hctx st retiredIds
      pe se 4880 true (by decide) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [mallocImplSlottedOpenSpec]
      unfold mmapOpenHeapSep allocMetaStateSep
      simp only [Nat.zero_add]
      have hp_in : 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat < Pure.MMAP_THRESHOLD ∧
          Pure.MallocngStateInv st ∧
          (∀ sc, SlottedSizeClassChoice rb0.x0.toNat sc →
            AllocSlotFastSmallPre sc rb0.x0.toNat st pe se) ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤
            Pure.MAX_HEAP_PHYS_INIT :=
        ⟨hreq1, hlt, hinv, fun sc => hslot_pre st pe se rb0.x0.toNat sc hrpre hlt hinv hP, hcap⟩
      sep_frame
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [mallocImplSlottedOpenSpec]
      refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
      have hQ'' := hslot_post st st'' pe se rb0.x0.toNat physRem slotsRem hrpre hlt hinv hcap hP hstep
      have hfold : mmapOpenHeapSep γ pl st'' retiredIds physRem slotsRem ⊢
          MallocngHeapP (Q rb0.x0.toNat) γ pl 0 0 := by
        simpa only [Nat.zero_add] using
          (mmapOpenHeapSep_to_heapP (physAvail := 0) (physExtra := physRem)
            (slotsAvail := 0) (slotsExtra := slotsRem) hstep.1 (by simpa using hstep.2.1) hQ'')
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ hfold)
  · have hge : Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat := Nat.le_of_not_lt hlt
    have ⟨hfast, hpg, hslots2⟩ := hmmap_pre st pe se rb0.x0.toNat hrpre hge hinv hP
    have hopen := libc_malloc_impl_mmap_open_ok (γ := γ) hpl deps hctx st retiredIds
      pe se 4880 true (by decide) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [mallocImplMmapOpenSpec]
      unfold mmapOpenHeapSep allocMetaStateSep
      simp only [Nat.zero_add]
      have hp_in : Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ Pure.MAX_MALLOC_REQ ∧
          Pure.MallocngStateInv st ∧
          (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
          Arm64.pageAlignUp (rb0.x0.toNat + 20) ≤ pe ∧ 2 ≤ se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤
            Pure.MAX_HEAP_PHYS_INIT :=
        ⟨hge, hreq_hi, hinv, hfast, hpg, hslots2, hcap⟩
      sep_frame
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [mallocImplMmapOpenSpec]
      refine sepExists_elim fun st' => sepExists_elim fun newG =>
        sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
      have hQ' := hmmap_post st st' newG pe se rb0.x0.toNat physRem slotsRem hrpre hge hinv hcap hP hstep
      have hfold : mmapOpenHeapSep γ pl st' retiredIds physRem slotsRem ⊢
          MallocngHeapP (Q rb0.x0.toNat) γ pl 0 0 := by
        simpa only [Nat.zero_add] using
          (mmapOpenHeapSep_to_heapP (physAvail := 0) (physExtra := physRem)
            (slotsAvail := 0) (slotsExtra := slotsRem) hstep.1 (by simpa using hstep.2.1) hQ')
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ hfold)

/-- Symbol-level `free(ptr)` on `MallocngHeapP P γ pl 0 0 → MallocngHeapP Q γ pl 0 0`. -/
theorem free_pool_step_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req : Nat)
    (hfree : ∀ (st st' : Pure.MallocngState) (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤
        Pure.MAX_HEAP_PHYS_INIT →
      P st 0 pe 0 se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      FreeBlockOpenPost st gPos idx allocId req off st' unmapPages →
      Q st' 0 (pe + unmapPages * 4096) 0 (se + (if 0 < unmapPages then 2 else 0))) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      { stackNeed := 1680
        pre := fun rb =>
          ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
          ptsToUninit ptr req ∗
          MallocngBlock γ ptr req ∗
          MallocngHeapP P γ pl 0 0
        post := fun _ _ => MallocngHeapP Q γ pl 0 0 } := by
  refine free_wrap_sym_ok hpl hcode_wrap ?_
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only
  refine Reaches.assert_pure (φ := rb0.x0 = ptr ∧ ptr ≠ 0#64) (by sep_frame)
    fun ⟨hx0, hptr_nz⟩ => ?_
  conv => lhs; unfold MallocngHeapP; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        0 + pe ≤ Pure.MAX_HEAP_PHYS_INIT ∧
      P st 0 pe 0 se)
    (by sep_frame) fun ⟨hinv, hcap0, hP⟩ => ?_
  have hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤
      Pure.MAX_HEAP_PHYS_INIT := by omega
  have hopen := libc_free_block_open_ok (γ := γ) hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
    ptr req st retiredIds pe se 1680 (by decide) rb0 1680 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [freeBlockOpenSpec]
    unfold allocMetaStateSep
    simp only [Nat.zero_add]
    have hp_in : rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st := ⟨hx0, hptr_nz, hinv⟩
    sep_frame
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [freeBlockOpenSpec]
    refine sepExists_elim fun allocId => ?_
    unfold freeBlockOpenPostSep
    refine sepExists_elim fun gPos => sepExists_elim fun idx => sepExists_elim fun off =>
      sepExists_elim fun hgPos => sepExists_elim fun hidx =>
      sepExists_elim fun st' => sepExists_elim fun unmapPages => ?_
    refine pure_sepConj_elim_left fun ⟨hsl, _hptr, hpost⟩ => ?_
    have hcap' : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        0 + (pe + unmapPages * 4096) ≤ Pure.MAX_HEAP_PHYS_INIT := by
      have := hpost.meta_next.1; have := hpost.phys_sum; omega
    have hQ' := hfree st st' pe se gPos idx allocId off unmapPages hgPos hidx hinv hcap hP hsl hpost
    simp only [allocMetaStateSepAt_gib64, groupSepAt_gib64]
    unfold allocMetaStateSep MallocngHeapP
    simp only [Nat.zero_add]
    refine Entails.trans ?_ (sepExists_intro _ st')
    refine Entails.trans ?_ (sepExists_intro _ (pe + unmapPages * 4096))
    refine Entails.trans ?_ (sepExists_intro _ (se + (if 0 < unmapPages then 2 else 0)))
    refine Entails.trans ?_ (sepExists_intro _ (allocId :: retiredIds))
    exact pure_sepConj_intro_left ⟨hpost.inv, hcap', hQ'⟩ (by sep_frame)

/-! ## 4. Pure Transition Lemmas for `CommonStructWf`, `swissSurplus`, `smallSpent`, & `mappedGroupCount` -/

theorem mappedGroupCount_le_93_of_counts {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInv st)
    (hsl5 : Pure.slottedUserAllocCount st ≤ 5)
    (hmm26 : Pure.mmap63UserAllocCount st ≤ 26) :
    mappedGroupCount st ≤ 93 := by
  have h93 := (Pure.groups_length_and_meta_supply_of_small_counts hinv hp hsl5 hmm26).1
  unfold mappedGroupCount
  exact Nat.le_trans (List.length_filter_le _ _) h93

private theorem groupWf_core {st : Pure.MallocngState} {g : Pure.GroupDesc}
    (hgw : Pure.GroupWf st g) :
    g.groupId < st.nextGroupId ∧
    (∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
      g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
    (g.sc < 48 ∨ g.sc = Pure.MMAP_SC) ∧
    (g.sc = Pure.MMAP_SC → g.lastIdx = 0 ∧ 0 < g.mapPages ∧ g.parentSlot = none) :=
  ⟨hgw.1, hgw.2.2.1, hgw.2.2.2.2.2.2.2.2.1, hgw.2.2.2.2.2.2.2.2.2.1⟩

theorem metaAreas_pos_of_group {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {g : Pure.GroupDesc} (hg : g ∈ st.groups) :
    1 ≤ st.metaAreas.length := by
  obtain ⟨_, ⟨ma, hma, _⟩, _, _⟩ := groupWf_core (inv_groups_wf hinv g hg)
  exact List.length_pos_of_mem hma

private theorem nodup_map_eq_of_mem {α : Type} {f : α → Nat} {xs : List α}
    (hnd : (xs.map f).Nodup) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (hf : f x = f y) :
    x = y := by
  induction xs with
  | nil => nomatch hx
  | cons z tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hxtl <;> rcases List.mem_cons.mp hy with rfl | hytl
    · rfl
    · exact absurd (hf ▸ List.mem_map_of_mem hytl) hnd.1
    · exact absurd (hf.symm ▸ List.mem_map_of_mem hxtl) hnd.1
    · exact ih hnd.2 hxtl hytl

private theorem groupSwissSurplus_set_free {g : Pure.GroupDesc}
    {idx allocId req off : Nat} (hdr : Option (BitVec 8 × BitVec 16))
    (hidx : idx < g.slots.length)
    (hsl : g.slots[idx]'hidx = .userAlloc allocId req off) :
    groupSwissSurplus { g with slots := g.slots.set idx (.free hdr) } + reqSwissSurplus g req =
      groupSwissSurplus g := by
  let g1 : Pure.GroupDesc := { g with slots := g.slots.set idx (.free hdr) }
  have hfn : slotSwissSurplus g1 = slotSwissSurplus g := by
    funext sl
    cases sl with
    | userAlloc a r o => exact reqSwissSurplus_congr rfl rfl rfl rfl
    | _ => rfl
  change ((g.slots.set idx (.free hdr)).map (slotSwissSurplus g1)).sum + reqSwissSurplus g req =
    (g.slots.map (slotSwissSurplus g)).sum
  rw [hfn]
  have hs := sum_map_set_eq g.slots hidx (.free hdr) (slotSwissSurplus g)
  rw [hsl] at hs
  dsimp only [slotSwissSurplus] at hs
  omega

private theorem groupSwissSurplus_set_alloc_of_free {g : Pure.GroupDesc}
    {idx allocId req off : Nat} {av : BitVec 32}
    (hidx : idx < g.slots.length)
    (hfree : match g.slots[idx]'hidx with | .free _ => True | _ => False) :
    groupSwissSurplus { g with availMask := av, slots := g.slots.set idx (.userAlloc allocId req off) } =
      groupSwissSurplus g + reqSwissSurplus g req := by
  let g1 : Pure.GroupDesc :=
    { g with availMask := av, slots := g.slots.set idx (.userAlloc allocId req off) }
  have hfn : slotSwissSurplus g1 = slotSwissSurplus g := by
    funext sl
    cases sl with
    | userAlloc a r o => exact reqSwissSurplus_congr rfl rfl rfl rfl
    | _ => rfl
  change ((g.slots.set idx (.userAlloc allocId req off)).map (slotSwissSurplus g1)).sum =
    (g.slots.map (slotSwissSurplus g)).sum + reqSwissSurplus g req
  rw [hfn]
  have hs := sum_map_set_eq g.slots hidx (.userAlloc allocId req off) (slotSwissSurplus g)
  have hz : slotSwissSurplus g (g.slots[idx]'hidx) = 0 := by
    revert hfree; cases g.slots[idx]'hidx <;> simp [slotSwissSurplus]
  rw [hz] at hs
  dsimp only [slotSwissSurplus] at hs
  omega

private theorem groupSwissSurplus_set_resize {g : Pure.GroupDesc}
    {idx allocId oldReq newReq oldOff newOff : Nat}
    (hidx : idx < g.slots.length)
    (hsl : g.slots[idx]'hidx = .userAlloc allocId oldReq oldOff) :
    groupSwissSurplus { g with slots := g.slots.set idx (.userAlloc allocId newReq newOff) } +
      reqSwissSurplus g oldReq =
    groupSwissSurplus g + reqSwissSurplus g newReq := by
  let g1 : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc allocId newReq newOff) }
  have hfn : slotSwissSurplus g1 = slotSwissSurplus g := by
    funext sl
    cases sl with
    | userAlloc a r o => exact reqSwissSurplus_congr rfl rfl rfl rfl
    | _ => rfl
  change ((g.slots.set idx (.userAlloc allocId newReq newOff)).map (slotSwissSurplus g1)).sum +
      reqSwissSurplus g oldReq =
    (g.slots.map (slotSwissSurplus g)).sum + reqSwissSurplus g newReq
  rw [hfn]
  have hs := sum_map_set_eq g.slots hidx (.userAlloc allocId newReq newOff) (slotSwissSurplus g)
  rw [hsl] at hs
  dsimp only [slotSwissSurplus] at hs
  omega

private theorem allocSlotGroupsRel_surplus_eq {st st' : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st)
    (hnd' : (st'.groups.map Pure.GroupDesc.groupId).Nodup)
    (hrel : AllocSlotGroupsRel st st') :
    swissSurplus st' = swissSurplus st := by
  apply Nat.le_antisymm
  · refine nodup_map_sum_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId
      groupSwissSurplus groupSwissSurplus hnd' fun g' hg' hpos => ?_
    rcases hrel.1 g' hg' with ⟨g0, hg0, hgid, hsc, hli, hmp, hstr, hreqs⟩ | ⟨_, hreqs0⟩
    · exact ⟨g0, hg0, hgid, Nat.le_of_eq (groupSwissSurplus_congr hsc hli hmp hstr hreqs)⟩
    · change groupUserAllocReqs g' = [] at hreqs0
      rw [groupSwissSurplus_eq_reqs, hreqs0] at hpos
      simp at hpos
  · refine nodup_map_sum_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId
      groupSwissSurplus groupSwissSurplus (inv_groupId_nodup hinv) fun g0 hg0 _ => ?_
    obtain ⟨g', hg', hgid, _, _, _, _⟩ := hrel.2 g0 hg0
    rcases hrel.1 g' hg' with ⟨g1, hg1, hgid1, hsc1, hli1, hmp1, hstr1, hreqs1⟩ | ⟨hge_ng, _⟩
    · have heq : g1 = g0 :=
        nodup_map_eq_of_mem (inv_groupId_nodup hinv) hg1 hg0 (hgid1.symm.trans hgid)
      subst heq
      exact ⟨g', hg', hgid.symm, Nat.le_of_eq (groupSwissSurplus_congr hsc1 hli1 hmp1 hstr1 hreqs1).symm⟩
    · exfalso
      have hlt_ng := (groupWf_core (inv_groups_wf hinv g0 hg0)).1
      omega

/-- Slotted `malloc` transition (`SlottedOpenStep`) preserves `CommonStructWf`, establishes
    `1 ≤ st''.metaAreas.length`, increments `slottedUserAllocCount` by `1` (preserving
    `mmap63UserAllocCount`), and updates `swissSurplus` by exactly `reqSwissSurplus g commit req`. -/
theorem SlottedOpenStep.common_and_surplus {fastSmall : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st'' : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hcw : CommonStructWf st)
    (hstep : SlottedOpenStep fastSmall req physBudget slotsBudget st st'' physRem slotsRem) :
    CommonStructWf st'' ∧
    1 ≤ st''.metaAreas.length ∧
    Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    st.nextGroupId ≤ st''.nextGroupId ∧
    ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length),
      sc < 48 ∧
      SlottedSizeClassChoice req sc ∧
      (st'.groups[gPos]'hgPos).sc = sc ∧
      AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physRem slotsRem ∧
      swissSurplus st'' = swissSurplus st + reqSwissSurplus (st'.groups[gPos]'hgPos) req ∧
      st''.groups.map Pure.GroupDesc.physBytes = st'.groups.map Pure.GroupDesc.physBytes ∧
      mappedGroupCount st'' = mappedGroupCount st' ∧
      (∀ gidLo bStart bEnd, smallSpent gidLo bStart bEnd st'' = smallSpent gidLo bStart bEnd st') ∧
      st''.nextGroupId = st'.nextGroupId ∧
      (st'.groups.map Pure.GroupDesc.groupId).Nodup ∧
      (∀ p : Pure.GroupDesc → Bool,
        (∀ g1 g2 : Pure.GroupDesc,
          g1.groupId = g2.groupId → g1.sc = g2.sc → g1.lastIdx = g2.lastIdx →
          g1.mapPages = g2.mapPages → g1.stride = g2.stride → p g1 = p g2) →
        (st''.groups.filter p).length = (st'.groups.filter p).length) ∧
      (∀ P : Pure.GroupDesc → Prop,
        (∀ g1 g2 : Pure.GroupDesc,
          g1.groupId = g2.groupId → g1.sc = g2.sc → g1.lastIdx = g2.lastIdx →
          g1.mapPages = g2.mapPages → g1.stride = g2.stride → P g1 → P g2) →
        (∀ g' ∈ st'.groups, P g') → ∀ g'' ∈ st''.groups, P g'') := by
  obtain ⟨hinv'', _, _, _, sc, gPos, st', hgPos, off, hsc48, hchoice, hok0, hextra, _, _, hst''⟩ := hstep
  obtain ⟨hgPos_ok, _, hp'', hsl'', hmm'', _, hpb''⟩ :=
    Pure.PoolStructInv_commitUserAlloc_of_postOk (off := off) hsc48 hok0 (hextra.1 0 (hcw.1.toInFlight 0))
  cases Subsingleton.elim hgPos_ok hgPos
  rw [← hst''] at hp'' hsl'' hmm'' hpb''
  have hsl_tot : Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 :=
    hsl''.trans (congrArg (· + 1) hextra.2.1)
  have hmm_tot : Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st :=
    hmm''.trans hextra.2.2.1
  let g := st'.groups[gPos]'hgPos
  let idx := Pure.ctz32Pure g.availMask
  let g' : Pure.GroupDesc :=
    { g with availMask := Pure.popLowestBit32 g.availMask,
             slots := g.slots.set idx (.userAlloc st'.nextAllocId req off) }
  obtain ⟨hgPos_sf, hidx_lt, hdr3, hsl_free_eq, hg_sc, _, _⟩ := hok0.slot_free_props hsc48
  cases Subsingleton.elim hgPos_sf hgPos
  have hslot_free : match g.slots[idx]'hidx_lt with | .free _ => True | _ => False := by
    dsimp only [g, idx]; rw [hsl_free_eq]; trivial
  have hgrps'' : st''.groups = st'.groups.set gPos g' := by
    rw [hst'']; rfl
  have hnd' : (st'.groups.map Pure.GroupDesc.groupId).Nodup := by
    have heq_map : st''.groups.map Pure.GroupDesc.groupId = st'.groups.map Pure.GroupDesc.groupId := by
      refine List.ext_getElem (by simp [hgrps'']) fun k hk1 hk2 => ?_
      rw [List.getElem_map, List.getElem_map]
      simp only [hgrps'']
      by_cases hk : k = gPos
      · subst hk; rw [List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hk)]
    rw [← heq_map]; exact inv_groupId_nodup hinv''
  have hng'' : st''.nextGroupId = st'.nextGroupId := by rw [hst'']; rfl
  have hcw'' : CommonStructWf st'' := by
    refine ⟨hp'', fun gx hgx h32 r0 hr0 => ?_, fun gx hgx h63 r0 hr0 => ?_⟩
    · rw [hgrps''] at hgx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
      have hi' : i < st'.groups.length := by simpa using hi
      by_cases heq : i = gPos
      · subst heq; rw [List.getElem_set_self] at h32 hr0
        change 32 ≤ g.sc at h32
        have hmem_set : ∀ {sl}, sl ∈ g.slots.set idx (.userAlloc st'.nextAllocId req off) →
            sl = .userAlloc st'.nextAllocId req off ∨ sl ∈ g.slots :=
          fun hm => (List.mem_or_eq_of_mem_set hm).symm
        unfold groupUserAllocReqs at hr0
        rw [List.mem_filterMap] at hr0
        obtain ⟨sl, hsl_m, hsl_r⟩ := hr0
        rcases hmem_set hsl_m with rfl | hold
        · simp at hsl_r; subst hsl_r; exact sc_ge32_req_ge_8000 (hg_sc ▸ h32) hchoice
        · rcases hextra.2.2.2.2.2.1.1 (st'.groups[i]'hi') (List.getElem_mem hi') with
            ⟨g0, hg0, _, hsc0, _, _, _, hreqs0⟩ | ⟨_, hreqs_nil⟩
          · change groupUserAllocReqs (st'.groups[i]'hi') = groupUserAllocReqs g0 at hreqs0
            refine hcw.2.1 g0 hg0 (hsc0 ▸ h32) r0 ?_
            rw [← hreqs0]; unfold groupUserAllocReqs; rw [List.mem_filterMap]
            exact ⟨sl, hold, hsl_r⟩
          · exfalso
            change groupUserAllocReqs (st'.groups[i]'hi') = [] at hreqs_nil
            have : r0 ∈ groupUserAllocReqs (st'.groups[i]'hi') := by
              unfold groupUserAllocReqs; rw [List.mem_filterMap]; exact ⟨sl, hold, hsl_r⟩
            rw [hreqs_nil] at this; nomatch this
      · rw [List.getElem_set_ne (by omega)] at h32 hr0
        rcases hextra.2.2.2.2.2.1.1 (st'.groups[i]'hi') (List.getElem_mem hi') with
          ⟨g0, hg0, _, hsc0, _, _, _, hreqs0⟩ | ⟨_, hreqs_nil⟩
        · change groupUserAllocReqs (st'.groups[i]'hi') = groupUserAllocReqs g0 at hreqs0
          exact hcw.2.1 g0 hg0 (hsc0 ▸ h32) r0 (hreqs0 ▸ hr0)
        · change groupUserAllocReqs (st'.groups[i]'hi') = [] at hreqs_nil
          rw [hreqs_nil] at hr0; nomatch hr0
    · rw [hgrps''] at hgx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
      have hi' : i < st'.groups.length := by simpa using hi
      by_cases heq : i = gPos
      · subst heq; rw [List.getElem_set_self] at h63
        change g.sc = Pure.MMAP_SC at h63; rw [hg_sc] at h63; unfold Pure.MMAP_SC at h63; omega
      · rw [List.getElem_set_ne (by omega)] at h63 hr0
        rcases hextra.2.2.2.2.2.1.1 (st'.groups[i]'hi') (List.getElem_mem hi') with
          ⟨g0, hg0, _, hsc0, _, _, _, hreqs0⟩ | ⟨_, hreqs_nil⟩
        · change groupUserAllocReqs (st'.groups[i]'hi') = groupUserAllocReqs g0 at hreqs0
          exact hcw.2.2 g0 hg0 (hsc0 ▸ h63) r0 (hreqs0 ▸ hr0)
        · change groupUserAllocReqs (st'.groups[i]'hi') = [] at hreqs_nil
          rw [hreqs_nil] at hr0; nomatch hr0
  have hma1 : 1 ≤ st''.metaAreas.length := by
    have hmem'' : g' ∈ st''.groups := by
      rw [hgrps'']
      have hp' : gPos < (st'.groups.set gPos g').length := by simpa using hgPos
      simpa only [List.getElem_set_self] using List.getElem_mem hp'
    exact metaAreas_pos_of_group hinv'' hmem''
  have hsurp'' : swissSurplus st'' = swissSurplus st + reqSwissSurplus g req := by
    have hsurp' := allocSlotGroupsRel_surplus_eq hinv hnd' hextra.2.2.2.2.2.1
    unfold swissSurplus at hsurp' ⊢
    rw [hgrps'']
    have hs := sum_map_set_eq st'.groups hgPos g' groupSwissSurplus
    have hg_eq := groupSwissSurplus_set_alloc_of_free (allocId := st'.nextAllocId) (req := req)
      (off := off) (av := Pure.popLowestBit32 g.availMask) hidx_lt hslot_free
    change groupSwissSurplus g' = groupSwissSurplus g + reqSwissSurplus g req at hg_eq
    dsimp only [g] at hg_eq ⊢
    omega
  have hmp'' : mappedGroupCount st'' = mappedGroupCount st' := by
    unfold mappedGroupCount; rw [hgrps'']
    exact filter_length_set_eq st'.groups hgPos g' _ rfl
  have hsp'' : ∀ gidLo bStart bEnd,
      smallSpent gidLo bStart bEnd st'' = smallSpent gidLo bStart bEnd st' := by
    intro gidLo bStart bEnd
    unfold smallSpent; rw [hgrps'']
    have h1 := sum_map_set_eq st'.groups hgPos g'
      (fun x => if isPoolSmall gidLo bStart bEnd x then x.physBytes else 0)
    have hsum_f : ∀ gs : List Pure.GroupDesc,
        ((gs.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum =
          (gs.map fun x => if isPoolSmall gidLo bStart bEnd x then x.physBytes else 0).sum := by
      intro gs; induction gs with
      | nil => rfl
      | cons x xs ih => simp [List.filter_cons]; split <;> simp [ih]
    rw [hsum_f, hsum_f]
    have heq_ps : isPoolSmall gidLo bStart bEnd g' = isPoolSmall gidLo bStart bEnd g := rfl
    have heq_pb : g'.physBytes = g.physBytes := rfl
    dsimp only [g] at heq_ps heq_pb
    rw [heq_ps, heq_pb] at h1; omega
  refine ⟨hcw'', hma1, hsl_tot, hmm_tot, hng'' ▸ hextra.2.2.2.2.1,
    sc, gPos, st', hgPos, hsc48, hchoice, hg_sc, hextra, hsurp'', hpb'', hmp'', hsp'',
    hng'', hnd', ?_, ?_⟩
  · intro p hcongr; rw [hgrps'']
    exact filter_length_set_eq st'.groups hgPos g' p (hcongr g' g rfl rfl rfl rfl rfl)
  · intro P hcongr hall g'' hg''
    rw [hgrps''] at hg''
    rcases List.mem_or_eq_of_mem_set hg'' with hm | rfl
    · exact hall g'' hm
    · exact hcongr g g' rfl rfl rfl rfl rfl (hall g (List.getElem_mem hgPos))

/-- Individual-`mmap` (`sc = 63`) transition (`Mmap63OpenStep`) preserves `CommonStructWf`,
    establishes `1 ≤ st'.metaAreas.length`, keeps `swissSurplus` and `smallSpent` unchanged, and
    increments `mappedGroupCount` by `1`. -/
theorem Mmap63OpenStep.common_and_surplus {fastOnly : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hge : Pure.MMAP_THRESHOLD ≤ req)
    (hcw : CommonStructWf st)
    (hstep : Mmap63OpenStep fastOnly req physBudget slotsBudget st st' newG physRem slotsRem) :
    CommonStructWf st' ∧
    1 ≤ st'.metaAreas.length ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st + 1 ∧
    st'.nextGroupId = st.nextGroupId + 1 ∧
    swissSurplus st' = swissSurplus st ∧
    mappedGroupCount st' = mappedGroupCount st + 1 ∧
    (∀ gidLo bStart bEnd, smallSpent gidLo bStart bEnd st' = smallSpent gidLo bStart bEnd st) ∧
    (∀ gidLo bStart bEnd,
      (∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g) →
      (∀ g ∈ st'.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g)) ∧
    (∀ tier gidLo bStart bEnd,
      PoolTierCountsOk tier gidLo bStart bEnd st →
      PoolTierCountsOk tier gidLo bStart bEnd st') := by
  obtain ⟨_, hp', hsl', hmm', _, _⟩ := hstep.poolStructInv hcw.1
  obtain ⟨hinv', _, _, _, hng', _, hsc_ng, _, hmp_ng, _, ⟨off, hslots_ng⟩, hgrps', _, _, _⟩ := hstep
  have hmp_pos : 0 < newG.mapPages := by
    rw [hmp_ng]
    unfold Arm64.pageAlignUp Arm64.PAGE_SIZE Pure.MMAP_THRESHOLD at *
    omega
  have hnot_ps : ∀ gidLo bStart bEnd, isPoolSmall gidLo bStart bEnd newG = false := by
    intro gidLo bStart bEnd
    unfold isPoolSmall; rw [hsc_ng]; unfold Pure.MMAP_SC; simp
  have hcw' : CommonStructWf st' := by
    refine ⟨hp', fun gx hgx h32 r0 hr0 => ?_, fun gx hgx h63 r0 hr0 => ?_⟩
    · rw [hgrps', List.mem_append, List.mem_singleton] at hgx
      rcases hgx with hm | rfl
      · exact hcw.2.1 gx hm h32 r0 hr0
      · unfold groupUserAllocReqs at hr0; rw [hslots_ng] at hr0; simp at hr0; subst hr0
        unfold Pure.MMAP_THRESHOLD at hge; omega
    · rw [hgrps', List.mem_append, List.mem_singleton] at hgx
      rcases hgx with hm | rfl
      · exact hcw.2.2 gx hm h63 r0 hr0
      · unfold groupUserAllocReqs at hr0; rw [hslots_ng] at hr0; simp at hr0; subst hr0; exact hge
  have hma1 : 1 ≤ st'.metaAreas.length :=
    metaAreas_pos_of_group hinv' (g := newG) (by rw [hgrps']; simp)
  have hsurp_ng : groupSwissSurplus newG = 0 := by
    unfold groupSwissSurplus; rw [hslots_ng]; simp [slotSwissSurplus, reqSwissSurplus, hsc_ng, Pure.MMAP_SC]
  have hsurp' : swissSurplus st' = swissSurplus st := by
    unfold swissSurplus; rw [hgrps', List.map_append, List.sum_append]; simp [hsurp_ng]
  have hmc' : mappedGroupCount st' = mappedGroupCount st + 1 := by
    unfold mappedGroupCount; rw [hgrps', List.filter_append, List.length_append]
    simp [hmp_pos]
  have hsp' : ∀ gidLo bStart bEnd,
      smallSpent gidLo bStart bEnd st' = smallSpent gidLo bStart bEnd st := by
    intro gidLo bStart bEnd
    unfold smallSpent; rw [hgrps', List.filter_append]
    simp [hnot_ps]
  refine ⟨hcw', hma1, hsl', hmm', hng', hsurp', hmc', hsp', ?_, ?_⟩
  · intro gidLo bStart bEnd hwf g hg hps
    rw [hgrps', List.mem_append, List.mem_singleton] at hg
    rcases hg with hm | rfl
    · exact hwf g hm hps
    · rw [hnot_ps] at hps; nomatch hps
  · intro tier gidLo bStart bEnd hcnt r hr32
    rw [hgrps', List.filter_append]
    have hnr : [newG].filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r)) = [] := by
      simp [hnot_ps]
    rw [hnr, List.append_nil]
    exact hcnt r hr32

/-- `free(ptr)` open-state postcondition (`FreeBlockOpenPost`) preserves `CommonStructWf`,
    `PoolSmallGroupWf`, and `PoolTierCountsOk`, tracks exact user-alloc count decrements and
    `mappedGroupCount`, and establishes the exact `E_nonpool` + `swissSurplus` conservation law! -/
theorem FreeBlockOpenPost.common_and_surplus
    {st st' : Pure.MallocngState} {gPos idx allocId req off unmapPages : Nat}
    (hinv : Pure.MallocngStateInv st) (hcw : CommonStructWf st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st' unmapPages) :
    let g0 := st.groups[gPos]'hgPos
    CommonStructWf st' ∧
    st'.metaAreas.length = st.metaAreas.length ∧
    st'.nextGroupId = st.nextGroupId ∧
    mappedGroupCount st' + (if 0 < unmapPages then 1 else 0) = mappedGroupCount st ∧
    (g0.sc < 48 →
      Pure.slottedUserAllocCount st' + 1 = Pure.slottedUserAllocCount st ∧
      Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st) ∧
    (g0.sc = Pure.MMAP_SC →
      Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
      Pure.mmap63UserAllocCount st' + 1 = Pure.mmap63UserAllocCount st) ∧
    (Pure.totalUserAllocCount st' + 1 = Pure.totalUserAllocCount st) ∧
    (∀ gidLo bStart bEnd,
      (∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g) →
      (∀ g' ∈ st'.groups, isPoolSmall gidLo bStart bEnd g' = true → PoolSmallGroupWf g')) ∧
    (∀ tier gidLo bStart bEnd,
      PoolTierCountsOk tier gidLo bStart bEnd st →
      PoolTierCountsOk tier gidLo bStart bEnd st') ∧
    swissSurplus st' + reqSwissSurplus g0 req ≤ swissSurplus st ∧
    (∀ gidLo bStart bEnd,
      smallSpent gidLo bStart bEnd st ≤
        smallSpent gidLo bStart bEnd st' + unmapPages * 4096 ∧
      Pure.freePhysRefund req + swissSurplus st' + smallSpent gidLo bStart bEnd st ≤
        unmapPages * 4096 + swissSurplus st + smallSpent gidLo bStart bEnd st' ∧
      (Pure.IsSwissTableReq req →
        Pure.tableAllocCost req + swissSurplus st' + smallSpent gidLo bStart bEnd st ≤
          unmapPages * 4096 + swissSurplus st + smallSpent gidLo bStart bEnd st')) := by
  intro g0
  have hp' : Pure.PoolStructInv st' := hpost.pool_inv hcw.1
  let stVac := Pure.vacateSlotState st gPos idx (vacatedHdr3 off)
  let g1 : Pure.GroupDesc := { g0 with slots := g0.slots.set idx (.free (some (vacatedHdr3 off))) }
  have hstVac_grps : stVac.groups = st.groups.set gPos g1 := by
    dsimp only [stVac]; unfold Pure.vacateSlotState; rw [List.getElem?_eq_getElem hgPos]
  obtain ⟨hpVac, hsl_vac, hmm_vac, hpb_vac⟩ :=
    Pure.PoolStructInv_vacateSlot (vacatedHdr3 off) hcw.1 hgPos hidx hsl
  have hnd_vac : (stVac.groups.map Pure.GroupDesc.groupId).Nodup := by
    have heq_map : stVac.groups.map Pure.GroupDesc.groupId = st.groups.map Pure.GroupDesc.groupId := by
      refine List.ext_getElem (by simp [hstVac_grps]) fun k hk1 hk2 => ?_
      rw [List.getElem_map, List.getElem_map]
      simp only [hstVac_grps]
      by_cases hk : k = gPos
      · subst hk; rw [List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hk)]
    rw [heq_map]; exact inv_groupId_nodup hinv
  obtain ⟨hcnts, hsub⟩ := hpost.vac_counts_sub
  -- Every `g' ∈ st'.groups` matches a pre-group `g ∈ st.groups` with subset `groupUserAllocReqs`:
  have hsub_orig : ∀ g' ∈ st'.groups, ∃ g ∈ st.groups,
      g'.groupId = g.groupId ∧ g'.sc = g.sc ∧ g'.lastIdx = g.lastIdx ∧
      g'.mapPages = g.mapPages ∧ g'.stride = g.stride ∧
      (∀ r0 ∈ groupUserAllocReqs g', r0 ∈ groupUserAllocReqs g) := by
    intro g' hg'
    obtain ⟨gv, hgv, hgid, hsc, hli, hmp, hstr, hreqs, _⟩ := hsub g' hg'
    rw [hstVac_grps] at hgv
    rcases List.mem_or_eq_of_mem_set hgv with hm | rfl
    · exact ⟨gv, hm, hgid, hsc, hli, hmp, hstr, fun r0 hr0 => hreqs ▸ hr0⟩
    · refine ⟨g0, List.getElem_mem hgPos, hgid, hsc, hli, hmp, hstr, fun r0 hr0 => ?_⟩
      rw [hreqs] at hr0; unfold groupUserAllocReqs at hr0 ⊢
      rw [List.mem_filterMap] at hr0 ⊢
      obtain ⟨sl, hsl_m, hsl_r⟩ := hr0
      rcases List.mem_or_eq_of_mem_set hsl_m with hm | rfl
      · exact ⟨sl, hm, hsl_r⟩
      · simp at hsl_r
  have hcw' : CommonStructWf st' := by
    refine ⟨hp', fun g' hg' h32 r0 hr0 => ?_, fun g' hg' h63 r0 hr0 => ?_⟩
    · obtain ⟨g, hg, _, hsc, _, _, _, hsub_r⟩ := hsub_orig g' hg'
      exact hcw.2.1 g hg (hsc ▸ h32) r0 (hsub_r r0 hr0)
    · obtain ⟨g, hg, _, hsc, _, _, _, hsub_r⟩ := hsub_orig g' hg'
      exact hcw.2.2 g hg (hsc ▸ h63) r0 (hsub_r r0 hr0)
  have hg0_sc_or : g0.sc < 48 ∨ g0.sc = Pure.MMAP_SC :=
    (groupWf_core (inv_groups_wf hinv g0 (List.getElem_mem hgPos))).2.2.1
  have hsl_lt : g0.sc < 48 →
      Pure.slottedUserAllocCount st' + 1 = Pure.slottedUserAllocCount st ∧
      Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st := by
    intro h48; obtain ⟨h1, h2, _⟩ := hsl_vac h48
    exact ⟨hcnts.1.trans rfl ▸ h1, hcnts.2.1.trans h2⟩
  have hsl_63 : g0.sc = Pure.MMAP_SC →
      Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
      Pure.mmap63UserAllocCount st' + 1 = Pure.mmap63UserAllocCount st := by
    intro h63; obtain ⟨h1, h2, _⟩ := hmm_vac h63
    exact ⟨hcnts.1.trans h1, hcnts.2.1 ▸ h2⟩
  have htot' : Pure.totalUserAllocCount st' + 1 = Pure.totalUserAllocCount st := by
    unfold Pure.totalUserAllocCount
    rcases hg0_sc_or with h48 | h63
    · obtain ⟨h1, h2⟩ := hsl_lt h48; omega
    · obtain ⟨h1, h2⟩ := hsl_63 h63; omega
  have hsurp_le_vac : swissSurplus st' ≤ swissSurplus stVac := by
    refine nodup_map_sum_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId
      groupSwissSurplus groupSwissSurplus (inv_groupId_nodup hpost.inv) fun g' hg' _ => ?_
    obtain ⟨gv, hgv, hgid, hsc, hli, hmp, hstr, hreqs, _⟩ := hsub g' hg'
    exact ⟨gv, hgv, hgid, Nat.le_of_eq (groupSwissSurplus_congr hsc hli hmp hstr hreqs)⟩
  have hsurp_vac : swissSurplus stVac + reqSwissSurplus g0 req = swissSurplus st := by
    unfold swissSurplus; rw [hstVac_grps]
    have hs := sum_map_set_eq st.groups hgPos g1 groupSwissSurplus
    have hg1_s := groupSwissSurplus_set_free (some (vacatedHdr3 off)) hidx hsl
    change groupSwissSurplus g1 + reqSwissSurplus g0 req = groupSwissSurplus g0 at hg1_s
    dsimp only [g0] at hg1_s ⊢
    omega
  have hsurp_ineq : swissSurplus st' + reqSwissSurplus g0 req ≤ swissSurplus st := by omega
  refine ⟨hcw', hpost.meta_next.1, hpost.meta_next.2, hpost.mapped_count_eq,
    hsl_lt, hsl_63, htot', ?_, ?_, hsurp_ineq, ?_⟩
  · intro gidLo bStart bEnd hwf g' hg' hps'
    obtain ⟨g, hg, hgid, hsc, hli, hmp, _, _⟩ := hsub_orig g' hg'
    have hpb : g'.physBytes = g.physBytes := by simp [Pure.GroupDesc.physBytes, hmp]
    have hps : isPoolSmall gidLo bStart bEnd g = true := by
      unfold isPoolSmall isPoolGid at hps' ⊢
      rwa [hgid, hsc, hmp] at hps'
    obtain ⟨h1, h2, h3, h4⟩ := hwf g hg hps
    refine ⟨by rwa [hsc], by rwa [hpb, hsc], fun hlt => ?_, fun h36 => ?_⟩
    · rw [hli, hsc]; exact h3 (by rwa [← hsc])
    · rcases h4 (by rwa [← hsc]) with h | h
      · left; rwa [hli]
      · right; rwa [hpb]
  · intro tier gidLo bStart bEnd hcnt r hr32
    refine Nat.le_trans
      (nodup_filter_length_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId
        (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))
        (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))
        (inv_groupId_nodup hpost.inv) fun g' hg' hfg => ?_)
      (hcnt r hr32)
    obtain ⟨g, hg, hgid, hsc, _, hmp, _, _⟩ := hsub_orig g' hg'
    refine ⟨g, hg, hgid, ?_⟩
    unfold isPoolSmall isPoolGid at hfg ⊢
    rwa [hgid, hsc, hmp] at hfg
  · intro gidLo bStart bEnd
    -- Partition `stVac.groups` into `pKept` (`groupId` present in `st'.groups`) and `!pKept` (`gsErased`):
    let pKept : Pure.GroupDesc → Bool := fun gv => st'.groups.any (fun g' => g'.groupId == gv.groupId)
    let gsKept := stVac.groups.filter pKept
    let gsErased := stVac.groups.filter (fun gv => !pKept gv)
    have hsp_vac : smallSpent gidLo bStart bEnd stVac = smallSpent gidLo bStart bEnd st := by
      unfold smallSpent; rw [hstVac_grps]
      have hsum_f : ∀ gs : List Pure.GroupDesc,
          ((gs.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum =
            (gs.map fun x => if isPoolSmall gidLo bStart bEnd x then x.physBytes else 0).sum := by
        intro gs; induction gs with
        | nil => rfl
        | cons x xs ih => simp [List.filter_cons]; split <;> simp [ih]
      rw [hsum_f, hsum_f]
      have h1 := sum_map_set_eq st.groups hgPos g1
        (fun x => if isPoolSmall gidLo bStart bEnd x then x.physBytes else 0)
      have heq_ps : isPoolSmall gidLo bStart bEnd g1 = isPoolSmall gidLo bStart bEnd g0 := rfl
      have heq_pb : g1.physBytes = g0.physBytes := rfl
      dsimp only [g0] at heq_ps heq_pb
      rw [heq_ps, heq_pb] at h1; omega
    have hkept_pb_eq : (gsKept.map Pure.GroupDesc.physBytes).sum =
        (st'.groups.map Pure.GroupDesc.physBytes).sum := by
      apply Nat.le_antisymm
      · refine nodup_map_sum_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId
          Pure.GroupDesc.physBytes Pure.GroupDesc.physBytes
          (nodup_groupId_filter pKept hnd_vac) fun gv hgv _ => ?_
        rw [List.mem_filter] at hgv
        simp only [pKept, List.any_eq_true, beq_iff_eq] at hgv
        obtain ⟨g', hg', hgid⟩ := hgv.2
        obtain ⟨gv2, hgv2, hgid2, _, _, hmp2, _, _⟩ := hsub g' hg'
        have heq : gv2 = gv :=
          nodup_map_eq_of_mem hnd_vac hgv2 hgv.1 (hgid2.symm.trans hgid)
        subst heq
        exact ⟨g', hg', hgid.symm, by simp [Pure.GroupDesc.physBytes, hmp2]⟩
      · refine nodup_map_sum_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId
          Pure.GroupDesc.physBytes Pure.GroupDesc.physBytes
          (inv_groupId_nodup hpost.inv) fun g' hg' _ => ?_
        obtain ⟨gv, hgv, hgid, _, _, hmp, _, _⟩ := hsub g' hg'
        have hpk : pKept gv = true := by
          simp only [pKept, List.any_eq_true, beq_iff_eq]; exact ⟨g', hg', hgid⟩
        exact ⟨gv, List.mem_filter.mpr ⟨hgv, hpk⟩, hgid, by simp [Pure.GroupDesc.physBytes, hmp]⟩
    have hkept_sp_eq : ((gsKept.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum =
        smallSpent gidLo bStart bEnd st' := by
      unfold smallSpent
      apply Nat.le_antisymm
      · refine nodup_filter_sum_le (isPoolSmall gidLo bStart bEnd) (isPoolSmall gidLo bStart bEnd)
          Pure.GroupDesc.physBytes Pure.GroupDesc.physBytes
          (nodup_groupId_filter pKept hnd_vac) fun gv hgv hps _ => ?_
        rw [List.mem_filter] at hgv
        simp only [pKept, List.any_eq_true, beq_iff_eq] at hgv
        obtain ⟨g', hg', hgid⟩ := hgv.2
        obtain ⟨gv2, hgv2, hgid2, hsc2, _, hmp2, _, _⟩ := hsub g' hg'
        have heq : gv2 = gv :=
          nodup_map_eq_of_mem hnd_vac hgv2 hgv.1 (hgid2.symm.trans hgid)
        subst heq
        have hps' : isPoolSmall gidLo bStart bEnd g' = true := by
          unfold isPoolSmall isPoolGid at hps ⊢; rwa [hgid2, hsc2, hmp2]
        exact ⟨g', hg', hgid.symm, hps', by simp [Pure.GroupDesc.physBytes, hmp2]⟩
      · refine nodup_filter_sum_le (isPoolSmall gidLo bStart bEnd) (isPoolSmall gidLo bStart bEnd)
          Pure.GroupDesc.physBytes Pure.GroupDesc.physBytes
          (inv_groupId_nodup hpost.inv) fun g' hg' hps' _ => ?_
        obtain ⟨gv, hgv, hgid, hsc, _, hmp, _, _⟩ := hsub g' hg'
        have hpk : pKept gv = true := by
          simp only [pKept, List.any_eq_true, beq_iff_eq]; exact ⟨g', hg', hgid⟩
        have hps : isPoolSmall gidLo bStart bEnd gv = true := by
          unfold isPoolSmall isPoolGid at hps' ⊢; rwa [hgid, hsc, hmp] at hps'
        exact ⟨gv, List.mem_filter.mpr ⟨hgv, hpk⟩, hgid, hps, by simp [Pure.GroupDesc.physBytes, hmp]⟩
    have herased_sum : (gsErased.map Pure.GroupDesc.physBytes).sum = unmapPages * 4096 := by
      have hp_part := sum_filter_partition stVac.groups pKept Pure.GroupDesc.physBytes
      have hv_sum : (stVac.groups.map Pure.GroupDesc.physBytes).sum =
          (st.groups.map Pure.GroupDesc.physBytes).sum := by rw [hpb_vac]
      have hp_sum := hpost.phys_sum
      dsimp only [gsKept, gsErased] at hkept_pb_eq ⊢
      omega
    have hsp_split : smallSpent gidLo bStart bEnd st =
        smallSpent gidLo bStart bEnd st' +
          ((gsErased.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum := by
      rw [← hsp_vac]; unfold smallSpent
      have hp_part := sum_filter_partition (stVac.groups.filter (isPoolSmall gidLo bStart bEnd))
        pKept Pure.GroupDesc.physBytes
      have e1 : (stVac.groups.filter (isPoolSmall gidLo bStart bEnd)).filter pKept =
          gsKept.filter (isPoolSmall gidLo bStart bEnd) := by
        dsimp only [gsKept]; rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun _ _ => Bool.and_comm _ _
      have e2 : (stVac.groups.filter (isPoolSmall gidLo bStart bEnd)).filter (fun x => !pKept x) =
          gsErased.filter (isPoolSmall gidLo bStart bEnd) := by
        dsimp only [gsErased]; rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun _ _ => Bool.and_comm _ _
      rw [hp_part, e1, e2]; unfold smallSpent at hkept_sp_eq; rw [hkept_sp_eq]
    have herased_part := sum_filter_partition gsErased (isPoolSmall gidLo bStart bEnd) Pure.GroupDesc.physBytes
    let ePool := ((gsErased.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum
    let eNonPool := ((gsErased.filter (fun g => !isPoolSmall gidLo bStart bEnd g)).map Pure.GroupDesc.physBytes).sum
    change (gsErased.map Pure.GroupDesc.physBytes).sum = ePool + eNonPool at herased_part
    change smallSpent gidLo bStart bEnd st = smallSpent gidLo bStart bEnd st' + ePool at hsp_split
    -- Helper: if `39 ≤ g0.sc` and `g0.lastIdx = 0`, then `g1 ∈ gsErased` (`eNonPool ≥ g0.physBytes`):
    have hsingle_erased : 39 ≤ g0.sc → g0.lastIdx = 0 → g0.physBytes ≤ eNonPool := by
      intro h39 hli0
      have hg1_mem : g1 ∈ stVac.groups := by
        rw [hstVac_grps]
        have hpos' : gPos < (st.groups.set gPos g1).length := by simpa using hgPos
        simpa only [List.getElem_set_self] using List.getElem_mem hpos'
      have hgw0 := inv_groups_wf hinv g0 (List.getElem_mem hgPos)
      have hslen0 : (st.groups[gPos]'hgPos).slots.length = 1 := by
        have := hgw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [g0] at this hli0; omega
      have hidx0 : idx = 0 := by omega
      have hg1_reqs : groupUserAllocReqs g1 = [] := by
        subst hidx0
        have hslen0' : g0.slots.length = 1 := hslen0
        cases hsls : g0.slots with
        | nil => simp [hsls] at hslen0'
        | cons s0 rest =>
          simp [hsls] at hslen0'
          subst hslen0'
          dsimp only [g1]; simp [hsls, groupUserAllocReqs]
      have hnot_kept : pKept g1 = false := by
        cases hpk : pKept g1
        · rfl
        · exfalso
          simp only [pKept, List.any_eq_true, beq_iff_eq] at hpk
          obtain ⟨g', hg', hgid⟩ := hpk
          obtain ⟨gv2, hgv2, hgid2, hsc2, _, _, _, hreqs2, _⟩ := hsub g' hg'
          have heq : gv2 = g1 :=
            nodup_map_eq_of_mem hnd_vac hgv2 hg1_mem (hgid2.symm.trans hgid)
          subst heq
          have hgw' := inv_groups_wf hpost.inv g' hg'
          have haf' : g'.isAllFree = true := by
            rw [Pure.GroupDesc.isAllFree_eq_true_iff hgw']
            intro sl hsl_m
            cases sl with
            | free _ => trivial
            | userAlloc a r o =>
              have : r ∈ groupUserAllocReqs g' := mem_groupUserAllocReqs_of_slot hsl_m
              rw [hreqs2, hg1_reqs] at this; nomatch this
            | nestedGroup cid preq poff =>
              obtain ⟨pidx, hpidx, hp_eq⟩ := List.mem_iff_getElem.mp hsl_m
              have hw_sl := hgw'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 pidx hpidx
              rw [hp_eq] at hw_sl
              obtain ⟨_, _, _, _, cg, hcg, _, _, _, hpar, _⟩ := hw_sl
              have ⟨_, hle23⟩ := hp'.nested_gid_lt cg hcg g' hg' pidx hpar
              rw [hsc2] at hle23; dsimp only [g1] at hle23; omega
          have ⟨_, _, _, hlt39, _, _⟩ := hp'.all_free_ring g' hg' haf'
          rw [hsc2] at hlt39; dsimp only [g1] at hlt39; omega
      have hg1_erased : g1 ∈ gsErased.filter (fun g => !isPoolSmall gidLo bStart bEnd g) := by
        rw [List.mem_filter]
        refine ⟨List.mem_filter.mpr ⟨hg1_mem, by simp [hnot_kept]⟩, ?_⟩
        have hps_f : isPoolSmall gidLo bStart bEnd g1 = false := by
          unfold isPoolSmall; dsimp only [g1]; simp [show ¬ g0.sc ≤ 36 by omega]
        simp [hps_f]
      simpa only [show g1.physBytes = g0.physBytes from rfl] using
        mem_le_sum (List.mem_map_of_mem (f := Pure.GroupDesc.physBytes) hg1_erased)
    have href_bound : Pure.freePhysRefund req + swissSurplus st' + smallSpent gidLo bStart bEnd st ≤
        unmapPages * 4096 + swissSurplus st + smallSpent gidLo bStart bEnd st' := by
      by_cases hlt0 : req < Pure.MMAP_THRESHOLD
      · have hr0 : Pure.freePhysRefund req = 0 := by simp [Pure.freePhysRefund, hlt0]
        omega
      · have hge0 : Pure.MMAP_THRESHOLD ≤ req := Nat.le_of_not_lt hlt0
        have hr_eq : Pure.freePhysRefund req = Arm64.Process.pageAlignUp (req + 20) := by
          simp [Pure.freePhysRefund, hlt0]
        have hgw0 := inv_groups_wf hinv g0 (List.getElem_mem hgPos)
        have hw_sl := hgw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
        rw [hsl] at hw_sl
        have h63 : g0.sc = Pure.MMAP_SC := hw_sl.2.2.2.2.1 hge0
        have hli0 : g0.lastIdx = 0 := ((groupWf_core hgw0).2.2.2 h63).1
        have hsf := Pure.reallocSlotFacts_of_userAlloc hgw0 hidx hsl
        have hfit : 16 * off + req + 4 ≤ g0.stride := hsf.fit_stride
        have hstr : g0.stride = g0.mapPages * 4096 - 16 := by
          change Pure.groupStride g0.sc g0.lastIdx g0.mapPages = _
          rw [h63, Pure.groupStride_mmap]
        have hpg_le : Arm64.Process.pageAlignUp (req + 20) ≤ g0.physBytes := by
          unfold Pure.GroupDesc.physBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
        have he := hsingle_erased (by rw [h63]; decide) hli0
        omega
    refine ⟨by omega, href_bound, fun hswiss => ?_⟩
    -- Case-split on `req < MMAP_THRESHOLD`:
    by_cases hlt : req < Pure.MMAP_THRESHOLD
    · have hg0_lt48 : g0.sc < 48 := by
        rcases hg0_sc_or with h48 | h63
        · exact h48
        · exfalso
          have hge := hcw.2.2 g0 (List.getElem_mem hgPos) h63 req
            (mem_groupUserAllocReqs_of_slot (List.mem_of_getElem hsl))
          omega
      rcases Pure.isSwissTableReq_lt_mmap_cases hswiss hlt with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      -- `k = 2..8`: `tableAllocCost = 0`:
      · have hc0 : Pure.tableAllocCost 76 = 0 := by decide
        omega
      · have hc0 : Pure.tableAllocCost 144 = 0 := by decide
        omega
      · have hc0 : Pure.tableAllocCost 280 = 0 := by decide
        omega
      · have hc0 : Pure.tableAllocCost 552 = 0 := by decide
        omega
      · have hc0 : Pure.tableAllocCost 1096 = 0 := by decide
        omega
      · have hc0 : Pure.tableAllocCost 2184 = 0 := by decide
        omega
      · have hc0 : Pure.tableAllocCost 4360 = 0 := by decide
        omega
      -- `k = 9` (`8712`): `tableAllocCost = 65536 ≤ reqSwissSurplus g0 8712`:
      · have hc : Pure.tableAllocCost 8712 = 65536 := by decide
        have hs : 65536 ≤ reqSwissSurplus g0 8712 := by
          unfold reqSwissSurplus
          simp only [hg0_lt48, ↓reduceIte, show (8712 == 69640) = false by decide,
            show (8712 == 34824) = false by decide, Bool.false_eq_true]
          split
          · decide
          · simp
        omega
      -- `k = 10` (`17416`): `tableAllocCost = 131072 = reqSwissSurplus g0 17416`:
      · have hc : Pure.tableAllocCost 17416 = 131072 := by decide
        have hs : reqSwissSurplus g0 17416 = 131072 := by unfold reqSwissSurplus; simp [hg0_lt48]
        omega
      -- `k = 11` (`34824`): `tableAllocCost = 262144`:
      · have hc : Pure.tableAllocCost 34824 = 262144 := by decide
        unfold reqSwissSurplus at hsurp_ineq
        simp only [hg0_lt48, ↓reduceIte, show (34824 == 69640) = false by decide,
          show (34824 == 34824) = true by decide, Bool.false_eq_true] at hsurp_ineq
        split at hsurp_ineq
        · rename_i htrim
          have he := hsingle_erased (by omega) htrim.2.1
          omega
        · omega
      -- `k = 12` (`69640`): `tableAllocCost = 524288`:
      · have hc : Pure.tableAllocCost 69640 = 524288 := by decide
        unfold reqSwissSurplus at hsurp_ineq
        simp only [hg0_lt48, ↓reduceIte, show (69640 == 69640) = true by decide] at hsurp_ineq
        split at hsurp_ineq
        · rename_i htrim
          have he := hsingle_erased (by omega) htrim.2.1
          omega
        · omega
    · -- `MMAP_THRESHOLD ≤ req` (`sc = 63`):
      have hge : Pure.MMAP_THRESHOLD ≤ req := Nat.le_of_not_lt hlt
      have hgw0 := inv_groups_wf hinv g0 (List.getElem_mem hgPos)
      have hw_sl := hgw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
      rw [hsl] at hw_sl
      have h63 : g0.sc = Pure.MMAP_SC := hw_sl.2.2.2.2.1 hge
      have hli0 : g0.lastIdx = 0 := ((groupWf_core hgw0).2.2.2 h63).1
      have hsf := Pure.reallocSlotFacts_of_userAlloc hgw0 hidx hsl
      have hfit : 16 * off + req + 4 ≤ g0.stride := hsf.fit_stride
      have hstr : g0.stride = g0.mapPages * 4096 - 16 := by
        change Pure.groupStride g0.sc g0.lastIdx g0.mapPages = _
        rw [h63, Pure.groupStride_mmap]
      have hpg_le : Arm64.Process.pageAlignUp (req + 20) ≤ g0.physBytes := by
        unfold Pure.GroupDesc.physBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
      have hc : Pure.tableAllocCost req = Arm64.Process.pageAlignUp (req + 20) :=
        Pure.tableAllocCost_of_ge_mmap hge
      have he := hsingle_erased (by rw [h63]; decide) hli0
      omega

/-- In-place `realloc` (`Pure.inPlaceResizeState`) preserves `CommonStructWf`, `metaAreas`,
    `nextGroupId`, `mappedGroupCount`, `smallSpent`, `PoolSmallGroupWf`, `PoolTierCountsOk`, and
    all user-allocation counts, while bounding `swissSurplus` growth by `mallocPhysCost newReq`. -/
theorem inPlaceResizeState_common_and_surplus
    {st : Pure.MallocngState} {gPos idx allocId oldReq newReq off : Nat}
    (_hinv : Pure.MallocngStateInv st) (hcw : CommonStructWf st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hle : oldReq ≤ newReq)
    (hnew1 : 1 ≤ newReq)
    (hnew_lt : newReq < Pure.MMAP_THRESHOLD) :
    let st' := Pure.inPlaceResizeState st gPos idx allocId newReq off
    CommonStructWf st' ∧
    st'.metaAreas.length = st.metaAreas.length ∧
    st'.nextGroupId = st.nextGroupId ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
    mappedGroupCount st' = mappedGroupCount st ∧
    (∀ gidLo bStart bEnd, smallSpent gidLo bStart bEnd st' = smallSpent gidLo bStart bEnd st) ∧
    (∀ gidLo bStart bEnd,
      (∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g) →
      (∀ g' ∈ st'.groups, isPoolSmall gidLo bStart bEnd g' = true → PoolSmallGroupWf g')) ∧
    (∀ tier gidLo bStart bEnd,
      PoolTierCountsOk tier gidLo bStart bEnd st →
      PoolTierCountsOk tier gidLo bStart bEnd st') ∧
    swissSurplus st' ≤ swissSurplus st + Pure.mallocPhysCost newReq := by
  intro st'
  obtain ⟨hp', hsl', hmm', _, _⟩ :=
    Pure.PoolStructInv_inPlaceResize (newReq := newReq) (off := off) hcw.1 hgPos hidx hsl
  let g0 := st.groups[gPos]'hgPos
  let g1 : Pure.GroupDesc := { g0 with slots := g0.slots.set idx (.userAlloc allocId newReq off) }
  have hgrps' : st'.groups = st.groups.set gPos g1 := by
    dsimp only [st']; unfold Pure.inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]
  have hma' : st'.metaAreas = st.metaAreas := by
    dsimp only [st']; unfold Pure.inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]
  have hng' : st'.nextGroupId = st.nextGroupId := by
    dsimp only [st']; unfold Pure.inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]
  have hcw' : CommonStructWf st' := by
    refine ⟨hp', fun gx hgx h32 r0 hr0 => ?_, fun gx hgx h63 r0 hr0 => ?_⟩
    · rw [hgrps'] at hgx
      rcases List.mem_or_eq_of_mem_set hgx with hm | rfl
      · exact hcw.2.1 gx hm h32 r0 hr0
      · change 32 ≤ g0.sc at h32
        unfold groupUserAllocReqs at hr0; rw [List.mem_filterMap] at hr0
        obtain ⟨sl, hsl_m, hsl_r⟩ := hr0
        rcases List.mem_or_eq_of_mem_set hsl_m with hm | rfl
        · exact hcw.2.1 g0 (List.getElem_mem hgPos) h32 r0
            (by unfold groupUserAllocReqs; rw [List.mem_filterMap]; exact ⟨sl, hm, hsl_r⟩)
        · simp at hsl_r; subst hsl_r
          have hold8000 := hcw.2.1 g0 (List.getElem_mem hgPos) h32 oldReq
            (mem_groupUserAllocReqs_of_slot (List.mem_of_getElem hsl))
          omega
    · rw [hgrps'] at hgx
      rcases List.mem_or_eq_of_mem_set hgx with hm | rfl
      · exact hcw.2.2 gx hm h63 r0 hr0
      · change g0.sc = Pure.MMAP_SC at h63; dsimp only [g0] at h63; unfold Pure.MMAP_SC at h63; omega
  have hmc' : mappedGroupCount st' = mappedGroupCount st := by
    unfold mappedGroupCount; rw [hgrps']
    exact filter_length_set_eq st.groups hgPos g1 _ rfl
  have hsp' : ∀ gidLo bStart bEnd,
      smallSpent gidLo bStart bEnd st' = smallSpent gidLo bStart bEnd st := by
    intro gidLo bStart bEnd; unfold smallSpent; rw [hgrps']
    have hsum_f : ∀ gs : List Pure.GroupDesc,
        ((gs.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum =
          (gs.map fun x => if isPoolSmall gidLo bStart bEnd x then x.physBytes else 0).sum := by
      intro gs; induction gs with
      | nil => rfl
      | cons x xs ih => simp [List.filter_cons]; split <;> simp [ih]
    rw [hsum_f, hsum_f]
    have h1 := sum_map_set_eq st.groups hgPos g1
      (fun x => if isPoolSmall gidLo bStart bEnd x then x.physBytes else 0)
    have heq_ps : isPoolSmall gidLo bStart bEnd g1 = isPoolSmall gidLo bStart bEnd g0 := rfl
    have heq_pb : g1.physBytes = g0.physBytes := rfl
    dsimp only [g0] at heq_ps heq_pb
    rw [heq_ps, heq_pb] at h1; omega
  have hsurp_le : swissSurplus st' ≤ swissSurplus st + Pure.mallocPhysCost newReq := by
    unfold swissSurplus; rw [hgrps']
    have hs := sum_map_set_eq st.groups hgPos g1 groupSwissSurplus
    have hg1_s := groupSwissSurplus_set_resize (newReq := newReq) (newOff := off) hidx hsl
    change groupSwissSurplus g1 + reqSwissSurplus g0 oldReq =
      groupSwissSurplus g0 + reqSwissSurplus g0 newReq at hg1_s
    have hstep_s := reqSwissSurplus_inPlace_le (g := g0) hnew1 hle hnew_lt
    dsimp only [g0] at hg1_s hstep_s
    omega
  refine ⟨hcw', congrArg List.length hma', hng', hsl', hmm', hmc', hsp', ?_, ?_, hsurp_le⟩
  · intro gidLo bStart bEnd hwf g' hg' hps'
    rw [hgrps'] at hg'
    rcases List.mem_or_eq_of_mem_set hg' with hm | rfl
    · exact hwf g' hm hps'
    · exact hwf g0 (List.getElem_mem hgPos) hps'
  · intro tier gidLo bStart bEnd hcnt r hr32
    rw [hgrps', filter_length_set_eq st.groups hgPos g1 _ rfl]
    exact hcnt r hr32

/-- `mremap` resize (`Pure.mremapResizeState`) preserves `CommonStructWf`, `metaAreas`, `nextGroupId`,
    `mappedGroupCount`, `smallSpent`, `PoolSmallGroupWf`, `PoolTierCountsOk`, all user-alloc counts,
    and `swissSurplus`. -/
theorem mremapResizeState_common_and_surplus
    {st : Pure.MallocngState} {gPos allocId oldReq newReq oldOff off newPages : Nat}
    {newBase : BitVec 64}
    (hinv : Pure.MallocngStateInv st) (hcw : CommonStructWf st)
    (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl0 : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq oldOff)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hmp_pos : 0 < newPages)
    (hthr : Pure.MMAP_THRESHOLD ≤ newReq) :
    let st' := Pure.mremapResizeState st gPos newBase newPages allocId newReq off
    CommonStructWf st' ∧
    st'.metaAreas.length = st.metaAreas.length ∧
    st'.nextGroupId = st.nextGroupId ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
    mappedGroupCount st' = mappedGroupCount st ∧
    swissSurplus st' = swissSurplus st ∧
    (∀ gidLo bStart bEnd, smallSpent gidLo bStart bEnd st' = smallSpent gidLo bStart bEnd st) ∧
    (∀ gidLo bStart bEnd,
      (∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g) →
      (∀ g' ∈ st'.groups, isPoolSmall gidLo bStart bEnd g' = true → PoolSmallGroupWf g')) ∧
    (∀ tier gidLo bStart bEnd,
      PoolTierCountsOk tier gidLo bStart bEnd st →
      PoolTierCountsOk tier gidLo bStart bEnd st') := by
  intro st'
  obtain ⟨hp', hsl', hmm', _, _⟩ :=
    Pure.PoolStructInv_mremapResize hinv hcw.1 hgPos hsc63 hidx0 hsl0 hmp_pos (off := off)
      (newGroupAddr := newBase) (newReq := newReq)
  let g0 := st.groups[gPos]'hgPos
  let g1 : Pure.GroupDesc :=
    { g0 with groupAddr := newBase, mapPages := newPages,
              slots := [.userAlloc allocId newReq off] }
  have hgrps' : st'.groups = st.groups.set gPos g1 := by
    dsimp only [st']; unfold Pure.mremapResizeState Pure.mremapResizeGroup
    rw [List.getElem?_eq_getElem hgPos]
  have hma' : st'.metaAreas = st.metaAreas := by
    dsimp only [st']; unfold Pure.mremapResizeState; rw [List.getElem?_eq_getElem hgPos]
  have hng' : st'.nextGroupId = st.nextGroupId := by
    dsimp only [st']; unfold Pure.mremapResizeState; rw [List.getElem?_eq_getElem hgPos]
  have hgw0 := inv_groups_wf hinv g0 (List.getElem_mem hgPos)
  have hg0_63 : g0.sc = Pure.MMAP_SC := hsc63
  have hg0_mp_pos : 0 < g0.mapPages := ((groupWf_core hgw0).2.2.2 hg0_63).2.1
  have hcw' : CommonStructWf st' := by
    refine ⟨hp', fun gx hgx h32 r0 hr0 => ?_, fun gx hgx h63 r0 hr0 => ?_⟩
    · rw [hgrps'] at hgx
      rcases List.mem_or_eq_of_mem_set hgx with hm | rfl
      · exact hcw.2.1 gx hm h32 r0 hr0
      · unfold groupUserAllocReqs at hr0; dsimp only [g1] at hr0; simp at hr0; subst hr0
        unfold Pure.MMAP_THRESHOLD at hthr; omega
    · rw [hgrps'] at hgx
      rcases List.mem_or_eq_of_mem_set hgx with hm | rfl
      · exact hcw.2.2 gx hm h63 r0 hr0
      · unfold groupUserAllocReqs at hr0; dsimp only [g1] at hr0; simp at hr0; subst hr0; exact hthr
  have hmc' : mappedGroupCount st' = mappedGroupCount st := by
    unfold mappedGroupCount; rw [hgrps']
    have hp_mp : decide (0 < g1.mapPages) = decide (0 < (st.groups[gPos]'hgPos).mapPages) := by
      dsimp only [g1]; dsimp only [g0] at hg0_mp_pos; simp [hmp_pos, hg0_mp_pos]
    exact filter_length_set_eq st.groups hgPos g1 _ hp_mp
  have hsurp' : swissSurplus st' = swissSurplus st := by
    unfold swissSurplus; rw [hgrps']
    have hs := sum_map_set_eq st.groups hgPos g1 groupSwissSurplus
    have hz1 : groupSwissSurplus g1 = 0 := by
      unfold groupSwissSurplus; dsimp only [g1]
      have h1_63 : ¬ g0.sc < 48 := by rw [hg0_63]; decide
      simp [slotSwissSurplus, reqSwissSurplus, h1_63]
    have hz0 : groupSwissSurplus g0 = 0 := by
      rw [groupSwissSurplus_eq_reqs]
      have h0_63 : ¬ g0.sc < 48 := by rw [hg0_63]; decide
      have : ∀ r ∈ groupUserAllocReqs g0, reqSwissSurplus g0 r = 0 := by
        intro r _; unfold reqSwissSurplus; simp [h0_63]
      have hmap0 : (groupUserAllocReqs g0).map (reqSwissSurplus g0) =
          (groupUserAllocReqs g0).map (fun _ => 0) :=
        List.map_congr_left this
      rw [hmap0]; clear this hmap0
      generalize groupUserAllocReqs g0 = rs
      induction rs with
      | nil => rfl
      | cons _ tl ih => simp [ih]
    dsimp only [g0] at hz0
    omega
  have hps_f : ∀ gidLo bStart bEnd,
      isPoolSmall gidLo bStart bEnd g1 = false ∧ isPoolSmall gidLo bStart bEnd g0 = false := by
    intro gidLo bStart bEnd
    have hnot36 : ¬ g0.sc ≤ 36 := by rw [hg0_63]; decide
    refine ⟨?_, ?_⟩
    · unfold isPoolSmall; dsimp only [g1]; simp [hnot36]
    · unfold isPoolSmall; simp [hnot36]
  have hsp' : ∀ gidLo bStart bEnd,
      smallSpent gidLo bStart bEnd st' = smallSpent gidLo bStart bEnd st := by
    intro gidLo bStart bEnd; unfold smallSpent; rw [hgrps']
    have hsum_f : ∀ gs : List Pure.GroupDesc,
        ((gs.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum =
          (gs.map fun x => if isPoolSmall gidLo bStart bEnd x then x.physBytes else 0).sum := by
      intro gs; induction gs with
      | nil => rfl
      | cons x xs ih => simp [List.filter_cons]; split <;> simp [ih]
    rw [hsum_f, hsum_f]
    have h1 := sum_map_set_eq st.groups hgPos g1
      (fun x => if isPoolSmall gidLo bStart bEnd x then x.physBytes else 0)
    obtain ⟨hf1, hf0⟩ := hps_f gidLo bStart bEnd
    dsimp only [g0] at hf0
    rw [hf1, hf0] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    omega
  refine ⟨hcw', congrArg List.length hma', hng', hsl', hmm', hmc', hsurp', hsp', ?_, ?_⟩
  · intro gidLo bStart bEnd hwf g' hg' hps'
    rw [hgrps'] at hg'
    rcases List.mem_or_eq_of_mem_set hg' with hm | rfl
    · exact hwf g' hm hps'
    · rw [(hps_f gidLo bStart bEnd).1] at hps'; nomatch hps'
  · intro tier gidLo bStart bEnd hcnt r hr32
    have ⟨hf1, hf0⟩ := hps_f gidLo bStart bEnd
    dsimp only [g0] at hf0
    rw [hgrps', filter_length_set_eq st.groups hgPos g1 _ (by simp [hf1, hf0])]
    exact hcnt r hr32

end VerifiedLibraries.Mallocng

end
