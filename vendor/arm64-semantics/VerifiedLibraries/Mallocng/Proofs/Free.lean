/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.FreeBase
public import VerifiedLibraries.Mallocng.Proofs.ReallocFallback

/-!
# Top-Level `__libc_free` and `free` Verification (`VerifiedLibraries.Mallocng.Proofs.Free`)

Composes all `VerifiedLibraries/Mallocng` deallocation proof shards (`stackNeed := 1680`) at any
`vg : VaGranularity` (`.gib2` and `.gib64`):
1. `step_free_nonnull_0_at` / `step_free_nonnull_0`: open-state composition of
   `ghostNatMap_lookup`, `Pure.lookupUserAlloc`, `step_free_getmeta_0_to_164`,
   `step_free_stride_164_to_320`, `step_free_canaries_320_to_200`, `step_free_fast_200`, and
   `step_free_slow_2a0_at`.
2. Open-state `freeBlockOpenSpecAt` / `freeBlockOpenSpec` and symbol-level
   `libc_free_block_open_ok_at`, `free_block_open_ok_at`, `libc_free_block_open_ok`, and
   `free_block_open_ok`.
3. Predicate-parameterized (`MallocngHeapPAt vg`) `libc_free_block_pq_sym_ok_at`,
   `free_block_pq_sym_ok_at`, `libc_free_null_p_sym_ok_at`, `free_null_p_sym_ok_at`,
   `libc_free_p_sym_ok_at`, and `free_p_sym_ok_at`.
4. `MallocngHeapAt vg` (`_at`) and `.gib64` (`@[fn_spec]`) symbol contracts on `__libc_free` and
   `free`.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

private theorem freeBlockSlotOpenPostSepAt_to_open {vg : VaGranularity} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {ptr : BitVec 64} {gPos idx allocId req off : Nat}
    {retiredIds : List Nat} {physB slotsB : Nat}
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off)) :
    freeBlockSlotOpenPostSepAt vg γ pl st gPos idx allocId req off retiredIds physB slotsB ⊢
      (∃ₛ aid : Nat, freeBlockOpenPostSepAt vg γ pl st ptr aid req retiredIds physB slotsB) := by
  unfold freeBlockSlotOpenPostSepAt freeBlockOpenPostSepAt
  refine sepExists_elim fun st' => sepExists_elim fun unmapPages => ?_
  apply pure_sepConj_elim_left; intro hpost
  refine Entails.trans ?_ (sepExists_intro _ allocId)
  refine Entails.trans ?_ (sepExists_intro _ gPos)
  refine Entails.trans ?_ (sepExists_intro _ idx)
  refine Entails.trans ?_ (sepExists_intro _ off)
  refine Entails.trans ?_ (sepExists_intro _ hgPos)
  refine Entails.trans ?_ (sepExists_intro _ hidx)
  refine Entails.trans ?_ (sepExists_intro _ st')
  refine Entails.trans ?_ (sepExists_intro _ unmapPages)
  exact pure_sepConj_intro_left ⟨hsl, hptr, hpost⟩ Entails.rfl

private theorem freeBlockOpenPostSepAt_to_heap {vg : VaGranularity} {γ : GName} {pl : LinkPlacement}
    {st : Pure.MallocngState} {ptr : BitVec 64} {allocId req refund : Nat}
    {physAvail slotsAvail physExtra slotsExtra : Nat} {retiredIds : List Nat}
    (href : refund = Pure.freePhysRefund req)
    (hcap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg) :
    freeBlockOpenPostSepAt vg γ pl st ptr allocId req retiredIds
      (physAvail + physExtra) (slotsAvail + slotsExtra) ⊢
    MallocngHeapAt vg γ pl (physAvail + refund) slotsAvail := by
  unfold freeBlockOpenPostSepAt
  refine sepExists_elim fun gPos => sepExists_elim fun idx => sepExists_elim fun off =>
    sepExists_elim fun _hgPos => sepExists_elim fun _hidx =>
    sepExists_elim fun st' => sepExists_elim fun unmapPages => ?_
  apply pure_sepConj_elim_left
  rintro ⟨_hsl, _hptr, hpost⟩
  have href_le : refund ≤ unmapPages * 4096 := href ▸ hpost.mmap_and_refund.2
  let physExtra' := physExtra + (unmapPages * 4096 - refund)
  let slotsExtra' := slotsExtra + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0)
  have hphys_eq : (physAvail + physExtra) + unmapPages * 4096 = (physAvail + refund) + physExtra' := by
    dsimp only [physExtra']; omega
  have hslots_eq : (slotsAvail + slotsExtra) + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0) =
      slotsAvail + slotsExtra' := by
    dsimp only [slotsExtra']; omega
  have hcap' : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum +
      (physAvail + refund) + physExtra' ≤ maxHeapPhysInit vg := by
    have := hpost.meta_next.1
    have := hpost.phys_sum
    dsimp only [physExtra']
    omega
  rw [hphys_eq, hslots_eq]
  exact mallocngHeap_intro_free_at st' (physAvail + refund) slotsAvail physExtra' slotsExtra'
    (allocId :: retiredIds) hpost.inv hcap'

/-- Core (non-`mremap`) granularity-parameterized open-state non-null `__libc_free(ptr)` proof. -/
theorem step_free_nonnull_0_core_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {rb0 : MachineRegs} {st : Pure.MallocngState}
    {ptr : BitVec 64} {req physB slotsB : Nat}
    {retiredIds : List Nat}
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (hinv : Pure.MallocngStateInv st)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx0_in : rb0.x0 = ptr) (hptr_nz : ptr ≠ 0#64) :
    Reaches onExit (pl.atomAddr libc_freeAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
        ptsToUninit ptr req ∗
        MallocngBlock γ ptr req ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        allocMetaStateSepAt vg pl st physB slotsB ∗
        sepList (groupSepAt vg) st.groups)
      (freeHeapRetPost rb0
        (∃ₛ allocId : Nat, freeBlockOpenPostSepAt vg γ pl st ptr allocId req retiredIds physB slotsB)) := by
  simp only [MallocngBlock, sepExists_sepConj_left, sepExists_sepConj_right]
  apply Reaches.exists_left; intro allocId
  apply Reaches.exists_left; intro info
  apply Reaches.assert_pure
    (φ := ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
      info.ptr = ptr ∧ info.reqSize = req)
    (by sep_frame)
  rintro ⟨_, hptr_al, _hptr_64, hinfo_ptr, hinfo_req⟩
  apply Reaches.assert_pure (φ := st.allocTable allocId = some (Pure.encodeBlockInfo info))
    (by
      refine Entails.trans
        (stepPull_free (A := ghostNatMapAuth γ st.allocTable)
          (B := ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info))
          (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl)) ?_
      exact Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
        (Entails.trans (sepConj_elim_left _ _) ghostNatMap_lookup))
  intro htbl
  have hreq_lt : info.reqSize < 2 ^ 64 := by
    have : ptr.toNat ≠ 0 := fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
    rw [hinfo_req]; omega
  obtain ⟨gPos, idx, hgPos, hidx, off, _, hsl_raw, hptr_raw, _hgw⟩ :=
    Pure.lookupUserAlloc hinv hreq_lt htbl
  have hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off := by
    rwa [hinfo_req] at hsl_raw
  have hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) := by
    rwa [hinfo_ptr] at hptr_raw
  let g := st.groups[gPos]'hgPos
  let remSlack := (g.stride - 4) - (16 * off + req)
  let offset16 := idx * (g.stride / 16) + off
  refine Reaches.mono_post
    (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (freeBlockSlotOpenPostSepAt_to_open hgPos hidx hsl hptr))))) ?_
  have hpEnd : g.slotAddr idx + BitVec.ofNat 64 (16 * off + req) = ptr + BitVec.ofNat 64 req := by
    rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hslot_eq : slotSep g (g.slots[idx]'hidx, idx) =
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack) := by
    dsimp only [g] at hsl ⊢
    rw [hsl]; unfold slotSep; dsimp only [remSlack, offset16]
    have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx
      ((g.stride - 4) - (16 * off + req)) (idx * (g.stride / 16)) off
    dsimp only at hexp; rw [← hptr] at hexp; rw [hexp, hpEnd, sepConj_assoc]
  have hgrp_eq : groupSepAt vg (st.groups[gPos]'hgPos) =
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
       groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
       sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g) := by
    change groupSepAt vg g = _
    rw [groupSepAt_extract_slot (vg := vg) g idx hidx, hslot_eq]; ac_rfl
  unfold allocMetaStateSepAt
  rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos, hgrp_eq]
  -- 1. `+0x000 .. +0x164` (`get_meta`):
  refine Reaches.mono_pre
    (stepPull_free (by sep_frame; exact Entails.rfl)
      (stepPull_free (by sep_frame; exact Entails.rfl)
        (stepPull_free (by sep_frame; exact Entails.rfl)
          (stepPull_free (by sep_frame; exact Entails.rfl)
            (stepPull_free (by sep_frame; exact Entails.rfl)
              (stepPull_free (by sep_frame; exact Entails.rfl)
                (stepPull_free (by sep_frame; exact Entails.rfl)
                  (by sep_frame; exact Entails.rfl))))))))
    (step_free_getmeta_0_to_164 hpl hcode_lf hsc_ro hsp0 hinv hgPos hidx hsl
      hptr hptr_nz hptr_al hx0_in
      fun rb164 hsp_bound hf164 hx0_1 hx2_1 hx4_1 hx5_1 hx7_1 hx8_1 hx9_1 hx19_1 hx20_1 => ?_)
  -- 2. `+0x164 .. +0x320` (`get_stride`):
  have hgmo_eq : groupMetaOnlySep g =
      (ptsToU64 (g.metaAddr + 32#64) .full
        (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
       (ptsToU64 g.metaAddr .full g.prevMeta ∗
        ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
        ptsToU32 (g.metaAddr + 28#64) .full g.freedMask)) := by
    unfold groupMetaOnlySep; ac_rfl
  rw [hgmo_eq]
  refine Reaches.mono_pre
    (stepPull_free (by sep_frame; exact Entails.rfl)
      (stepPull_free (by sep_frame; exact Entails.rfl)
        (by sep_frame; exact Entails.rfl)))
    (step_free_stride_164_to_320 hpl hcode_lf hsc_ro hinv hgPos hidx hsl hf164
      hx0_1 hx2_1 hx4_1 hx5_1 hx7_1 hx8_1 hx9_1 hx19_1 hx20_1
      fun rb320 hf320 hx0_3 hx2_3 hx3_3 hx5_3 hx9_3 hx19_3 hx20_3 => ?_)
  -- 3. `+0x320 .. +0x200` (canaries):
  refine Reaches.mono_pre
    (stepPull_free (by sep_frame; exact Entails.rfl)
      (stepPull_free (by sep_frame; exact Entails.rfl)
        (stepPull_free (by sep_frame; exact Entails.rfl)
          (stepPull_free (by sep_frame; exact Entails.rfl)
            (stepPull_free (by sep_frame; exact Entails.rfl)
              (by sep_frame; exact Entails.rfl))))))
    (step_free_canaries_320_to_200 (vg := vg) hcode_lf hinv hgPos hidx hsl hptr hf320
      hx0_3 hx2_3 hx3_3 hx5_3 hx9_3 hx19_3 hx20_3
      fun rb200 hf200 hx0_2 hx9_2 hx19_2 hx20_2 => ?_)
  -- 4. `+0x200 .. +0x294 / +0x2a0` (`step_free_fast_200` + `step_free_slow_2a0_at`):
  refine Reaches.mono_pre ?_
    (step_free_fast_200 (vg := vg) (γ := γ) (pl := pl) (info := info) (retiredIds := retiredIds)
      (physB := physB) (slotsB := slotsB)
      hpl hcode_lf hnl0 hsp0 hsp_bound hinv hgPos hidx hsl hptr hptr_nz hptr_al
      hf200 hx0_2 hx9_2 hx19_2 hx20_2
      fun rb_s hvac htbl1 hphys1 hma1 hf_s hx19_s hx20_s =>
        step_free_slow_2a0_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
          hsp0 hsp_bound hinv hgPos hidx hsl hvac htbl1 hphys1 hma1 hf_s hx19_s hx20_s)
  unfold allocMetaStateSepAt
  rw [hgmo_eq]
  sep_frame

/-- Full granularity-parameterized open-state non-null `__libc_free(ptr)` proof (`ptr ≠ 0#64`). -/
theorem step_free_nonnull_0_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {rb0 : MachineRegs} {st : Pure.MallocngState}
    {ptr : BitVec 64} {req physB slotsB : Nat}
    {retiredIds : List Nat}
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (hinv : Pure.MallocngStateInv st)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx0_in : rb0.x0 = ptr) (hptr_nz : ptr ≠ 0#64) :
    Reaches onExit (pl.atomAddr libc_freeAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
        ptsToUninit ptr req ∗
        MallocngBlock γ ptr req ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        allocMetaStateSepAt vg pl st physB slotsB ∗
        sepList (groupSepAt vg) st.groups)
      (freeHeapRetPost rb0
        (∃ₛ allocId : Nat, freeBlockOpenPostSepAt vg γ pl st ptr allocId req retiredIds physB slotsB)) :=
  step_free_nonnull_0_core_at hpl deps.toCore hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
    hinv hsp0 hx0_in hptr_nz

/-- Full `.gib64` open-state non-null `__libc_free(ptr)` proof (`ptr ≠ 0#64`). -/
theorem step_free_nonnull_0 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {rb0 : MachineRegs} {st : Pure.MallocngState}
    {ptr : BitVec 64} {req physB slotsB : Nat}
    {retiredIds : List Nat}
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (hinv : Pure.MallocngStateInv st)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hx0_in : rb0.x0 = ptr) (hptr_nz : ptr ≠ 0#64) :
    Reaches onExit (pl.atomAddr libc_freeAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
        ptsToUninit ptr req ∗
        MallocngBlock γ ptr req ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        allocMetaStateSep pl st physB slotsB ∗
        sepList groupSep st.groups)
      (freeHeapRetPost rb0
        (∃ₛ allocId : Nat, freeBlockOpenPostSep γ pl st ptr allocId req retiredIds physB slotsB)) := by
  simpa only [allocMetaStateSepAt_gib64, groupSepAt_gib64, freeBlockOpenPostSepAt_gib64] using
    step_free_nonnull_0_at (vg := .gib64) hpl deps.toAtGib64 hcode_lf hcode_nf hsc_ro hnl0
      hdeps_ctx hinv hsp0 hx0_in hptr_nz

/-- Lifts any `AbiCallOk` contract on `__libc_free` across the 1-instruction `freeAtom`
    tail-jump wrapper (`0x0: b __libc_free`). -/
theorem free_wrap_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {spec : AbiSpec} (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "free") ctx spec := by
  rw [hpl.sym_free]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  have hpc0 : pl.atomAddr freeAtom.id = pl.atomAddr freeAtom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc0]
  have hcs0 : CalleeSavedPreserved rb0 rb0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Reaches.mono_pre
    (show (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0) ⊢
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0 ∗ emp) by sep_frame) ?_
  refine step_atom_tail_jump26_conseq (atom := freeAtom) (pl := pl) (off := 0x0)
    (rb0 := rb0) (rb := rb0) (cap := spec.stackNeed) (spec := spec) (R := emp)
    hcode_wrap rfl rfl rfl rfl (by decide) (by decide) rfl hcs0 hsp0 (Nat.le_refl _)
    (by simp [LinkPlacement.callTarget, hpl.ven_free, LinkPlacement.targetBase]; exact hok)
    fun rb' _hcs' => by sep_frame

/-! ## Open-State Non-Null Block Deallocation (`freeBlockOpenSpecAt` / `freeBlockOpenSpec`) -/

/-- Granularity-parameterized open-state `AbiSpec` for freeing a non-null `MallocngBlock γ ptr req`
    (`stackNeed ≥ 1680`, default `1680`). Preserves `Pure.PoolStructInv` conditionally and exposes
    exact physical-page and VA-slot refunds (`unmapPages * 4096`, `if 0 < unmapPages then 2 else 0`). -/
def freeBlockOpenSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB : Nat)
    (stackNeed : Nat := 1680) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st⌝ ∗
    ptsToUninit ptr req ∗
    MallocngBlock γ ptr req ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    allocMetaStateSepAt vg pl st physB slotsB ∗
    sepList (groupSepAt vg) st.groups
  post := fun _ _ =>
    ∃ₛ allocId : Nat, freeBlockOpenPostSepAt vg γ pl st ptr allocId req retiredIds physB slotsB

/-- `.gib64` open-state `AbiSpec` for freeing a non-null `MallocngBlock γ ptr req`. -/
def freeBlockOpenSpec (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB : Nat)
    (stackNeed : Nat := 1680) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st⌝ ∗
    ptsToUninit ptr req ∗
    MallocngBlock γ ptr req ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    allocMetaStateSep pl st physB slotsB ∗
    sepList groupSep st.groups
  post := fun _ _ =>
    ∃ₛ allocId : Nat, freeBlockOpenPostSep γ pl st ptr allocId req retiredIds physB slotsB

@[simp] theorem freeBlockOpenSpecAt_gib64 (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB stackNeed : Nat) :
    freeBlockOpenSpecAt .gib64 γ pl ptr req st retiredIds physB slotsB stackNeed =
      freeBlockOpenSpec γ pl ptr req st retiredIds physB slotsB stackNeed := by
  unfold freeBlockOpenSpecAt freeBlockOpenSpec
  simp [allocMetaStateSepAt_gib64, groupSepAt_gib64, freeBlockOpenPostSepAt_gib64]

#derive_abi_frames freeBlockOpenSpecAt

#derive_abi_frames freeBlockOpenSpec

/-- Core granularity-parameterized open-state `AbiCallOk` for `__libc_free(ptr)` (`ptr ≠ 0#64`). -/
theorem libc_free_block_open_core_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB : Nat)
    (stackNeed : Nat := 1680) (hstack : 1680 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockOpenSpecAt vg γ pl ptr req st retiredIds physB slotsB stackNeed) := by
  have hbase : AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockOpenSpecAt vg γ pl ptr req st retiredIds physB slotsB 1680) := by
    rw [hpl.sym_libc_free]
    apply AbiCallOk.of_exact_stack
    intro rb0 hsp0
    change Reaches onExit (pl.atomAddr libc_freeAtom.id) _
      (freeHeapRetPost rb0
        (∃ₛ allocId : Nat, freeBlockOpenPostSepAt vg γ pl st ptr allocId req retiredIds physB slotsB))
    dsimp only [freeBlockOpenSpecAt]
    apply Reaches.assert_pure
      (φ := rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st)
      (by sep_frame)
    rintro ⟨hx0, hptr_nz, hinv⟩
    refine Reaches.mono_pre (by sep_frame)
      (step_free_nonnull_0_core_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
        hinv hsp0 hx0 hptr_nz)
  exact AbiCallOk.conseq
    (spec := freeBlockOpenSpecAt vg γ pl ptr req st retiredIds physB slotsB 1680)
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hbase

/-- Granularity-parameterized open-state `AbiCallOk` for `__libc_free(ptr)` (`ptr ≠ 0#64`). -/
theorem libc_free_block_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB : Nat)
    (stackNeed : Nat := 1680) (hstack : 1680 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockOpenSpecAt vg γ pl ptr req st retiredIds physB slotsB stackNeed) :=
  libc_free_block_open_core_ok_at hpl deps.toCore hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
    ptr req st retiredIds physB slotsB stackNeed hstack

/-- Core granularity-parameterized open-state `AbiCallOk` for `free(ptr)` (`ptr ≠ 0#64`). -/
theorem free_block_open_core_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB : Nat)
    (stackNeed : Nat := 1680) (hstack : 1680 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockOpenSpecAt vg γ pl ptr req st retiredIds physB slotsB stackNeed) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_block_open_core_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      ptr req st retiredIds physB slotsB stackNeed hstack)

/-- Granularity-parameterized open-state `AbiCallOk` for `free(ptr)` (`ptr ≠ 0#64`). -/
theorem free_block_open_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB : Nat)
    (stackNeed : Nat := 1680) (hstack : 1680 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockOpenSpecAt vg γ pl ptr req st retiredIds physB slotsB stackNeed) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_block_open_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      ptr req st retiredIds physB slotsB stackNeed hstack)

/-- Symbol-level open-state `AbiCallOk` for `__libc_free(ptr)` on `.gib64` (`ptr ≠ 0#64`). -/
theorem libc_free_block_open_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB : Nat)
    (stackNeed : Nat := 1680) (hstack : 1680 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockOpenSpec γ pl ptr req st retiredIds physB slotsB stackNeed) := by
  simpa only [freeBlockOpenSpecAt_gib64] using
    libc_free_block_open_ok_at (vg := .gib64) (γ := γ) hpl deps.toAtGib64 hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      ptr req st retiredIds physB slotsB stackNeed hstack

/-- Symbol-level open-state `AbiCallOk` for `free(ptr)` on `.gib64` (`ptr ≠ 0#64`). -/
theorem free_block_open_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req : Nat) (st : Pure.MallocngState)
    (retiredIds : List Nat) (physB slotsB : Nat)
    (stackNeed : Nat := 1680) (hstack : 1680 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockOpenSpec γ pl ptr req st retiredIds physB slotsB stackNeed) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_block_open_ok hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      ptr req st retiredIds physB slotsB stackNeed hstack)

/-! ## Predicate-Parameterized (`MallocngHeapPAt vg`) `free` Contracts -/

/-- Core granularity-parameterized `__libc_free(ptr)` on a non-null block stepping
    `MallocngHeapPAt vg P → MallocngHeapPAt vg Q`. -/
theorem libc_free_block_pq_core_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hfree : ∀ (st st2 : Pure.MallocngState) (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      Q st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0))) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) ptr req physAvail slotsAvail 1680) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]
  refine Reaches.assert_pure (φ := rb0.x0 = ptr ∧ ptr ≠ 0#64) (by sep_frame)
    fun ⟨hx0, hptr_nz⟩ => ?_
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hopen := libc_free_block_open_core_ok_at (vg := vg) (γ := γ) hpl deps hcode_lf hcode_nf
    hsc_ro hnl0 hdeps_ctx ptr req st retiredIds (physAvail + pe) (slotsAvail + se)
    1680 (by decide) rb0 1680 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [freeBlockOpenSpecAt]
    unfold allocMetaStateSepAt
    have hp_in : rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st := ⟨hx0, hptr_nz, hinv⟩
    sep_frame
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [freeBlockOpenSpecAt]
    refine sepExists_elim fun allocId => ?_
    unfold freeBlockOpenPostSepAt
    refine sepExists_elim fun gPos => sepExists_elim fun idx => sepExists_elim fun off =>
      sepExists_elim fun hgPos => sepExists_elim fun hidx =>
      sepExists_elim fun st2 => sepExists_elim fun unmapPages => ?_
    refine pure_sepConj_elim_left fun ⟨hsl, hptr_eq, hpost⟩ => ?_
    have href_le : Pure.freePhysRefund req ≤ unmapPages * 4096 := hpost.mmap_and_refund.2
    let pe' := pe + (unmapPages * 4096 - Pure.freePhysRefund req)
    let se' := se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0)
    have hp_eq : (physAvail + pe) + unmapPages * 4096 = (physAvail + Pure.freePhysRefund req) + pe' := by
      dsimp only [pe']; omega
    have hs_eq : (slotsAvail + se) + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0) = slotsAvail + se' := by
      dsimp only [se']; omega
    have hcap' : 4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
        (physAvail + Pure.freePhysRefund req) + pe' ≤ maxHeapPhysInit vg := by
      have := hpost.meta_next.1
      have := hpost.phys_sum
      dsimp only [pe']; omega
    have hQ' := hfree st st2 pe se gPos idx allocId off unmapPages hgPos hidx hinv hcap hP
      hsl hptr_eq hpost
    rw [hp_eq, hs_eq]
    unfold allocMetaStateSepAt MallocngHeapPAt
    refine Entails.trans ?_ (sepExists_intro _ st2)
    refine Entails.trans ?_ (sepExists_intro _ pe')
    refine Entails.trans ?_ (sepExists_intro _ se')
    refine Entails.trans ?_ (sepExists_intro _ (allocId :: retiredIds))
    exact pure_sepConj_intro_left ⟨hpost.inv, hcap', hQ'⟩ (by sep_frame)

/-- Granularity-parameterized `__libc_free(ptr)` on a non-null block stepping
    `MallocngHeapPAt vg P → MallocngHeapPAt vg Q`, matching `Realloc.lean`'s `h_free`. -/
theorem libc_free_block_pq_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hfree : ∀ (st st2 : Pure.MallocngState) (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      Q st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0))) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) ptr req physAvail slotsAvail 1680) :=
  libc_free_block_pq_core_sym_ok_at hpl deps.toCore hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
    ptr req physAvail slotsAvail hfree

/-- Core granularity-parameterized `free(ptr)` on a non-null block stepping `P → Q`. -/
theorem free_block_pq_core_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hfree : ∀ (st st2 : Pure.MallocngState) (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      Q st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0))) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) ptr req physAvail slotsAvail 1680) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_block_pq_core_sym_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      ptr req physAvail slotsAvail hfree)

/-- Granularity-parameterized `free(ptr)` on a non-null block stepping `P → Q`. -/
theorem free_block_pq_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hfree : ∀ (st st2 : Pure.MallocngState) (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      Q st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0))) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) ptr req physAvail slotsAvail 1680) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_block_pq_sym_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      ptr req physAvail slotsAvail hfree)

/-- Granularity-parameterized `__libc_free(NULL)` over `MallocngHeapPAt vg P`. -/
theorem libc_free_null_p_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeNullBudgetSpec (MallocngHeapPAt vg P γ pl) physAvail slotsAvail 1680) := by
  rw [hpl.sym_libc_free]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [freeNullBudgetSpec]
  refine Reaches.assert_pure (φ := rb0.x0 = 0#64) (by sep_frame) fun hx0 => ?_
  refine Reaches.mono_pre (by sep_frame) (step_free_null_0 hcode_lf hsp0 hx0)

/-- Granularity-parameterized `free(NULL)` over `MallocngHeapPAt vg P`. -/
theorem free_null_p_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeNullBudgetSpec (MallocngHeapPAt vg P γ pl) physAvail slotsAvail 1680) :=
  free_wrap_sym_ok hpl hcode_wrap (libc_free_null_p_sym_ok_at hpl hcode_lf physAvail slotsAvail)

/-- Core unified `__libc_free(p)` (`freeBudgetSpec`) over `MallocngHeapPAt vg P`. -/
theorem libc_free_p_core_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat)
    (hfree : ∀ (p : BitVec 64) (req : Nat) (st st2 : Pure.MallocngState)
      (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      p ≠ 0#64 →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      p = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      P st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0))) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [freeBudgetSpec]
  have hpre_or :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
        (MallocngHeapPAt vg P γ pl physAvail slotsAvail ∗
          ((⌜rb0.x0 = 0#64 ∧ refund = 0⌝) ∨ₛ
            (∃ₛ req, ⌜rb0.x0 ≠ 0#64 ∧ refund = Pure.freePhysRefund req⌝ ∗
              ptsToUninit rb0.x0 req ∗ MallocngBlock γ rb0.x0 req)))) ⊢
      ((⌜rb0.x0 = 0#64 ∧ refund = 0⌝ ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail)) ∨ₛ
        ((∃ₛ req, ⌜rb0.x0 ≠ 0#64 ∧ refund = Pure.freePhysRefund req⌝ ∗
            ptsToUninit rb0.x0 req ∗ MallocngBlock γ rb0.x0 req) ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail))) := by
    rw [← sepOr_sepConj_left]
    sep_perm
  refine Reaches.mono_pre hpre_or (Reaches.or_left ?_ ?_)
  · refine Reaches.assert_pure (φ := rb0.x0 = 0#64 ∧ refund = 0) (by sep_frame)
      fun ⟨hx0, href0⟩ => ?_
    subst href0; rw [Nat.add_zero]
    have hnull := libc_free_null_p_sym_ok_at (vg := vg) (onExit := onExit) (P := P) (γ := γ)
      hpl hcode_lf physAvail slotsAvail rb0 1680 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ hnull
    dsimp only [freeNullBudgetSpec]; sep_frame
  · simp only [sepExists_sepConj_left]
    refine Reaches.exists_left fun req => ?_
    refine Reaches.assert_pure (φ := rb0.x0 ≠ 0#64 ∧ refund = Pure.freePhysRefund req) (by sep_frame)
      fun ⟨hne, href⟩ => ?_
    subst href
    have hblk := libc_free_block_pq_core_sym_ok_at (vg := vg) (P := P) (Q := P) (γ := γ)
      hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx rb0.x0 req physAvail slotsAvail
      (fun st st2 pe se gPos idx allocId off unmapPages hgPos hidx =>
        hfree rb0.x0 req st st2 pe se gPos idx allocId off unmapPages hgPos hidx hne)
      rb0 1680 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ hblk
    dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]
    have hp : rb0.x0 = rb0.x0 ∧ rb0.x0 ≠ 0#64 := ⟨rfl, hne⟩
    sep_frame

/-- Unified `__libc_free(p)` (`freeBudgetSpec`) over `MallocngHeapPAt vg P`. -/
theorem libc_free_p_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat)
    (hfree : ∀ (p : BitVec 64) (req : Nat) (st st2 : Pure.MallocngState)
      (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      p ≠ 0#64 →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      p = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      P st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0))) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) :=
  libc_free_p_core_sym_ok_at hpl deps.toCore hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
    refund physAvail slotsAvail hfree

/-- Core unified `free(p)` (`freeBudgetSpec`) over `MallocngHeapPAt vg P`. -/
theorem free_p_core_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat)
    (hfree : ∀ (p : BitVec 64) (req : Nat) (st st2 : Pure.MallocngState)
      (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      p ≠ 0#64 →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      p = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      P st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0))) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_p_core_sym_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      refund physAvail slotsAvail hfree)

/-- Unified `free(p)` (`freeBudgetSpec`) over `MallocngHeapPAt vg P`. -/
theorem free_p_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat)
    (hfree : ∀ (p : BitVec 64) (req : Nat) (st st2 : Pure.MallocngState)
      (pe se gPos idx allocId off unmapPages : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      p ≠ 0#64 →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      p = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages →
      P st2 (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail (se + (if 0 < unmapPages then vmaTokenSlotCost vg (unmapPages * 4096) else 0))) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_p_sym_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      refund physAvail slotsAvail hfree)

/-! ## `MallocngHeapAt vg` (`_at`) & `.gib64` (`@[fn_spec]`) `free` Contracts -/

/-- Granularity-parameterized `AbiCallOk` for `__libc_free(p)` (`freeBudgetSpec`). -/
theorem libc_free_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) := by
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact libc_free_p_sym_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
    refund physAvail slotsAvail (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

/-- Granularity-parameterized `AbiCallOk` for `__libc_free(ptr)` (`freeBlockBudgetSpec`). -/
theorem libc_free_block_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) ptr req physAvail slotsAvail 1680) := by
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact libc_free_block_pq_sym_ok_at (P := fun _ _ _ _ _ => True) (Q := fun _ _ _ _ _ => True)
    hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx ptr req physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

/-- Granularity-parameterized `AbiCallOk` for `__libc_free(NULL)` (`freeNullBudgetSpec`). -/
theorem libc_free_null_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (_hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (_hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (_hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (_hdeps_ctx : ctx ⊢ deps.Ctx)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeNullBudgetSpec (MallocngHeapAt vg γ pl) physAvail slotsAvail 1680) := by
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact libc_free_null_p_sym_ok_at (P := fun _ _ _ _ _ => True) hpl hcode_lf physAvail slotsAvail

/-- Granularity-parameterized `AbiCallOk` for `free(p)` (`freeBudgetSpec`). -/
theorem free_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_sym_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx refund physAvail slotsAvail)

/-- Granularity-parameterized `AbiCallOk` for `free(ptr)` (`freeBlockBudgetSpec`). -/
theorem free_block_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) ptr req physAvail slotsAvail 1680) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_block_sym_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      ptr req physAvail slotsAvail)

/-- Granularity-parameterized `AbiCallOk` for `free(NULL)` (`freeNullBudgetSpec`). -/
theorem free_null_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeNullBudgetSpec (MallocngHeapAt vg γ pl) physAvail slotsAvail 1680) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_null_sym_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx physAvail slotsAvail)

/-- Symbol-level `AbiCallOk` for `__libc_free(p)` (`freeBudgetSpec`, `stackNeed := 1680`). -/
@[fn_spec "__libc_free"]
theorem libc_free_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) := by
  simpa only [MallocngHeapAt_gib64] using
    libc_free_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      refund physAvail slotsAvail

/-- Symbol-level `AbiCallOk` for `__libc_free(ptr)` on a non-null block (`freeBlockBudgetSpec`,
    `stackNeed := 1680`), matching `Realloc.lean`'s `h_free` hypothesis directly. -/
@[fn_spec "__libc_free"]
theorem libc_free_block_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) ptr req physAvail slotsAvail 1680) := by
  simpa only [MallocngHeapAt_gib64] using
    libc_free_block_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      ptr req physAvail slotsAvail

/-- Symbol-level `AbiCallOk` for `__libc_free(NULL)` (`freeNullBudgetSpec`, `stackNeed := 1680`). -/
@[fn_spec "__libc_free"]
theorem libc_free_null_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeNullBudgetSpec (MallocngHeap γ pl) physAvail slotsAvail 1680) := by
  simpa only [MallocngHeapAt_gib64] using
    libc_free_null_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      physAvail slotsAvail

/-- Symbol-level `AbiCallOk` for `free(p)` (`freeBudgetSpec`, `stackNeed := 1680`). -/
@[fn_spec "free"]
theorem free_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (refund physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_sym_ok hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx refund physAvail slotsAvail)

/-- Symbol-level `AbiCallOk` for `free(ptr)` on a non-null block (`freeBlockBudgetSpec`,
    `stackNeed := 1680`). -/
@[fn_spec "free"]
theorem free_block_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) ptr req physAvail slotsAvail 1680) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_block_sym_ok hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx
      ptr req physAvail slotsAvail)

/-- Symbol-level `AbiCallOk` for `free(NULL)` (`freeNullBudgetSpec`, `stackNeed := 1680`). -/
@[fn_spec "free"]
theorem free_null_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeNullBudgetSpec (MallocngHeap γ pl) physAvail slotsAvail 1680) :=
  free_wrap_sym_ok hpl hcode_wrap
    (libc_free_null_sym_ok hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx physAvail slotsAvail)

end VerifiedLibraries.Mallocng

end
