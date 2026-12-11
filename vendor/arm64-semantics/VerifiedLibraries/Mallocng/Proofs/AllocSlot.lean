/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotFast
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotDequeue
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotRing
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotActivate
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewCnt
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmap
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewNested

/-!
# Top-Level `alloc_slot` Verification (`AllocSlot`)

Composes all fast-path, ring-dequeue, group-activation, slot-count selection, root `mmap`, and
nested parent-slot carving branches into:
1. `alloc_slot_step_atom_ok` / `alloc_slot_step_ok`: single-step `AbiCallOk` for `allocSlotSpec`
   under a strictly larger size-class recursion hypothesis `sc < psc < 48`, and
2. `alloc_slot_mono_sym_ok` / `alloc_slot_sym_ok` / `alloc_slot_ctx_ok`: full `48 - sc` fuel
   induction closing the recursive `alloc_slot` loop across all `sc`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Prologue Stack Frame & Empty-Ring (`0x280`) Helpers -/

private theorem stack96_split (sp' : BitVec 64) :
    ptsToUninit sp' 96 =
      (ptsToUninit sp' 16 ∗
        ptsToUninit (sp' + 0x10#64) 16 ∗
        ptsToUninit (sp' + 0x20#64) 16 ∗
        ptsToUninit (sp' + 0x30#64) 16 ∗
        ptsToUninit (sp' + 0x40#64) 16 ∗
        ptsToUninit (sp' + 0x50#64) 16) := by
  have s1 : ptsToUninit sp' 96 = (ptsToUninit sp' 16 ∗ ptsToUninit (sp' + 16#64) 80) :=
    ptsToUninit_add (addr := sp') (m := 16) (n := 80) (by decide)
  have s2 : ptsToUninit (sp' + 16#64) 80 =
      (ptsToUninit (sp' + 16#64) 16 ∗ ptsToUninit (sp' + 0x20#64) 64) := by
    have h := ptsToUninit_add (addr := sp' + 16#64) (m := 16) (n := 64) (by decide)
    have ha : sp' + 16#64 + 16#64 = sp' + 0x20#64 := by bv_omega
    simpa only [ha] using h
  have s3 : ptsToUninit (sp' + 0x20#64) 64 =
      (ptsToUninit (sp' + 0x20#64) 16 ∗ ptsToUninit (sp' + 0x30#64) 48) := by
    have h := ptsToUninit_add (addr := sp' + 0x20#64) (m := 16) (n := 48) (by decide)
    have ha : sp' + 0x20#64 + 16#64 = sp' + 0x30#64 := by bv_omega
    simpa only [ha] using h
  have s4 : ptsToUninit (sp' + 0x30#64) 48 =
      (ptsToUninit (sp' + 0x30#64) 16 ∗ ptsToUninit (sp' + 0x40#64) 32) := by
    have h := ptsToUninit_add (addr := sp' + 0x30#64) (m := 16) (n := 32) (by decide)
    have ha : sp' + 0x30#64 + 16#64 = sp' + 0x40#64 := by bv_omega
    simpa only [ha] using h
  have s5 : ptsToUninit (sp' + 0x40#64) 32 =
      (ptsToUninit (sp' + 0x40#64) 16 ∗ ptsToUninit (sp' + 0x50#64) 16) := by
    have h := ptsToUninit_add (addr := sp' + 0x40#64) (m := 16) (n := 16) (by decide)
    have ha : sp' + 0x40#64 + 16#64 = sp' + 0x50#64 := by bv_omega
    simpa only [ha] using h
  rw [s1, s2, s3, s4, s5]

private theorem sp_off_align8_bound {sp' : BitVec 64} (off : Nat)
    (hsp_al : sp'.toNat % 16 = 0) (hsp_lt : sp'.toNat + 96 ≤ 2 ^ 64)
    (hoff8 : off % 8 = 0) (hoff_bnd : off + 16 ≤ 96) :
    (sp' + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
    (sp' + BitVec.ofNat 64 off).toNat + 16 ≤ 2 ^ 64 := by
  have hadd : (sp' + BitVec.ofNat 64 off).toNat = sp'.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sp'.toNat + off < 2 ^ 64)]
  rw [hadd]
  exact ⟨by omega, by omega⟩

private theorem sxtw_x0_eq_ofNat {x0 : BitVec 64} {sc : Nat}
    (hsc : sc < 48) (hx0 : x0.truncate 32 = BitVec.ofNat 32 sc) :
    (x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
      BitVec.ofNat 64 sc := by
  have hbit : x0.getLsbD 31 = false := by
    have htr : (x0.truncate 32).getLsbD 31 = x0.getLsbD 31 := by simp
    rw [← htr, hx0]
    have hfin : ∀ i : Fin 48, (BitVec.ofNat 32 i.val).getLsbD 31 = false := by decide
    exact hfin ⟨sc, hsc⟩
  rw [hbit]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq
  have hmask : BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = 0xffffffff#64 := rfl
  rw [hmask, BitVec.toNat_and]
  have hmod : x0.toNat &&& (0xffffffff#64).toNat = (x0.truncate 32).toNat := by
    change x0.toNat &&& (2 ^ 32 - 1) = x0.toNat % 2 ^ 32
    exact Nat.and_two_pow_sub_one_eq_mod x0.toNat 32
  rw [hmod, hx0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64)]

private theorem group_stride_ge_of_avail {st : Pure.MallocngState} {g : Pure.GroupDesc} {sc : Nat}
    (hinv : Pure.MallocngStateInv st) (hmem : g ∈ st.groups)
    (hsc48 : sc < 48) (hg_sc : g.sc = sc) (hav : g.availMask ≠ 0#32) :
    Pure.sizeClassStride sc ≤ g.stride := by
  have hwf := inv_groups_wf hinv g hmem
  unfold Pure.GroupWf at hwf
  rcases hwf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hstr, _⟩
  rw [← hg_sc]
  exact hstr (hg_sc ▸ hsc48) (Or.inl hav)

private theorem metaAddr24_align_bound {m : BitVec 64}
    (hal : m.toNat % 8 = 0) (hlim : m.toNat + 40 ≤ USER_VA_LIMIT) :
    (m + 24#64).toNat % 4 = 0 ∧ (m + 24#64).toNat + 4 ≤ 2 ^ 64 := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hadd : (m + 24#64).toNat = m.toNat + 24 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : m.toNat + 24 < 2 ^ 64)]
  rw [hadd]
  exact ⟨by omega, by omega⟩

/-- Composes `allocSlot_new_cnt_280` at `alloc_slot+0x280` with `allocSlot_new_nested_664` (`0x664`)
    and `allocSlot_new_root_35c` (`0x35c`). -/
theorem allocSlot_empty_280 {vg : VaGranularity} {fastSmall : Bool}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {rb0 rb : MachineRegs} {sc req : Nat} {st0 st1 : Pure.MallocngState}
    {physBudget slotsBudget : Nat}
    (hpl : MallocngPlacement pl)
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hrec : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      AbiCallOk onExit (pl.symAddr "alloc_slot") ctx
        (allocSlotSpecMonoAt vg pl psc preq pst ppb psb fastSmall))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : allocSlotStackNeed sc ≤ rb0.sp.toNat)
    (hsimd : AllocSlotSimd rb0 rb)
    (hsc : sc < 48) (hreq_lt : req < Pure.MMAP_THRESHOLD) (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hx21 : rb.x21 = BitVec.ofNat 64 sc)
    (hx22 : rb.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx23 : rb.x23 = BitVec.ofNat 64 sc)
    (hx25 : rb.x25 = BitVec.ofNat 64 req)
    (hinv0 : Pure.MallocngStateInv st0) (hrel1 : AllocSlotEmptyRingRel st0 st1)
    (hinv1 : Pure.MallocngStateInv st1) (hring1 : st1.activeRings[sc]? = some [])
    (hring_lt1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (htbl1 : st1.allocTable = st0.allocTable) (hmono1 : Pure.AllocSlotMetaMono st0 st1)
    (hmode_pre : if fastSmall then AllocSlotFastSmallPre sc req st0 physBudget slotsBudget
      else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧
        Pure.allocSlotSlotsNeed sc ≤ slotsBudget ∧
        metaShiftGuardAt vg st0 (if sc ≤ 23 then 25 - sc else 1))
    (hphys_cap1 : 4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget ≤ maxHeapPhysInit vg) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x280#64)
      (ctx ∗ regsOwn rb ∗ allocSlotFullStackSep rb0 (rb0.sp - 0x60#64) sc ∗
        allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗ sepList (groupSepAt vg) st1.groups)
      (allocSlotRetPostAt vg pl rb0 sc req st0 physBudget slotsBudget fastSmall) := by
  have hmode_pre_base : if fastSmall then AllocSlotFastSmallPre sc req st0 physBudget slotsBudget
      else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧ Pure.allocSlotSlotsNeed sc ≤ slotsBudget := by
    cases hfs : fastSmall
    · simp only [hfs, Bool.false_eq_true, ↓reduceIte] at hmode_pre ⊢
      exact ⟨hmode_pre.1, hmode_pre.2.1⟩
    · simpa [hfs] using hmode_pre
  have hmguard0 : fastSmall = false → metaShiftGuardAt vg st0 (if sc ≤ 23 then 25 - sc else 1) := by
    intro hfs; simp only [hfs, Bool.false_eq_true, ↓reduceIte] at hmode_pre; exact hmode_pre.2.2
  have ham_budget : if fastSmall then st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount
      else 16384 ≤ physBudget ∧ 4 ≤ slotsBudget ∧ metaShiftGuardAt vg st1 0 := by
    cases hfs : fastSmall
    · obtain ⟨hphys_need, hslots_need, hmguard_st0⟩ :
          Pure.allocSlotPhysNeed sc req ≤ physBudget ∧
          Pure.allocSlotSlotsNeed sc ≤ slotsBudget ∧
          metaShiftGuardAt vg st0 (if sc ≤ 23 then 25 - sc else 1) := by
        simpa [hfs] using hmode_pre
      have hma10 : st1.metaAreas.length = st0.metaAreas.length := hrel1.1.2.2.2.1
      have hmguard_st1 : metaShiftGuardAt vg st1 0 :=
        metaShiftGuardAt_mono hmguard_st0 (by omega)
      exact ⟨Nat.le_trans (Pure.allocSlotPhysNeed_ge_16384 sc req) hphys_need,
        by unfold Pure.allocSlotSlotsNeed at hslots_need; omega, hmguard_st1⟩
    · obtain ⟨_, hmeta0, _⟩ : AllocSlotFastSmallPre sc req st0 physBudget slotsBudget := by
        simpa [hfs] using hmode_pre
      have hcnt10 := hrel1.1.2.2.2.2.1
      have hpos1 : 1 ≤ st1.freeMetaRing.length + st1.availMetaCount := by omega
      simp only [↓reduceIte]
      rcases hr : st1.freeMetaRing with _ | ⟨mh, mt⟩
      · rw [hr] at hpos1; exact Or.inr (by simp at hpos1; omega)
      · exact Or.inl (List.cons_ne_nil mh mt)
  exact allocSlot_new_cnt_280 (fastOnly := fastSmall) deps hpl hctx hsp0 hsp_bound hsimd hsc
    hx21 hx22 hx23 hx25 hinv1 hring1 hring_lt1 htbl1 hmono1 ham_budget hphys_cap1
    (fun rb' st2 m cnt pb2 sb2 hsimd' hinv2 hcarved2 ham2 hstep2 _hgrps2 hring2 hring_lt2 htbl2 hmono2
      hplo2 hphi2 hslo2 hshi2 hcap2 hrcnt hcnt2 hcnt31 hfit2048
      gx0 gx19 gx20 gx21 gx22 gx23 gx24 _gx25 gx26 _gx27 gx28 =>
      allocSlot_new_nested_664 deps hpl hctx hrec hsp0 hsp_bound hsimd' hsc
        hreq_lt hreq_sc hinv0 hrel1 hinv2 hcarved2 ham2 hstep2 hring2 hring_lt2 htbl2 hmono2
        hmode_pre_base hmguard0 hplo2 hphi2 hslo2 hshi2 hcap2 hrcnt hcnt2 hcnt31 hfit2048
        gx0 gx19 gx20 gx21 gx22 gx23 gx24 gx26 gx28)
    (fun rb' st2 m cnt pb2 sb2 hsimd' hinv2 hcarved2 ham2 hstep2 _hgrps2 hring2 hring_lt2 htbl2 hmono2
      hplo2 hphi2 hslo2 hshi2 hcap2 hrcnt hgt2048 hsc7 hcnt1 hcnt32 hprod hc1_27
      gx0 gx2 gx4 gx6 gx19 gx20 gx21 gx22 gx23 gx24 gx25 _gx26 gx27 _gx28 =>
      allocSlot_new_root_35c deps hpl hctx hsp0 hsp_bound hsimd' hsc7 hsc
        hreq_lt hreq_sc hinv0 hrel1.1 hrel1.2.1 hrel1.2.2 hinv2 hcarved2 ham2 hstep2
        hring2 hring_lt2 htbl2 hmono2 hmode_pre_base hplo2 hphi2 hslo2 hshi2 hcap2
        hrcnt hgt2048 hcnt1 hcnt32 hprod hc1_27
        gx0 gx2 gx4 gx6 gx19 gx20 gx21 gx22 gx23 gx24 gx25 gx27)

/-! ## 2. Single-Step `alloc_slot` Verification (`alloc_slot_step_atom_ok_at`, `alloc_slot_step_ok_at`) -/

/-- Granularity-parameterized persistent-context single-step `AbiCallOk` proof for
    `alloc_slotAtom` (`2260` B), parameterized over any `ctx ⊢ MallocngCoreCodeRodataCtx ...`. -/
private theorem alloc_slot_step_ctx_atom_ok_at {vg : VaGranularity} {fastSmall : Bool}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    {sc req : Nat} {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hrec : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      AbiCallOk onExit (pl.symAddr "alloc_slot") ctx
        (allocSlotSpecMonoAt vg pl psc preq pst ppb psb fastSmall)) :
    AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) := by
  let fullCtx := ctx
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  change Reaches onExit (pl.atomAddr alloc_slotAtom.id) _
    (allocSlotRetPostAt vg pl rb0 sc req st physBudget slotsBudget fastSmall)
  dsimp only [allocSlotSpecAt, allocSlotStateSepAt]
  apply Reaches.dupl_pers
  apply Reaches.assert_pure
    (φ := sc < 48 ∧ req < Pure.MMAP_THRESHOLD ∧ req + 4 ≤ Pure.sizeClassStride sc ∧
      rb0.x0.truncate 32 = BitVec.ofNat 32 sc ∧ rb0.x1 = BitVec.ofNat 64 req ∧
      Pure.MallocngStateInv st ∧
      (if fastSmall then AllocSlotFastSmallPre sc req st physBudget slotsBudget
       else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧
         Pure.allocSlotSlotsNeed sc ≤ slotsBudget ∧
         metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1)) ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget ≤ maxHeapPhysInit vg)
    (by sep_frame)
  rintro ⟨hsc, hreq_lt, hreq_sc, hx0_in, hx1_in, hinv, hmode_pre, hphys_cap⟩
  rw [stackBelow_split_bottom (Nat.le_refl (allocSlotStackNeed sc))]
  apply Reaches.assert_pure (φ := allocSlotStackNeed sc ≤ rb0.sp.toNat) (by sep_frame)
  intro hsp_bound
  rw [← stackBelow_split_bottom (Nat.le_refl (allocSlotStackNeed sc))]
  have h96_le : 96 ≤ allocSlotStackNeed sc := by unfold allocSlotStackNeed; omega
  have hcode : fullCtx ⊢ CodeAtomLoaded alloc_slotAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hdeb : fullCtx ⊢ RODataAtomLoaded debruijn32_4681Atom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hsc_ro : fullCtx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  let sp' := rb0.sp - 0x60#64
  have hsp_al : sp'.toNat % 16 = 0 := sp_sub96_aligned16 hsp0 (by omega)
  have hsp_lt : sp'.toNat + 96 ≤ 2 ^ 64 := by
    have hrb_lt := rb0.sp.isLt
    have hsp'_eq : sp'.toNat = rb0.sp.toNat - 96 := by
      dsimp only [sp']
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ rb0.sp.toNat; omega))]
      rfl
    omega
  have hsp0_bnd : sp'.toNat + 16 ≤ 2 ^ 64 := by omega
  obtain ⟨hsp10_al, hsp10_bnd⟩ := sp_off_align8_bound 0x10 hsp_al hsp_lt (by decide) (by decide)
  obtain ⟨hsp20_al, hsp20_bnd⟩ := sp_off_align8_bound 0x20 hsp_al hsp_lt (by decide) (by decide)
  obtain ⟨hsp30_al, hsp30_bnd⟩ := sp_off_align8_bound 0x30 hsp_al hsp_lt (by decide) (by decide)
  obtain ⟨hsp40_al, hsp40_bnd⟩ := sp_off_align8_bound 0x40 hsp_al hsp_lt (by decide) (by decide)
  obtain ⟨hsp50_al, hsp50_bnd⟩ := sp_off_align8_bound 0x50 hsp_al hsp_lt (by decide) (by decide)
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hact_al0 : (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)).toNat % 8 = 0 := by
    dsimp only [ctxAddr]; rw [← hmca]
    exact ctxAddr_off_align8 (0x50 + 8 * sc) hpl.ctx_align hpl.ctx_bound (by omega) (by omega)
  have hact_bnd0 : (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)).toNat + 8 ≤ 2 ^ 64 := by
    dsimp only [ctxAddr]; rw [← hmca]
    exact ctxAddr_off_bound (0x50 + 8 * sc) 8 hpl.ctx_bound (by omega)
  have hact_al : (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3).toNat % 8 = 0 := by
    rw [active_addr_lsl3 ctxAddr hsc]; exact hact_al0
  have hact_bnd : (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3).toNat + 8 ≤ 2 ^ 64 := by
    rw [active_addr_lsl3 ctxAddr hsc]; exact hact_bnd0
  have hpre :
      (fullCtx ∗ fullCtx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (allocSlotStackNeed sc) ∗
        ⌜sc < 48 ∧ req < Pure.MMAP_THRESHOLD ∧ req + 4 ≤ Pure.sizeClassStride sc ∧
          rb0.x0.truncate 32 = BitVec.ofNat 32 sc ∧ rb0.x1 = BitVec.ofNat 64 req ∧
          Pure.MallocngStateInv st ∧
          (if fastSmall then AllocSlotFastSmallPre sc req st physBudget slotsBudget
           else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧
             Pure.allocSlotSlotsNeed sc ≤ slotsBudget ∧
             metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1)) ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            physBudget ≤ maxHeapPhysInit vg⌝ ∗
        (allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)) ⊢
      (CodeAtomLoaded alloc_slotAtom pl ∗ fullCtx ∗ regsOwn rb0 ∗
        ptsToUninit sp' 96 ∗ StackBelow sp' (allocSlotStackNeed sc - 96) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) := by
    refine Entails.trans (sepConj_mono_left _ hcode) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ (stackBelow_alloc h96_le))))) ?_
    dsimp only [sp']
    sep_frame
  refine Reaches.mono_pre hpre ?_
  have hrb0 : rb0 = etaRegs rb0 := etaRegs_eq rb0
  rw [stack96_split sp', allocMetaStateSepAt_eq_active_split pl st hsc physBudget slotsBudget,
    ← active_addr_lsl3 (pl.atomAddr malloc_contextAtomId) hsc]
  dsimp only [sp']
  conv =>
    arg 3
    rw [hrb0]
    dsimp only [etaRegs]
    rw [hx1_in]
  sym_steps 8
  rw [add_pageOf_lo12Of, sxtw_x0_eq_ofNat hsc hx0_in]
  sym_steps 4
  rw [active_addr_lsl3 (pl.atomAddr malloc_contextAtomId) hsc]
  have hsc_len : sc < st.activeRings.length := by
    rw [(inv_activeRings_wf hinv).1]; exact hsc
  have hring_eq : st.activeRings[sc]? = some (st.activeRings[sc]'hsc_len) :=
    List.getElem?_eq_getElem hsc_len
  rcases hr0 : st.activeRings[sc]'hsc_len with _ | ⟨gid0, rest0⟩
  · -- Empty `active[sc]` (`x2 = 0#64`) -> `0x278 .. 0x280` -> `allocSlot_empty_280`:
    have hring0 : st.activeRings[sc]? = some [] := hr0 ▸ hring_eq
    rw [activeHeadMetaAddr_of_nil hring0]
    sym_branch hcbz
    sym_steps 2
    let rb_280 :=
      { etaRegs rb0 with
        sp := sp', x1 := BitVec.ofNat 64 sc + 10#64, x2 := 0#64,
        x3 := pl.atomAddr malloc_contextAtomId,
        x21 := BitVec.ofNat 64 sc, x22 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
        x23 := BitVec.ofNat 64 sc, x25 := BitVec.ofNat 64 req, x29 := sp' }
    have hsimd_280 : AllocSlotSimd rb0 rb_280 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine Reaches.mono_pre ?_
      (allocSlot_empty_280 (vg := vg) (ctx := fullCtx) (rb := rb_280) (st0 := st) (st1 := st)
        deps hpl hctx hrec hsp0 hsp_bound hsimd_280
        hsc hreq_lt hreq_sc rfl (by dsimp only [rb_280]; rw [hmca]) rfl rfl
        hinv (AllocSlotEmptyRingRel_refl st) hinv hring0 (fun _ _ => rfl) rfl
        (Pure.AllocSlotMetaMono.refl st) hmode_pre hphys_cap)
    rw [allocMetaStateSepAt_eq_active_split pl st hsc physBudget slotsBudget,
      activeHeadMetaAddr_of_nil hring0]
    unfold allocSlotFullStackSep
    dsimp only [rb_280, etaRegs, sp']
    sep_frame
  · -- Non-empty `active[sc] = gid0 :: rest0` (`x2 = g0.metaAddr ≠ 0`) -> `0x34`:
    have hring0 : st.activeRings[sc]? = some (gid0 :: rest0) := hr0 ▸ hring_eq
    obtain ⟨_, hmem_ring, _⟩ := (inv_activeRings_wf hinv).2 sc hsc_len
    obtain ⟨g0, hg0_mem, hg0_gid, hg0_sc⟩ :=
      hmem_ring gid0 (by rw [hr0]; exact List.Mem.head _)
    obtain ⟨g0Pos, hg0Pos, hg0_eq⟩ := List.getElem_of_mem hg0_mem
    obtain ⟨hm0_nz, hm0_al, hm0_lim⟩ := metaAddr_props_of_inv hinv hg0_mem
    obtain ⟨hm24_al, hm24_bnd⟩ := metaAddr24_align_bound hm0_al hm0_lim
    rw [activeHeadMetaAddr_of_head hinv hring0 hg0_mem hg0_gid]
    sym_branch hcbz
    · exact absurd (beq_iff_eq.mp hcbz) hm0_nz
    · -- At `0x34`: `ldr w0, [x2, #0x18]`:
      rw [sepList_extract (groupSepAt vg) st.groups g0Pos hg0Pos, hg0_eq, groupSepAt_eq_avail g0]
      sym_step
      sym_branch hcbnz
      · -- `g0.availMask ≠ 0` -> `0x208` (`allocSlot_fast_pop_208`):
        have hav_ne : g0.availMask ≠ 0#32 := by
          intro hz; rw [hz] at hcbnz; simp at hcbnz
        have hstr_ge : Pure.sizeClassStride sc ≤ g0.stride :=
          group_stride_ge_of_avail hinv hg0_mem hsc hg0_sc hav_ne
        have hok0 : Pure.AllocSlotPostOk sc req st g0Pos :=
          Pure.AllocSlotPostOk.of_inv hinv hg0Pos
            (by rw [hg0_eq]; exact hg0_sc)
            (by rw [hg0_eq]; exact hav_ne)
            (by rw [hg0_eq]; exact Nat.le_trans hreq_sc hstr_ge)
        have hring0_pos : st.activeRings[sc]? = some ((st.groups[g0Pos]'hg0Pos).groupId :: rest0) := by
          rw [hg0_eq, hg0_gid]; exact hring0
        let rb_208 :=
          { etaRegs rb0 with
            sp := sp', x0 := g0.availMask.zeroExtend 64,
            x1 := BitVec.ofNat 64 sc + 10#64, x2 := g0.metaAddr,
            x3 := pl.atomAddr malloc_contextAtomId,
            x21 := BitVec.ofNat 64 sc, x22 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
            x23 := BitVec.ofNat 64 sc, x25 := BitVec.ofNat 64 req, x29 := sp' }
        have hf_208 : AllocSlotFrameFast rb0 rb_208 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine Reaches.mono_pre ?_
          (allocSlot_fast_pop_208 (vg := vg) (ctx := fullCtx) (rb := rb_208) (st := st) (st' := st)
            (gPos := g0Pos) (rest := rest0)
            (physBudget' := physBudget) (slotsBudget' := slotsBudget)
            hcode hdeb hsp0 hsp_bound hf_208 hg0Pos hinv hok0 (Pure.AllocSlotMetaMono.refl st) hring0_pos
            (fun _ _ => rfl) rfl (by rw [hg0_eq]; exact hav_ne)
            (by dsimp only [rb_208]; rw [hg0_eq])
            (by dsimp only [rb_208]; rw [hg0_eq])
            (AllocSlotExtraPost_refl fastSmall sc req st g0Pos physBudget slotsBudget)
            (Nat.le_refl _) (Nat.le_refl _) hphys_cap)
        rw [allocMetaStateSepAt_eq_active_split pl st hsc physBudget slotsBudget,
          activeHeadMetaAddr_of_head hinv hring0 hg0_mem hg0_gid,
          sepList_extract (groupSepAt vg) st.groups g0Pos hg0Pos, hg0_eq, groupSepAt_eq_avail g0]
        unfold allocSlotFastStackSep
        dsimp only [rb_208, etaRegs, sp']
        sep_frame
      · -- `g0.availMask = 0` -> `0x3c .. 0x44` (`allocSlot_dequeue_44`):
        have hav_eq : g0.availMask = 0#32 := by simpa [bne_iff_ne] using hcbnz
        sym_steps 2
        have hx1_add : BitVec.ofNat 64 sc + 10#64 = BitVec.ofNat 64 (sc + 10) := by bv_omega
        have hring0_pos : st.activeRings[sc]? = some ((st.groups[g0Pos]'hg0Pos).groupId :: rest0) := by
          rw [hg0_eq, hg0_gid]; exact hring0
        let rb_44 :=
          { etaRegs rb0 with
            sp := sp', x0 := g0.availMask.zeroExtend 64,
            x1 := BitVec.ofNat 64 sc + 10#64, x2 := g0.metaAddr,
            x3 := pl.atomAddr malloc_contextAtomId,
            x21 := BitVec.ofNat 64 sc, x22 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
            x23 := BitVec.ofNat 64 sc, x25 := BitVec.ofNat 64 req, x29 := sp' }
        have hsimd_44 : AllocSlotSimd rb0 rb_44 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine Reaches.mono_pre ?_
          (allocSlot_dequeue_44 (ctx := fullCtx) (rb := rb_44) (req := req) (st := st) (st0 := st)
            (g0Pos := g0Pos) (rest0 := rest0)
            (physBudget' := physBudget) (slotsBudget' := slotsBudget)
            hpl hcode hsp0 hsp_bound hsimd_44 hsc rfl
            (by dsimp only [rb_44]; rw [hmca]) rfl rfl
            (by dsimp only [rb_44]; rw [hmca])
            (by dsimp only [rb_44]; exact hx1_add)
            hg0Pos hinv hring0_pos (fun _ _ => rfl) rfl (Pure.AllocSlotMetaMono.refl st)
            (by rw [hg0_eq]; exact hav_eq)
            (by dsimp only [rb_44]; rw [hg0_eq])
            hphys_cap
            (fun rb' st1 g1Pos hg1Pos rest1 hsimd1 _gx21 gx22 gx23 _gx25 gx2
              hinv1 hring1 hring_lt1 htbl1 hmono1 hav1 hfm1 hcap1 hst1 =>
              have hrel1 : AllocSlotPreActRel st st1 :=
                hst1.elim
                  (fun hrot => hrot ▸
                    AllocSlotPreActRel_rotate (AllocSlotPreActRel_refl st) hsc_len hring0_pos)
                  (fun ⟨hfm0, hdeq⟩ => hdeq ▸
                    (AllocSlotEmptyRingRel_dequeueEmptyHead hinv hsc hg0Pos hring0_pos
                      (hg0_eq ▸ hav_eq) hfm0).1)
              allocSlot_activate_a8 hpl hcode hdeb hsc_ro
                hsp0 hsp_bound hsimd1 hsc hreq_sc gx22 gx23 hg1Pos hinv1 hring1 hring_lt1 htbl1 hmono1
                hrel1 hav1 hfm1 gx2 hcap1)
            (fun rb' st1 hsimd1 gx21 gx22 gx23 gx25 hinv1 hring1 hring_lt1 htbl1 hmono1 hcap1 hst1 =>
              have hrel1 : AllocSlotEmptyRingRel st st1 := by
                rcases hst1 with ⟨hfm0, rfl, rfl⟩
                exact AllocSlotEmptyRingRel_dequeueEmptyHead hinv hsc hg0Pos hring0_pos
                  (hg0_eq ▸ hav_eq) hfm0
              allocSlot_empty_280 (vg := vg) deps hpl hctx hrec hsp0 hsp_bound hsimd1
                hsc hreq_lt hreq_sc gx21 gx22 gx23 gx25 hinv hrel1 hinv1 hring1 hring_lt1 htbl1 hmono1
                hmode_pre hcap1))
        rw [allocMetaStateSepAt_eq_active_split pl st hsc physBudget slotsBudget,
          activeHeadMetaAddr_of_head hinv hring0 hg0_mem hg0_gid,
          sepList_extract (groupSepAt vg) st.groups g0Pos hg0Pos, hg0_eq, groupSepAt_eq_avail g0]
        unfold allocSlotFullStackSep
        dsimp only [rb_44, etaRegs, sp']
        sep_frame

/-- Granularity-parameterized core single-step `AbiCallOk` proof for `alloc_slotAtom`. -/
theorem alloc_slot_step_core_atom_ok_at {vg : VaGranularity} {fastSmall : Bool}
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    {sc req : Nat} {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hrec : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      AbiCallOk onExit (pl.symAddr "alloc_slot")
        (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
        (allocSlotSpecMonoAt vg pl psc preq pst ppb psb fastSmall)) :
    AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) :=
  alloc_slot_step_ctx_atom_ok_at hpl deps Entails.rfl hrec

/-- Granularity-parameterized single-step `AbiCallOk` proof for `alloc_slotAtom` (`2260` B),
    assuming `allocSlotSpecMonoAt vg` holds for recursive parent calls at `sc < psc < 48`. -/
theorem alloc_slot_step_atom_ok_at {vg : VaGranularity} {fastSmall : Bool}
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    {sc req : Nat} {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hrec : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      AbiCallOk onExit (pl.symAddr "alloc_slot")
        (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
        (allocSlotSpecMonoAt vg pl psc preq pst ppb psb fastSmall)) :
    AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) :=
  alloc_slot_step_ctx_atom_ok_at hpl deps.toCore
    (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte) hrec

/-- Single-step `AbiCallOk` proof for `alloc_slotAtom` (`2260` B) at `.gib64`. -/
theorem alloc_slot_step_atom_ok {fastSmall : Bool} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    {sc req : Nat} {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hrec : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      AbiCallOk onExit (pl.symAddr "alloc_slot")
        (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
        (allocSlotSpecMono pl psc preq pst ppb psb fastSmall)) :
    AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpec pl sc req st physBudget slotsBudget fastSmall) :=
  alloc_slot_step_atom_ok_at (vg := .gib64) hpl deps.toAtGib64
    auxvPtr pairs randPtr rand16 secureByte hrec

/-- Granularity-parameterized core symbol-level single-step `AbiCallOk` for `alloc_slot(sc, req)`. -/
theorem alloc_slot_step_core_ok_at {vg : VaGranularity} {fastSmall : Bool}
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    {sc req : Nat} {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hrec : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      AbiCallOk onExit (pl.symAddr "alloc_slot")
        (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
        (allocSlotSpecMonoAt vg pl psc preq pst ppb psb fastSmall)) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) := by
  rw [hpl.sym_alloc_slot]
  exact alloc_slot_step_core_atom_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte hrec

/-- Granularity-parameterized symbol-level single-step `AbiCallOk` for `alloc_slot(sc, req)`. -/
theorem alloc_slot_step_ok_at {vg : VaGranularity} {fastSmall : Bool}
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    {sc req : Nat} {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hrec : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      AbiCallOk onExit (pl.symAddr "alloc_slot")
        (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
        (allocSlotSpecMonoAt vg pl psc preq pst ppb psb fastSmall)) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) := by
  rw [hpl.sym_alloc_slot]
  exact alloc_slot_step_atom_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte hrec

/-- Symbol-level single-step `AbiCallOk` for `alloc_slot(sc, req)` (`allocSlotSpec`). -/
theorem alloc_slot_step_ok {fastSmall : Bool} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    {sc req : Nat} {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hrec : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      AbiCallOk onExit (pl.symAddr "alloc_slot")
        (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
        (allocSlotSpecMono pl psc preq pst ppb psb fastSmall)) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpec pl sc req st physBudget slotsBudget fastSmall) :=
  alloc_slot_step_ok_at (vg := .gib64) hpl deps.toAtGib64
    auxvPtr pairs randPtr rand16 secureByte hrec

/-! ## 3. Full `48 - sc` Fuel Induction (`alloc_slot_sym_ok_at`, `alloc_slot_ctx_ok_at`) -/

private theorem allocSlotSpecMono_vacuous_ge48 {vg : VaGranularity} {fastSmall : Bool}
    {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {sc req : Nat} {st : Pure.MallocngState}
    {physBudget slotsBudget : Nat} (hge : 48 ≤ sc) :
    AbiCallOk onExit entry ctx (allocSlotSpecMonoAt vg pl sc req st physBudget slotsBudget fastSmall) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _hsp0
  dsimp only [allocSlotSpecMonoAt, allocSlotSpecAt]
  apply Reaches.assert_pure
    (φ := sc < 48 ∧ req < Pure.MMAP_THRESHOLD ∧ req + 4 ≤ Pure.sizeClassStride sc ∧
      rb0.x0.truncate 32 = BitVec.ofNat 32 sc ∧ rb0.x1 = BitVec.ofNat 64 req ∧
      Pure.MallocngStateInv st ∧
      (if fastSmall then AllocSlotFastSmallPre sc req st physBudget slotsBudget
       else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧
         Pure.allocSlotSlotsNeed sc ≤ slotsBudget ∧
         metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1)) ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget ≤ maxHeapPhysInit vg)
    (by sep_frame)
  rintro ⟨hlt, _⟩
  omega

private theorem alloc_slot_mono_core_fuel_at {vg : VaGranularity} {fastSmall : Bool}
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) :
    ∀ (fuel sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat),
      sc < 48 → 48 - sc ≤ fuel →
      AbiCallOk onExit (pl.symAddr "alloc_slot")
        (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
        (allocSlotSpecMonoAt vg pl sc req st physBudget slotsBudget fastSmall)
  | 0, sc, _req, _st, _pb, _sb, hsc, hfuel => by omega
  | fuel + 1, sc, req, st, pb, sb, _hsc, hfuel =>
      alloc_slot_step_core_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte
        fun psc preq pst ppb psb hlt hp48 =>
          alloc_slot_mono_core_fuel_at hpl deps auxvPtr pairs randPtr rand16 secureByte
            fuel psc preq pst ppb psb hp48 (by omega)

/-- Granularity-parameterized core `48 - sc` induction proving `allocSlotSpecMonoAt vg` across all `sc`. -/
theorem alloc_slot_mono_core_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecMonoAt vg pl sc req st physBudget slotsBudget fastSmall) := by
  rcases Nat.lt_or_ge sc 48 with hsc | hge
  · exact alloc_slot_mono_core_fuel_at hpl deps auxvPtr pairs randPtr rand16 secureByte
      (48 - sc) sc req st physBudget slotsBudget hsc (Nat.le_refl _)
  · exact allocSlotSpecMono_vacuous_ge48 hge

/-- Granularity-parameterized `48 - sc` induction proving `allocSlotSpecMonoAt vg` across all `sc`. -/
theorem alloc_slot_mono_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecMonoAt vg pl sc req st physBudget slotsBudget fastSmall) :=
  AbiCallOk.mono_ctx
    (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (alloc_slot_mono_core_sym_ok_at hpl deps.toCore auxvPtr pairs randPtr rand16 secureByte
      sc req st physBudget slotsBudget fastSmall)

/-- Full `48 - sc` induction proving `allocSlotSpecMono` for `alloc_slot(sc, req)` across all `sc`. -/
theorem alloc_slot_mono_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecMono pl sc req st physBudget slotsBudget fastSmall) :=
  alloc_slot_mono_sym_ok_at (vg := .gib64) hpl deps.toAtGib64
    auxvPtr pairs randPtr rand16 secureByte sc req st physBudget slotsBudget fastSmall

/-- Granularity-parameterized core symbol-level `AbiCallOk` for `alloc_slot(sc, req)`. -/
theorem alloc_slot_core_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) :=
  abiCallOk_allocSlotSpec_of_mono
    (alloc_slot_mono_core_sym_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte
      sc req st physBudget slotsBudget fastSmall)

/-- Granularity-parameterized symbol-level `AbiCallOk` for `alloc_slot(sc, req)` (`allocSlotSpecAt vg`). -/
theorem alloc_slot_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) :=
  abiCallOk_allocSlotSpec_of_mono
    (alloc_slot_mono_sym_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte
      sc req st physBudget slotsBudget fastSmall)

/-- Full symbol-level `@[fn_spec "alloc_slot"]` theorem for `alloc_slot(sc, req)` (`allocSlotSpec`) across all `sc`. -/
@[fn_spec "alloc_slot"]
theorem alloc_slot_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpec pl sc req st physBudget slotsBudget fastSmall) :=
  alloc_slot_sym_ok_at (vg := .gib64) hpl deps.toAtGib64
    auxvPtr pairs randPtr rand16 secureByte sc req st physBudget slotsBudget fastSmall

/-- Granularity-parameterized core atom-level `AbiCallOk` for `alloc_slotAtom`. -/
theorem alloc_slot_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) := by
  rw [← hpl.sym_alloc_slot]
  exact alloc_slot_core_sym_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte
    sc req st physBudget slotsBudget fastSmall

/-- Granularity-parameterized atom-level `AbiCallOk` for `alloc_slotAtom` (`allocSlotSpecAt vg`). -/
theorem alloc_slot_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) := by
  rw [← hpl.sym_alloc_slot]
  exact alloc_slot_sym_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte
    sc req st physBudget slotsBudget fastSmall

/-- Atom-level `AbiCallOk` for `alloc_slotAtom` (`allocSlotSpec`) across all `sc`. -/
theorem alloc_slot_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpec pl sc req st physBudget slotsBudget fastSmall) := by
  rw [← hpl.sym_alloc_slot]
  exact alloc_slot_sym_ok hpl deps auxvPtr pairs randPtr rand16 secureByte
    sc req st physBudget slotsBudget fastSmall

/-- Granularity-parameterized core persistent-context monotonic wrapper around
    `alloc_slot_core_sym_ok_at`. -/
theorem alloc_slot_core_ctx_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot") ctx
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) :=
  AbiCallOk.mono_ctx hctx
    (alloc_slot_core_sym_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte
      sc req st physBudget slotsBudget fastSmall)

/-- Granularity-parameterized persistent-context monotonic wrapper around `alloc_slot_sym_ok_at`
    matching `Malloc.lean`'s `h_alloc_slot` callback signature directly. -/
theorem alloc_slot_ctx_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot") ctx
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) :=
  AbiCallOk.mono_ctx hctx
    (alloc_slot_sym_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte
      sc req st physBudget slotsBudget fastSmall)

/-- Persistent-context monotonic wrapper around `alloc_slot_sym_ok` matching `Malloc.lean`'s
    `h_alloc_slot` callback signature directly. -/
theorem alloc_slot_ctx_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot") ctx
      (allocSlotSpec pl sc req st physBudget slotsBudget fastSmall) :=
  alloc_slot_ctx_ok_at (vg := .gib64) hpl deps.toAtGib64 hctx
    sc req st physBudget slotsBudget fastSmall

end VerifiedLibraries.Mallocng

end
