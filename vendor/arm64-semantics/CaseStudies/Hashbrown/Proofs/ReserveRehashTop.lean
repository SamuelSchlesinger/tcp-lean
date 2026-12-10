/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.ReserveRehash
public import CaseStudies.Hashbrown.Proofs.MapSpecs

/-!
# Top-Level `RawTable::reserve_rehash` Entry & `@[fn_spec]` Contract (`CaseStudies.Hashbrown.Proofs.ReserveRehashTop`)

Completes the entry dispatcher (`+0x000..+0x074` and `+0x22c..+0x274`) of `reserveRehashAtom`
(`0x2256b0..0x225b1c`) and seals `reserve_rehash_one_atom_ok` and `reserve_rehash_one_sym_ok`:
- Saves callee-saved GPRs (`x19..x27`, `x29, x30`) onto the 96-byte stack frame (`rehashSavedStackOwn`)
  while preserving `x28` and `d8..d15` (`RehashUnsavedPreserved`),
- Dispatches unallocated empty tables (`entries = []`, `bucketMask = 0`) to `resize_entry_ok`
  (`+0x278`) with `newK = 2` (`4` buckets),
- Dispatches allocated tables (`entries.length = 2 ^ k0`, `2 ≤ k0 ≤ 30`) between
  `rehash_in_place_branch_ok` (`+0x078`, when `mapM.length + 1 ≤ fullCapacity (2 ^ k0) / 2`) and
  capacity doubling (`newK = k0 + 1`, `k0 ≤ 29` via `InsertBudgetOk`) through either the small-table
  path (`+0x060..+0x074`) or the `umulh + clz` path (`+0x22c..+0x274`) into `resize_entry_ok` (`+0x278`),
- Proves all three `Fallibility::capacity_overflow` branches (`+0x024`, `+0x230`, `+0x270`) unreachable.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.RustStd

/-! ## 1. Pure Hardware Arithmetic & `TableBackingOwn` Fact Helpers -/

private theorem ubfm_lsl_cond : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
private theorem ubfm_lsl_cond2 : (BitfieldOp.UBFM == BitfieldOp.UBFM && true) = true := rfl
private theorem ubfm_lsr_cond : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
private theorem ite_true_eq {α : Type _} (a b : α) : (if (true = true) then a else b) = a := rfl
private theorem ite_true_and_true {α : Type _} (a b : α) :
    (if (true = true ∧ True) then a else b) = a := rfl

private theorem ite_decide_eq_true {p : Prop} [Decidable p] {α : Type _} (a b : α) :
    (if (decide p = true) then a else b) = (if p then a else b) := by
  by_cases hp : p <;> simp [hp]

private theorem ite_cc_sub64 {α : Type _} (x y : BitVec 64) (a b : α) :
    (if ConditionHolds .CC (subPState x y) then a else b) = (if x < y then a else b) := by
  simp [conditionHolds_CC_subPState]

private theorem ite_ls_sub64 {α : Type _} (x y : BitVec 64) (a b : α) :
    (if ConditionHolds .LS (subPState x y) then a else b) = (if x ≤ y then a else b) := by
  simp [conditionHolds_LS_subPState]

private theorem fullCapacity_mask_hw_fin31 :
    ∀ k : Fin 31, 2 ≤ k.val →
      let mask := BitVec.ofNat 64 (2 ^ k.val - 1)
      let b := mask + 1#64
      b = BitVec.ofNat 64 (2 ^ k.val) ∧
      (if mask < 8#64 then mask
       else (((b >>> 3) <<< 3) - (b >>> 3))) =
        BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k.val)) := by
  decide

private theorem fullCapacity_mask_hw {k0 : Nat} (hk2 : 2 ≤ k0) (hk30 : k0 ≤ 30) :
    let mask := BitVec.ofNat 64 (2 ^ k0 - 1)
    let b := mask + 1#64
    b = BitVec.ofNat 64 (2 ^ k0) ∧
    (if mask < 8#64 then mask
     else (((b >>> 3) <<< 3) - (b >>> 3))) =
      BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) :=
  fullCapacity_mask_hw_fin31 ⟨k0, by omega⟩ hk2

private theorem csinc_max_fullCapacity {a fc : Nat} (hle : a ≤ fc) (hfc : fc + 1 < 2 ^ 64) :
    let x20 := BitVec.ofNat 64 fc
    let x8 := x20 + 1#64
    let x9 := BitVec.ofNat 64 a + 1#64
    (if x8 ≤ x9 then x9 else x20 + 1#64) =
      BitVec.ofNat 64 (fc + 1) := by
  intro x20 x8 x9
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have hx20_nat : x20.toNat = fc := by
    dsimp only [x20]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hx8_eq : x8 = BitVec.ofNat 64 (fc + 1) := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [x8]
    rw [BitVec.toNat_add, hx20_nat, h1, BitVec.toNat_ofNat]
  have ha_nat : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hx9_eq : x9 = BitVec.ofNat 64 (a + 1) := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [x9]
    rw [BitVec.toNat_add, ha_nat, h1, BitVec.toNat_ofNat]
  by_cases hcond : x8 ≤ x9
  · simp only [hcond, ↓reduceIte]
    rw [hx8_eq, hx9_eq, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hfc, Nat.mod_eq_of_lt (by omega)] at hcond
    have heq : a = fc := by omega
    rw [hx9_eq, heq]
  · simp only [hcond, ↓reduceIte]
    exact hx8_eq

private theorem hw_double_large_mask_fin30 :
    ∀ k : Fin 30, 4 ≤ k.val →
      let cap := BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k.val) + 1)
      0xffffffffffffffff#64 >>>
        ((BitVec.ofNat 64
          (countLeadingZeros
            (((((((cap <<< 3).setWidth 128 * 0x2492492492492493#128) >>> 64).setWidth 64) +
              (((cap <<< 3) -
                ((((cap <<< 3).setWidth 128 * 0x2492492492492493#128) >>> 64).setWidth 64)) >>> 1)) >>> 2) -
              1#64))).toNat % 64) =
        BitVec.ofNat 64 (2 ^ (k.val + 1) - 1) := by
  decide

private theorem hw_double_large_mask {k0 : Nat} (hk4 : 4 ≤ k0) (hk29 : k0 ≤ 29) :
    let cap := BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1)
    0xffffffffffffffff#64 >>>
      ((BitVec.ofNat 64
        (countLeadingZeros
          (((((((cap <<< 3).setWidth 128 * 0x2492492492492493#128) >>> 64).setWidth 64) +
            (((cap <<< 3) -
              ((((cap <<< 3).setWidth 128 * 0x2492492492492493#128) >>> 64).setWidth 64)) >>> 1)) >>> 2) -
            1#64))).toNat % 64) =
      BitVec.ofNat 64 (2 ^ (k0 + 1) - 1) :=
  hw_double_large_mask_fin30 ⟨k0, by omega⟩ hk4

private theorem tableBackingOwn_nil_facts (block : BitVec 64 → Nat → SepProp) (h : RawMapHdr) :
    TableBackingOwn block h [] ⊢
      ⌜h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧ h.items = 0#64⌝ ∗
      TableBackingOwn block h [] := by
  unfold TableBackingOwn
  simp only [List.isEmpty_nil, ↓reduceIte]
  apply pure_sepConj_elim_left
  intro ⟨_, hm, hg, hi, hc1, hc2, hc3⟩
  exact pure_sepConj_intro_left ⟨hm, hg, hi⟩
    (pure_sepConj_intro_left ⟨trivial, hm, hg, hi, hc1, hc2, hc3⟩ Entails.rfl)

private theorem tableBackingOwn_nonempty_facts (block : BitVec 64 → Nat → SepProp) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) {k0 : Nat}
    (hne : entries ≠ []) (hlen : entries.length = 2 ^ k0) :
    TableBackingOwn block h entries ⊢
      ⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
        h.items = BitVec.ofNat 64 (h.items.toNat)⌝ ∗
      TableBackingOwn block h entries := by
  have hempty_f : entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  unfold TableBackingOwn
  rw [hempty_f]
  simp only [↓reduceIte, Bool.false_eq_true, hlen]
  apply pure_sepConj_elim_left
  intro hp
  exact pure_sepConj_intro_left ⟨hp.1, hp.2.2.1⟩
    (pure_sepConj_intro_left hp Entails.rfl)

/-! ## 2. Entry Sub-Branches (`+0x22c..+0x278`, Empty Dispatch, & Allocated Dispatch) -/

/-- Large-capacity doubling branch (`+0x22c..+0x274` -> `+0x278` `resize_entry_ok`, `4 ≤ k0 ≤ 29`). -/
private theorem rehash_large_double_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rb0 rb : MachineRegs) (mapPtr k : BitVec 64) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) (mapM : CliMap)
    (k0 netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec)
    (hk0_4 : 4 ≤ k0) (hk0_29 : k0 ≤ 29) (hlen0 : entries.length = 2 ^ k0)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 96 + (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ≤ rb0.sp.toNat)
    (hmap_ne : mapPtr ≠ 0#64) (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hinv_old : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href_old : Pure.RefinesAssocMap entries mapM)
    (hbud_old : liveTableCost entries ≤ liveUsed)
    (hbud_new : liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ (k0 + 1))) ≤ netBudget)
    (hunsaved : RehashUnsavedPreserved rb0 rb)
    (hsp : rb.sp = rb0.sp - 96#64)
    (hx0 : rb.x0 = mapPtr)
    (hx8 : rb.x8 = BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1))
    (hx22 : rb.x22 = BitVec.ofNat 64 mapM.length)
    (hx23 : rb.x23 = h.bucketMask)
    (hx24 : rb.x24 = h.bucketMask + 1#64) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x22c)
      (ctx ∗ regsOwn rb ∗
        rehashSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        rawMapHdrOwn mapPtr .full h ∗
        TableBackingOwn m.Block h entries ∗
        ta.Pool netBudget liveUsed (liveTableCount entries) sc)
      (rehashExitPost rb0 (96 + Nat.max m.mallocStackNeed m.freeStackNeed)
        ((reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
            m.mallocStackNeed m.freeStackNeed).post rb0 rb0)) := by
  have hb_ub : 2 ^ k0 ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide : 0 < 2) hk0_29
  have hfc_ub : Pure.fullCapacity (2 ^ k0) < 2 ^ k0 := Pure.fullCapacity_lt_pow2 (by omega)
  sym_steps 1
  sym_branch hlsr61
  · exfalso
    have hz : (rb.x8 >>> 61) = 0#64 := by
      rw [hx8]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
      change (Pure.fullCapacity (2 ^ k0) + 1) / 2 ^ 61 = 0
      omega
    rw [hz] at hlsr61
    exact Bool.noConfusion hlsr61
  · sym_steps 15
    have hmask_eq := hw_double_large_mask hk0_4 hk0_29
    have hubfm_t : (BitfieldOp.UBFM == BitfieldOp.UBFM && true) = true := rfl
    have hubfm_eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
    sym_branch hhi_mask
    · exfalso
      try simp only [decide_true] at hhi_mask
      try rw [hubfm_t] at hhi_mask
      try rw [hubfm_eq] at hhi_mask
      simp only [↓reduceIte, BitVec.truncate, BitVec.zeroExtend, hx8] at hhi_mask
      rw [hmask_eq] at hhi_mask
      simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat] at hhi_mask
      have hk1_ub : 2 ^ (k0 + 1) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    · sym_steps 1
      refine resize_entry_ok m ta rb0 _ mapPtr k h entries mapM (k0 + 1) netBudget liveUsed sc
        hpl_rs hpl_app hcode hshim_noalloc hshim_alloc hrdl_alloc hshim_dealloc hrdl_dealloc
        hm_ctx hmemset hsp_al hsp_bnd hmap_ne hmap_al hmap_bnd hinv_old href_old hbud_old
        (by omega) (by omega) (Or.inr ⟨k0, by omega, hk0_29, rfl, hlen0⟩) hbud_new
        { x28_eq := hunsaved.x28_eq
          d8_eq := hunsaved.d8_eq, d9_eq := hunsaved.d9_eq
          d10_eq := hunsaved.d10_eq, d11_eq := hunsaved.d11_eq
          d12_eq := hunsaved.d12_eq, d13_eq := hunsaved.d13_eq
          d14_eq := hunsaved.d14_eq, d15_eq := hunsaved.d15_eq }
        hsp hx0 hx22 hx23 hx24 ?_
      try simp only [decide_true]
      try rw [hubfm_t]
      try rw [hubfm_eq]
      simp only [↓reduceIte, BitVec.truncate, BitVec.zeroExtend, hx8]
      rw [hmask_eq]
      apply BitVec.eq_of_toNat_eq
      have hk1_ub : 2 ^ (k0 + 1) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hk1_lb : 2 ^ 5 ≤ 2 ^ (k0 + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      change ((2 ^ (k0 + 1) - 1) % 2 ^ 64 + 1) % 2 ^ 64 = (2 ^ (k0 + 1)) % 2 ^ 64
      omega

/-- Empty-table dispatch (`+0x01c..+0x074` -> `+0x278` `resize_entry_ok` with `newK = 2`). -/
private theorem rehash_dispatch_empty_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rb0 rb : MachineRegs) (mapPtr k : BitVec 64) (h : RawMapHdr)
    (mapM : CliMap) (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 96 + (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ≤ rb0.sp.toNat)
    (hmap_ne : mapPtr ≠ 0#64) (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hinv_old : Pure.SwissTableInv [] h.growthLeft.toNat h.items.toNat)
    (href_old : Pure.RefinesAssocMap [] mapM)
    (hbud_old : liveTableCost [] ≤ liveUsed)
    (hbud_le : liveUsed ≤ netBudget)
    (hunsaved : RehashUnsavedPreserved rb0 rb)
    (hsp : rb.sp = rb0.sp - 96#64)
    (hx0 : rb.x0 = mapPtr)
    (hx1 : rb.x1 = 1#64) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x1c)
      (ctx ∗ regsOwn rb ∗
        rehashSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        rawMapHdrOwn mapPtr .full h ∗
        TableBackingOwn m.Block h [] ∗
        ta.Pool netBudget liveUsed (liveTableCount []) sc)
      (rehashExitPost rb0 (96 + Nat.max m.mallocStackNeed m.freeStackNeed)
        ((reserveRehashOneSpec ta.Pool m.Block mapPtr k [] mapM netBudget liveUsed sc
            m.mallocStackNeed m.freeStackNeed).post rb0 rb0)) := by
  have hdup_back :
      (ctx ∗ regsOwn rb ∗
        rehashSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        rawMapHdrOwn mapPtr .full h ∗
        TableBackingOwn m.Block h [] ∗
        ta.Pool netBudget liveUsed (liveTableCount []) sc) ⊢
      (⌜h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧ h.items = 0#64⌝ ∗
        (ctx ∗ regsOwn rb ∗
          rehashSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
          rawMapHdrOwn mapPtr .full h ∗
          TableBackingOwn m.Block h [] ∗
          ta.Pool netBudget liveUsed (liveTableCount []) sc)) := by
    have h1 := tableBackingOwn_nil_facts m.Block h
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_left _ h1)))))) ?_
    sep_frame
  refine Reaches.mono_pre hdup_back ?_
  apply Reaches.pure_left
  intro ⟨hmask0, _hgl0, hitems0⟩
  have hmapM_len : mapM.length = 0 := by
    have hfull := href_old.2.1
    simp only [List.countP_nil] at hfull
    omega
  have h8_lt : mapPtr.toNat + 8 < 2 ^ 64 := by omega
  have h8_al : (mapPtr + 8#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]; have c : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [c, Nat.mod_eq_of_lt h8_lt]; omega
  have h8_bnd : (mapPtr + 8#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; have c : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [c, Nat.mod_eq_of_lt h8_lt]; omega
  have h24_lt : mapPtr.toNat + 24 < 2 ^ 64 := by omega
  have h24_al : (mapPtr + 24#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]; have c : (24#64 : BitVec 64).toNat = 24 := rfl
    rw [c, Nat.mod_eq_of_lt h24_lt]; omega
  have h24_bnd : (mapPtr + 24#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; have c : (24#64 : BitVec 64).toNat = 24 := rfl
    rw [c, Nat.mod_eq_of_lt h24_lt]; omega
  have hrb_norm : regsOwn rb = regsOwn { rb with x0 := mapPtr, x1 := 1#64 } := by
    refine congrArg regsOwn ?_
    cases rb; simp only at hx0 hx1; subst hx0 hx1; rfl
  rw [hrb_norm]
  conv => arg 3; unfold rawMapHdrOwn
  -- `+0x01c: ldr x22, [x0, #0x18]; +0x020: adds x9, x22, x1; +0x024: b.hs +0x3f0`
  sym_steps 2
  sym_branch hhs_ovf
  · exfalso
    rw [hitems0] at hhs_ovf
    exact absurd hhs_ovf (by decide)
  · -- `+0x028..+0x048: ldr x23, [x0, #0x8] .. cmp x9, x20, lsr #1; b.ls +0x78`
    sym_steps 8
    sym_branch hls_in_place
    · exfalso
      rw [hitems0, hmask0] at hls_in_place
      exact absurd hls_in_place (by decide)
    · -- `+0x04c..+0x05c: add x8, x20, #1; cmp x8, x9; csinc; cmp x8, #15; b.hs +0x22c`
      sym_steps 4
      sym_branch hhs_ge15
      · exfalso
        rw [hitems0, hmask0] at hhs_ge15
        exact absurd hhs_ge15 (by decide)
      · -- `+0x060..+0x074: small capacity -> x25 = 4, b +0x278`
        sym_steps 6
        have hcost4 : Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ 2)) = 0 := by decide
        have hbud_new : liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ 2)) ≤ netBudget := by
          rw [hcost4, Nat.add_zero]; exact hbud_le
        refine reaches_frame_regs
          (resize_entry_ok m ta rb0 _ mapPtr k h [] mapM 2 netBudget liveUsed sc
            hpl_rs hpl_app hcode hshim_noalloc hshim_alloc hrdl_alloc hshim_dealloc hrdl_dealloc
            hm_ctx hmemset hsp_al hsp_bnd hmap_ne hmap_al hmap_bnd hinv_old href_old hbud_old
            (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) hbud_new
            (rehashUnsaved_trans hunsaved {})
            hsp rfl
            (by rw [hitems0, hmapM_len])
            rfl rfl
            (by dsimp only; rw [hitems0, hmask0]; decide))
          (by unfold rawMapHdrOwn; sep_cancel)

/-- Allocated-table dispatch (`+0x01c..+0x074` -> `rehash_in_place_branch_ok`, `rehash_large_double_ok`,
    or `resize_entry_ok`). -/
private theorem rehash_dispatch_nonempty_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rb0 rb : MachineRegs) (mapPtr k : BitVec 64) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (MuslRust.memmoveSpec .full dstBs srcBs))
    (hent_ne : entries ≠ [])
    (hfull_del :
      entries.countP Pure.BucketEntry.isFull + entries.countP Pure.BucketEntry.isDeleted =
        Pure.fullCapacity entries.length)
    (hbud : InsertBudgetOk entries k mapM netBudget liveUsed)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 96 + (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ≤ rb0.sp.toNat)
    (hmap_ne : mapPtr ≠ 0#64) (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hinv_old : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href_old : Pure.RefinesAssocMap entries mapM)
    (hunsaved : RehashUnsavedPreserved rb0 rb)
    (hsp : rb.sp = rb0.sp - 96#64)
    (hx0 : rb.x0 = mapPtr)
    (hx1 : rb.x1 = 1#64) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x1c)
      (ctx ∗ regsOwn rb ∗
        rehashSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        rawMapHdrOwn mapPtr .full h ∗
        TableBackingOwn m.Block h entries ∗
        ta.Pool netBudget liveUsed (liveTableCount entries) sc)
      (rehashExitPost rb0 (96 + Nat.max m.mallocStackNeed m.freeStackNeed)
        ((reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
            m.mallocStackNeed m.freeStackNeed).post rb0 rb0)) := by
  rcases hinv_old with ⟨rfl, _⟩ | ⟨k0, hk0_2, hk0_30, hlen0, hitems_full, hcap_sum, hnodup, hprobe⟩
  · exact False.elim (hent_ne rfl)
  have hinv_saved : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat :=
    Or.inr ⟨k0, hk0_2, hk0_30, hlen0, hitems_full, hcap_sum, hnodup, hprobe⟩
  obtain ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk0_2 hk0_30
  have hfc_ub : Pure.fullCapacity (2 ^ k0) < 2 ^ k0 := Pure.fullCapacity_lt_pow2 hk0_2
  have hitems_len : h.items.toNat = mapM.length :=
    Pure.SwissTableInv_items_eq_length hinv_saved href_old
  have hlen_le_fc : mapM.length ≤ Pure.fullCapacity (2 ^ k0) := by omega
  obtain ⟨hbud_old, hbud_le, hbud_resize⟩ := hbud
  have hdup_back :
      (ctx ∗ regsOwn rb ∗
        rehashSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        rawMapHdrOwn mapPtr .full h ∗
        TableBackingOwn m.Block h entries ∗
        ta.Pool netBudget liveUsed (liveTableCount entries) sc) ⊢
      (⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
        h.items = BitVec.ofNat 64 (h.items.toNat)⌝ ∗
        (ctx ∗ regsOwn rb ∗
          rehashSavedStackOwn rb0 ∗
          StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
          rawMapHdrOwn mapPtr .full h ∗
          TableBackingOwn m.Block h entries ∗
          ta.Pool netBudget liveUsed (liveTableCount entries) sc)) := by
    have h1 := tableBackingOwn_nonempty_facts m.Block h entries hent_ne hlen0
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_left _ h1)))))) ?_
    sep_frame
  refine Reaches.mono_pre hdup_back ?_
  apply Reaches.pure_left
  intro ⟨hmask_eq, hitems_bv⟩
  have hitems_mapM : h.items = BitVec.ofNat 64 mapM.length := by
    rw [hitems_bv, hitems_len]
  have h8_lt : mapPtr.toNat + 8 < 2 ^ 64 := by omega
  have h8_al : (mapPtr + 8#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]; have c : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [c, Nat.mod_eq_of_lt h8_lt]; omega
  have h8_bnd : (mapPtr + 8#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; have c : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [c, Nat.mod_eq_of_lt h8_lt]; omega
  have h24_lt : mapPtr.toNat + 24 < 2 ^ 64 := by omega
  have h24_al : (mapPtr + 24#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]; have c : (24#64 : BitVec 64).toNat = 24 := rfl
    rw [c, Nat.mod_eq_of_lt h24_lt]; omega
  have h24_bnd : (mapPtr + 24#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; have c : (24#64 : BitVec 64).toNat = 24 := rfl
    rw [c, Nat.mod_eq_of_lt h24_lt]; omega
  have hrb_norm : regsOwn rb = regsOwn { rb with x0 := mapPtr, x1 := 1#64 } := by
    refine congrArg regsOwn ?_
    cases rb; simp only at hx0 hx1; subst hx0 hx1; rfl
  rw [hrb_norm]
  conv => arg 3; unfold rawMapHdrOwn
  -- `+0x01c: ldr x22, [x0, #0x18]; +0x020: adds x9, x22, x1; +0x024: b.hs +0x3f0`
  sym_steps 2
  sym_branch hhs_ovf
  · exfalso
    try rw [decide_eq_true_eq] at hhs_ovf
    have h1_nat : (1#64 : BitVec 64).toNat = 1 := rfl
    try rw [h1_nat] at hhs_ovf
    rw [hitems_len] at hhs_ovf
    omega
  · -- `+0x028..+0x048: ldr x23, [x0, #0x8] .. cmp x9, x20, lsr #1; b.ls +0x78`
    sym_steps 8
    obtain ⟨hx24_val, hx20_val⟩ := fullCapacity_mask_hw hk0_2 hk0_30
    have hx9_nat : (h.items + 1#64).toNat = mapM.length + 1 := by
      rw [BitVec.toNat_add, hitems_len]
      have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    have hx20_lsr_nat : ((BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0))) >>> 1).toNat =
        Pure.fullCapacity (2 ^ k0) / 2 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    sym_branch hls_in_place
    · -- Taken (`+0x078`: `rehash_in_place_branch_ok`)
      repeat rw [ubfm_lsl_cond] at hls_in_place
      repeat rw [ubfm_lsl_cond2] at hls_in_place
      repeat rw [ubfm_lsr_cond] at hls_in_place
      repeat rw [ite_true_and_true] at hls_in_place
      repeat rw [ite_true_eq] at hls_in_place
      repeat rw [ite_cc_sub64] at hls_in_place
      repeat rw [ite_decide_eq_true] at hls_in_place
      try rw [decide_eq_true_eq] at hls_in_place
      rw [hmask_eq, hx20_val, BitVec.le_def, hx9_nat, hx20_lsr_nat] at hls_in_place
      refine reaches_frame_regs
        (rehash_in_place_branch_ok m ta rb0 _ mapPtr k h entries mapM k0 netBudget liveUsed sc
          hpl_app hcode hmemmove hk0_2 hk0_30 hlen0 hsp_al hsp_bnd hmap_ne hmap_al hmap_bnd
          hinv_saved href_old hbud_old hbud_le hls_in_place
          (rehashUnsaved_trans hunsaved {})
          hsp rfl
          (by dsimp only; repeat rw [ubfm_lsr_cond]; repeat rw [ite_true_eq]; rw [hmask_eq, hx24_val])
          (by
            dsimp only
            simp only [ubfm_lsr_cond, Bool.true_and, decide_eq_true_eq, ↓reduceIte]
            rw [hmask_eq]; exact hx20_val)
          rfl hmask_eq
          (by rw [hmask_eq]; exact hx24_val))
        (by unfold rawMapHdrOwn; sep_cancel)
    · -- Not taken (`fullCapacity (2 ^ k0) / 2 < mapM.length + 1`): double capacity to `2 ^ (k0 + 1)`
      repeat rw [ubfm_lsl_cond] at hls_in_place
      repeat rw [ubfm_lsl_cond2] at hls_in_place
      repeat rw [ubfm_lsr_cond] at hls_in_place
      repeat rw [ite_true_and_true] at hls_in_place
      repeat rw [ite_true_eq] at hls_in_place
      repeat rw [ite_cc_sub64] at hls_in_place
      repeat rw [ite_decide_eq_true] at hls_in_place
      try rw [decide_eq_false_iff_not] at hls_in_place
      rw [hmask_eq, hx20_val] at hls_in_place
      try rw [BitVec.le_def] at hls_in_place
      try rw [BitVec.lt_def] at hls_in_place
      rw [hx9_nat, hx20_lsr_nat] at hls_in_place
      have hgt_half : Pure.fullCapacity entries.length / 2 <
          entries.countP Pure.BucketEntry.isFull + 1 := by
        rw [hlen0, href_old.2.1]; omega
      obtain ⟨hlen_le29, hbud_mul2⟩ := hbud_resize hgt_half hent_ne hfull_del
      have hk0_29 : k0 ≤ 29 := by
        apply Classical.byContradiction
        intro hgt29
        have hk30_eq : k0 = 30 := by omega
        subst hk30_eq
        rw [hlen0] at hlen_le29
        omega
      have hbud_new :
          liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ (k0 + 1))) ≤ netBudget := by
        have h2pow : 2 * entries.length = 2 ^ (k0 + 1) := by
          rw [hlen0, Nat.pow_succ, Nat.mul_comm]
        rwa [h2pow] at hbud_mul2
      -- `+0x04c..+0x05c: add x8, x20, #1; cmp x8, x9; csinc x8, x9, x20, ls; cmp x8, #15; b.hs +0x22c`
      sym_steps 4
      have hx8_csinc :
          (if BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) + 1#64 ≤ h.items + 1#64
           then h.items + 1#64
           else BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)) + 1#64) =
          BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1) := by
        rw [hitems_mapM]
        exact csinc_max_fullCapacity hlen_le_fc (by omega)
      sym_branch hhs_ge15
      · -- Taken (`+0x22c`: `15 ≤ fullCapacity (2 ^ k0) + 1`, so `4 ≤ k0 ≤ 29`)
        repeat rw [ubfm_lsl_cond] at hhs_ge15
        repeat rw [ubfm_lsl_cond2] at hhs_ge15
        repeat rw [ubfm_lsr_cond] at hhs_ge15
        repeat rw [ite_true_and_true] at hhs_ge15
        repeat rw [ite_true_eq] at hhs_ge15
        repeat rw [ite_cc_sub64] at hhs_ge15
        repeat rw [ite_ls_sub64] at hhs_ge15
        repeat rw [ite_decide_eq_true] at hhs_ge15
        try rw [decide_eq_true_eq] at hhs_ge15
        rw [hmask_eq, hx20_val, hx8_csinc, BitVec.le_def] at hhs_ge15
        have h15_nat : (15#64 : BitVec 64).toNat = 15 := rfl
        have hfc1_nat : (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1)).toNat =
            Pure.fullCapacity (2 ^ k0) + 1 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [h15_nat, hfc1_nat] at hhs_ge15
        have hk0_4 : 4 ≤ k0 := by
          apply Classical.byContradiction
          intro hlt4
          have hc : k0 = 2 ∨ k0 = 3 := by omega
          rcases hc with rfl | rfl <;> simp [Pure.fullCapacity] at hhs_ge15
        refine reaches_frame_regs
          (rehash_large_double_ok m ta rb0 _ mapPtr k h entries mapM k0 netBudget liveUsed sc
            hpl_rs hpl_app hcode hshim_noalloc hshim_alloc hrdl_alloc hshim_dealloc hrdl_dealloc
            hm_ctx hmemset hk0_4 hk0_29 hlen0 hsp_al hsp_bnd hmap_ne hmap_al hmap_bnd
            hinv_saved href_old hbud_old hbud_new
            (rehashUnsaved_trans hunsaved {})
            hsp rfl
            (by
              dsimp only
              simp only [ubfm_lsr_cond, Bool.true_and, decide_eq_true_eq, ↓reduceIte]
              rw [hmask_eq, hx20_val]; exact hx8_csinc)
            hitems_mapM rfl rfl)
          (by unfold rawMapHdrOwn; sep_cancel)
      · -- Not taken (`fullCapacity (2 ^ k0) + 1 < 15`, so `2 ≤ k0 ≤ 3`): `+0x060..+0x074 -> +0x278`
        repeat rw [ubfm_lsl_cond] at hhs_ge15
        repeat rw [ubfm_lsl_cond2] at hhs_ge15
        repeat rw [ubfm_lsr_cond] at hhs_ge15
        repeat rw [ite_true_and_true] at hhs_ge15
        repeat rw [ite_true_eq] at hhs_ge15
        repeat rw [ite_cc_sub64] at hhs_ge15
        repeat rw [ite_ls_sub64] at hhs_ge15
        repeat rw [ite_decide_eq_true] at hhs_ge15
        try rw [decide_eq_false_iff_not] at hhs_ge15
        rw [hmask_eq, hx20_val, hx8_csinc] at hhs_ge15
        try rw [BitVec.le_def] at hhs_ge15
        try rw [BitVec.lt_def] at hhs_ge15
        have h15_nat : (15#64 : BitVec 64).toNat = 15 := rfl
        have hfc1_nat : (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) + 1)).toNat =
            Pure.fullCapacity (2 ^ k0) + 1 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [h15_nat, hfc1_nat] at hhs_ge15
        have hk0_3 : k0 ≤ 3 := by
          apply Classical.byContradiction
          intro hgt3
          have hk0_4 : 4 ≤ k0 := by omega
          have hb_ge16 : 2 ^ 4 ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide : 0 < 2) hk0_4
          unfold Pure.fullCapacity at hhs_ge15
          have hne0 : 2 ^ k0 ≠ 0 := by omega
          have hnle8 : ¬ 2 ^ k0 ≤ 8 := by omega
          simp only [hne0, hnle8, ↓reduceIte] at hhs_ge15
          omega
        sym_steps 6
        refine reaches_frame_regs
          (resize_entry_ok m ta rb0 _ mapPtr k h entries mapM (k0 + 1) netBudget liveUsed sc
            hpl_rs hpl_app hcode hshim_noalloc hshim_alloc hrdl_alloc hshim_dealloc hrdl_dealloc
            hm_ctx hmemset hsp_al hsp_bnd hmap_ne hmap_al hmap_bnd hinv_saved href_old hbud_old
            (by omega) (by omega) (Or.inr ⟨k0, hk0_2, hk0_29, rfl, hlen0⟩) hbud_new
            (rehashUnsaved_trans hunsaved {})
            hsp rfl hitems_mapM rfl rfl ?_)
          (by unfold rawMapHdrOwn; sep_cancel)
        dsimp only
        simp only [ubfm_lsr_cond, Bool.true_and, decide_eq_true_eq, ↓reduceIte]
        rw [hmask_eq, hx20_val, hx8_csinc]
        have hc : k0 = 2 ∨ k0 = 3 := by omega
        rcases hc with rfl | rfl <;> decide

/-! ## 3. Public Atom & Symbol Contracts (`reserve_rehash_one_atom_ok`, `reserve_rehash_one_sym_ok`) -/

/-- Atom-level proof of `reserveRehashAtom` (`RawTable::reserve_rehash(mapPtr, 1, _, 1)`). -/
theorem reserve_rehash_one_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr k : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (MuslRust.memmoveSpec .full dstBs srcBs)) :
    AbiCallOk onExit (pl.atomAddr reserveRehashAtom.id) ctx
      (reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp_al
  -- Duplicate `192 + max ... ≤ rb0.sp.toNat` from `StackBelow` before allocating 96 bytes
  have hdup_sp :
      (ctx ∗ regsOwn rb0 ∗
        StackBelow rb0.sp (192 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        (reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
          m.mallocStackNeed m.freeStackNeed).pre rb0) ⊢
      (⌜192 + Nat.max m.mallocStackNeed m.freeStackNeed ≤ rb0.sp.toNat⌝ ∗
        (ctx ∗ regsOwn rb0 ∗
          StackBelow rb0.sp (192 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
          (reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
            m.mallocStackNeed m.freeStackNeed).pre rb0)) := by
    have h1 := stackBelow_dup_bound rb0.sp (192 + Nat.max m.mallocStackNeed m.freeStackNeed)
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ h1))) ?_
    sep_frame
  refine Reaches.mono_pre hdup_sp ?_
  apply Reaches.pure_left
  intro hsp_bnd_raw
  have hsp_bnd : 96 + (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ≤ rb0.sp.toNat := by omega
  dsimp only [reserveRehashOneSpec]
  apply Reaches.assert_pure
    (φ := rb0.x0 = mapPtr ∧
      rb0.x1 = 1#64 ∧
      rb0.x3 = 1#64 ∧
      (entries = [] ∨
        entries.countP Pure.BucketEntry.isFull + entries.countP Pure.BucketEntry.isDeleted =
          Pure.fullCapacity entries.length) ∧
      InsertBudgetOk entries k mapM netBudget liveUsed)
    (by sep_frame)
  intro ⟨hx0, hx1, _hx3, hfull_or_nil, hbud⟩
  -- Unpack `U64MapOwn`
  unfold U64MapOwn
  have hunpack_u64 :
      (ctx ∗ regsOwn rb0 ∗
        StackBelow rb0.sp (192 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        (⌜rb0.x0 = mapPtr ∧
          rb0.x1 = 1#64 ∧
          rb0.x3 = 1#64 ∧
          (entries = [] ∨
            entries.countP Pure.BucketEntry.isFull + entries.countP Pure.BucketEntry.isDeleted =
              Pure.fullCapacity entries.length) ∧
          InsertBudgetOk entries k mapM netBudget liveUsed⌝ ∗
          (∃ₛ h : RawMapHdr,
            ⌜mapPtr ≠ 0#64 ∧
              mapPtr.toNat % 8 = 0 ∧
              mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
              Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
              Pure.RefinesAssocMap entries mapM⌝ ∗
            rawMapHdrOwn mapPtr .full h ∗
            TableBackingOwn m.Block h entries) ∗
          ta.Pool netBudget liveUsed (liveTableCount entries) sc)) ⊢
      (∃ₛ h : RawMapHdr,
        ctx ∗ regsOwn rb0 ∗
          StackBelow rb0.sp (192 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
          ⌜mapPtr ≠ 0#64 ∧
            mapPtr.toNat % 8 = 0 ∧
            mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
            Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
            Pure.RefinesAssocMap entries mapM⌝ ∗
          rawMapHdrOwn mapPtr .full h ∗
          TableBackingOwn m.Block h entries ∗
          ta.Pool netBudget liveUsed (liveTableCount entries) sc) := by
    have h1 :
        (ctx ∗ regsOwn rb0 ∗
          StackBelow rb0.sp (192 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
          (⌜rb0.x0 = mapPtr ∧
            rb0.x1 = 1#64 ∧
            rb0.x3 = 1#64 ∧
            (entries = [] ∨
              entries.countP Pure.BucketEntry.isFull + entries.countP Pure.BucketEntry.isDeleted =
                Pure.fullCapacity entries.length) ∧
            InsertBudgetOk entries k mapM netBudget liveUsed⌝ ∗
            (∃ₛ h : RawMapHdr,
              ⌜mapPtr ≠ 0#64 ∧
                mapPtr.toNat % 8 = 0 ∧
                mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
                Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
                Pure.RefinesAssocMap entries mapM⌝ ∗
              rawMapHdrOwn mapPtr .full h ∗
              TableBackingOwn m.Block h entries) ∗
            ta.Pool netBudget liveUsed (liveTableCount entries) sc)) ⊢
        ((ctx ∗ regsOwn rb0 ∗
            StackBelow rb0.sp (192 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
            ta.Pool netBudget liveUsed (liveTableCount entries) sc) ∗
          ∃ₛ h : RawMapHdr,
            ⌜mapPtr ≠ 0#64 ∧
              mapPtr.toNat % 8 = 0 ∧
              mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
              Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
              Pure.RefinesAssocMap entries mapM⌝ ∗
            rawMapHdrOwn mapPtr .full h ∗
            TableBackingOwn m.Block h entries) := by sep_frame
    refine Entails.trans h1 ?_
    rw [sepExists_sepConj_right]
    refine sepExists_mono fun h => ?_
    sep_frame
  refine Reaches.mono_pre hunpack_u64 ?_
  refine Reaches.exists_left fun h => ?_
  apply Reaches.assert_pure
    (φ := mapPtr ≠ 0#64 ∧
      mapPtr.toNat % 8 = 0 ∧
      mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
      Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
      Pure.RefinesAssocMap entries mapM)
    (by sep_frame)
  intro ⟨hmap_ne, hmap_al, hmap_bnd, hinv_old, href_old⟩
  -- Normalize `rehashExitPost` stack size (`96 + (96 + max ...) = 192 + max ...`)
  refine Reaches.mono_post
    (post' := rehashExitPost rb0 (96 + Nat.max m.mallocStackNeed m.freeStackNeed)
      ((reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
          m.mallocStackNeed m.freeStackNeed).post rb0 rb0))
    ?_ ?_
  · intro pc'
    unfold rehashExitPost
    dsimp only [reserveRehashOneSpec]
    rw [show 96 + (96 + Nat.max m.mallocStackNeed m.freeStackNeed) =
        192 + Nat.max m.mallocStackNeed m.freeStackNeed by omega]
    exact Entails.rfl
  · -- Prologue (`+0x000..+0x018`, 7 instructions): allocate 96-byte frame and spill `x19..x27, x29, x30`
    sym_stack_alloc 96
    rw [show (192 + Nat.max m.mallocStackNeed m.freeStackNeed) - 96 =
        96 + Nat.max m.mallocStackNeed m.freeStackNeed by omega]
    sym_steps 7
    have hsp_off24 : (rb0.sp - 96#64) + 16#64 + 8#64 = (rb0.sp - 96#64) + 24#64 := by
      rw [BitVec.add_assoc]; rfl
    have hsp_off48 : ((rb0.sp - 96#64) + 24#64) + 24#64 = (rb0.sp - 96#64) + 48#64 := by
      rw [BitVec.add_assoc]; rfl
    have hsp_off64 : ((rb0.sp - 96#64) + 48#64) + 16#64 = (rb0.sp - 96#64) + 64#64 := by
      rw [BitVec.add_assoc]; rfl
    have hsp_off80 : ((rb0.sp - 96#64) + 64#64) + 16#64 = (rb0.sp - 96#64) + 80#64 := by
      rw [BitVec.add_assoc]; rfl
    refine reaches_frame_regs
      (R2 := rehashSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        rawMapHdrOwn mapPtr .full h ∗
        TableBackingOwn m.Block h entries ∗
        ta.Pool netBudget liveUsed (liveTableCount entries) sc)
      ?_
      (by
        repeat rw [hsp_off24]
        repeat rw [hsp_off48]
        repeat rw [hsp_off64]
        repeat rw [hsp_off80]
        unfold rehashSavedStackOwn
        dsimp only
        sep_frame)
    by_cases hent_nil : entries = []
    · subst hent_nil
      exact rehash_dispatch_empty_ok m ta rb0 _ mapPtr k h mapM netBudget liveUsed sc
        hpl_rs hpl_app hcode hshim_noalloc hshim_alloc hrdl_alloc hshim_dealloc hrdl_dealloc
        hm_ctx hmemset hsp_al hsp_bnd hmap_ne hmap_al hmap_bnd hinv_old href_old
        hbud.1 hbud.2.1 {} rfl hx0 hx1
    · rcases hfull_or_nil with rfl | hfull_del
      · exact False.elim (hent_nil rfl)
      · exact rehash_dispatch_nonempty_ok m ta rb0 _ mapPtr k h entries mapM netBudget liveUsed sc
          hpl_rs hpl_app hcode hshim_noalloc hshim_alloc hrdl_alloc hshim_dealloc hrdl_dealloc
          hm_ctx hmemset hmemmove hent_nil hfull_del hbud hsp_al hsp_bnd hmap_ne hmap_al hmap_bnd
          hinv_old href_old {} rfl hx0 hx1

/-- Public symbol-level `@[fn_spec]` contract for `RawTable::reserve_rehash(mapPtr, 1, _, 1)`,
    discharging `hreserve` in `hb_insert_with_reserve_ok`. -/
@[fn_spec "_RINvMs6_NtCs89ugn4b1LpI_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCshFcXHcRlu86_18hashbrown_verified13FxBuildHasherE0EB1F_"]
theorem reserve_rehash_one_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr k : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (MuslRust.memmoveSpec .full dstBs srcBs)) :
    AbiCallOk onExit (pl.symAddr reserveRehashSym) ctx
      (reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed) := by
  rw [hpl_app.sym_reserve_rehash]
  exact reserve_rehash_one_atom_ok m ta mapPtr k entries mapM netBudget liveUsed sc
    hpl_rs hpl_app hcode hshim_noalloc hshim_alloc hrdl_alloc hshim_dealloc hrdl_dealloc
    hm_ctx hmemset hmemmove

end CaseStudies.Hashbrown

end
