/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Malloc
public import VerifiedLibraries.Mallocng.Proofs.Realloc

/-!
# Base Contracts, Entry/Header Steppers, & `posix_memalign` Lifters (`AlignedAllocBase`)

Defines the non-OOM AAPCS64 contracts (`alignedAllocNonOomSpec`, `posixMemalignUninitNonOomSpec`,
`posixMemalignNonOomSpec`, plus heap-stepping and open-state variants), proves the entry and
in-band header steppers for `aligned_allocAtom` (`+0x00 .. +0x104`) when `align ∈ {1, 2, 4, 8, 16}`,
and proves generic `posix_memalignAtom` lifters from any `alignedAllocNonOomSpec` contract.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. AAPCS64 Contracts for `aligned_alloc` & `posix_memalign` -/

/-- Non-OOM AAPCS64 `aligned_alloc(align, req)` contract for `align ∈ {1, 2, 4, 8, 16}`. -/
def alignedAllocNonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (maxReq : Nat := Pure.MMAP_THRESHOLD - 1)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let align := rb.x0.toNat; let req := rb.x1.toNat
    ⌜(align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧ 1 ≤ req ∧ req ≤ maxReq ∧
      Pure.mallocPhysCost req ≤ physAvail ∧ Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let align := rb.x0.toNat; let req := rb.x1.toNat; let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗
    heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)

#derive_abi_frames alignedAllocNonOomSpec

/-- Heap-stepping `aligned_alloc(align, req)` contract (`heapIn → heapOut`). -/
def alignedAllocStepSpec (heapIn heapOut : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (maxReq : Nat := Pure.MMAP_THRESHOLD - 1) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (alignedAllocNonOomSpec heapIn block physAvail slotsAvail maxReq stackNeed).pre
  post := (alignedAllocNonOomSpec heapOut block physAvail slotsAvail maxReq stackNeed).post

@[simp] theorem alignedAllocStepSpec_self (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa maxReq sn : Nat) :
    alignedAllocStepSpec heap heap block pa sa maxReq sn = alignedAllocNonOomSpec heap block pa sa maxReq sn := rfl

#derive_abi_frames alignedAllocStepSpec

/-- ID-exposing open-state `aligned_alloc(align, req)` contract (`1 ≤ req < MMAP_THRESHOLD`) at `vg`. -/
def alignedAllocOpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb0 =>
    let align := rb0.x0.toNat; let req := rb0.x1.toNat
    (match fastSmall with
     | false =>
       ⌜(align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧
         1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
         Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg⌝
     | true =>
       ⌜(align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧
         1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
         (∀ sc, SlottedSizeClassChoice req sc → AllocSlotFastSmallPre sc req st physBudget slotsBudget) ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg⌝) ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  post := fun rb0 rb' =>
    let align := rb0.x0.toNat; let req := rb0.x1.toNat; let ptr := rb'.x0
    ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' allocId physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗ MallocngBlockWithId γ allocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

#derive_abi_frames alignedAllocOpenIdSpecAt

/-- Open-state `aligned_alloc(align, req)` contract (`1 ≤ req < MMAP_THRESHOLD`) at `vg`. -/
def alignedAllocOpenSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := (alignedAllocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).pre
  post := fun rb0 rb' =>
    let align := rb0.x0.toNat; let req := rb0.x1.toNat; let ptr := rb'.x0
    ∃ₛ (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        SlottedOpenStepAt vg fastSmall req physBudget slotsBudget st st'' physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

#derive_abi_frames alignedAllocOpenSpecAt

/-- Non-OOM AAPCS64 `posix_memalign(memptr, align, req)` contract over `ptsToUninit memptr 8`
    for `align ∈ {8, 16}`, storing `ptr` at `memptr` and returning `0`. -/
def posixMemalignUninitNonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (maxReq : Nat := Pure.MMAP_THRESHOLD - 1)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let memptr := rb.x0; let align := rb.x1.toNat; let req := rb.x2.toNat
    ⌜(align = 8 ∨ align = 16) ∧ memptr ≠ 0#64 ∧ memptr.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ req ∧ req ≤ maxReq ∧
      Pure.mallocPhysCost req ≤ physAvail ∧ Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    ptsToUninit memptr 8 ∗ heap physAvail slotsAvail
  post := fun rb rb' =>
    let memptr := rb.x0; let align := rb.x1.toNat; let req := rb.x2.toNat
    ⌜rb'.x0 = 0#64⌝ ∗
    ∃ₛ (ptr : BitVec 64),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToU64 memptr .full ptr ∗ ptsToUninit ptr req ∗ block ptr req ∗
      heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)

#derive_abi_frames posixMemalignUninitNonOomSpec

/-- Non-OOM AAPCS64 `posix_memalign(memptr, align, req)` contract over `ptsToU64 memptr .full oldVal`. -/
def posixMemalignNonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (oldVal : BitVec 64) (physAvail slotsAvail : Nat)
    (maxReq : Nat := Pure.MMAP_THRESHOLD - 1) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let memptr := rb.x0; let align := rb.x1.toNat; let req := rb.x2.toNat
    ⌜(align = 8 ∨ align = 16) ∧ memptr ≠ 0#64 ∧ memptr.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ req ∧ req ≤ maxReq ∧
      Pure.mallocPhysCost req ≤ physAvail ∧ Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    ptsToU64 memptr .full oldVal ∗ heap physAvail slotsAvail
  post := (posixMemalignUninitNonOomSpec heap block physAvail slotsAvail maxReq stackNeed).post

#derive_abi_frames posixMemalignNonOomSpec

/-! ## 2. 32-Byte Stack Frame & Pure Arithmetic Helpers for `aligned_allocAtom` -/

/-- Callee-saved register preservation inside `aligned_allocAtom`'s 32-byte (`0x20`) stack frame. -/
structure AlignedAllocFrame (rb0 rb : MachineRegs) : Prop where
  sp_eq : rb.sp = rb0.sp - 0x20#64
  x21_eq : rb.x21 = rb0.x21
  x22_eq : rb.x22 = rb0.x22
  x23_eq : rb.x23 = rb0.x23
  x24_eq : rb.x24 = rb0.x24
  x25_eq : rb.x25 = rb0.x25
  x26_eq : rb.x26 = rb0.x26
  x27_eq : rb.x27 = rb0.x27
  x28_eq : rb.x28 = rb0.x28
  d8_eq : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

theorem AlignedAllocFrame.of_call {rb0 rb rb' : MachineRegs}
    (hf : AlignedAllocFrame rb0 rb) (hcs : CalleeSavedPreserved rb rb') :
    AlignedAllocFrame rb0 rb' :=
  ⟨hcs.sp_eq.trans hf.sp_eq, hcs.x21_eq.trans hf.x21_eq, hcs.x22_eq.trans hf.x22_eq,
   hcs.x23_eq.trans hf.x23_eq, hcs.x24_eq.trans hf.x24_eq, hcs.x25_eq.trans hf.x25_eq,
   hcs.x26_eq.trans hf.x26_eq, hcs.x27_eq.trans hf.x27_eq, hcs.x28_eq.trans hf.x28_eq,
   hcs.d8_eq.trans hf.d8_eq, hcs.d9_eq.trans hf.d9_eq, hcs.d10_eq.trans hf.d10_eq,
   hcs.d11_eq.trans hf.d11_eq, hcs.d12_eq.trans hf.d12_eq, hcs.d13_eq.trans hf.d13_eq,
   hcs.d14_eq.trans hf.d14_eq, hcs.d15_eq.trans hf.d15_eq⟩

abbrev Gpr21To28 (rb : MachineRegs) :=
  (rb.x21, rb.x22, rb.x23, rb.x24, rb.x25, rb.x26, rb.x27, rb.x28)

theorem AlignedAllocFrame.step {rb0 rb rb' : MachineRegs} (hf : AlignedAllocFrame rb0 rb)
    (hsp : rb'.sp = rb0.sp - 0x20#64) (hgpr : Gpr21To28 rb' = Gpr21To28 rb)
    (hsimd : rb'.simd = rb.simd) : AlignedAllocFrame rb0 rb' :=
  ⟨hsp, (congrArg Prod.fst hgpr).trans hf.x21_eq, (congrArg (fun p => p.2.1) hgpr).trans hf.x22_eq,
   (congrArg (fun p => p.2.2.1) hgpr).trans hf.x23_eq, (congrArg (fun p => p.2.2.2.1) hgpr).trans hf.x24_eq,
   (congrArg (fun p => p.2.2.2.2.1) hgpr).trans hf.x25_eq, (congrArg (fun p => p.2.2.2.2.2.1) hgpr).trans hf.x26_eq,
   (congrArg (fun p => p.2.2.2.2.2.2.1) hgpr).trans hf.x27_eq, (congrArg (fun p => p.2.2.2.2.2.2.2) hgpr).trans hf.x28_eq,
   hsimd ▸ hf.d8_eq, hsimd ▸ hf.d9_eq, hsimd ▸ hf.d10_eq, hsimd ▸ hf.d11_eq,
   hsimd ▸ hf.d12_eq, hsimd ▸ hf.d13_eq, hsimd ▸ hf.d14_eq, hsimd ▸ hf.d15_eq⟩

/-- Spilled callee-saved registers in `aligned_allocAtom`'s `0x20`-byte frame at `sp'`. -/
def alignedAllocSavedSep (rb0 : MachineRegs) (sp' : BitVec 64) : SepProp :=
  ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20)

theorem mod_align_of_mod16 {n align : Nat} (h16 : n % 16 = 0)
    (ha : align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) : n % align = 0 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega

theorem sp_sub32_al16 {sp : BitVec 64} (hsp0 : sp.toNat % 16 = 0) (hle : 32 ≤ sp.toNat) :
    (sp - 32#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 32 ≤ sp.toNat; omega)), BitVec.toNat_ofNat]; omega

theorem stack32_split (sp' : BitVec 64) :
    ptsToUninit sp' 32 = (ptsToUninit sp' 16 ∗ ptsToUninit (sp' + 0x10#64) 16) :=
  ptsToUninit_add (by decide : 16 + 16 ≤ 2 ^ 64)

theorem and_0xf_zero_aa {v : BitVec 64} (h : v.toNat % 16 = 0) : v &&& 0xf#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq; change (v.toNat &&& (2 ^ 4 - 1)) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, h]

theorem neg_and_0xf_zero_aa {v : BitVec 64} (h : v.toNat % 16 = 0) : (0#64 - v) &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq; have hv_lt := v.isLt
  have hm : (0#64 - v).toNat % 16 = 0 := by
    by_cases hz : v.toNat = 0
    · have hv0 : v = 0#64 := BitVec.eq_of_toNat_eq hz; subst hv0; rfl
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - v.toNat < 2 ^ 64)]; omega
  change ((0#64 - v).toNat &&& (2 ^ 4 - 1)) = 0; rw [Nat.and_two_pow_sub_one_eq_mod, hm]

private theorem evalPureInstr?_ccmp_w64_reg (pc : BitVec 64) (rn rm : Reg)
    (nzcv : BitVec 4) (cond : CondCode) (rb : MachineRegs) :
    evalPureInstr? pc (.condCompareReg .W64 true rn rm nzcv cond) rb =
      some (pc + 4#64, rb.setPState
        (if ConditionHolds cond rb.pstate then subPState (rb.readReg .W64 rn) (rb.readReg .W64 rm)
         else PState.ofBits4 nzcv)) := by
  dsimp only [evalPureInstr?, evalCondComparePure]; cases ConditionHolds cond rb.pstate <;> rfl

private theorem align_pow2_prologue_facts {x0 : BitVec 64} {req : Nat}
    (ha : x0.toNat = 1 ∨ x0.toNat = 2 ∨ x0.toNat = 4 ∨ x0.toNat = 8 ∨ x0.toNat = 16)
    (hreq_hi : req ≤ Pure.MAX_MALLOC_REQ) :
    (x0 &&& ~~~(0#64 - x0)) = 0#64 ∧ ((0#64 - x0) &&& x0) = x0 ∧
    ConditionHolds .CS (subPState (~~~x0) (BitVec.ofNat 64 req)) = true ∧
    (if decide (16#64 ≤ x0) = true then x0 else 16#64) = 16#64 := by
  have hmax : Pure.MAX_MALLOC_REQ ≤ 0x7fffffffffffeffe := by decide
  have hx0_cases : x0 = 1#64 ∨ x0 = 2#64 ∨ x0 = 4#64 ∨ x0 = 8#64 ∨ x0 = 16#64 := by
    rcases ha with h | h | h | h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
    · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))))
  rcases hx0_cases with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, ?_, by decide⟩ <;>
    (rw [conditionHolds_CS_subPState, decide_eq_true_iff, BitVec.le_def];
     simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64)]; omega)

/-! ## 3. Modular Steppers for `aligned_allocAtom` (`+0x00 .. +0x104`) -/

/-- Steps `+0x00 .. +0x60`: allocates the 32-byte frame, validates `align` and `req`, checks
    `__malloc_replaced == 0` (skipping `+0x40 .. +0x48`), sets `x19 = 16#64, x0 = req`. -/
theorem step_aligned_alloc_prologue_00_to_60 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl) {rb0 : MachineRegs}
    {req stackNeed : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_need : 32 ≤ stackNeed) (hsp_bound : stackNeed ≤ rb0.sp.toNat)
    (ha : rb0.x0.toNat = 1 ∨ rb0.x0.toNat = 2 ∨ rb0.x0.toNat = 4 ∨
      rb0.x0.toNat = 8 ∨ rb0.x0.toNat = 16)
    (hx1 : rb0.x1.toNat = req) (_hreq_lo : 1 ≤ req) (hreq_hi : req ≤ Pure.MAX_MALLOC_REQ)
    (hcont : ∀ rb1 : MachineRegs,
      let sp' := rb0.sp - 0x20#64
      AlignedAllocFrame rb0 rb1 →
      rb1.x0 = BitVec.ofNat 64 req → rb1.x19 = 16#64 → rb1.x20 = BitVec.ofNat 64 req →
      Reaches onExit (pl.atomAddr aligned_allocAtom.id + 0x60#64)
        (ctx ∗ regsOwn rb1 ∗ alignedAllocSavedSep rb0 sp' ∗ StackBelow sp' (stackNeed - 32) ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ F) post) :
    Reaches onExit (pl.atomAddr aligned_allocAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ F) post := by
  have hx1_bv : rb0.x1 = BitVec.ofNat 64 req := by rw [← hx1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ⟨hbics, hand_x2, hcmp_hs, hcsel16⟩ := align_pow2_prologue_facts ha hreq_hi
  have hsp'_al : (rb0.sp - 32#64).toNat % 16 = 0 := sp_sub32_al16 hsp0 (by omega)
  have hsp_sub : (rb0.sp - 32#64).toNat = rb0.sp.toNat - 32 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 32 ≤ rb0.sp.toNat; omega))]; rfl
  have hsp_lt : (rb0.sp - 32#64).toNat + 32 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hrep_al : (pl.symAddr "__malloc_replaced").toNat % 4 = 0 := by
    rw [hpl.sym_malloc_replaced]; exact hpl.replaced_align
  have hrep_bnd : (pl.symAddr "__malloc_replaced").toNat + 4 ≤ 2 ^ 64 := by
    have := hpl.replaced_bound; have : USER_VA_LIMIT < 2 ^ 64 := by decide
    rw [hpl.sym_malloc_replaced]; omega
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb0 ∗ (⌜32 ≤ rb0.sp.toNat⌝ ∗ StackBelow (rb0.sp - 32#64) (stackNeed - 32) ∗
      ptsToUninit (rb0.sp - 32#64) 32) ∗ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ F)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (stackBelow_alloc hsp_need)))) ?_
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb0 ∗ ptsToUninit (rb0.sp - 32#64) 32 ∗
      StackBelow (rb0.sp - 32#64) (stackNeed - 32) ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ F) (by sep_frame) ?_
  rw [stack32_split (rb0.sp - 32#64), ← hpl.sym_malloc_replaced]
  have hregs0 : regsOwn rb0 = regsOwn { rb0 with x1 := BitVec.ofNat 64 req } := by
    apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb0, hx1_bv]
  rw [hregs0]
  sym_steps 6; rw [hbics, hand_x2]; sym_branch _hbne
  sym_steps 5
  refine step_atom_pure_noReloc (off := 0x2c)
    (inst := .condCompareReg .W64 true (.gpr 2#5) (.gpr 1#5) 2#4 .CS)
    hcode (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (evalPureInstr?_ccmp_w64_reg _ _ _ _ _ _) ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x2c + 4#64 = 0x30#64 from rfl]
  dsimp only [MachineRegs.setPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]
  rw [hcmp_hs]; simp only [↓reduceIte]
  sym_branch hbhi
  · exfalso; have hlt : 34359738367 < rb0.x0.toNat := by simpa [BitVec.lt_def] using hbhi
    omega
  sym_steps 3 -- `0x34..0x3c` (`__malloc_replaced == 0` -> `0x4c`)
  sym_steps 5 -- `0x4c..0x5c`
  refine reaches_bind_regs_realloc fun rb1 hrb1 => ?_
  have hf1 : AlignedAllocFrame rb0 rb1 := by
    rw [hrb1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx19_1 : rb1.x19 = 16#64 := by rw [hrb1]; dsimp only; exact hcsel16
  have hx0_1 : rb1.x0 = BitVec.ofNat 64 req := by rw [hrb1]; dsimp only; rw [hcsel16]; bv_omega
  refine Reaches.mono_pre ?_ (hcont rb1 hf1 hx0_1 hx19_1 (by rw [hrb1]))
  rw [hpl.sym_malloc_replaced]; unfold alignedAllocSavedSep; sep_frame

/-- Steps `+0x64 .. +0x104`: checks `ptr ≠ 0` and `ptr % 16 == 0`, loads `[ptr - 4 .. ptr)` IB
    header (`[ptr - 4] == 0` jumps directly to `+0xd8`), computes `g.groupAddr`, and checks
    `g->meta->mem == g`. -/
theorem step_aligned_alloc_ibHdr_64_to_104 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {gPos idx allocId req off : Nat} {ptr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hf : AlignedAllocFrame rb0 rb)
    (hx0 : rb.x0 = ptr) (hx19 : rb.x19 = 16#64) (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hcont : ∀ rb2 : MachineRegs,
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + req)
      let offset16 := idx * (g.stride / 16) + off
      AlignedAllocFrame rb0 rb2 →
      rb2.x0 = ptr → rb2.x1 = g.metaAddr → rb2.x2 = BitVec.ofNat 64 idx →
      rb2.x4 = BitVec.ofNat 64 offset16 → rb2.x6 = g.groupAddr →
      rb2.x19 = 16#64 → rb2.x20 = BitVec.ofNat 64 req →
      Reaches onExit (pl.atomAddr aligned_allocAtom.id + 0x104#64)
        (ctx ∗ regsOwn rb2 ∗
          ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          ptsToU64 g.groupAddr .full g.metaAddr ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ F) post) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + req)
    let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr aligned_allocAtom.id + 0x64#64)
      (ctx ∗ regsOwn rb ∗
        ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
        ptsToU64 g.groupAddr .full g.metaAddr ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ F) post := by
  intro g remSlack offset16
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hoff16_le : offset16 ≤ 65535 := hsf.offset16_le
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hva_end := hsf.va_end_le
  have hg_al16 : g.groupAddr.toNat % 16 = 0 := hgw.2.2.2.2.1
  have hg_nz : g.groupAddr ≠ 0#64 := hgw.2.2.2.1
  have hg_ge16 : 16 ≤ g.groupAddr.toNat := by
    have : g.groupAddr.toNat ≠ 0 := fun h => hg_nz (BitVec.eq_of_toNat_eq h); omega
  have hg_al8 : g.groupAddr.toNat % 8 = 0 := by omega
  have hg_bnd8 : g.groupAddr.toNat + 8 ≤ 2 ^ 64 := by omega
  obtain ⟨ma, hma_mem, k, hk_lt, hmeta_eq⟩ := hgw.2.2.1
  have ⟨_, hma_al, _, hma_va, hma_cs⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ma hma_mem
  have hk_le100 : k < 101 := Nat.lt_of_lt_of_le hk_lt hma_cs
  have hm16_tn : (g.metaAddr + 16#64).toNat = ma.base.toNat + (40 + 40 * k) := by
    have hm_eq16 : g.metaAddr + 16#64 = ma.base + BitVec.ofNat 64 (40 + 40 * k) := by
      dsimp only [g]; rw [hmeta_eq, BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]; congr 1; omega
    rw [hm_eq16, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 40 + 40 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ma.base.toNat + (40 + 40 * k) < 2 ^ 64)]
  have hmeta16_al : (g.metaAddr + 16#64).toNat % 8 = 0 := by omega
  have hmeta16_bnd : (g.metaAddr + 16#64).toNat + 8 ≤ 2 ^ 64 := by omega
  have hptr_tn : ptr.toNat = g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) := by
    have hcnt : idx + 1 ≤ g.lastIdx + 1 := by have := hsf.idx_le_act; have := hsf.act_le_last; omega
    have hmul : idx * g.stride + g.stride ≤ (g.lastIdx + 1) * g.stride := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hcnt
    have hfit := hsf.fit_stride
    dsimp only [g] at hptr ⊢; rw [hptr]; unfold Pure.GroupDesc.slotAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) < 2 ^ 64)]
  have hp4_bnd : (ptr - 4#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ ptr.toNat; omega)), BitVec.toNat_ofNat]; omega
  have hp3_bnd : (ptr - 3#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 3 ≤ ptr.toNat; omega)), BitVec.toNat_ofNat]; omega
  have hp2_bnd : (ptr - 2#64).toNat + 2 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 2 ≤ ptr.toNat; omega)), BitVec.toNat_ofNat]; omega
  have hp2_al2 : (ptr - 2#64).toNat % 2 = 0 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 2 ≤ ptr.toNat; omega)),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64)]; omega
  have hsplit_ib : ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) =
      (ptsToU8 (ptr - 4#64) .full 0#8 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
       ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16)) :=
    ibHeaderBytes_split_b3 ptr idx remSlack offset16
  rw [hsplit_ib]
  have hregs0 : regsOwn rb = regsOwn { rb with x0 := ptr, x19 := 16#64, x20 := BitVec.ofNat 64 req } := by
    apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx19, hx20]
  rw [hregs0]
  sym_branch hcbz_ptr
  · exfalso; exact hptr_nz (by simpa using hcbz_ptr)
  sym_steps 2; rw [and_0xf_zero_aa hptr_al]; sym_branch _hbne_al
  sym_steps 5; sym_branch _hcbz0
  have hw2_eq : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack) &&& 133143986207#64)) =
      BitVec.ofNat 64 idx := by
    rw [ibHdrByte_and1f_w32 hidx_lt32]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, BitVec.truncate, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
  have hw4_eq : BitVec.zeroExtend 64 (BitVec.ofNat 16 offset16) = BitVec.ofNat 64 offset16 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : offset16 < 65536)]
  rw [hw2_eq, hw4_eq]
  have hlsl_off : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16 <<< 4)) =
      BitVec.ofNat 64 (16 * offset16) := by
    have hsh : BitVec.ofNat 64 offset16 <<< 4 = BitVec.ofNat 64 (16 * offset16) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm _ 16,
        Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 64)]
    have htr : (BitVec.ofNat 64 (16 * offset16)).truncate 32 = BitVec.ofNat 32 (16 * offset16) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    rw [hsh, htr]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 32 (16 * offset16)).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32)]; omega
    simp [hmsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 64)]
  have hptr_grp : ptr + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * offset16)) = g.groupAddr := by
    have hmul16 : 16 * offset16 = idx * g.stride + 16 * off := hsf.offset16_mul16
    have hp_g : ptr = g.groupAddr + BitVec.ofNat 64 (16 + 16 * offset16) := by
      dsimp only [g] at hptr hmul16 ⊢; rw [hptr]; unfold Pure.GroupDesc.slotAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc 16, ← hmul16]
    rw [hp_g]; bv_omega
  generalize hdx : (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * offset16)) = dx at hptr_grp
  have hpts_grp : ptsToU64 g.groupAddr .full g.metaAddr = ptsToU64 (ptr + dx) .full g.metaAddr := by
    rw [hptr_grp]
  sym_steps 4
  refine reaches_bind_regs_realloc fun rb_e8 hrb_e8 => ?_
  have hf_e8 : AlignedAllocFrame rb0 rb_e8 :=
    AlignedAllocFrame.step hf (by rw [hrb_e8]; exact hf.sp_eq) (by rw [hrb_e8]) (by rw [hrb_e8])
  have hx0_e8 : rb_e8.x0 = ptr := by rw [hrb_e8]
  have hx1_e8 : rb_e8.x1 = dx := by
    rw [hrb_e8, ← hdx]
    change 0xfffffffffffffff0#64 - BitVec.signExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16 <<< 4)))) = _
    rw [truncate32_zeroExtend64, hlsl_off]
  have hx3_e8 : rb_e8.x3 = g.groupAddr := by
    rw [hrb_e8, ← hptr_grp, ← hdx]
    change ptr + (0xfffffffffffffff0#64 - BitVec.signExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16 <<< 4))))) = _
    rw [truncate32_zeroExtend64, hlsl_off]
  have hregs_e8 : regsOwn rb_e8 = regsOwn { rb_e8 with x0 := ptr, x1 := dx, x3 := g.groupAddr } := by
    apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb_e8, hx0_e8, hx1_e8, hx3_e8]
  rw [hregs_e8, hpts_grp]; rw [← hptr_grp] at hg_al8 hg_bnd8
  sym_step; rw [← hpts_grp]; sym_steps 3
  refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
  refine Reaches.mono_pre (by rw [hsplit_ib]; sep_frame)
    (hcont rb2
      (AlignedAllocFrame.step hf_e8 (by rw [hrb2]; exact hf_e8.sp_eq) (by rw [hrb2]) (by rw [hrb2]))
      (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2, hrb_e8])
      (by rw [hrb2, hrb_e8]) (by rw [hrb2]) (by rw [hrb2, hrb_e8]) (by rw [hrb2, hrb_e8]))

/-! ## 4. Generic `posix_memalignAtom` Lifters -/

/-- Lifts any `alignedAllocNonOomSpec` contract on `pl.symAddr "aligned_alloc"` across
    `posix_memalignAtom` (`stackNeed := alignedAllocStack + 32`) with `ptsToUninit memptr 8`. -/
theorem posix_memalign_uninit_of_aligned_alloc_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedAllocStack : Nat}
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (haa : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedAllocStack)) :
    AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
      (posixMemalignUninitNonOomSpec heap block physAvail slotsAvail maxReq (alignedAllocStack + 32)) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [posixMemalignUninitNonOomSpec]
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (stackBelow_alloc (by omega : 32 ≤ alignedAllocStack + 32))))) ?_
  rw [Nat.add_sub_cancel]
  refine Reaches.assert_pure
    (φ := 32 ≤ rb0.sp.toNat ∧ (rb0.x1.toNat = 8 ∨ rb0.x1.toNat = 16) ∧ rb0.x0 ≠ 0#64 ∧
      rb0.x0.toNat + 8 ≤ USER_VA_LIMIT ∧ 1 ≤ rb0.x2.toNat ∧ rb0.x2.toNat ≤ maxReq ∧
      Pure.mallocPhysCost rb0.x2.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x2.toNat ≤ slotsAvail)
    (by sep_frame) fun ⟨hsp32, ha, _hm_nz, hm_va, hreq_lo, hreq_hi, hpcost, hscost⟩ => ?_
  have hm_bnd8 : rb0.x0.toNat + 8 ≤ 2 ^ 64 := Nat.le_trans hm_va (by decide)
  have hsp'_al : (rb0.sp - 32#64).toNat % 16 = 0 := sp_sub32_al16 hsp0 hsp32
  have hsp_sub : (rb0.sp - 32#64).toNat = rb0.sp.toNat - 32 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 32 ≤ rb0.sp.toNat; omega))]; rfl
  have hsp_lt : (rb0.sp - 32#64).toNat + 32 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hsp16_al8 : ((rb0.sp - 32#64) + 0x10#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (rb0.sp - 32#64).toNat + 16 < 2 ^ 64)]; omega
  have hsp16_bnd8 : ((rb0.sp - 32#64) + 0x10#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (rb0.sp - 32#64).toNat + 16 < 2 ^ 64)]; omega
  have h16_split : ptsToUninit ((rb0.sp - 32#64) + 0x10#64) 16 =
      (ptsToUninit ((rb0.sp - 32#64) + 0x10#64) 8 ∗ ptsToUninit ((rb0.sp - 32#64) + 0x18#64) 8) := by
    rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]
    have hadd : ((rb0.sp - 32#64) + 0x10#64) + BitVec.ofNat 64 8 = (rb0.sp - 32#64) + 0x18#64 := by bv_omega
    rw [hadd]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb0 ∗ ptsToUninit (rb0.sp - 32#64) 32 ∗
      StackBelow (rb0.sp - 32#64) alignedAllocStack ∗
      ptsToUninit rb0.x0 8 ∗ heap physAvail slotsAvail) (by sep_frame) ?_
  rw [stack32_split (rb0.sp - 32#64), h16_split]
  sym_step; sym_branch hbls
  · exfalso; have hle7 : rb0.x1.toNat ≤ 7 := by simpa [BitVec.le_def] using hbls
    omega
  sym_steps 7
  refine reaches_bind_regs_realloc fun rb1 hrb1 => ?_
  have hsp1 : rb1.sp = rb0.sp - 32#64 := by rw [hrb1]
  have hx0_1 : rb1.x0 = rb0.x1 := by rw [hrb1]
  have hx1_1 : rb1.x1 = rb0.x2 := by rw [hrb1]
  have hsp1_al : rb1.sp.toNat % 16 = 0 := by rw [hsp1]; exact hsp'_al
  have ha_aa : rb1.x0.toNat = 1 ∨ rb1.x0.toNat = 2 ∨ rb1.x0.toNat = 4 ∨
      rb1.x0.toNat = 8 ∨ rb1.x0.toNat = 16 := by
    rw [hx0_1]; rcases ha with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp alignedAllocStack ∗
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedAllocStack).pre rb1 ∗
      (ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsToU64 ((rb0.sp - 32#64) + 0x10#64) .full rb0.x19 ∗
        ptsToUninit ((rb0.sp - 32#64) + 0x18#64) 8 ∗ ptsToUninit rb0.x0 8))
    (by
      dsimp only [alignedAllocNonOomSpec]; rw [hsp1, hx1_1]
      have hp_aa : (rb1.x0.toNat = 1 ∨ rb1.x0.toNat = 2 ∨ rb1.x0.toNat = 4 ∨
          rb1.x0.toNat = 8 ∨ rb1.x0.toNat = 16) ∧ 1 ≤ rb0.x2.toNat ∧ rb0.x2.toNat ≤ maxReq ∧
          Pure.mallocPhysCost rb0.x2.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x2.toNat ≤ slotsAvail :=
        ⟨ha_aa, hreq_lo, hreq_hi, hpcost, hscost⟩
      sep_frame) ?_
  refine step_atom_call26_frameX30 (off := 0x24)
    (alignedAllocNonOomSpec_frameX30 heap block physAvail slotsAvail maxReq alignedAllocStack)
    hcode_pm (r := ⟨0x24, .call26, .sym "aligned_alloc" false, 0⟩)
    (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) (by decide)
    hsp1_al (Nat.le_refl _)
    (by simp [LinkPlacement.callTarget, hven_pm, LinkPlacement.targetBase]; exact haa)
    fun rb2 hcs2 => ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x24 + 4#64 = 0x28#64 from rfl]
  dsimp only [alignedAllocNonOomSpec]; rw [hsp1, hx0_1, hx1_1]
  refine Reaches.assert_pure
    (φ := rb2.x0 ≠ 0#64 ∧ rb2.x0.toNat % 16 = 0 ∧ rb2.x0.toNat % rb0.x1.toNat = 0 ∧
      rb2.x0.toNat + rb0.x2.toNat ≤ USER_VA_LIMIT ∧ rb2.x0.toNat + rb0.x2.toNat ≤ 2 ^ 64)
    (by sep_frame) fun ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64⟩ => ?_
  let ptr := rb2.x0
  rcases hcs2 with ⟨hx19_2, hx20_2, hx21_2, hx22_2, hx23_2, hx24_2, hx25_2, hx26_2,
    hx27_2, hx28_2, _, hsp2, hd8_2, hd9_2, hd10_2, hd11_2, hd12_2, hd13_2, hd14_2, hd15_2⟩
  rw [hrb1] at hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2 hx27_2 hx28_2 hsp2
  rw [hrb1] at hd8_2 hd9_2 hd10_2 hd11_2 hd12_2 hd13_2 hd14_2 hd15_2
  have hregs2 : regsOwn rb2 = regsOwn { rb2 with sp := rb0.sp - 32#64, x0 := ptr, x19 := rb0.x0 } := by
    apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb2, hsp2, hx19_2]
  let tailRes : SepProp :=
    ptsToU64 rb0.x0 .full ptr ∗ ptsToUninit ptr rb0.x2.toNat ∗ block ptr rb0.x2.toNat ∗
    heap (physAvail - Pure.mallocPhysCost rb0.x2.toNat) (slotsAvail - Pure.mallocSlotsCost rb0.x2.toNat)
  have htail :
      Reaches onExit (pl.atomAddr posix_memalignAtom.id + 0x28#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow (rb0.sp - 32#64) alignedAllocStack ∗
          ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsToU64 ((rb0.sp - 32#64) + 0x10#64) .full rb0.x19 ∗
          ptsToUninit ((rb0.sp - 32#64) + 0x18#64) 8 ∗ ptsToUninit rb0.x0 8 ∗
          ptsToUninit ptr rb0.x2.toNat ∗ block ptr rb0.x2.toNat ∗
          heap (physAvail - Pure.mallocPhysCost rb0.x2.toNat)
            (slotsAvail - Pure.mallocSlotsCost rb0.x2.toNat))
        (fun retPc => ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (alignedAllocStack + 32) ∗ ⌜rb'.x0 = 0#64⌝ ∗ tailRes) := by
    rw [hregs2]; sym_step; sym_branch hcbz
    · exfalso; exact hptr_nz (by simpa using hcbz)
    sym_steps 4; dsimp only [tailRes, ptsToU64]; sym_stack_free; sym_ret
  refine Reaches.mono_pre (by sep_frame) (Reaches.mono_post (fun retPc => ?_) htail)
  refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
  refine Entails.trans ?_ (sepExists_intro _ ptr); dsimp only [tailRes]
  exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64⟩ (by sep_frame)

private theorem bupd_ptsToU64_uninit_sep (p v : BitVec 64) (R : SepProp) :
    (ptsToU64 p .full v ∗ R) ⊢ |==> (ptsToUninit p 8 ∗ R) :=
  Entails.trans (sepConj_mono_left R (ptsTo_uninit_of_full p (leBytes64 v))) (bupd_frame_r _ R)

/-- Lifts any `alignedAllocNonOomSpec` contract across `posix_memalignAtom` over `ptsToU64 memptr .full oldVal`. -/
theorem posix_memalign_of_aligned_alloc_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedAllocStack : Nat} (oldVal : BitVec 64)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (haa : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedAllocStack)) :
    AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
      (posixMemalignNonOomSpec heap block oldVal physAvail slotsAvail maxReq (alignedAllocStack + 32)) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.bupd_left ?_ (posix_memalign_uninit_of_aligned_alloc_atom_ok hcode_pm hven_pm haa
    rb0 (alignedAllocStack + 32) hsp0 (Nat.le_refl _))
  dsimp only [posixMemalignNonOomSpec, posixMemalignUninitNonOomSpec]
  let R : SepProp := ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (alignedAllocStack + 32) ∗
    ⌜(rb0.x1.toNat = 8 ∨ rb0.x1.toNat = 16) ∧ rb0.x0 ≠ 0#64 ∧ rb0.x0.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ rb0.x2.toNat ∧ rb0.x2.toNat ≤ maxReq ∧
      Pure.mallocPhysCost rb0.x2.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x2.toNat ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  exact Entails.trans (by dsimp only [R]; sep_frame)
    (Entails.trans (bupd_ptsToU64_uninit_sep rb0.x0 oldVal R) (bupd_mono (by dsimp only [R]; sep_frame)))

end VerifiedLibraries.Mallocng

end
