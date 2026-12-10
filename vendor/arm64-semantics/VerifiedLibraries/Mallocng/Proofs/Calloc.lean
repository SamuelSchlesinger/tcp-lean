/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Allzerop
public import VerifiedLibraries.Mallocng.Proofs.CallocClear

/-!
# Verification of `calloc` (`VerifiedLibraries.Mallocng.Proofs.Calloc`)

Verifies `callocAtom` (`⟨"mallocng_calloc", 4⟩`, exporting `"calloc"`) end-to-end across:
1. Overflow-checked 64-bit multiplication (`cbz x1`, `umulh x2, x0, x1`, `cbnz x2`, `mul x19, x1, x0`),
2. Delegation to `malloc(nmemb * sz)` (`0x20: bl malloc`) and non-null check (`0x28: cbz x0`),
3. Verification that `__malloc_replaced == 0` (`0x2c .. 0x34`),
4. Call to `__malloc_allzerop(ptr)` (`0xac: bl __malloc_allzerop`) returning `0#64` (either via
   strong `malloc_allzeropAtom` for `1 ≤ nmemb * sz ≤ CALLOC_ALLZEROP_ZERO_MAX` (`10,908`) or via
   weak `mallocng_calloc_malloc_allzeropAtom` up to `Pure.MAX_MALLOC_REQ`),
5. Zero-fill (`0x38 .. 0xdc`, proved in `CallocClear.lean`) across both the `1 .. 4095` tail-call
   fast path and the `≥ 4096` multi-page `mal0_clear` backward scan loop.

Exports `callocNonOomSpec`, `callocStepSpec`, open-state `calloc_open_sym_ok_at`, predicate-stepping
`calloc_pq_sym_ok_at`, granularity-generic `calloc_ok_at` (`vg : VaGranularity`, covering `.gib2`
and `.gib64`), `.gib64` `@[fn_spec "calloc"] calloc_sym_ok` / `calloc_ok`, and weak-stub full-range
`calloc_weak_stub_pq_sym_ok_at` / `calloc_weak_stub_ok_at` / `calloc_weak_stub_ok`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. AAPCS64 `calloc` Specifications -/

/-- Exact stack budget (`48` frame bytes + `4880` `malloc` budget) required by `callocAtom`. -/
abbrev CALLOC_STACK_NEED : Nat := 4928

/-- Non-OOM AAPCS64 `calloc(nmemb, sz)` contract returning a 16-byte-aligned zero-filled buffer
    of `total := nmemb * sz` bytes (`1 ≤ total ≤ maxReq`). -/
def callocNonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let total := rb.x0.toNat * rb.x1.toNat
    ⌜1 ≤ total ∧
      total ≤ maxReq ∧
      Pure.mallocPhysCost total ≤ physAvail ∧
      Pure.mallocSlotsCost total ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let total := rb.x0.toNat * rb.x1.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + total ≤ USER_VA_LIMIT ∧
      ptr.toNat + total ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full (List.replicate total 0#8) ∗
    block ptr total ∗
    heap (physAvail - Pure.mallocPhysCost total)
      (slotsAvail - Pure.mallocSlotsCost total)

#derive_abi_frames callocNonOomSpec

/-- State-predicate-stepping `calloc(nmemb, sz)` contract (`heapIn → heapOut`). -/
def callocStepSpec (heapIn heapOut : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (callocNonOomSpec heapIn block maxReq physAvail slotsAvail stackNeed).pre
  post := (callocNonOomSpec heapOut block maxReq physAvail slotsAvail stackNeed).post

@[simp] theorem callocStepSpec_self (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq physAvail slotsAvail stackNeed : Nat) :
    callocStepSpec heap heap block maxReq physAvail slotsAvail stackNeed =
      callocNonOomSpec heap block maxReq physAvail slotsAvail stackNeed :=
  rfl

#derive_abi_frames callocStepSpec

/-- ID-exposing open-state `AbiSpec` for `calloc(nmemb, sz)` (`1 ≤ total ≤ CALLOC_ALLZEROP_ZERO_MAX`)
    at granularity `vg`. -/
def callocOpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := CALLOC_STACK_NEED) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let total := rb.x0.toNat * rb.x1.toNat
    ⌜1 ≤ total ∧
      total ≤ CALLOC_ALLZEROP_ZERO_MAX ∧
      Pure.MallocngStateInv st ∧
      Pure.mallocPhysCost total ≤ physBudget ∧
      Pure.mallocSlotsCost total ≤ slotsBudget ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget ≤ maxHeapPhysInit vg ∧
      metaShiftGuardAt vg st 25⌝ ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  post := fun rb rb' =>
    let total := rb.x0.toNat * rb.x1.toNat
    let ptr := rb'.x0
    ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧
        ptr.toNat + total ≤ USER_VA_LIMIT ∧
        ptr.toNat + total ≤ 2 ^ 64 ∧
        SlottedOpenIdStepAt vg false total physBudget slotsBudget st st'' allocId physRem slotsRem⌝ ∗
      ptsTo ptr .full (List.replicate total 0#8) ∗
      MallocngBlockWithId γ allocId ptr total ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

/-- Open-state `AbiSpec` for `calloc(nmemb, sz)` (`1 ≤ total ≤ CALLOC_ALLZEROP_ZERO_MAX`) at `vg`. -/
def callocOpenSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := CALLOC_STACK_NEED) : AbiSpec where
  stackNeed := stackNeed
  pre := (callocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed).pre
  post := fun rb rb' =>
    let total := rb.x0.toNat * rb.x1.toNat
    let ptr := rb'.x0
    ∃ₛ (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧
        ptr.toNat + total ≤ USER_VA_LIMIT ∧
        ptr.toNat + total ≤ 2 ^ 64 ∧
        SlottedOpenStepAt vg false total physBudget slotsBudget st st'' physRem slotsRem⌝ ∗
      ptsTo ptr .full (List.replicate total 0#8) ∗
      MallocngBlock γ ptr total ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

#derive_abi_frames callocOpenIdSpecAt

#derive_abi_frames callocOpenSpecAt

/-- ID-exposing open-state `AbiSpec` for `calloc(nmemb, sz)` across the full slotted range
    `1 ≤ total < Pure.MMAP_THRESHOLD` (`1 .. 131,051`, covering both `mal0_clear` when
    `__malloc_allzerop = 0` and freshly `mmap`-ed trimmed single-slot groups when
    `__malloc_allzerop = 1`) at granularity `vg`. -/
def callocSlottedOpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := CALLOC_STACK_NEED) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let total := rb.x0.toNat * rb.x1.toNat
    ⌜1 ≤ total ∧
      total < Pure.MMAP_THRESHOLD ∧
      Pure.MallocngStateInv st ∧
      Pure.mallocPhysCost total ≤ physBudget ∧
      Pure.mallocSlotsCost total ≤ slotsBudget ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget ≤ maxHeapPhysInit vg ∧
      metaShiftGuardAt vg st 25⌝ ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  post := (callocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed).post

/-- Open-state `AbiSpec` for `calloc(nmemb, sz)` across the full slotted range
    `1 ≤ total < Pure.MMAP_THRESHOLD` at `vg`. -/
def callocSlottedOpenSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := CALLOC_STACK_NEED) : AbiSpec where
  stackNeed := stackNeed
  pre := (callocSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed).pre
  post := (callocOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed).post

#derive_abi_frames callocSlottedOpenIdSpecAt

#derive_abi_frames callocSlottedOpenSpecAt

/-! ## 2. Pure 64-Bit Multiply Helpers & Shared Prologue / Post-`malloc` Execution -/

private theorem umulh_eq_zero_of_lt {a b : BitVec 64} (hlt : a.toNat * b.toNat < 2 ^ 64) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have ha : (a.zeroExtend 128).toNat = a.toNat := by
    have := a.isLt; simp; omega
  have hb : (b.zeroExtend 128).toNat = b.toNat := by
    have := b.isLt; simp; omega
  have hprod : (a.zeroExtend 128 * b.zeroExtend 128).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, ha, hb, Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat < 2 ^ 128)]
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hprod]
  omega

private theorem mul_comm_ofNat_of_lt {a b : BitVec 64} (hlt : a.toNat * b.toNat < 2 ^ 64) :
    b * a = BitVec.ofNat 64 (a.toNat * b.toNat) := by
  rw [BitVec.mul_comm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- Steps `callocAtom + 0x00 .. + 0x20`: allocates the 48-byte stack frame, saves `x29, x30, x19, x20`,
    verifies `x1 ≠ 0` and 64-bit multiplication non-overflow (`umulh == 0`), and sets
    `x0 = x19 = BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat)` at the `0x20: bl malloc` call site. -/
theorem step_calloc_prologue_00_to_20 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb0 : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (h1 : 1 ≤ rb0.x0.toNat * rb0.x1.toNat)
    (hlt64 : rb0.x0.toNat * rb0.x1.toNat < 2 ^ 64)
    (hcont : ∀ rb_20 : MachineRegs,
      48 ≤ rb0.sp.toNat →
      CallocFrame rb0 rb_20 →
      rb_20.x21 = rb0.x21 →
      rb_20.x0 = BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat) →
      rb_20.x19 = BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat) →
      Reaches onExit (pl.atomAddr callocAtom.id + 0x20#64)
        (ctx ∗ regsOwn rb_20 ∗ callocStackFastSep rb0 (rb0.sp - 0x30#64) 4880 ∗ F)
        post) :
    Reaches onExit (pl.atomAddr callocAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4928 ∗ F)
      post := by
  refine Reaches.assert_pure (φ := 4928 ≤ rb0.sp.toNat) (by unfold StackBelow; sep_frame)
    fun hsp_bound => ?_
  have hsp48 : 48 ≤ rb0.sp.toNat := by omega
  have hsp'_al : (rb0.sp - 0x30#64).toNat % 16 = 0 := sp_sub48_aligned16 hsp0 hsp48
  have hx1_nz : rb0.x1 ≠ 0#64 := fun hx1z => by
    rw [hx1z] at h1; simp at h1
  rw [show pl.atomAddr callocAtom.id = pl.atomAddr callocAtom.id + BitVec.ofNat 64 0 by simp]
  sym_stack_alloc 0x30
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb0 ∗ ptsToUninit (rb0.sp - 0x30#64) 48 ∗
      StackBelow (rb0.sp - 0x30#64) 4880 ∗ F)
    (by sep_frame) ?_
  rw [stack48_split_calloc (rb0.sp - 0x30#64)]
  sym_steps 3
  sym_branch hcbz_x1
  · exfalso; exact hx1_nz (by simpa using hcbz_x1)
  sym_steps 1
  sym_branch hcbnz_x2
  · exfalso
    rw [umulh_eq_zero_of_lt hlt64] at hcbnz_x2
    simp at hcbnz_x2
  sym_steps 2
  refine reaches_bind_regs_calloc fun rb_20 hrb_20 => ?_
  have hf_20 : CallocFrame rb0 rb_20 := by
    rw [hrb_20]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx0_20 : rb_20.x0 = BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat) := by
    rw [hrb_20]; exact mul_comm_ofNat_of_lt hlt64
  have hx19_20 : rb_20.x19 = BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat) := by
    rw [hrb_20]; exact mul_comm_ofNat_of_lt hlt64
  refine Reaches.mono_pre ?_
    (hcont rb_20 hsp48 hf_20 (by rw [hrb_20]) hx0_20 hx19_20)
  unfold callocStackFastSep
  sep_frame

/-- Steps `callocAtom + 0x24 .. + 0xdc` after `0x20: bl malloc` returns `ptr ≠ 0#64`:
    verifies `__malloc_replaced == 0#32`, invokes `0xac: bl __malloc_allzerop` against any
    `stackNeed = 0` `azSpec` returning `0#64`, takes `0xb0: cbz w0, 0x38`, and finishes via
    `step_calloc_clear_38`. -/
private theorem step_calloc_after_malloc_24_to_ret {onExit : ProcessOutcome → Prop}
    {ctx R_mid F_az R_out : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb0 rb_m : MachineRegs} {ptr : BitVec 64} {total : Nat}
    {azSpec : AbiSpec}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hndef_allzerop : pl.undefWeak "__malloc_allzerop" = false)
    (hven_allzerop : pl.veneerAt callocAtom.id 0xac = none)
    (hven_memset1 : pl.veneerAt callocAtom.id 0x58 = none)
    (hven_memset2 : pl.veneerAt callocAtom.id 0xdc = none)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (haz_frame : azSpec.FrameX30)
    (haz_sn : azSpec.stackNeed = 0)
    (haz_ok : AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx azSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp48 : 48 ≤ rb0.sp.toNat)
    (hptr_nz : ptr ≠ 0#64)
    (hptr_64 : ptr.toNat + total ≤ 2 ^ 64)
    (hf : CallocFrame rb0 rb_m)
    (hx21 : rb_m.x21 = rb0.x21)
    (hx0 : rb_m.x0 = ptr)
    (hx19 : rb_m.x19 = BitVec.ofNat 64 total)
    (haz_pre : ∀ rb_ac : MachineRegs, rb_ac.x0 = ptr →
      (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) ⊢
        (azSpec.pre rb_ac ∗ F_az))
    (haz_post : ∀ rb_ac rb_az : MachineRegs,
      (azSpec.post rb_ac rb_az ∗ F_az) ⊢ (⌜rb_az.x0 = 0#64⌝ ∗ R_out)) :
    Reaches onExit (pl.atomAddr callocAtom.id + 0x24#64)
      (ctx ∗ regsOwn rb_m ∗ callocStackFastSep rb0 (rb0.sp - 0x30#64) 4880 ∗
        ptsToUninit ptr total ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid)
      (callocClearPost rb0 4928 ptr total R_out) := by
  let sp' := rb0.sp - 0x30#64
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub48_aligned16 hsp0 hsp48
  have hrep_al : (pl.symAddr "__malloc_replaced").toNat % 4 = 0 := by
    rw [hpl.sym_malloc_replaced]; exact hpl.replaced_align
  have hrep_bnd : (pl.symAddr "__malloc_replaced").toNat + 4 ≤ 2 ^ 64 := by
    have := hpl.replaced_bound; unfold USER_VA_LIMIT at this
    rw [hpl.sym_malloc_replaced]; omega
  have hrb_m : rb_m = { rb_m with
      sp := sp', x0 := ptr, x19 := BitVec.ofNat 64 total, x21 := rb0.x21 } := by
    rw [AtomSep.MachineRegs.eta_eq rb_m, hf.sp_eq, hx0, hx19, hx21]
  have hpre_rep :
      (ctx ∗ regsOwn rb_m ∗ callocStackFastSep rb0 sp' 4880 ∗
        ptsToUninit ptr total ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) =
      (ctx ∗ regsOwn rb_m ∗
        ptsToU32 (pl.symAddr "__malloc_replaced") .full 0#32 ∗
        (callocStackFastSep rb0 sp' 4880 ∗ ptsToUninit ptr total ∗ R_mid)) := by
    rw [← hpl.sym_malloc_replaced]; ac_rfl
  rw [hpre_rep, hrb_m]
  sym_steps 1
  sym_branch hcbz_ptr
  · exfalso; exact hptr_nz (by simpa using hcbz_ptr)
  sym_steps 2
  sym_branch _hcbz_rep
  · -- `0x34: cbz w1, 0xac` TAKEN (`__malloc_replaced == 0#32`)
    refine reaches_bind_regs_calloc fun rb_ac hrb_ac => ?_
    have hf_ac : CallocFrame rb0 rb_ac :=
      CallocFrame.of_simd_eq hf (by rw [hrb_ac]) (by rw [hrb_ac]; exact hf.x22_eq)
        (by rw [hrb_ac]; exact hf.x23_eq) (by rw [hrb_ac]; exact hf.x24_eq)
        (by rw [hrb_ac]; exact hf.x25_eq) (by rw [hrb_ac]; exact hf.x26_eq)
        (by rw [hrb_ac]; exact hf.x27_eq) (by rw [hrb_ac]; exact hf.x28_eq) (by rw [hrb_ac])
    have hx21_ac : rb_ac.x21 = rb0.x21 := by rw [hrb_ac]
    have hx19_ac : rb_ac.x19 = BitVec.ofNat 64 total := by rw [hrb_ac]
    have hx20_ac : rb_ac.x20 = ptr := by rw [hrb_ac]
    have hx0_ac : rb_ac.x0 = ptr := by rw [hrb_ac]
    have hsp_ac : rb_ac.sp = sp' := by rw [hrb_ac]
    have hsp_al_ac : rb_ac.sp.toNat % 16 = 0 := by rw [hsp_ac]; exact hsp'_al
    have hrel_ac : relocSiteAt callocAtom.relocs 0xac =
        some { offset := 0xac, kind := .call26, target := .sym "__malloc_allzerop" true, addend := 0 } := by
      decide +kernel
    have htgt_ac : pl.callTarget callocAtom.id 0xac (.sym "__malloc_allzerop" true) =
        pl.symAddr "__malloc_allzerop" := by
      rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_allzerop]; rfl
    have hpre_ac :
        (ctx ∗ regsOwn rb_ac ∗
          (ptsToU32 (pl.symAddr "__malloc_replaced") .full 0#32 ∗
            (callocStackFastSep rb0 sp' 4880 ∗ ptsToUninit ptr total ∗ R_mid))) ⊢
        (ctx ∗ regsOwn rb_ac ∗ StackBelow rb_ac.sp 4880 ∗ azSpec.pre rb_ac ∗
          (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsToUninit (sp' + 0x20#64) 16 ∗
            ptsToUninit ptr total ∗ F_az)) := by
      rw [hpl.sym_malloc_replaced, hsp_ac]
      unfold callocStackFastSep
      have hlhs_eq :
          (ctx ∗ regsOwn rb_ac ∗
            (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
              ((ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
                ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' 4880) ∗
                ptsToUninit ptr total ∗ R_mid))) =
          ((ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) ∗
            (ctx ∗ regsOwn rb_ac ∗ StackBelow sp' 4880 ∗
              ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
              ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
              ptsToUninit (sp' + 0x20#64) 16 ∗ ptsToUninit ptr total)) := by
        ac_rfl
      rw [hlhs_eq]
      exact Entails.trans (sepConj_mono_left _ (haz_pre rb_ac hx0_ac))
        (Entails.of_eq (by ac_rfl))
    refine Reaches.mono_pre hpre_ac ?_
    refine step_atom_call26_frameX30 haz_frame hcode hrel_ac
      (by decide) (by decide) hndef_allzerop (by decide +kernel) (by decide)
      hsp_al_ac (by rw [haz_sn]; exact Nat.zero_le 4880)
      (by rw [htgt_ac]; exact haz_ok) fun rb_az hcs_az => ?_
    rw [BitVec.add_assoc, show BitVec.ofNat 64 0xac + 4#64 = 0xb0#64 from rfl]
    have hf_az : CallocFrame rb0 rb_az := CallocFrame.of_call hf_ac hcs_az
    have hx21_az : rb_az.x21 = rb0.x21 := hcs_az.x21_eq.trans hx21_ac
    have hx19_az : rb_az.x19 = BitVec.ofNat 64 total := hcs_az.x19_eq.trans hx19_ac
    have hx20_az : rb_az.x20 = ptr := hcs_az.x20_eq.trans hx20_ac
    have hpost_az :
        (ctx ∗ regsOwn rb_az ∗ StackBelow rb_ac.sp 4880 ∗ azSpec.post rb_ac rb_az ∗
          (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsToUninit (sp' + 0x20#64) 16 ∗
            ptsToUninit ptr total ∗ F_az)) ⊢
        (⌜rb_az.x0 = 0#64⌝ ∗
          (ctx ∗ regsOwn rb_az ∗ callocStackFastSep rb0 sp' (4928 - 48) ∗
            ptsToUninit ptr total ∗ R_out)) := by
      rw [hsp_ac]
      unfold callocStackFastSep
      have h2_az := haz_post rb_ac rb_az
      refine Entails.trans ?_
        (Entails.trans (sepConj_mono_left _ h2_az) (Entails.of_eq (by
          change ((⌜rb_az.x0 = 0#64⌝ ∗ R_out) ∗
            (ctx ∗ regsOwn rb_az ∗
              ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
              ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
              ptsToUninit (sp' + 0x20#64) 16 ∗
              StackBelow sp' 4880 ∗ ptsToUninit ptr total)) =
            (⌜rb_az.x0 = 0#64⌝ ∗
              (ctx ∗ regsOwn rb_az ∗
                (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                  ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
                  ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' 4880) ∗
                ptsToUninit ptr total ∗ R_out))
          ac_rfl)))
      exact Entails.of_eq (by
        change _ = ((azSpec.post rb_ac rb_az ∗ F_az) ∗
          (ctx ∗ regsOwn rb_az ∗
            ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsToUninit (sp' + 0x20#64) 16 ∗
            StackBelow sp' 4880 ∗ ptsToUninit ptr total))
        ac_rfl)
    refine Reaches.mono_pre hpost_az (Reaches.pure_left fun hx0_az => ?_)
    have hrb_az : rb_az = { rb_az with x0 := 0#64 } := by
      rw [AtomSep.MachineRegs.eta_eq rb_az, hx0_az]
    rw [hrb_az]
    sym_branch _hcbz_az
    refine reaches_bind_regs_calloc fun rb_38 hrb_38 => ?_
    have hf_38 : CallocFrame rb0 rb_38 :=
      CallocFrame.of_simd_eq hf_az (by rw [hrb_38]; exact hf_az.sp_eq)
        (by rw [hrb_38]; exact hf_az.x22_eq) (by rw [hrb_38]; exact hf_az.x23_eq)
        (by rw [hrb_38]; exact hf_az.x24_eq) (by rw [hrb_38]; exact hf_az.x25_eq)
        (by rw [hrb_38]; exact hf_az.x26_eq) (by rw [hrb_38]; exact hf_az.x27_eq)
        (by rw [hrb_38]; exact hf_az.x28_eq) (by rw [hrb_38])
    exact step_calloc_clear_38 (cap := 4928) (R := R_out)
      hcode hven_memset1 hven_memset2 hmemset hsp0 hsp48 (by decide)
      hptr_nz hptr_64 hf_38
      (by rw [hrb_38]; exact hx21_az)
      (by rw [hrb_38]; exact hx19_az)
      (by rw [hrb_38]; exact hx20_az)

/-- Steps `callocAtom + 0x24 .. + 0xc0` when `malloc` returned a non-null zero-filled buffer `ptr`
    and `__malloc_allzerop(ptr)` returns `1#64`, taking the fast return at `0xb0 .. 0xc0`. -/
theorem step_calloc_after_malloc_24_to_ret_allzerop1 {onExit : ProcessOutcome → Prop}
    {ctx R_mid F_az R_out : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb0 rb_m : MachineRegs} {ptr : BitVec 64} {total : Nat}
    {azSpec : AbiSpec}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hndef_allzerop : pl.undefWeak "__malloc_allzerop" = false)
    (hven_allzerop : pl.veneerAt callocAtom.id 0xac = none)
    (haz_frame : azSpec.FrameX30) (haz_sn : azSpec.stackNeed = 0)
    (haz_ok : AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx azSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp48 : 48 ≤ rb0.sp.toNat) (hptr_nz : ptr ≠ 0#64)
    (hf : CallocFrame rb0 rb_m) (hx21 : rb_m.x21 = rb0.x21)
    (hx0 : rb_m.x0 = ptr) (hx19 : rb_m.x19 = BitVec.ofNat 64 total)
    (haz_pre : ∀ rb_ac : MachineRegs, rb_ac.x0 = ptr →
      (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) ⊢
        (azSpec.pre rb_ac ∗ F_az))
    (haz_post : ∀ rb_ac rb_az : MachineRegs,
      (azSpec.post rb_ac rb_az ∗ F_az) ⊢ (⌜rb_az.x0 = 1#64⌝ ∗ R_out)) :
    Reaches onExit (pl.atomAddr callocAtom.id + 0x24#64)
      (ctx ∗ regsOwn rb_m ∗ callocStackFastSep rb0 (rb0.sp - 0x30#64) 4880 ∗
        ptsTo ptr .full (List.replicate total 0#8) ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid)
      (callocClearPost rb0 4928 ptr total R_out) := by
  let sp' := rb0.sp - 0x30#64
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub48_aligned16 hsp0 hsp48
  have hsp_back : sp' + 48#64 = rb0.sp := by dsimp only [sp']; bv_omega
  have hrep_al : (pl.symAddr "__malloc_replaced").toNat % 4 = 0 := by
    rw [hpl.sym_malloc_replaced]; exact hpl.replaced_align
  have hrep_bnd : (pl.symAddr "__malloc_replaced").toNat + 4 ≤ 2 ^ 64 := by
    have := hpl.replaced_bound; unfold USER_VA_LIMIT at this
    rw [hpl.sym_malloc_replaced]; omega
  have hrb_m : rb_m = { rb_m with
      sp := sp', x0 := ptr, x19 := BitVec.ofNat 64 total, x21 := rb0.x21 } := by
    rw [AtomSep.MachineRegs.eta_eq rb_m, hf.sp_eq, hx0, hx19, hx21]
  have hpre_rep :
      (ctx ∗ regsOwn rb_m ∗ callocStackFastSep rb0 sp' 4880 ∗
        ptsTo ptr .full (List.replicate total 0#8) ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) =
      (ctx ∗ regsOwn rb_m ∗
        ptsToU32 (pl.symAddr "__malloc_replaced") .full 0#32 ∗
        (callocStackFastSep rb0 sp' 4880 ∗ ptsTo ptr .full (List.replicate total 0#8) ∗ R_mid)) := by
    rw [← hpl.sym_malloc_replaced]; ac_rfl
  rw [hpre_rep, hrb_m]
  sym_steps 1
  sym_branch hcbz_ptr
  · exfalso; exact hptr_nz (by simpa using hcbz_ptr)
  sym_steps 2
  sym_branch _hcbz_rep
  · -- `0x34: cbz w1, 0xac` TAKEN (`__malloc_replaced == 0#32`)
    refine reaches_bind_regs_calloc fun rb_ac hrb_ac => ?_
    have hf_ac : CallocFrame rb0 rb_ac :=
      CallocFrame.of_simd_eq hf (by rw [hrb_ac]) (by rw [hrb_ac]; exact hf.x22_eq)
        (by rw [hrb_ac]; exact hf.x23_eq) (by rw [hrb_ac]; exact hf.x24_eq)
        (by rw [hrb_ac]; exact hf.x25_eq) (by rw [hrb_ac]; exact hf.x26_eq)
        (by rw [hrb_ac]; exact hf.x27_eq) (by rw [hrb_ac]; exact hf.x28_eq) (by rw [hrb_ac])
    have hx21_ac : rb_ac.x21 = rb0.x21 := by rw [hrb_ac]
    have hx20_ac : rb_ac.x20 = ptr := by rw [hrb_ac]
    have hx0_ac : rb_ac.x0 = ptr := by rw [hrb_ac]
    have hsp_ac : rb_ac.sp = sp' := by rw [hrb_ac]
    have hsp_al_ac : rb_ac.sp.toNat % 16 = 0 := by rw [hsp_ac]; exact hsp'_al
    have hrel_ac : relocSiteAt callocAtom.relocs 0xac =
        some { offset := 0xac, kind := .call26, target := .sym "__malloc_allzerop" true, addend := 0 } := by
      decide +kernel
    have htgt_ac : pl.callTarget callocAtom.id 0xac (.sym "__malloc_allzerop" true) =
        pl.symAddr "__malloc_allzerop" := by
      rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_allzerop]; rfl
    let stkAc :=
      ctx ∗ regsOwn rb_ac ∗ StackBelow sp' 4880 ∗
      ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
      ptsToUninit (sp' + 0x20#64) 16 ∗ ptsTo ptr .full (List.replicate total 0#8)
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb_ac ∗ StackBelow rb_ac.sp 4880 ∗ azSpec.pre rb_ac ∗
        (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsToUninit (sp' + 0x20#64) 16 ∗ ptsTo ptr .full (List.replicate total 0#8) ∗ F_az))
      (by
        rw [hpl.sym_malloc_replaced, hsp_ac]; unfold callocStackFastSep
        refine Entails.trans (Q := (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) ∗ stkAc)
          (by dsimp only [stkAc]; sep_perm) ?_
        refine Entails.trans (sepConj_mono_left stkAc (haz_pre rb_ac hx0_ac)) ?_
        dsimp only [stkAc]; sep_perm) ?_
    refine step_atom_call26_frameX30 haz_frame hcode hrel_ac
      (by decide) (by decide) hndef_allzerop (by decide +kernel) (by decide)
      hsp_al_ac (by rw [haz_sn]; exact Nat.zero_le 4880)
      (by rw [htgt_ac]; exact haz_ok) fun rb_az hcs_az => ?_
    rw [BitVec.add_assoc, show BitVec.ofNat 64 0xac + 4#64 = 0xb0#64 from rfl]
    have hf_az : CallocFrame rb0 rb_az := CallocFrame.of_call hf_ac hcs_az
    have hx21_az : rb_az.x21 = rb0.x21 := hcs_az.x21_eq.trans hx21_ac
    have hx20_az : rb_az.x20 = ptr := hcs_az.x20_eq.trans hx20_ac
    let stkRest :=
      ctx ∗ regsOwn rb_az ∗
      ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
      ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' 4880 ∗
      ptsTo ptr .full (List.replicate total 0#8)
    refine Reaches.mono_pre
      (P' := ⌜rb_az.x0 = 1#64⌝ ∗
        (ctx ∗ regsOwn rb_az ∗ ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsToUninit (sp' + 0x20#64) 16 ∗ StackBelow sp' 4880 ∗
          (ptsTo ptr .full (List.replicate total 0#8) ∗ R_out)))
      (by
        rw [hsp_ac]
        refine Entails.trans (Q := (azSpec.post rb_ac rb_az ∗ F_az) ∗ stkRest)
          (by dsimp only [stkRest]; sep_perm) ?_
        refine Entails.trans (sepConj_mono_left stkRest (haz_post rb_ac rb_az)) ?_
        dsimp only [stkRest]; sep_perm)
      (Reaches.pure_left fun hx0_az => ?_)
    have hrb_az : rb_az = { rb_az with
        sp := sp', x0 := 1#64, x20 := ptr, x21 := rb0.x21,
        x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25,
        x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28 } := by
      rw [AtomSep.MachineRegs.eta_eq rb_az, hf_az.sp_eq, hx0_az, hx20_az, hx21_az,
        hf_az.x22_eq, hf_az.x23_eq, hf_az.x24_eq, hf_az.x25_eq,
        hf_az.x26_eq, hf_az.x27_eq, hf_az.x28_eq]
    rw [hrb_az]
    sym_branch _hcbz_az
    sym_steps 3
    rw [hsp_back]
    dsimp only [sp']
    sym_stack_free
    unfold callocClearPost
    have hd8 := hf_az.d8_eq; have hd9 := hf_az.d9_eq; have hd10 := hf_az.d10_eq
    have hd11 := hf_az.d11_eq; have hd12 := hf_az.d12_eq; have hd13 := hf_az.d13_eq
    have hd14 := hf_az.d14_eq; have hd15 := hf_az.d15_eq
    sym_ret

/-! ## 3. Open-State & Closed `MallocngHeapPAt` / `MallocngHeapAt` Contracts (Strong `__malloc_allzerop`) -/

/-- Atom-level ID-exposing open-state `AbiCallOk` for `callocAtom` across the full slotted range
    `1 ≤ nmemb * sz < Pure.MMAP_THRESHOLD` (`1 .. 131,051`). -/
theorem calloc_slotted_open_id_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.atomAddr callocAtom.id) ctx
      (callocSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [callocSlottedOpenIdSpecAt, callocOpenIdSpecAt]
  let total := rb0.x0.toNat * rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := 1 ≤ total ∧ total < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
      Pure.mallocPhysCost total ≤ physBudget ∧ Pure.mallocSlotsCost total ≤ slotsBudget ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget ≤ maxHeapPhysInit vg ∧
      metaShiftGuardAt vg st 25)
    (by sep_frame) fun ⟨h1, hlt_mmap, hinv, hpcost, hscost, hcap, hmeta_guard⟩ => ?_
  have hlt64 : total < 2 ^ 64 := by
    unfold Pure.MMAP_THRESHOLD at hlt_mmap; omega
  have hcode_wrap : ctx ⊢ CodeAtomLoaded mallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  refine Reaches.mono_pre
    (show _ ⊢ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4928 ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget)
      by sep_frame) ?_
  refine step_calloc_prologue_00_to_20 hcode_calloc hsp0 h1 hlt64
    fun rb_20 hsp48 hf_20 hx21_20 hx0_20 hx19_20 => ?_
  let sp' := rb0.sp - 0x30#64
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub48_aligned16 hsp0 hsp48
  have hsp_20_al : rb_20.sp.toNat % 16 = 0 := by rw [hf_20.sp_eq]; exact hsp'_al
  have hx0_20_nat : rb_20.x0.toNat = total := by
    rw [hx0_20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  let mSpec := mallocImplSlottedOpenIdZeroSpecAt vg γ pl st retiredIds physBudget slotsBudget 4880 false
  have hm_frame : mSpec.FrameX30 :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hm_ok : AbiCallOk onExit (pl.symAddr "malloc") ctx mSpec :=
    malloc_wrap_sym_ok hpl hcode_wrap
      (libc_malloc_impl_slotted_zero_id_open_ok_at hpl deps hctx st retiredIds physBudget slotsBudget 4880 false (by decide))
  have hrel20 : relocSiteAt callocAtom.relocs 0x20 =
      some { offset := 0x20, kind := .call26, target := .sym "malloc" false, addend := 0 } := by
    decide +kernel
  have htgt20 : pl.callTarget callocAtom.id 0x20 (.sym "malloc" false) = pl.symAddr "malloc" := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hplExt.ven_calloc_malloc]; rfl
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb_20 ∗ StackBelow rb_20.sp 4880 ∗ mSpec.pre rb_20 ∗
      (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (sp' + 0x20#64) 16))
    (by
      dsimp only [mSpec, mallocImplSlottedOpenIdZeroSpecAt, mallocImplSlottedOpenIdSpecAt, callocStackFastSep]
      rw [hf_20.sp_eq, hx0_20_nat]
      have hp_m : 1 ≤ total ∧ total < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
          Pure.mallocPhysCost total ≤ physBudget ∧ Pure.mallocSlotsCost total ≤ slotsBudget ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            physBudget ≤ maxHeapPhysInit vg ∧
          metaShiftGuardAt vg st 25 :=
        ⟨h1, hlt_mmap, hinv, hpcost, hscost, hcap, hmeta_guard⟩
      sep_frame) ?_
  refine step_atom_call26_frameX30 hm_frame hcode_calloc hrel20
    (by decide) (by decide) rfl (by decide +kernel) (by decide)
    hsp_20_al (Nat.le_refl 4880) (by rw [htgt20]; exact hm_ok) fun rb_m hcs_m => ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x20 + 4#64 = 0x24#64 from rfl]
  have hf_m : CallocFrame rb0 rb_m := CallocFrame.of_call hf_20 hcs_m
  have hx21_m : rb_m.x21 = rb0.x21 := hcs_m.x21_eq.trans hx21_20
  have hx19_m : rb_m.x19 = BitVec.ofNat 64 total := hcs_m.x19_eq.trans hx19_20
  dsimp only [mSpec, mallocImplSlottedOpenIdZeroSpecAt]
  rw [hf_20.sp_eq, hx0_20_nat]
  conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun allocId => Reaches.exists_left fun st'' =>
    Reaches.exists_left fun physRem => Reaches.exists_left fun slotsRem =>
      Reaches.exists_left fun isZero => ?_
  let ptr := rb_m.x0
  refine Reaches.assert_pure
    (φ := ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + total ≤ USER_VA_LIMIT ∧
      ptr.toNat + total ≤ 2 ^ 64 ∧
      SlottedOpenIdStepAt vg false total physBudget slotsBudget st st'' allocId physRem slotsRem ∧
      (∀ {gPos idx off} (hgPos : gPos < st''.groups.length)
         (hidx : idx < (st''.groups[gPos]'hgPos).slots.length),
         (st''.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId total off →
         (st''.groups[gPos]'hgPos).sc < 48 ∧
         isTrimmedSingleMmapGroup (st''.groups[gPos]'hgPos) = isZero))
    (by dsimp only [ptr]; sep_frame)
    fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep_id, htrim_eq⟩ => ?_
  have hinv'' : Pure.MallocngStateInv st'' := hstep_id.1
  let azSpec := mallocAllzeropOpenSpecAt vg γ pl st'' retiredIds allocId ptr total physRem slotsRem
  have haz_ok : AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx azSpec :=
    malloc_allzerop_open_sym_ok_at hpl hplExt hcode_allzerop hsc_ro
      st'' retiredIds allocId ptr total physRem slotsRem
  let R_mid : SepProp :=
    MallocngBlockWithId γ allocId ptr total ∗
    ghostNatMapAuth γ st''.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st'' ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    brkOwn st''.brkStart st''.brkCur ∗ ErrnoOwn ∗
    protNoneRange st''.availMetaAreaBrk (4096 * st''.availMetaAreas) ∗
    sepList (metaAreaSep st''.secret) st''.metaAreas ∗
    sepList (freeMetaNodeSep st''.freeMetaRing) st''.freeMetaRing.zipIdx ∗
    physMem physRem ∗ vaSlotsAt vg slotsRem ∗
    sepList (groupSepAt vg) st''.groups
  let R_out : SepProp :=
    MallocngBlockWithId γ allocId ptr total ∗
    mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem
  have hpost_fold : ∀ retPc, callocClearPost rb0 4928 ptr total R_out retPc ⊢
      (⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 4928 ∗
        ∃ₛ (aid : Nat) (st_o : Pure.MallocngState) (pr sr : Nat),
          ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
            rb'.x0.toNat + total ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + total ≤ 2 ^ 64 ∧
            SlottedOpenIdStepAt vg false total physBudget slotsBudget st st_o aid pr sr⌝ ∗
          ptsTo rb'.x0 .full (List.replicate total 0#8) ∗
          MallocngBlockWithId γ aid rb'.x0 total ∗
          mmapOpenHeapSepAt vg γ pl st_o retiredIds pr sr) := by
    intro retPc
    dsimp only [callocClearPost, R_out]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine pure_sepConj_elim_left fun hx0' => ?_
    rw [hx0']
    refine Entails.trans ?_ (sepExists_intro _ allocId)
    refine Entails.trans ?_ (sepExists_intro _ st'')
    refine Entails.trans ?_ (sepExists_intro _ physRem)
    refine Entails.trans ?_ (sepExists_intro _ slotsRem)
    exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep_id⟩
      (Entails.of_eq (by ac_rfl))
  cases isZero
  · -- `isZero = false`: `__malloc_allzerop(ptr) = 0#64`, zero via `mal0_clear`.
    have hpre_24 :
        (ctx ∗ regsOwn rb_m ∗ StackBelow sp' 4880 ∗
          (⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + total ≤ USER_VA_LIMIT ∧
            ptr.toNat + total ≤ 2 ^ 64 ∧
            SlottedOpenIdStepAt vg false total physBudget slotsBudget st st'' allocId physRem slotsRem ∧
            (∀ {gPos idx off} (hgPos : gPos < st''.groups.length)
               (hidx : idx < (st''.groups[gPos]'hgPos).slots.length),
               (st''.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId total off →
               (st''.groups[gPos]'hgPos).sc < 48 ∧
               isTrimmedSingleMmapGroup (st''.groups[gPos]'hgPos) = false)⌝ ∗
            ptsToUninit ptr total ∗ MallocngBlockWithId γ allocId ptr total ∗
            mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem) ∗
          (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsToUninit (sp' + 0x20#64) 16)) ⊢
        (ctx ∗ regsOwn rb_m ∗ callocStackFastSep rb0 sp' 4880 ∗
          ptsToUninit ptr total ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) := by
      unfold callocStackFastSep mmapOpenHeapSepAt allocMetaStateSepAt
      dsimp only [R_mid]
      sep_frame
    refine Reaches.mono_pre (by simpa using hpre_24)
      (Reaches.mono_post hpost_fold
        (step_calloc_after_malloc_24_to_ret (azSpec := azSpec) (F_az := emp)
          (R_mid := R_mid) (R_out := R_out)
          hpl hcode_calloc hplExt.ndef_allzerop hplExt.ven_calloc_allzerop
          hplExt.ven_calloc_memset1 hplExt.ven_calloc_memset2 hmemset
          (mallocAllzeropOpenSpecAt_frameX30 vg γ pl st'' retiredIds allocId ptr total physRem slotsRem)
          rfl haz_ok hsp0 hsp48 hptr_nz hptr_64 hf_m hx21_m rfl hx19_m
          (fun rb_ac hx0_ac => by
            dsimp only [azSpec, mallocAllzeropOpenSpecAt, R_mid]
            unfold mmapOpenHeapSepAt allocMetaStateSepAt
            have hp_az : rb_ac.x0 = ptr ∧ Pure.MallocngStateInv st'' := ⟨hx0_ac, hinv''⟩
            sep_frame)
          (fun _rb_ac rb_az => by
            dsimp only [azSpec, mallocAllzeropOpenSpecAt, R_out]
            rw [sepConj_emp]
            refine sepExists_elim fun gPos => sepExists_elim fun hgPos =>
              sepExists_elim fun idx => sepExists_elim fun hidx => sepExists_elim fun off => ?_
            refine pure_sepConj_elim_left fun ⟨hsl, hx0_az⟩ => ?_
            obtain ⟨hsc48, htr_f⟩ := htrim_eq hgPos hidx hsl
            have hz : allzeropGroupResult (st''.groups[gPos]'hgPos) = 0#64 := by
              rw [allzeropGroupResult_eq_of_sc_lt48 hsc48, htr_f]; rfl
            exact pure_sepConj_intro_left (hx0_az.trans hz) Entails.rfl)))
  · -- `isZero = true`: freshly `mmap`-ed trimmed single-slot group, `__malloc_allzerop(ptr) = 1#64`.
    have hpre_24 :
        (ctx ∗ regsOwn rb_m ∗ StackBelow sp' 4880 ∗
          (⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + total ≤ USER_VA_LIMIT ∧
            ptr.toNat + total ≤ 2 ^ 64 ∧
            SlottedOpenIdStepAt vg false total physBudget slotsBudget st st'' allocId physRem slotsRem ∧
            (∀ {gPos idx off} (hgPos : gPos < st''.groups.length)
               (hidx : idx < (st''.groups[gPos]'hgPos).slots.length),
               (st''.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId total off →
               (st''.groups[gPos]'hgPos).sc < 48 ∧
               isTrimmedSingleMmapGroup (st''.groups[gPos]'hgPos) = true)⌝ ∗
            ptsTo ptr .full (List.replicate total 0#8) ∗ MallocngBlockWithId γ allocId ptr total ∗
            mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem) ∗
          (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsToUninit (sp' + 0x20#64) 16)) ⊢
        (ctx ∗ regsOwn rb_m ∗ callocStackFastSep rb0 sp' 4880 ∗
          ptsTo ptr .full (List.replicate total 0#8) ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) := by
      unfold callocStackFastSep mmapOpenHeapSepAt allocMetaStateSepAt
      dsimp only [R_mid]
      sep_frame
    refine Reaches.mono_pre (by simpa using hpre_24)
      (Reaches.mono_post hpost_fold
        (step_calloc_after_malloc_24_to_ret_allzerop1 (azSpec := azSpec) (F_az := emp)
          (R_mid := R_mid) (R_out := R_out)
          hpl hcode_calloc hplExt.ndef_allzerop hplExt.ven_calloc_allzerop
          (mallocAllzeropOpenSpecAt_frameX30 vg γ pl st'' retiredIds allocId ptr total physRem slotsRem)
          rfl haz_ok hsp0 hsp48 hptr_nz hf_m hx21_m rfl hx19_m
          (fun rb_ac hx0_ac => by
            dsimp only [azSpec, mallocAllzeropOpenSpecAt, R_mid]
            unfold mmapOpenHeapSepAt allocMetaStateSepAt
            have hp_az : rb_ac.x0 = ptr ∧ Pure.MallocngStateInv st'' := ⟨hx0_ac, hinv''⟩
            sep_frame)
          (fun _rb_ac rb_az => by
            dsimp only [azSpec, mallocAllzeropOpenSpecAt, R_out]
            rw [sepConj_emp]
            refine sepExists_elim fun gPos => sepExists_elim fun hgPos =>
              sepExists_elim fun idx => sepExists_elim fun hidx => sepExists_elim fun off => ?_
            refine pure_sepConj_elim_left fun ⟨hsl, hx0_az⟩ => ?_
            obtain ⟨hsc48, htr_t⟩ := htrim_eq hgPos hidx hsl
            have h1z : allzeropGroupResult (st''.groups[gPos]'hgPos) = 1#64 := by
              rw [allzeropGroupResult_eq_of_sc_lt48 hsc48, htr_t]; rfl
            exact pure_sepConj_intro_left (hx0_az.trans h1z) Entails.rfl)))

/-- Symbol-level ID-exposing open-state `AbiCallOk` for `calloc` across the full slotted range
    `1 ≤ nmemb * sz < Pure.MMAP_THRESHOLD` (`1 .. 131,051`). -/
theorem calloc_slotted_open_id_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928) := by
  rw [hplExt.sym_calloc]
  exact calloc_slotted_open_id_atom_ok_at hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset
    st retiredIds physBudget slotsBudget

/-- Symbol-level open-state `AbiCallOk` for `calloc` across the full slotted range
    `1 ≤ nmemb * sz < Pure.MMAP_THRESHOLD` at `vg`. -/
theorem calloc_slotted_open_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocSlottedOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928) := by
  have hid := calloc_slotted_open_id_sym_ok_at (vg := vg) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset
    st retiredIds physBudget slotsBudget
  refine AbiCallOk.conseq
    (spec := callocSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928)
    (spec' := callocSlottedOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun rb rb' => ?_) hid
  dsimp only [callocSlottedOpenIdSpecAt, callocSlottedOpenSpecAt, callocOpenIdSpecAt, callocOpenSpecAt]
  refine sepExists_elim fun allocId => sepExists_elim fun st'' =>
    sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
  refine pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64, hstep_id⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ st'')
  refine Entails.trans ?_ (sepExists_intro _ physRem)
  refine Entails.trans ?_ (sepExists_intro _ slotsRem)
  exact pure_sepConj_intro_left ⟨hnz, h16, hva, h64, hstep_id.to_step⟩
    (sepConj_mono_right _ (sepConj_mono_left _ (MallocngBlockWithId_to_block (allocId := allocId))))

/-- Closed `MallocngHeapPAt vg P → MallocngHeapPAt vg Q` contract for `calloc` across the full
    slotted range `1 ≤ nmemb * sz ≤ Pure.MMAP_THRESHOLD - 1` (`1 .. 131,051`). -/
theorem calloc_slotted_pq_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) (Pure.MMAP_THRESHOLD - 1) physAvail slotsAvail 4928) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [callocStepSpec, callocNonOomSpec]
  let total := rb0.x0.toNat * rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := 1 ≤ total ∧ total ≤ Pure.MMAP_THRESHOLD - 1 ∧
      Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail)
    (by sep_frame) fun ⟨h1, hmax, hpcost, hscost⟩ => ?_
  have hlt_mmap : total < Pure.MMAP_THRESHOLD := by
    unfold Pure.MMAP_THRESHOLD at hmax ⊢; omega
  conv => arg 3; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hopen := calloc_slotted_open_sym_ok_at (vg := vg) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset
    st retiredIds (physAvail + pe) (slotsAvail + se) rb0 4928 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [callocSlottedOpenSpecAt, callocSlottedOpenIdSpecAt]
    unfold mmapOpenHeapSepAt allocMetaStateSepAt
    have hp_in : 1 ≤ total ∧ total < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
        Pure.mallocPhysCost total ≤ physAvail + pe ∧ Pure.mallocSlotsCost total ≤ slotsAvail + se ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          (physAvail + pe) ≤ maxHeapPhysInit vg ∧
        metaShiftGuardAt vg st 25 :=
      ⟨h1, hlt_mmap, hinv, by omega, by omega, by omega, hmeta_guard st pe se hinv hcap hP⟩
    sep_frame
  · intro retPc
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [callocSlottedOpenSpecAt, callocOpenSpecAt]
    refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
    refine pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64, hstep⟩ => ?_
    have ⟨hinv'', hcap'', _, _, sc, _, _, _, _, hsc48, hchoice, _, hextra, _, _, _⟩ := hstep
    have ⟨hpb_rem, hsb_rem, _⟩ := hextra.2.2.2.2.2.2
    have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost h1 hlt_mmap hsc48 hchoice.to_or
    have hneed_s := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc total hlt_mmap
    dsimp only [total] at hpcost hscost hneed_p hneed_s
    let pa' := physAvail - Pure.mallocPhysCost (rb0.x0.toNat * rb0.x1.toNat)
    let sa' := slotsAvail - Pure.mallocSlotsCost (rb0.x0.toNat * rb0.x1.toNat)
    have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
    have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
    have hQ'' := hslot st st'' pe se total physRem slotsRem h1 hlt_mmap hpcost hscost hinv hcap hP hstep
    have hfold : mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem ⊢
        MallocngHeapPAt vg Q γ pl pa' sa' := by
      rw [← hp_eq, ← hs_eq]
      exact mmapOpenHeapSepAt_to_heapPAt hinv'' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap'') hQ''
    refine pure_sepConj_intro_left ⟨hnz, h16, hva, h64⟩ ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ hfold)

/-- Granularity-generic (`vg : VaGranularity`) closed `calloc` contract over `MallocngHeapAt vg γ pl`
    covering the full slotted range `1 ≤ nmemb * sz ≤ Pure.MMAP_THRESHOLD - 1`. -/
theorem calloc_slotted_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ)
        (Pure.MMAP_THRESHOLD - 1) physAvail slotsAvail 4928) := by
  have h0 := calloc_slotted_pq_sym_ok_at
    (vg := vg) (P := fun _ _ _ _ _ => True) (Q := fun _ _ _ _ _ => True) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun st pe _ hinv hcap _ => hmeta_guard st pe hinv hcap)
  rw [MallocngHeapPAt_true_fn_eq vg γ pl, callocStepSpec_self] at h0
  exact h0

/-- Atom-level ID-exposing open-state `AbiCallOk` for `callocAtom` (`1 ≤ nmemb * sz ≤ CALLOC_ALLZEROP_ZERO_MAX`). -/
theorem calloc_open_id_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.atomAddr callocAtom.id) ctx
      (callocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928) := by
  refine AbiCallOk.conseq
    (spec := callocSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928)
    (spec' := callocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
    (calloc_slotted_open_id_atom_ok_at hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset
      st retiredIds physBudget slotsBudget)
  dsimp only [callocSlottedOpenIdSpecAt, callocOpenIdSpecAt]
  refine pure_sepConj_elim_left fun ⟨h1, hmax, hinv, hpc, hsc, hcap, hmg⟩ => ?_
  have hlt : rb.x0.toNat * rb.x1.toNat < Pure.MMAP_THRESHOLD := by
    unfold CALLOC_ALLZEROP_ZERO_MAX at hmax; unfold Pure.MMAP_THRESHOLD; omega
  exact pure_sepConj_intro_left ⟨h1, hlt, hinv, hpc, hsc, hcap, hmg⟩ Entails.rfl

/-- Symbol-level ID-exposing open-state `AbiCallOk` for `calloc` (`1 ≤ nmemb * sz ≤ CALLOC_ALLZEROP_ZERO_MAX`). -/
theorem calloc_open_id_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928) := by
  rw [hplExt.sym_calloc]
  exact calloc_open_id_atom_ok_at hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset
    st retiredIds physBudget slotsBudget

/-- Symbol-level open-state `AbiCallOk` for `calloc` (`1 ≤ nmemb * sz ≤ CALLOC_ALLZEROP_ZERO_MAX`) at `vg`. -/
theorem calloc_open_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget 4928) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  have hid := calloc_open_id_sym_ok_at (vg := vg) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset st retiredIds physBudget slotsBudget
    rb0 4928 hsp0 (Nat.le_refl _)
  refine Reaches.mono_post ?_ hid
  intro retPc
  refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  dsimp only [callocOpenIdSpecAt, callocOpenSpecAt]
  refine sepExists_elim fun allocId => sepExists_elim fun st'' =>
    sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
  refine pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64, hstep_id⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ st'')
  refine Entails.trans ?_ (sepExists_intro _ physRem)
  refine Entails.trans ?_ (sepExists_intro _ slotsRem)
  exact pure_sepConj_intro_left ⟨hnz, h16, hva, h64, hstep_id.to_step⟩
    (sepConj_mono_right _ (sepConj_mono_left _ (MallocngBlockWithId_to_block (allocId := allocId))))

/-- Closed `MallocngHeapPAt vg P → MallocngHeapPAt vg Q` contract for `calloc`
    (`1 ≤ nmemb * sz ≤ CALLOC_ALLZEROP_ZERO_MAX`, covering `.gib2` and `.gib64`). -/
theorem calloc_pq_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req ≤ CALLOC_ALLZEROP_ZERO_MAX →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) CALLOC_ALLZEROP_ZERO_MAX physAvail slotsAvail 4928) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [callocStepSpec, callocNonOomSpec]
  let total := rb0.x0.toNat * rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := 1 ≤ total ∧ total ≤ CALLOC_ALLZEROP_ZERO_MAX ∧
      Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail)
    (by sep_frame) fun ⟨h1, hmax, hpcost, hscost⟩ => ?_
  have hlt_mmap : total < Pure.MMAP_THRESHOLD := by
    unfold CALLOC_ALLZEROP_ZERO_MAX at hmax; unfold Pure.MMAP_THRESHOLD; omega
  conv => arg 3; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hopen := calloc_open_sym_ok_at (vg := vg) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset
    st retiredIds (physAvail + pe) (slotsAvail + se) rb0 4928 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [callocOpenSpecAt, callocOpenIdSpecAt]
    unfold mmapOpenHeapSepAt allocMetaStateSepAt
    have hp_in : 1 ≤ total ∧ total ≤ CALLOC_ALLZEROP_ZERO_MAX ∧ Pure.MallocngStateInv st ∧
        Pure.mallocPhysCost total ≤ physAvail + pe ∧ Pure.mallocSlotsCost total ≤ slotsAvail + se ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          (physAvail + pe) ≤ maxHeapPhysInit vg ∧
        metaShiftGuardAt vg st 25 :=
      ⟨h1, hmax, hinv, by omega, by omega, by omega, hmeta_guard st pe se hinv hcap hP⟩
    sep_frame
  · intro retPc
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [callocOpenSpecAt]
    refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
    refine pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64, hstep⟩ => ?_
    have ⟨hinv'', hcap'', _, _, sc, _, _, _, _, hsc48, hchoice, _, hextra, _, _, _⟩ := hstep
    have ⟨hpb_rem, hsb_rem, _⟩ := hextra.2.2.2.2.2.2
    have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost h1 hlt_mmap hsc48 hchoice.to_or
    have hneed_s := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc total hlt_mmap
    dsimp only [total] at hpcost hscost hneed_p hneed_s
    let pa' := physAvail - Pure.mallocPhysCost (rb0.x0.toNat * rb0.x1.toNat)
    let sa' := slotsAvail - Pure.mallocSlotsCost (rb0.x0.toNat * rb0.x1.toNat)
    have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
    have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
    have hQ'' := hslot st st'' pe se total physRem slotsRem h1 hmax hpcost hscost hinv hcap hP hstep
    have hfold : mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem ⊢
        MallocngHeapPAt vg Q γ pl pa' sa' := by
      rw [← hp_eq, ← hs_eq]
      exact mmapOpenHeapSepAt_to_heapPAt hinv'' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap'') hQ''
    refine pure_sepConj_intro_left ⟨hnz, h16, hva, h64⟩ ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ hfold)

/-- Granularity-generic (`vg : VaGranularity`, covering `.gib2` and `.gib64`) closed `calloc`
    contract over `MallocngHeapAt vg γ pl` (`1 ≤ nmemb * sz ≤ CALLOC_ALLZEROP_ZERO_MAX`). -/
theorem calloc_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ)
        CALLOC_ALLZEROP_ZERO_MAX physAvail slotsAvail 4928) := by
  have h0 := calloc_pq_sym_ok_at
    (vg := vg) (P := fun _ _ _ _ _ => True) (Q := fun _ _ _ _ _ => True) (γ := γ)
    hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun st pe _ hinv hcap _ => hmeta_guard st pe hinv hcap)
  rw [MallocngHeapPAt_true_fn_eq vg γ pl, callocStepSpec_self] at h0
  exact h0

/-- Alias for `calloc_sym_ok_at` (`vg : VaGranularity`, covering `.gib2` and `.gib64`). -/
abbrev calloc_ok_at := @calloc_sym_ok_at

/-- `.gib64` symbol-level `@[fn_spec "calloc"]` contract (`callocNonOomSpec`, `stackNeed := 4928`). -/
@[fn_spec "calloc"]
theorem calloc_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ)
        CALLOC_ALLZEROP_ZERO_MAX physAvail slotsAvail 4928) := by
  simpa only [MallocngHeapAt_gib64] using
    calloc_sym_ok_at (vg := .gib64) hpl hplExt deps.toAtGib64 hctx
      hcode_calloc hcode_allzerop hmemset physAvail slotsAvail

/-- Alias for `calloc_sym_ok` (`.gib64`). -/
abbrev calloc_ok := @calloc_sym_ok

/-! ## 4. Full-Range (`1 ≤ nmemb * sz ≤ MAX_MALLOC_REQ`) Contracts with Weak `allzerop` Stub -/

/-- Full-range (`1 ≤ nmemb * sz ≤ Pure.MAX_MALLOC_REQ`) `MallocngHeapPAt vg P → Q` contract when
    `__malloc_allzerop` resolves to the weak stub `mallocng_calloc_malloc_allzeropAtom`. -/
theorem calloc_weak_stub_pq_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hsym_calloc : pl.symAddr "calloc" = pl.atomAddr callocAtom.id)
    (hsym_allzerop :
      pl.symAddr "__malloc_allzerop" = pl.atomAddr mallocng_calloc_malloc_allzeropAtom.id)
    (hndef_allzerop : pl.undefWeak "__malloc_allzerop" = false)
    (hven_malloc : pl.veneerAt callocAtom.id 0x20 = none)
    (hven_memset1 : pl.veneerAt callocAtom.id 0x58 = none)
    (hven_allzerop : pl.veneerAt callocAtom.id 0xac = none)
    (hven_memset2 : pl.veneerAt callocAtom.id 0xdc = none)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_weak_az : ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      Mmap63OpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st' newG physRem slotsRem →
      Q st' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (req : Nat) (st : Pure.MallocngState) (pe se : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) (maxMallocReqAt vg) physAvail slotsAvail 4928) := by
  rw [hsym_calloc]
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [callocStepSpec, callocNonOomSpec]
  let total := rb0.x0.toNat * rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := 1 ≤ total ∧ total ≤ maxMallocReqAt vg ∧
      Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail)
    (by sep_frame) fun ⟨h1, hmax, hpcost, hscost⟩ => ?_
  have hmax_top : total ≤ Pure.MAX_MALLOC_REQ := Nat.le_trans hmax (maxMallocReqAt_le vg)
  have hlt64 : total < 2 ^ 64 := by
    have : Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
    omega
  refine Reaches.mono_pre
    (show (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4928 ∗
        (⌜1 ≤ total ∧ total ≤ maxMallocReqAt vg ∧
          Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail⌝ ∗
          MallocngHeapPAt vg P γ pl physAvail slotsAvail)) ⊢
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4928 ∗
        MallocngHeapPAt vg P γ pl physAvail slotsAvail)
      by sep_frame) ?_
  refine step_calloc_prologue_00_to_20 hcode_calloc hsp0 h1 hlt64
    fun rb_20 hsp48 hf_20 hx21_20 hx0_20 hx19_20 => ?_
  let sp' := rb0.sp - 0x30#64
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub48_aligned16 hsp0 hsp48
  have hsp_20_al : rb_20.sp.toNat % 16 = 0 := by rw [hf_20.sp_eq]; exact hsp'_al
  have hx0_20_nat : rb_20.x0.toNat = total := by
    rw [hx0_20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  let mSpec := mallocStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
    (MallocngBlock γ) physAvail slotsAvail 4880
  have hm_frame : mSpec.FrameX30 :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hm_ok : AbiCallOk onExit (pl.symAddr "malloc") ctx mSpec :=
    malloc_pq_sym_ok_at hpl deps hctx physAvail slotsAvail hslot hmmap hmeta_guard hva_guard
  have hrel20 : relocSiteAt callocAtom.relocs 0x20 =
      some { offset := 0x20, kind := .call26, target := .sym "malloc" false, addend := 0 } := by
    decide +kernel
  have htgt20 : pl.callTarget callocAtom.id 0x20 (.sym "malloc" false) = pl.symAddr "malloc" := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_malloc]; rfl
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb_20 ∗ StackBelow rb_20.sp 4880 ∗ mSpec.pre rb_20 ∗
      (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (sp' + 0x20#64) 16))
    (by
      dsimp only [mSpec, mallocStepSpecAt, mallocNonOomSpecAt, callocStackFastSep]
      rw [hf_20.sp_eq, hx0_20_nat]
      have hp_m : 1 ≤ total ∧ total ≤ maxMallocReqAt vg ∧
          Pure.mallocPhysCost total ≤ physAvail ∧ Pure.mallocSlotsCost total ≤ slotsAvail :=
        ⟨h1, hmax, hpcost, hscost⟩
      sep_frame) ?_
  refine step_atom_call26_frameX30 hm_frame hcode_calloc hrel20
    (by decide) (by decide) rfl (by decide +kernel) (by decide)
    hsp_20_al (Nat.le_refl 4880) (by rw [htgt20]; exact hm_ok) fun rb_m hcs_m => ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x20 + 4#64 = 0x24#64 from rfl]
  have hf_m : CallocFrame rb0 rb_m := CallocFrame.of_call hf_20 hcs_m
  have hx21_m : rb_m.x21 = rb0.x21 := hcs_m.x21_eq.trans hx21_20
  have hx19_m : rb_m.x19 = BitVec.ofNat 64 total := hcs_m.x19_eq.trans hx19_20
  dsimp only [mSpec, mallocStepSpecAt, mallocNonOomSpecAt, mallocNonOomSpec]
  rw [hf_20.sp_eq, hx0_20_nat]
  let ptr := rb_m.x0
  let pa' := physAvail - Pure.mallocPhysCost total
  let sa' := slotsAvail - Pure.mallocSlotsCost total
  refine Reaches.assert_pure
    (φ := ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + total ≤ USER_VA_LIMIT ∧
      ptr.toNat + total ≤ 2 ^ 64)
    (by dsimp only [ptr]; sep_frame)
    fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ => ?_
  conv => arg 3; unfold MallocngHeapPAt; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun stQ => Reaches.exists_left fun peQ =>
    Reaches.exists_left fun seQ => Reaches.exists_left fun retiredIdsQ => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv stQ ∧
      4096 * stQ.metaAreas.length + (stQ.groups.map Pure.GroupDesc.physBytes).sum +
        pa' + peQ ≤ maxHeapPhysInit vg ∧
      Q stQ pa' peQ sa' seQ)
    (by sep_frame) fun ⟨hinvQ, hcapQ, hQ⟩ => ?_
  let azSpec := mallocAllzeropZeroSpec (MallocngHeapPAt vg Q γ pl) (MallocngBlock γ) ptr total pa' sa'
  have haz_ok : AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx azSpec :=
    mallocng_calloc_malloc_allzerop_sym_ok (MallocngHeapPAt vg Q γ pl) (MallocngBlock γ)
      ptr total pa' sa' hsym_allzerop hcode_weak_az
  let R_mid : SepProp :=
    MallocngBlock γ ptr total ∗
    ghostNatMapAuth γ stQ.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIdsQ ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) stQ ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    brkOwn stQ.brkStart stQ.brkCur ∗ ErrnoOwn ∗
    protNoneRange stQ.availMetaAreaBrk (4096 * stQ.availMetaAreas) ∗
    sepList (metaAreaSep stQ.secret) stQ.metaAreas ∗
    sepList (freeMetaNodeSep stQ.freeMetaRing) stQ.freeMetaRing.zipIdx ∗
    sepList (groupSepAt vg) stQ.groups ∗
    physMem (pa' + peQ) ∗ vaSlotsAt vg (sa' + seQ)
  let R_out : SepProp :=
    MallocngBlock γ ptr total ∗ MallocngHeapPAt vg Q γ pl pa' sa'
  have hpre_24 :
      (ctx ∗ regsOwn rb_m ∗ StackBelow sp' 4880 ∗
        (⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + total ≤ USER_VA_LIMIT ∧
          ptr.toNat + total ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr total ∗ MallocngBlock γ ptr total ∗
          (⌜Pure.MallocngStateInv stQ ∧
            4096 * stQ.metaAreas.length + (stQ.groups.map Pure.GroupDesc.physBytes).sum +
              pa' + peQ ≤ maxHeapPhysInit vg ∧
            Q stQ pa' peQ sa' seQ⌝ ∗
            ghostNatMapAuth γ stQ.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIdsQ ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) stQ ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn stQ.brkStart stQ.brkCur ∗ ErrnoOwn ∗
            protNoneRange stQ.availMetaAreaBrk (4096 * stQ.availMetaAreas) ∗
            sepList (metaAreaSep stQ.secret) stQ.metaAreas ∗
            sepList (freeMetaNodeSep stQ.freeMetaRing) stQ.freeMetaRing.zipIdx ∗
            sepList (groupSepAt vg) stQ.groups ∗
            physMem (pa' + peQ) ∗ vaSlotsAt vg (sa' + seQ))) ∗
        (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsToUninit (sp' + 0x20#64) 16)) ⊢
      (ctx ∗ regsOwn rb_m ∗ callocStackFastSep rb0 sp' 4880 ∗
        ptsToUninit ptr total ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) := by
    unfold callocStackFastSep
    dsimp only [R_mid]
    sep_frame
  refine Reaches.mono_pre hpre_24
    (Reaches.mono_post ?_
      (step_calloc_after_malloc_24_to_ret (azSpec := azSpec) (F_az := emp)
        (R_mid := R_mid) (R_out := R_out)
        hpl hcode_calloc hndef_allzerop hven_allzerop hven_memset1 hven_memset2 hmemset
        (mallocAllzeropZeroSpec_frameX30 (MallocngHeapPAt vg Q γ pl) (MallocngBlock γ) ptr total pa' sa')
        rfl haz_ok hsp0 hsp48 hptr_nz hptr_64 hf_m hx21_m rfl hx19_m
        (fun rb_ac hx0_ac => by
          dsimp only [azSpec, mallocAllzeropZeroSpec, R_mid]
          rw [sepConj_emp]
          have hfoldQ :
              (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
                ghostNatMapAuth γ stQ.allocTable ∗
                sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIdsQ ∗
                mallocCtxSep (pl.atomAddr malloc_contextAtom.id) stQ ∗
                ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
                brkOwn stQ.brkStart stQ.brkCur ∗ ErrnoOwn ∗
                protNoneRange stQ.availMetaAreaBrk (4096 * stQ.availMetaAreas) ∗
                sepList (metaAreaSep stQ.secret) stQ.metaAreas ∗
                sepList (freeMetaNodeSep stQ.freeMetaRing) stQ.freeMetaRing.zipIdx ∗
                sepList (groupSepAt vg) stQ.groups ∗
                physMem (pa' + peQ) ∗ vaSlotsAt vg (sa' + seQ)) ⊢
              MallocngHeapPAt vg Q γ pl pa' sa' := by
            refine Entails.trans ?_ (mmapOpenHeapSepAt_to_heapPAt (retiredIds := retiredIdsQ) hinvQ hcapQ hQ)
            unfold mmapOpenHeapSepAt allocMetaStateSepAt
            sep_frame
          refine Entails.trans ?_
            (pure_sepConj_intro_left hx0_ac (sepConj_mono_right _ hfoldQ))
          exact Entails.of_eq (by ac_rfl))
        (fun _rb_ac _rb_az => by
          dsimp only [azSpec, mallocAllzeropZeroSpec, R_out]
          rw [sepConj_emp]
          exact Entails.rfl)))
  intro retPc
  dsimp only [callocClearPost, R_out]
  refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  refine pure_sepConj_elim_left fun hx0' => ?_
  rw [hx0']
  exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ (Entails.of_eq (by ac_rfl))

/-- Granularity-generic (`vg : VaGranularity`) full-range (`1 ≤ nmemb * sz ≤ Pure.MAX_MALLOC_REQ`)
    `calloc` contract when linked with weak `mallocng_calloc_malloc_allzeropAtom`. -/
theorem calloc_weak_stub_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hsym_calloc : pl.symAddr "calloc" = pl.atomAddr callocAtom.id)
    (hsym_allzerop :
      pl.symAddr "__malloc_allzerop" = pl.atomAddr mallocng_calloc_malloc_allzeropAtom.id)
    (hndef_allzerop : pl.undefWeak "__malloc_allzerop" = false)
    (hven_malloc : pl.veneerAt callocAtom.id 0x20 = none)
    (hven_memset1 : pl.veneerAt callocAtom.id 0x58 = none)
    (hven_allzerop : pl.veneerAt callocAtom.id 0xac = none)
    (hven_memset2 : pl.veneerAt callocAtom.id 0xdc = none)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_weak_az : ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (req : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) slotsAvail := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ)
        (maxMallocReqAt vg) physAvail slotsAvail 4928) := by
  have h0 := calloc_weak_stub_pq_sym_ok_at
    (vg := vg) (P := fun _ _ _ _ _ => True) (Q := fun _ _ _ _ _ => True) (γ := γ)
    hpl hsym_calloc hsym_allzerop hndef_allzerop hven_malloc hven_memset1 hven_allzerop hven_memset2
    deps hctx hcode_calloc hcode_weak_az hmemset physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun st pe _ hinv hcap _ => hmeta_guard st pe hinv hcap)
    (fun req _ _ _ hge hhi hpc hsc _ _ _ =>
      largeVaReserveGuardAt_mono (hva_guard req hge hhi hpc hsc) (Nat.le_refl _) (Nat.le_add_right _ _))
  rw [MallocngHeapPAt_true_fn_eq vg γ pl, callocStepSpec_self] at h0
  exact h0

/-- `.gib64` full-range (`1 ≤ nmemb * sz ≤ Pure.MAX_MALLOC_REQ`) `calloc` contract when linked
    with weak `mallocng_calloc_malloc_allzeropAtom`. -/
theorem calloc_weak_stub_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hsym_calloc : pl.symAddr "calloc" = pl.atomAddr callocAtom.id)
    (hsym_allzerop :
      pl.symAddr "__malloc_allzerop" = pl.atomAddr mallocng_calloc_malloc_allzeropAtom.id)
    (hndef_allzerop : pl.undefWeak "__malloc_allzerop" = false)
    (hven_malloc : pl.veneerAt callocAtom.id 0x20 = none)
    (hven_memset1 : pl.veneerAt callocAtom.id 0x58 = none)
    (hven_allzerop : pl.veneerAt callocAtom.id 0xac = none)
    (hven_memset2 : pl.veneerAt callocAtom.id 0xdc = none)
    (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_weak_az : ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ)
        Pure.MAX_MALLOC_REQ physAvail slotsAvail 4928) := by
  simpa only [MallocngHeapAt_gib64, maxMallocReqAt_gib64] using
    calloc_weak_stub_ok_at (vg := .gib64) hpl hsym_calloc hsym_allzerop hndef_allzerop
      hven_malloc hven_memset1 hven_allzerop hven_memset2
      deps.toAtGib64 hctx hcode_calloc hcode_weak_az hmemset physAvail slotsAvail

end VerifiedLibraries.Mallocng

end
