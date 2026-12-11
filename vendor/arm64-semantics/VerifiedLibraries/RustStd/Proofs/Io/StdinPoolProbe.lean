/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Io.StdinPoolBase
public import VerifiedLibraries.RustStd.Proofs.Io.ProbeRead

/-!
# Step-Indexed `RawVec` Fresh Reserve & `small_probe_read` (`VerifiedLibraries.RustStd.Proofs.Io.StdinPoolProbe`)

Generalizes `finish_grow` (both step-indexed fresh allocation `initHeap k → initHeap (k + 1)` and
generic-`heap` reallocation), `do_reserve_and_handle` (`u8` fresh step `initHeap k → initHeap (k + 1)`),
and `small_probe_read::<Stdin>` (`initHeap k → initHeap (k + 1)` on non-empty `stdin`) so
`Stdin::read_to_end` pool initialization can advance `initHeap 1 → initHeap 2` without duplicating
`MallocngIface`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-! ## 1. Step-Indexed `RawVecInner::finish_grow` (Fresh) & Generic-Heap Realloc -/

/-- Non-OOM fresh-allocation contract for `RawVecInner::finish_grow` when `old_cap = 0`,
    advancing `initHeap k` to `initHeap (k + 1)`. -/
def finishGrowFreshStepSpec (initHeap : Nat → Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (k physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 = 0#64 ∧
      1 ≤ newReq ∧
      newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      Mallocng.Pure.mallocPhysCost newReq ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗
    initHeap k physAvail slotsAvail
  post := fun rb rb' =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsToUninit newPtr newReq ∗
    block newPtr newReq ∗
    initHeap (k + 1) (physAvail - Mallocng.Pure.mallocPhysCost newReq)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost newReq)

#derive_abi_frames finishGrowFreshStepSpec

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocInitStepSpec_frameX16 rdlAllocInitStepSpec_frameX30
  rdlReallocGrowSpec_frameX16 rdlReallocGrowSpec_frameX30
  finishGrowFreshStepSpec_frameX16 finishGrowFreshStepSpec_frameX30
  muslStdinReadSpec_frameX16 muslStdinReadSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

private theorem max_malloc_req_lt_pow64_step : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by
  dsimp [Mallocng.Pure.MAX_MALLOC_REQ]; omega

private theorem umulh_eq_zero_of_le_max_step {a b : BitVec 64}
    (h : a.toNat * b.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) = 0#64 := by
  have hlt64 : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h max_malloc_req_lt_pow64_step
  apply BitVec.eq_of_toNat_eq
  have ha : (a.zeroExtend 128).toNat = a.toNat := by have := a.isLt; simp; omega
  have hb : (b.zeroExtend 128).toNat = b.toNat := by have := b.isLt; simp; omega
  have hprod : (a.zeroExtend 128 * b.zeroExtend 128).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, ha, hb, Nat.mod_eq_of_lt (by omega)]
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hprod]; omega

private theorem mul_eq_ofNat_of_le_max_step {a b : BitVec 64}
    (h : a.toNat * b.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    a * b = BitVec.ofNat 64 (a.toNat * b.toNat) := by
  have hlt64 : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h max_malloc_req_lt_pow64_step
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]

private theorem mul_toNat_of_le_max_step {a b : BitVec 64}
    (h : a.toNat * b.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (a * b).toNat = a.toNat * b.toNat := by
  have hlt64 : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h max_malloc_req_lt_pow64_step
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt64]

private theorem not_isize_max_sub_align_lt_step {sz align : BitVec 64}
    (hsz : sz.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ) (ha : align.toNat ≤ 16) :
    ¬ (0x8000000000000000#64 - align < sz) := by
  rw [BitVec.lt_def]
  have hsz62 : sz.toNat ≤ 2 ^ 62 := by dsimp [Mallocng.Pure.MAX_MALLOC_REQ] at hsz; omega
  have hle := Pure.size_le_isize_max_sub_align hsz62 ha
  have hofNat : BitVec.ofNat 64 align.toNat = align := by simp
  rw [hofNat] at hle; omega

private theorem reaches_contradict_false_step {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

theorem finish_grow_fresh_step_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (initHeap : Nat → Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (k physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded finishGrowAtom pl)
    (hven_shim : pl.veneerAt finishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt finishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap block k physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr finishGrowAtom.id) ctx
      (finishGrowFreshStepSpec initHeap block outPtr k physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [finishGrowFreshStepSpec]
  have hpure_front :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + allocStackNeed) ∗
        (⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
          1 ≤ rb.x5.toNat * rb.x3.toNat ∧
          rb.x5.toNat * rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
          Mallocng.Pure.mallocPhysCost (rb.x5.toNat * rb.x3.toNat) ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost (rb.x5.toNat * rb.x3.toNat) ≤ slotsAvail⌝ ∗
        ptsToUninit outPtr 24 ∗ initHeap k physAvail slotsAvail)) =
      (⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
          1 ≤ rb.x5.toNat * rb.x3.toNat ∧
          rb.x5.toNat * rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
          Mallocng.Pure.mallocPhysCost (rb.x5.toNat * rb.x3.toNat) ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost (rb.x5.toNat * rb.x3.toNat) ≤ slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + allocStackNeed) ∗
          ptsToUninit outPtr 24 ∗ initHeap k physAvail slotsAvail)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left
    fun ⟨hx0, hout24, hx1, hnew1, hnewMax, halign16, halignNew, hphys, hslots⟩ => ?_
  subst hx0
  have humulh := umulh_eq_zero_of_le_max_step hnewMax
  have hmul_toNat := mul_toNat_of_le_max_step hnewMax
  have hmul_eq := mul_eq_ofNat_of_le_max_step hnewMax
  sym_stack_alloc 48
  sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps
    sym_branch hbr_isize
    · exfalso; simp at hbr_isize
      exact not_isize_max_sub_align_lt_step (by rw [hmul_toNat]; exact hnewMax) halign16 hbr_isize
    · sym_branch hbr_old0
      · sym_branch hbr_new0
        · exfalso; simp at hbr_new0; rw [hbr_new0] at hmul_toNat
          change 0 = rb.x5.toNat * rb.x3.toNat at hmul_toNat; omega
        · sym_call hshim
          sym_steps
          have hpure_alloc :
              1 ≤ (rb.x5 * rb.x3).toNat ∧
                (rb.x5 * rb.x3).toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
                rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ (rb.x5 * rb.x3).toNat ∧
                Mallocng.Pure.mallocPhysCost (rb.x5 * rb.x3).toNat ≤ physAvail ∧
                Mallocng.Pure.mallocSlotsCost (rb.x5 * rb.x3).toNat ≤ slotsAvail := by
            rw [hmul_toNat]
            exact ⟨hnew1, hnewMax, halign16, halignNew, hphys, hslots⟩
          sym_call halloc
          sym_branch hbr_nonnull
          · sym_steps; sym_stack_free; rw [hmul_toNat, hmul_eq]; sym_ret
          · simp only [bne_eq_false_iff_eq] at hbr_nonnull
            simp only [hbr_nonnull, ne_eq, not_true_eq_false, false_and]
            exact reaches_contradict_false_step (by sep_cancel)
      · exfalso; simp [hx1] at hbr_old0

/-- Generic-`heap` reallocation growth for `RawVecInner::finish_grow` (`old_cap > 0`). -/
theorem finish_grow_realloc_gen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded finishGrowAtom pl)
    (hven_realloc : pl.veneerAt finishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        ctx (rdlReallocGrowSpec heap block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr finishGrowAtom.id) ctx
      (finishGrowReallocSpec heap block outPtr oldPtr bs physAvail slotsAvail reallocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [finishGrowReallocSpec]
  have hpure_front :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + reallocStackNeed) ∗
        (⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 ≠ 0#64 ∧
          rb.x2 = oldPtr ∧ oldPtr ≠ 0#64 ∧
          bs.length ≤ rb.x5.toNat * rb.x1.toNat ∧
          rb.x5.toNat * rb.x1.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
          1 ≤ rb.x5.toNat * rb.x3.toNat ∧
          rb.x5.toNat * rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
          Mallocng.Pure.reallocPhysCost (rb.x5.toNat * rb.x3.toNat) ≤ physAvail ∧
          Mallocng.Pure.reallocSlotsCost (rb.x5.toNat * rb.x3.toNat) ≤ slotsAvail⌝ ∗
        ptsToUninit outPtr 24 ∗ ptsTo oldPtr .full bs ∗
        ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (rb.x5.toNat * rb.x1.toNat - bs.length) ∗
        block oldPtr (rb.x5.toNat * rb.x1.toNat) ∗ heap physAvail slotsAvail)) =
      (⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 ≠ 0#64 ∧
          rb.x2 = oldPtr ∧ oldPtr ≠ 0#64 ∧
          bs.length ≤ rb.x5.toNat * rb.x1.toNat ∧
          rb.x5.toNat * rb.x1.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
          1 ≤ rb.x5.toNat * rb.x3.toNat ∧
          rb.x5.toNat * rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
          Mallocng.Pure.reallocPhysCost (rb.x5.toNat * rb.x3.toNat) ≤ physAvail ∧
          Mallocng.Pure.reallocSlotsCost (rb.x5.toNat * rb.x3.toNat) ≤ slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + reallocStackNeed) ∗
          ptsToUninit outPtr 24 ∗ ptsTo oldPtr .full bs ∗
          ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (rb.x5.toNat * rb.x1.toNat - bs.length) ∗
          block oldPtr (rb.x5.toNat * rb.x1.toNat) ∗ heap physAvail slotsAvail)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left
    fun ⟨hx0, hout24, hx1_ne, hx2, hold_ne, hbsOld, holdNew, hnew1, hnewMax, halign16, halignNew, hphys, hslots⟩ => ?_
  subst hx0 hx2
  have humulh := umulh_eq_zero_of_le_max_step hnewMax
  have hmul_toNat := mul_toNat_of_le_max_step hnewMax
  have hmul_eq := mul_eq_ofNat_of_le_max_step hnewMax
  sym_stack_alloc 48
  sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps
    sym_branch hbr_isize
    · exfalso; simp at hbr_isize
      exact not_isize_max_sub_align_lt_step (by rw [hmul_toNat]; exact hnewMax) halign16 hbr_isize
    · sym_branch hbr_old0
      · exfalso; simp at hbr_old0; exact hx1_ne hbr_old0
      · sym_steps
        have hpure_realloc :
            rb.x2 ≠ 0#64 ∧ rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ (rb.x5 * rb.x3).toNat ∧
              bs.length ≤ rb.x5.toNat * rb.x1.toNat ∧
              rb.x5.toNat * rb.x1.toNat ≤ (rb.x5 * rb.x3).toNat ∧
              1 ≤ (rb.x5 * rb.x3).toNat ∧
              (rb.x5 * rb.x3).toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              Mallocng.Pure.reallocPhysCost (rb.x5 * rb.x3).toNat ≤ physAvail ∧
              Mallocng.Pure.reallocSlotsCost (rb.x5 * rb.x3).toNat ≤ slotsAvail := by
          rw [hmul_toNat]
          exact ⟨hold_ne, halign16, halignNew, hbsOld, holdNew, hnew1, hnewMax, hphys, hslots⟩
        have hcall_realloc := hrealloc (rb.x5.toNat * rb.x1.toNat)
        sym_call hcall_realloc
        sym_branch hbr_nonnull
        · sym_steps; sym_stack_free; rw [hmul_toNat, hmul_eq]; sym_ret
        · simp only [bne_eq_false_iff_eq] at hbr_nonnull
          simp only [hbr_nonnull, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false_step (by sep_cancel)

/-! ## 2. Step-Indexed `RawVecInner::do_reserve_and_handle` (`u8` Fresh) -/

/-- Non-OOM initial-allocation contract for `RawVecInner::do_reserve_and_handle` (`oldCap = 0`,
    `elem_align = 1#64`, `elem_size = 1#64`), advancing `initHeap k` to `initHeap (k + 1)`. -/
def doReserveFreshU8StepSpec (initHeap : Nat → Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (k physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧
      selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = 1#64 ∧
      rb.x4 = 1#64 ∧
      newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗
    ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    initHeap k physAvail slotsAvail
  post := fun rb _rb' =>
    let newCap := Pure.rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧
        newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗
      block newPtr newCap ∗
      initHeap (k + 1) (physAvail - Mallocng.Pure.mallocPhysCost newCap)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap)

#derive_abi_frames doReserveFreshU8StepSpec

attribute [local simp] doReserveFreshU8StepSpec_frameX16 doReserveFreshU8StepSpec_frameX30

private theorem req_sum_lt_pow64_step {oldCap a b : Nat}
    (h : Pure.rawVecGrowCap oldCap (a + b) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    a + b < 2 ^ 64 := by
  have hle := Pure.rawVecGrowCap_ge_req oldCap (a + b)
  dsimp [Mallocng.Pure.MAX_MALLOC_REQ] at h; omega

private theorem bv_max_if_step {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if BitVec.ofNat 64 y < BitVec.ofNat 64 x then BitVec.ofNat 64 x else BitVec.ofNat 64 y) =
      BitVec.ofNat 64 (Nat.max x y) := by
  have hlt_iff : (BitVec.ofNat 64 y < BitVec.ofNat 64 x) ↔ y < x := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  split
  · next h => exact congrArg (BitVec.ofNat 64) (by have := hlt_iff.mp h; unfold Nat.max; omega)
  · next h =>
    have hnlt : ¬ y < x := fun hyx => h (hlt_iff.mpr hyx)
    exact congrArg (BitVec.ofNat 64) (by unfold Nat.max; omega)

private theorem grow_cap_eval_u8_step {x1 x2 : BitVec 64}
    (hmax : Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    let sum := x2 + x1
    let dbl := (0#64 : BitVec 64)
    let m1 := if decide (dbl < sum) = true then sum else dbl
    let m2 := if decide (8#64 < m1) = true then m1 else 8#64
    m2 = BitVec.ofNat 64 (Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat)) := by
  have hsum_lt : x1.toNat + x2.toNat < 2 ^ 64 := req_sum_lt_pow64_step hmax
  have hsum_eq : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm x2.toNat x1.toNat,
      Nat.mod_eq_of_lt hsum_lt]
  dsimp only
  simp only [decide_eq_true_eq, hsum_eq]
  have h0 : (0#64 : BitVec 64) = BitVec.ofNat 64 (2 * 0) := rfl
  rw [h0, bv_max_if_step hsum_lt (by omega)]
  have hm1_lt : Nat.max (x1.toNat + x2.toNat) (2 * 0) < 2 ^ 64 := by
    have hle8 : Nat.max (x1.toNat + x2.toNat) (2 * 0) ≤
        Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat) := Nat.le_max_left _ 8
    dsimp [Mallocng.Pure.MAX_MALLOC_REQ] at hmax; omega
  have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  rw [h8, bv_max_if_step hm1_lt (by omega)]; rfl

private theorem grow_cap_reg_fresh_step {x1 x2 : BitVec 64}
    (hmax : Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (let minCap := if (1#64 == 1#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
       else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
       else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat)) :=
  grow_cap_eval_u8_step hmax

private theorem sp_out_no_wrap_step {sp : BitVec 64} (h64 : 64 ≤ sp.toNat) :
    ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 64 ≤ sp.toNat; exact h64)]; rfl
  have hadd : ((sp - 64#64) + 8#64).toNat = (sp.toNat - 64) + 8 := by
    rw [BitVec.toNat_add, hsub]
    exact Nat.mod_eq_of_lt (by change sp.toNat - 64 + 8 < 2 ^ 64; omega)
  omega

private theorem ptsToU64_pair_eq_step (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  have hlen1 : (leBytes64 a).length = 8 := by simp [leBytes64]
  have hlen2 : (leBytes64 b).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ; exact happ.symm

private theorem out_pair_eq_step (sp newPtr capBv : BitVec 64) (R : SepProp) :
    (ptsToU64 (sp - 64#64 + 16#64) .full newPtr ∗
      (ptsToU64 (sp - 64#64 + 24#64) .full capBv ∗ R)) =
      (ptsTo (sp - 64#64 + 16#64) .full (leBytes64 newPtr ++ leBytes64 capBv) ∗ R) := by
  rw [← sepConj_assoc]
  have ha : sp - 64#64 + 24#64 = (sp - 64#64 + 16#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha, ptsToU64_pair_eq_step]

private theorem bupd_fresh_step_post {ctx : SepProp} {block : BitVec 64 → Nat → SepProp}
    {heapPost : SepProp} {selfPtr newPtr : BitVec 64} {newCap : Nat}
    (h : (ctx ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsToUninit newPtr newCap ∗
        block newPtr newCap ∗ heapPost) ⊢
      |==> (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsToUninit newPtr newCap ∗
        block newPtr newCap ∗ heapPost)) :
    (ctx ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsToUninit newPtr newCap ∗
      block newPtr newCap ∗ heapPost) ⊢
    |==> (∃ₛ p : BitVec 64,
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + newCap ≤ USER_VA_LIMIT ∧ p.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full p ∗ ptsToUninit p newCap ∗
      block p newCap ∗ heapPost) :=
  Entails.trans h (bupd_mono (sepExists_intro
    (fun p =>
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + newCap ≤ USER_VA_LIMIT ∧ p.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full p ∗ ptsToUninit p newCap ∗
      block p newCap ∗ heapPost)
    newPtr))

theorem do_reserve_fresh_u8_step_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (initHeap : Nat → Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (k physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded doReserveU8Atom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded finishGrowAtom pl)
    (hven_fg : pl.veneerAt doReserveU8Atom.id 0x54 = none)
    (hven_shim : pl.veneerAt finishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt finishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap block k physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr doReserveU8Atom.id) ctx
      (doReserveFreshU8StepSpec initHeap block selfPtr oldPtr k physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [doReserveFreshU8StepSpec]
  have hpure_front :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + allocStackNeed) ∗
        (⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
          Pure.rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.mallocPhysCost (Pure.rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)) ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost (Pure.rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)) ≤ slotsAvail⌝ ∗
        ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
        initHeap k physAvail slotsAvail)) =
      (⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
          Pure.rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.mallocPhysCost (Pure.rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)) ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost (Pure.rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)) ≤ slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + allocStackNeed) ∗
          ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          initHeap k physAvail slotsAvail)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun ⟨hx0, hself16, hx3, hx4, hcapMax, hphys, hslots⟩ => ?_
  subst hx0
  let newCap := Pure.rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
  have hsum_lt : rb.x1.toNat + rb.x2.toNat < 2 ^ 64 := req_sum_lt_pow64_step hcapMax
  have hcap_lt64 : newCap < 2 ^ 64 := by
    dsimp [newCap]; dsimp [Mallocng.Pure.MAX_MALLOC_REQ] at hcapMax; omega
  have hcap_ge8 : 8 ≤ newCap := Pure.rawVecGrowCap_ge_eight 0 (rb.x1.toNat + rb.x2.toNat)
  have hcap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq_step rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64
  sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps
    rw [hx3, hx4, grow_cap_reg_fresh_step hcapMax]
    have hout_bound : ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := sp_out_no_wrap_step hsp_bound
    have h1mul : 1 * (BitVec.ofNat 64 newCap).toNat = newCap := by rw [Nat.one_mul, hcap_toNat]
    have hpure_fg :
        True ∧ (rb.sp - 64#64 + 8#64).toNat ≤ 18446744073709551592 ∧ True ∧
          1 ≤ 1 * (BitVec.ofNat 64 newCap).toNat ∧
          1 * (BitVec.ofNat 64 newCap).toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          True ∧ 1 ≤ 1 * (BitVec.ofNat 64 newCap).toNat ∧
          Mallocng.Pure.mallocPhysCost (1 * (BitVec.ofNat 64 newCap).toNat) ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost (1 * (BitVec.ofNat 64 newCap).toNat) ≤ slotsAvail := by
      rw [h1mul]
      exact ⟨trivial, by omega, trivial, by omega, hcapMax, trivial, by omega, hphys, hslots⟩
    have hfg := finish_grow_fresh_step_atom_ok initHeap block ((rb.sp - 64#64) + 8#64)
      k physAvail slotsAvail allocStackNeed hcode_fg hven_shim hven_alloc hshim halloc
    sym_call hfg
    dsimp only [newCap] at h1mul
    rw [h1mul, out_pair_eq_step]
    sym_steps
    sym_stack_free
    rw [← ptsToU64_pair_eq_step]
    sym_ret
    refine bupd_fresh_step_post ?_
    sep_frame

/-! ## 3. Step-Indexed `small_probe_read::<Stdin>` (`origStdin ≠ []`, `initHeap k → initHeap (k + 1)`) -/

def smallProbeReadNonEmptyStepSpec (initHeap : Nat → Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (vecPtr oldPtr : BitVec 64)
    (origStdin : List (BitVec 8))
    (k physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 256 + allocStackNeed
  pre := fun rb =>
    let n0 := (origStdin.take 32).length
    let cap0 := Pure.rawVecGrowCap 0 n0
    ⌜rb.x0 = vecPtr ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      origStdin ≠ [] ∧
      Mallocng.Pure.mallocPhysCost cap0 ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost cap0 ≤ slotsAvail⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
    stdinStream origStdin ∗
    initHeap k physAvail slotsAvail
  post := fun _ rb' =>
    let chunk := origStdin.take 32
    let n0 := chunk.length
    let cap0 := Pure.rawVecGrowCap 0 n0
    ∃ₛ newPtr : BitVec 64,
      ⌜rb'.x0 = 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 n0 ∧
        newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + cap0 ≤ USER_VA_LIMIT ∧
        newPtr.toNat + cap0 ≤ 2 ^ 64⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap0) ∗
      ptsToU64 (vecPtr + 8#64) .full newPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 n0) ∗
      ptsTo newPtr .full chunk ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 n0) (cap0 - n0) ∗
      block newPtr cap0 ∗
      stdinStream (origStdin.drop 32) ∗
      initHeap (k + 1) (physAvail - Mallocng.Pure.mallocPhysCost cap0)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost cap0)

#derive_abi_frames smallProbeReadNonEmptyStepSpec

private theorem reaches_pure_4th_pr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by ac_rfl
  rw [h]; exact Reaches.pure_left hk

private theorem reaches_pure_6th_pr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ rest)) := by ac_rfl
  rw [h]; exact Reaches.pure_left hk

private theorem reaches_let_regs_pr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := hk

private theorem reaches_uninit_buf32_pr {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {A B rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit addr 32 ∗ rest) post) :
    Reaches onExit pc
      (A ∗ B ∗ ptsTo addr .full (leBytes128 0#128 ++ leBytes128 0#128) ∗ rest) post := by
  have hlen : (leBytes128 0#128 ++ leBytes128 0#128).length = 32 := rfl
  have hupd : ptsTo addr .full (leBytes128 0#128 ++ leBytes128 0#128) ⊢ |==> ptsToUninit addr 32 := by
    rw [← hlen]; exact ptsTo_uninit_of_full addr _
  rw [show (A ∗ B ∗ ptsTo addr .full (leBytes128 0#128 ++ leBytes128 0#128) ∗ rest) =
      ((A ∗ B) ∗ ptsTo addr .full (leBytes128 0#128 ++ leBytes128 0#128) ∗ rest) by ac_rfl]
  refine Reaches.bupd_left (bupd_frame_mid hupd) ?_
  rwa [show ((A ∗ B) ∗ ptsToUninit addr 32 ∗ rest) = (A ∗ B ∗ ptsToUninit addr 32 ∗ rest) by ac_rfl]

private theorem reaches_reunite_buf32_pr {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {chunk : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hlen : chunk.length ≤ 32) (hk : Reaches onExit pc (ptsToUninit addr 32 ∗ R) post) :
    Reaches onExit pc
      (ptsTo addr .full chunk ∗
        ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗ R) post := by
  have hmerge : ptsToUninit addr chunk.length ∗
      ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (32 - chunk.length) = ptsToUninit addr 32 := by
    conv => rhs; rw [show 32 = chunk.length + (32 - chunk.length) by omega]
    exact (ptsToUninit_add (by omega)).symm
  have hupd : ptsTo addr .full chunk ∗
      ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ⊢ |==> ptsToUninit addr 32 := by
    rw [← hmerge]
    exact Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr chunk) Entails.rfl) (bupd_frame_r _ _)
  rw [show (ptsTo addr .full chunk ∗
      ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗ R) =
    ((ptsTo addr .full chunk ∗
      ptsToUninit (addr + BitVec.ofNat 64 chunk.length) (32 - chunk.length)) ∗ R) by ac_rfl]
  exact Reaches.bupd_left (Entails.trans (sepConj_mono hupd Entails.rfl) (bupd_frame_r _ R)) hk

private def probeSavedStackStep (sp0 : BitVec 64) (rb : MachineRegs) : SepProp :=
  ptsToUninit (sp0 + 32#64) 16 ∗
  ptsTo (sp0 + 128#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
  ptsTo (sp0 + 112#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (sp0 + 96#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsToUninit (sp0 + 72#64) 8 ∗
  ptsTo (sp0 + 80#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (sp0 + 64#64) .full (leBytes64 rb.x27) ∗
  ptsTo (sp0 + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30)

private theorem reaches_drop_slot_pr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A1 A2 : SepProp} {addr : BitVec 64} {bs : List (BitVec 8)} {Rest : SepProp}
    {post : BitVec 64 → SepProp} (n : Nat) (hn : bs.length = n)
    (hk : Reaches onExit pc (A1 ∗ A2 ∗ ptsToUninit addr n ∗ Rest) post) :
    Reaches onExit pc (A1 ∗ A2 ∗ ptsTo addr .full bs ∗ Rest) post := by
  subst hn
  exact Reaches.bupd_left
    (Entails.trans (sepConj_mono Entails.rfl (bupd_frame_mid (ptsTo_uninit_of_full addr bs)))
      (bupd_frame_l A1 _)) hk

private theorem small_probe_read_prologue_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb : MachineRegs) (stackRest : Nat) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hk : 144 ≤ rb.sp.toNat →
      Reaches onExit (pl.atomAddr smallProbeReadAtom.id + 0x38#64)
        (ctx ∗ regsOwn { rb with
          x0 := 0#64, x1 := rb.sp - 144#64, x2 := 32#64,
          x19 := rb.x0, x29 := (rb.sp - 144#64) + 48#64, sp := rb.sp - 144#64,
          simd := { rb.simd with v0 := 0#128 } } ∗
          ptsToUninit (rb.sp - 144#64) 32 ∗
          HiddenSep (probeSavedStackStep (rb.sp - 144#64) rb) ∗
          StackBelow (rb.sp - 144#64) stackRest ∗ Frame) post) :
    Reaches onExit (pl.atomAddr smallProbeReadAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (144 + stackRest) ∗ Frame) post := by
  sym_stack_alloc 144
  rw [show 144 + stackRest - 144 = stackRest by omega]
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  sym_step
  generalize hsp0_eq : rb.sp - 144#64 = sp0 at hsp0_al ⊢
  have hsp0_saved : True → rb.sp - 144#64 = sp0 := fun _ => hsp0_eq
  clear hsp0_eq
  sym_steps
  refine reaches_uninit_buf32_pr ?_
  rw [← hsp0_saved trivial]
  clear hsp0_saved hsp0_al
  refine Reaches.mono_pre ?_ (hk hsp_bound)
  dsimp only [HiddenSep, probeSavedStackStep]
  simp only [sepConj_assoc, BitVec.add_assoc]
  exact Entails.rfl

private theorem small_probe_read_epilogue_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb rb_ep : MachineRegs) (stackRest : Nat) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb.sp.toNat)
    (hsp_ep : rb_ep.sp = rb.sp - 144#64)
    (hk : Reaches onExit (pl.atomAddr smallProbeReadAtom.id + 0xac#64)
      (ctx ∗ regsOwn { rb_ep with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x29 := rb.x29, x30 := rb.x30, sp := rb.sp } ∗
        StackBelow rb.sp (stackRest + 144) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr smallProbeReadAtom.id + 0x90#64)
      (ctx ∗ regsOwn rb_ep ∗
        HiddenSep (probeSavedStackStep (rb.sp - 144#64) rb) ∗
        ptsToUninit (rb.sp - 144#64) 32 ∗
        StackBelow (rb.sp - 144#64) stackRest ∗ Frame) post := by
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  cases rb_ep; dsimp at hsp_ep; subst hsp_ep; rename_i simd; cases simd
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn _ ∗
      probeSavedStackStep (rb.sp - 144#64) rb ∗
      HiddenSep (ptsToUninit (rb.sp - 144#64) 32 ∗
        StackBelow (rb.sp - 144#64) stackRest ∗ Frame))
    (by dsimp only [HiddenSep]; exact Entails.rfl) ?_
  dsimp only [probeSavedStackStep]
  generalize hsp0_eq : rb.sp - 144#64 = sp0 at hsp0_al ⊢
  have hsp0_saved : True → rb.sp - 144#64 = sp0 := fun _ => hsp0_eq
  clear hsp0_eq
  conv => arg 3; simp only [sepConj_assoc]
  sym_step; refine reaches_drop_slot_pr 16 rfl ?_
  sym_step; refine reaches_drop_slot_pr 8 rfl ?_
  sym_step; refine reaches_drop_slot_pr 16 rfl ?_
  sym_step; refine reaches_drop_slot_pr 16 rfl ?_
  sym_step; refine reaches_drop_slot_pr 16 rfl ?_
  sym_step; sym_step
  dsimp only [HiddenSep]
  conv => arg 3; simp only [sepConj_assoc]
  rw [← hsp0_saved trivial]
  clear hsp0_saved hsp0_al
  sym_stack_free
  conv => arg 3; simp only [BitVec.sub_add_cancel]
  exact Reaches.mono_pre (by sep_cancel) hk

private theorem take32_bounds_pr {xs : List (BitVec 8)} (hne : xs ≠ []) :
    1 ≤ (xs.take 32).length ∧ (xs.take 32).length ≤ 32 := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x rest =>
    simp only [List.take_succ_cons, List.length_cons]
    have hle : (rest.take 31).length ≤ 31 := List.length_take_le 31 rest
    omega

private theorem probe_n0_bv_facts_pr {n0 : Nat} (hge1 : 1 ≤ n0) (hle32 : n0 ≤ 32) :
    (BitVec.ofNat 64 n0).toNat = n0 ∧
    ¬ (BitVec.ofNat 64 n0 + 1#64 == 0#64) = true ∧
    ¬ (0x21#64 ≤ BitVec.ofNat 64 n0) ∧
    (0#64 < BitVec.ofNat 64 n0) ∧
    Pure.rawVecGrowCap 0 n0 ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
  have htoNat : (BitVec.ofNat 64 n0).toNat = n0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨htoNat, ?_, ?_, ?_, ?_⟩
  · intro h
    have heq : BitVec.ofNat 64 n0 + 1#64 = 0#64 := beq_iff_eq.mp h
    have ht : (BitVec.ofNat 64 n0 + 1#64).toNat = n0 + 1 := by
      rw [BitVec.toNat_add, htoNat]; exact Nat.mod_eq_of_lt (by change n0 + 1 < 2 ^ 64; omega)
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [heq] at ht; omega
  · rw [BitVec.le_def, htoNat]; change ¬ (33 ≤ n0); omega
  · rw [BitVec.lt_def, htoNat]; change 0 < n0; omega
  · have hle : Pure.rawVecGrowCap 0 n0 ≤ 32 :=
      Pure.rawVecGrowCap_le_of_bounds hle32 (by omega) (by omega)
    have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
    omega

private theorem sp_sub144_add_le_pr {sp : BitVec 64} {n0 : Nat}
    (hsp : 144 ≤ sp.toNat) (hn0 : n0 ≤ 32) :
    (sp - 144#64).toNat + n0 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 144#64).toNat = sp.toNat - 144 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 144 ≤ sp.toNat; omega)]; rfl
  omega

private theorem small_probe_read_reserve_tail_step {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (initHeap : Nat → Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr n0bv : BitVec 64)
    (chunk : List (BitVec 8)) (rb2 : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (k physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hven_memcpy : pl.veneerAt smallProbeReadAtom.id 0x78 = none)
    (hven_res : pl.veneerAt smallProbeReadAtom.id 0x154 = none)
    (hres_ok : AbiCallOk onExit (pl.atomAddr doReserveU8Atom.id) ctx
      (doReserveFreshU8StepSpec initHeap block vecPtr oldPtr k physAvail slotsAvail allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full chunk))
    (hx19 : rb2.x19 = vecPtr) (hx20 : rb2.x20 = n0bv) (hx22 : rb2.x22 = 0#64)
    (hsp2 : rb2.sp.toNat % 16 = 0)
    (hsp_mc : rb2.sp.toNat + n0bv.toNat ≤ 2 ^ 64)
    (hn0_len : chunk.length = n0bv.toNat)
    (hvec16 : vecPtr.toNat ≤ 18446744073709551600)
    (hc567 :
      Pure.rawVecGrowCap 0 (0 + n0bv.toNat) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost (Pure.rawVecGrowCap 0 (0 + n0bv.toNat)) ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost (Pure.rawVecGrowCap 0 (0 + n0bv.toNat)) ≤ slotsAvail)
    (hk : ∀ (rb_mc : MachineRegs) (newPtr : BitVec 64),
      rb_mc.x19 = vecPtr → rb_mc.x20 = n0bv → rb_mc.x22 = 0#64 → rb_mc.sp = rb2.sp →
      CalleeSavedPreserved rb2 rb_mc →
      newPtr ≠ 0#64 → newPtr.toNat % 16 = 0 →
      newPtr.toNat + Pure.rawVecGrowCap 0 chunk.length ≤ USER_VA_LIMIT →
      newPtr.toNat + Pure.rawVecGrowCap 0 chunk.length ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr smallProbeReadAtom.id + 0x7c#64)
        (ctx ∗ regsOwn rb_mc ∗
          StackBelow rb2.sp (112 + allocStackNeed) ∗
          ptsTo newPtr .full chunk ∗
          ptsTo rb2.sp .full chunk ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 (Pure.rawVecGrowCap 0 chunk.length)) ∗
          ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 chunk.length)
            (Pure.rawVecGrowCap 0 chunk.length - chunk.length) ∗
          block newPtr (Pure.rawVecGrowCap 0 chunk.length) ∗
          initHeap (k + 1) (physAvail - Mallocng.Pure.mallocPhysCost (Pure.rawVecGrowCap 0 chunk.length))
            (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.rawVecGrowCap 0 chunk.length)) ∗
          ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ R) post) :
    Reaches onExit (pl.atomAddr smallProbeReadAtom.id + 0x140#64)
      (ctx ∗ regsOwn rb2 ∗
        StackBelow rb2.sp (112 + allocStackNeed) ∗
        ptsToU64 vecPtr .full 0#64 ∗
        ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
        ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
        ptsTo rb2.sp .full chunk ∗
        initHeap k physAvail slotsAvail ∗ R) post := by
  cases rb2; dsimp at hx19 hx20 hx22 hsp2 hsp_mc
  cases hx19.symm; cases hx20.symm; cases hx22
  sym_steps
  sym_call hres_ok
  let hcs_res := hcs
  have h0_plus_n0 : 0 + n0bv.toNat = chunk.length := by omega
  conv =>
    arg 3
    rw [h0_plus_n0]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun newPtr => ?_
  conv => arg 3; simp only [sepConj_assoc]
  refine reaches_pure_4th_pr fun ⟨hnew_ne, hnew_al, hnew_va, hnew_64⟩ => ?_
  sym_steps
  have hcap_split :
      ptsToUninit newPtr (Pure.rawVecGrowCap 0 chunk.length) =
        (ptsToUninit newPtr n0bv.toNat ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 chunk.length)
            (Pure.rawVecGrowCap 0 chunk.length - chunk.length)) := by
    have hge := Pure.rawVecGrowCap_ge_req 0 chunk.length
    have heq :
        Pure.rawVecGrowCap 0 chunk.length =
          chunk.length + (Pure.rawVecGrowCap 0 chunk.length - chunk.length) := by omega
    conv => lhs; rw [heq]
    conv => rhs; arg 1; rw [← hn0_len]
    exact ptsToUninit_add (by omega)
  conv => arg 3; rw [hcap_split]
  have hnew_mc : newPtr.toNat + n0bv.toNat ≤ 2 ^ 64 := by
    have hge := Pure.rawVecGrowCap_ge_req 0 chunk.length; omega
  sym_call hmemcpy
  refine reaches_pure_6th_pr fun _ => ?_
  conv => arg 3; simp only [sepConj_assoc]
  refine reaches_let_regs_pr ?_
  intro r_mc
  exact Reaches.mono_pre (by dsimp only; sep_cancel)
    (hk r_mc newPtr rfl rfl rfl rfl
      { d8_eq := hcs.d8_eq.trans hcs_res.d8_eq
        d9_eq := hcs.d9_eq.trans hcs_res.d9_eq
        d10_eq := hcs.d10_eq.trans hcs_res.d10_eq
        d11_eq := hcs.d11_eq.trans hcs_res.d11_eq
        d12_eq := hcs.d12_eq.trans hcs_res.d12_eq
        d13_eq := hcs.d13_eq.trans hcs_res.d13_eq
        d14_eq := hcs.d14_eq.trans hcs_res.d14_eq
        d15_eq := hcs.d15_eq.trans hcs_res.d15_eq }
      hnew_ne hnew_al hnew_va hnew_64)

theorem small_probe_read_nonempty_step_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (initHeap : Nat → Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (origStdin : List (BitVec 8))
    (k physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded smallProbeReadAtom pl)
    (hcode_res : ctx ⊢ CodeAtomLoaded doReserveU8Atom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded finishGrowAtom pl)
    (hven_read : pl.veneerAt smallProbeReadAtom.id 0x38 = none)
    (hven_memcpy : pl.veneerAt smallProbeReadAtom.id 0x78 = none)
    (hven_res : pl.veneerAt smallProbeReadAtom.id 0x154 = none)
    (hven_fg : pl.veneerAt doReserveU8Atom.id 0x54 = none)
    (hven_shim : pl.veneerAt finishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt finishGrowAtom.id 0x74 = none)
    (hread : AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec origStdin))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (origStdin.take 32)))
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap block k physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr smallProbeReadAtom.id) ctx
      (smallProbeReadNonEmptyStepSpec initHeap block vecPtr oldPtr origStdin
        k physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [smallProbeReadNonEmptyStepSpec]
  refine reaches_pure_4th_pr fun ⟨hx0, hvec24, hne, hphys, hslots⟩ => ?_
  subst hx0
  let chunk := origStdin.take 32
  let n0 := chunk.length
  have ⟨hn0_ge1, hn0_le32⟩ := take32_bounds_pr hne
  have ⟨hn0_toNat, hno_err, hno_ovf, hgt0, hcap_max⟩ :=
    probe_n0_bv_facts_pr hn0_ge1 hn0_le32
  conv => arg 3; rw [show 256 + allocStackNeed = 144 + (112 + allocStackNeed) by omega]
  refine small_probe_read_prologue_step rb (112 + allocStackNeed) _ _ hcode hsp fun hsp_bound => ?_
  have hsp_mc : (rb.sp - 144#64).toNat + n0 ≤ 2 ^ 64 := sp_sub144_add_le_pr hsp_bound hn0_le32
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := mod16_sub_aligned hsp rfl
  generalize hsp0_eq : rb.sp - 144#64 = sp0 at hsp_mc hsp0_al ⊢
  have hsp0_saved : True → rb.sp - 144#64 = sp0 := fun _ => hsp0_eq
  clear hsp0_eq
  have hread_lt : 32#64 < syscallErrThreshold := by decide
  have hread_pre : (0#64 : BitVec 64).truncate 32 = 0#32 ∧ 32#64 < syscallErrThreshold := by decide
  sym_call hread
  clear hread_lt hread_pre
  have hmin32 : min 32 MAX_RW_COUNT = 32 := by decide
  conv => arg 3; rw [hmin32]
  clear hmin32
  refine reaches_pure_4th_pr fun hx0_read => ?_
  have hr0_toNat : rb_ret.x0.toNat = n0 := by rw [hx0_read, hn0_toNat]
  have hr0_no_ovf : ¬ (0x21#64 ≤ rb_ret.x0) := by rw [hx0_read]; exact hno_ovf
  have hr0_gt0 : 0#64 < rb_ret.x0 := by rw [hx0_read]; exact hgt0
  sym_steps
  sym_branch hbr_err
  · exfalso
    have hr0_no_err : ¬ (rb_ret.x0 + 1#64 == 0#64) = true := by rw [hx0_read]; exact hno_err
    exact hr0_no_err hbr_err
  · sym_steps
    sym_branch hbr_ovf
    · exfalso; exact hr0_no_ovf (of_decide_eq_true hbr_ovf)
    · sym_steps
      sym_branch hbr_res
      · have hres_ok := do_reserve_fresh_u8_step_atom_ok initHeap block rb.x0 oldPtr
          k physAvail slotsAvail allocStackNeed
          hcode_res hcode_fg hven_fg hven_shim hven_alloc hshim halloc
        have h0_plus_r0 : 0 + rb_ret.x0.toNat = n0 := by omega
        have hc567 :
            Pure.rawVecGrowCap 0 (0 + rb_ret.x0.toNat) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              Mallocng.Pure.mallocPhysCost (Pure.rawVecGrowCap 0 (0 + rb_ret.x0.toNat)) ≤ physAvail ∧
              Mallocng.Pure.mallocSlotsCost (Pure.rawVecGrowCap 0 (0 + rb_ret.x0.toNat)) ≤ slotsAvail := by
          rw [h0_plus_r0]; exact ⟨hcap_max, hphys, hslots⟩
        refine Reaches.mono_pre
          (P' := ctx ∗ regsOwn _ ∗ StackBelow sp0 (112 + allocStackNeed) ∗
            ptsToU64 rb.x0 .full 0#64 ∗ ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
            ptsToU64 (rb.x0 + 16#64) .full 0#64 ∗ ptsTo sp0 .full chunk ∗
            initHeap k physAvail slotsAvail ∗ ?_)
          (by sep_frame; exact Entails.rfl)
          (small_probe_read_reserve_tail_step initHeap block rb.x0 oldPtr rb_ret.x0 chunk _ _ _
            k physAvail slotsAvail allocStackNeed hcode hven_memcpy hven_res hres_ok hmemcpy
            rfl rfl rfl hsp0_al ?_ hr0_toNat.symm (by omega) hc567
            fun rb_mc newPtr hx19_mc hx20_mc hx22_mc hsp_mc' hcs_mc
              hnew_ne hnew_al hnew_va hnew_64 => ?_)
        · dsimp only; rw [hr0_toNat]; exact hsp_mc
        · have hx28_mc : rb_mc.x28 = rb.x28 := hcs_mc.x28_eq
          have hrb_mc :
              rb_mc = { rb_mc with
                x19 := rb.x0, x20 := rb_ret.x0, x22 := 0#64, x28 := rb.x28, sp := sp0 } := by
            cases rb_mc; dsimp at hx19_mc hx20_mc hx22_mc hx28_mc hsp_mc'; subst_vars; rfl
          conv => arg 3; rw [hrb_mc]
          clear hrb_mc hx19_mc hx20_mc hx22_mc hx28_mc hsp_mc'
          sym_steps
          refine Reaches.mono_pre
            (P' := ptsTo sp0 .full chunk ∗
              ptsToUninit (sp0 + BitVec.ofNat 64 chunk.length) (32 - chunk.length) ∗ ?_)
            (by sep_frame; exact Entails.rfl)
            (reaches_reunite_buf32_pr hn0_le32 ?_)
          refine Reaches.mono_pre
            (P' := ctx ∗ regsOwn _ ∗ HiddenSep (probeSavedStackStep sp0 rb) ∗
              ptsToUninit sp0 32 ∗ StackBelow sp0 (112 + allocStackNeed) ∗ ?_)
            (by sep_frame; exact Entails.rfl) ?_
          rw [← hsp0_saved trivial]
          clear hsp0_saved hsp0_al hsp_mc
          refine small_probe_read_epilogue_step rb _ (112 + allocStackNeed) _ _ hcode hsp hsp_bound rfl ?_
          rw [show 112 + allocStackNeed + 144 = 256 + allocStackNeed by omega]
          conv =>
            arg 3
            rw [hx0_read]
            simp only [BitVec.add_zero, BitVec.zero_add]
          sym_ret
          refine Entails.trans ?_ (bupd_mono (sepExists_intro _ newPtr))
          sep_cancel
          exact ⟨trivial, trivial, hnew_ne, hnew_al, hnew_va, hnew_64⟩
      · exfalso
        have hnlt : ¬ (0#64 - 0#64 < rb_ret.x0) := of_decide_eq_false hbr_res
        exact hnlt hr0_gt0

end VerifiedLibraries.RustStd

end
