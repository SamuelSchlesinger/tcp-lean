/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecPure
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `alloc::raw_vec::RawVecInner::finish_grow` (`VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow`)

Verifies `_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std`
(`180` B) for both non-OOM growth regimes:
1. **Fresh allocation** (`old_cap = 0`, `newReq = elem_size * new_cap ≥ 1`), calling
   `__rust_no_alloc_shim_is_unstable_v2` and `__rust_alloc(newReq, align)`.
2. **Existing-allocation growth** (`old_cap ≥ 1`, `oldReq = elem_size * old_cap ≤ newReq`), calling
   `__rust_realloc(oldPtr, oldReq, align, newReq)` and refunding `freePhysRefund oldReq`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-- Contract for `__rust_no_alloc_shim_is_unstable_v2()` (`ret`). -/
def rustNoAllocShimSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames rustNoAllocShimSpec

/-- Non-OOM fresh-allocation contract for `RawVecInner::finish_grow` when `old_cap = 0`
    (`rb.x0 = outPtr`, `rb.x1 = 0#64`, `rb.x3 = new_cap`, `rb.x4 = align`, `rb.x5 = elem_size`). -/
def finishGrowFreshSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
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
    heap physAvail slotsAvail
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
    heap (physAvail - Mallocng.Pure.mallocPhysCost newReq)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost newReq)

#derive_abi_frames finishGrowFreshSpec

/-- Non-OOM growth contract for `RawVecInner::finish_grow` when `old_cap > 0` (`rb.x1 ≠ 0#64`,
    `rb.x0 = outPtr`, `rb.x2 = oldPtr`, `rb.x3 = new_cap`, `rb.x4 = align`, `rb.x5 = elem_size`). -/
def finishGrowReallocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + reallocStackNeed
  pre := fun rb =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 ≠ 0#64 ∧
      rb.x2 = oldPtr ∧
      oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧
      oldReq ≤ newReq ∧
      1 ≤ newReq ∧
      newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      Mallocng.Pure.reallocPhysCost newReq ≤ physAvail ∧
      Mallocng.Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap (physAvail - Mallocng.Pure.reallocPhysCost newReq + Mallocng.Pure.freePhysRefund oldReq)
      (slotsAvail - Mallocng.Pure.reallocSlotsCost newReq)

#derive_abi_frames finishGrowReallocSpec

private theorem max_malloc_req_lt_pow64 : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by
  dsimp [Mallocng.Pure.MAX_MALLOC_REQ]
  omega

private theorem umulh_eq_zero_of_le_max {a b : BitVec 64}
    (h : a.toNat * b.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) = 0#64 := by
  have hlt64 : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h max_malloc_req_lt_pow64
  apply BitVec.eq_of_toNat_eq
  have ha : (a.zeroExtend 128).toNat = a.toNat := by
    have := a.isLt
    simp
    omega
  have hb : (b.zeroExtend 128).toNat = b.toNat := by
    have := b.isLt
    simp
    omega
  have hprod : (a.zeroExtend 128 * b.zeroExtend 128).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, ha, hb, Nat.mod_eq_of_lt (by omega)]
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hprod]
  omega

private theorem mul_eq_ofNat_of_le_max {a b : BitVec 64}
    (h : a.toNat * b.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    a * b = BitVec.ofNat 64 (a.toNat * b.toNat) := by
  have hlt64 : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h max_malloc_req_lt_pow64
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]

private theorem mul_toNat_of_le_max {a b : BitVec 64}
    (h : a.toNat * b.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (a * b).toNat = a.toNat * b.toNat := by
  have hlt64 : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h max_malloc_req_lt_pow64
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt64]

private theorem not_isize_max_sub_align_lt {sz align : BitVec 64}
    (hsz : sz.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ) (ha : align.toNat ≤ 16) :
    ¬ (0x8000000000000000#64 - align < sz) := by
  rw [BitVec.lt_def]
  have hsz62 : sz.toNat ≤ 2 ^ 62 := by
    dsimp [Mallocng.Pure.MAX_MALLOC_REQ] at hsz
    omega
  have hle := Pure.size_le_isize_max_sub_align hsz62 ha
  have hofNat : BitVec.ofNat 64 align.toNat = align := by simp
  rw [hofNat] at hle
  omega

private theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

theorem finish_grow_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_shim :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x68 = none)
    (hven_alloc :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x74 = none)
    (hshim :
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
        ctx rustNoAllocShimSpec)
    (halloc :
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
        ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
      ctx
      (finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [finishGrowFreshSpec]
  have hpure_front :
      (ctx ∗
        regsOwn rb ∗
        StackBelow rb.sp (48 + allocStackNeed) ∗
        (⌜rb.x0 = outPtr ∧
          outPtr.toNat + 24 ≤ 2 ^ 64 ∧
          rb.x1 = 0#64 ∧
          1 ≤ rb.x5.toNat * rb.x3.toNat ∧
          rb.x5.toNat * rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x4.toNat ≤ 16 ∧
          rb.x4.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
          Mallocng.Pure.mallocPhysCost (rb.x5.toNat * rb.x3.toNat) ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost (rb.x5.toNat * rb.x3.toNat) ≤ slotsAvail⌝ ∗
        ptsToUninit outPtr 24 ∗
        m.Heap physAvail slotsAvail)) =
      (⌜rb.x0 = outPtr ∧
          outPtr.toNat + 24 ≤ 2 ^ 64 ∧
          rb.x1 = 0#64 ∧
          1 ≤ rb.x5.toNat * rb.x3.toNat ∧
          rb.x5.toNat * rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x4.toNat ≤ 16 ∧
          rb.x4.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
          Mallocng.Pure.mallocPhysCost (rb.x5.toNat * rb.x3.toNat) ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost (rb.x5.toNat * rb.x3.toNat) ≤ slotsAvail⌝ ∗
        (ctx ∗
          regsOwn rb ∗
          StackBelow rb.sp (48 + allocStackNeed) ∗
          ptsToUninit outPtr 24 ∗
          m.Heap physAvail slotsAvail)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun ⟨hx0, hout24, hx1, hnew1, hnewMax, halign16, halignNew, hphys, hslots⟩ => ?_
  subst hx0
  have humulh : (((rb.x5.zeroExtend 128 * rb.x3.zeroExtend 128) >>> 64).truncate 64) = 0#64 :=
    umulh_eq_zero_of_le_max hnewMax
  have hmul_toNat : (rb.x5 * rb.x3).toNat = rb.x5.toNat * rb.x3.toNat :=
    mul_toNat_of_le_max hnewMax
  have hmul_eq : rb.x5 * rb.x3 = BitVec.ofNat 64 (rb.x5.toNat * rb.x3.toNat) :=
    mul_eq_ofNat_of_le_max hnewMax
  sym_stack_alloc 48
  sym_steps
  sym_branch hbr_umulh
  · exfalso
    rw [humulh] at hbr_umulh
    simp at hbr_umulh
  · sym_steps
    sym_branch hbr_isize
    · exfalso
      simp at hbr_isize
      exact not_isize_max_sub_align_lt (by rw [hmul_toNat]; exact hnewMax) halign16 hbr_isize
    · sym_branch hbr_old0
      · sym_branch hbr_new0
        · exfalso
          simp at hbr_new0
          rw [hbr_new0] at hmul_toNat
          change 0 = rb.x5.toNat * rb.x3.toNat at hmul_toNat
          omega
        · sym_call hshim
          sym_steps
          have hpure_alloc :
              1 ≤ (rb.x5 * rb.x3).toNat ∧
                (rb.x5 * rb.x3).toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
                rb.x4.toNat ≤ 16 ∧
                rb.x4.toNat ≤ (rb.x5 * rb.x3).toNat ∧
                Mallocng.Pure.mallocPhysCost (rb.x5 * rb.x3).toNat ≤ physAvail ∧
                Mallocng.Pure.mallocSlotsCost (rb.x5 * rb.x3).toNat ≤ slotsAvail := by
            rw [hmul_toNat]
            exact ⟨hnew1, hnewMax, halign16, halignNew, hphys, hslots⟩
          sym_call halloc
          sym_branch hbr_nonnull
          · sym_steps
            sym_stack_free
            rw [hmul_toNat, hmul_eq]
            sym_ret
          · simp only [bne_eq_false_iff_eq] at hbr_nonnull
            simp only [hbr_nonnull, ne_eq, not_true_eq_false, false_and]
            exact reaches_contradict_false (by sep_cancel)
      · exfalso
        simp [hx1] at hbr_old0

theorem finish_grow_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_realloc :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x58 = none)
    (hrealloc :
      ∀ oldReq : Nat,
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
          ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
      ctx
      (finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail reallocStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [finishGrowReallocSpec]
  have hpure_front :
      (ctx ∗
        regsOwn rb ∗
        StackBelow rb.sp (48 + reallocStackNeed) ∗
        (⌜rb.x0 = outPtr ∧
          outPtr.toNat + 24 ≤ 2 ^ 64 ∧
          rb.x1 ≠ 0#64 ∧
          rb.x2 = oldPtr ∧
          oldPtr ≠ 0#64 ∧
          bs.length ≤ rb.x5.toNat * rb.x1.toNat ∧
          rb.x5.toNat * rb.x1.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
          1 ≤ rb.x5.toNat * rb.x3.toNat ∧
          rb.x5.toNat * rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x4.toNat ≤ 16 ∧
          rb.x4.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
          Mallocng.Pure.reallocPhysCost (rb.x5.toNat * rb.x3.toNat) ≤ physAvail ∧
          Mallocng.Pure.reallocSlotsCost (rb.x5.toNat * rb.x3.toNat) ≤ slotsAvail⌝ ∗
        ptsToUninit outPtr 24 ∗
        ptsTo oldPtr .full bs ∗
        ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (rb.x5.toNat * rb.x1.toNat - bs.length) ∗
        m.Block oldPtr (rb.x5.toNat * rb.x1.toNat) ∗
        m.Heap physAvail slotsAvail)) =
      (⌜rb.x0 = outPtr ∧
          outPtr.toNat + 24 ≤ 2 ^ 64 ∧
          rb.x1 ≠ 0#64 ∧
          rb.x2 = oldPtr ∧
          oldPtr ≠ 0#64 ∧
          bs.length ≤ rb.x5.toNat * rb.x1.toNat ∧
          rb.x5.toNat * rb.x1.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
          1 ≤ rb.x5.toNat * rb.x3.toNat ∧
          rb.x5.toNat * rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x4.toNat ≤ 16 ∧
          rb.x4.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
          Mallocng.Pure.reallocPhysCost (rb.x5.toNat * rb.x3.toNat) ≤ physAvail ∧
          Mallocng.Pure.reallocSlotsCost (rb.x5.toNat * rb.x3.toNat) ≤ slotsAvail⌝ ∗
        (ctx ∗
          regsOwn rb ∗
          StackBelow rb.sp (48 + reallocStackNeed) ∗
          ptsToUninit outPtr 24 ∗
          ptsTo oldPtr .full bs ∗
          ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (rb.x5.toNat * rb.x1.toNat - bs.length) ∗
          m.Block oldPtr (rb.x5.toNat * rb.x1.toNat) ∗
          m.Heap physAvail slotsAvail)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left
    fun ⟨hx0, hout24, hx1_ne, hx2, hold_ne, hbsOld, holdNew, hnew1, hnewMax, halign16, halignNew, hphys, hslots⟩ => ?_
  subst hx0 hx2
  have humulh : (((rb.x5.zeroExtend 128 * rb.x3.zeroExtend 128) >>> 64).truncate 64) = 0#64 :=
    umulh_eq_zero_of_le_max hnewMax
  have hmul_toNat : (rb.x5 * rb.x3).toNat = rb.x5.toNat * rb.x3.toNat :=
    mul_toNat_of_le_max hnewMax
  have hmul_eq : rb.x5 * rb.x3 = BitVec.ofNat 64 (rb.x5.toNat * rb.x3.toNat) :=
    mul_eq_ofNat_of_le_max hnewMax
  sym_stack_alloc 48
  sym_steps
  sym_branch hbr_umulh
  · exfalso
    rw [humulh] at hbr_umulh
    simp at hbr_umulh
  · sym_steps
    sym_branch hbr_isize
    · exfalso
      simp at hbr_isize
      exact not_isize_max_sub_align_lt (by rw [hmul_toNat]; exact hnewMax) halign16 hbr_isize
    · sym_branch hbr_old0
      · exfalso
        simp at hbr_old0
        exact hx1_ne hbr_old0
      · sym_steps
        have hpure_realloc :
            rb.x2 ≠ 0#64 ∧
              rb.x4.toNat ≤ 16 ∧
              rb.x4.toNat ≤ (rb.x5 * rb.x3).toNat ∧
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
        · sym_steps
          sym_stack_free
          rw [hmul_toNat, hmul_eq]
          sym_ret
        · simp only [bne_eq_false_iff_eq] at hbr_nonnull
          simp only [hbr_nonnull, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)

@[fn_spec "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std"]
theorem finish_grow_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym :
      pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std" =
        pl.atomAddr
          rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_shim :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x68 = none)
    (hven_alloc :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x74 = none)
    (hshim :
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
        ctx rustNoAllocShimSpec)
    (halloc :
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
        ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std")
      ctx
      (finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  exact finish_grow_fresh_atom_ok m outPtr physAvail slotsAvail allocStackNeed
    hcode hven_shim hven_alloc hshim halloc

@[fn_spec "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std"]
theorem finish_grow_realloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym :
      pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std" =
        pl.atomAddr
          rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_realloc :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x58 = none)
    (hrealloc :
      ∀ oldReq : Nat,
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
          ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std")
      ctx
      (finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail reallocStackNeed) := by
  rw [hsym]
  exact finish_grow_realloc_atom_ok m outPtr oldPtr bs physAvail slotsAvail reallocStackNeed
    hcode hven_realloc hrealloc

end VerifiedLibraries.RustStd
end
