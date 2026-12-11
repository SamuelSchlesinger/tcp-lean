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
public import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# General-Layout `RawVecInner::do_reserve_and_handle` (`VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveGen`)

Generalizes `VerifiedLibraries.RustStd.Proofs.Alloc.DoReserve` from `Vec<u8>` (`elemAlign = 1`,
`elemSize = 1`) to arbitrary element layouts `(elemAlign, elemSize)` satisfying `1 ≤ elemSize`,
`elemAlign ≤ 16`, and `elemAlign ≤ elemSize` for
`_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std`
(`140` B):
1. **Initial allocation** (`oldCap = 0`), allocating `newReq = elemSize * newCap` bytes
   (`newCap = rawVecGrowCapGen elemSize 0 (len + additional)`) via `RawVecInner::finish_grow`
   (`finish_grow_fresh_atom_ok`) and storing `(newCap, newPtr)` into `[selfPtr .. selfPtr + 16)`.
2. **Capacity growth** (`1 ≤ oldCap`), growing an existing `(oldPtr, oldCap)` block of
   `oldReq = elemSize * oldCap` bytes (with initialized prefix `bs`, `bs.length ≤ oldReq`) to
   `newReq = elemSize * newCap` bytes (`newCap = rawVecGrowCapGen elemSize oldCap (len + additional)`)
   via `RawVecInner::finish_grow` (`finish_grow_realloc_atom_ok`), storing `(newCap, newPtr)` into
   `[selfPtr .. selfPtr + 16)`, and refunding `freePhysRefund oldReq` to `m.Heap`.

### Disassembly Note on `rawVecMinNonZeroCap`
In the compiled `libstd` monomorphization `rINvNvMs2_..._do_reserve_and_handle..._3stdAtom`
(`+0x20`: `mov w10, #8`; `+0x3c..+0x44`: `cmp x5, #1; mov w9, #4; csel x9, x10, x9, eq`), LLVM IPSCCP
folded away the source-level `elem_size <= 1024` branch (as all internal `libstd` callers pass
`elem_size <= 1024`), so the machine code selects `if elemSize = 1 then 8 else 4` unconditionally
(agreeing with source-level `min_non_zero_cap` for all `elemSize ≤ 1024`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-! ## 1. Pure Capacity-Growth Model -/

/-- Exact minimum non-zero capacity selected by the machine code of
    `_RINvNvMs2_..._do_reserve_and_handle..._3std` (`+0x3c..+0x44`: `if elem_size == 1 then 8 else 4`). -/
def rawVecMinNonZeroCap (elemSize : Nat) : Nat :=
  if elemSize = 1 then 8 else 4

/-- Exact new element capacity selected by `RawVecInner::do_reserve_and_handle`:
    `max(max(reqCap, 2 * oldCap), rawVecMinNonZeroCap elemSize)`. -/
def rawVecGrowCapGen (elemSize oldCap reqCap : Nat) : Nat :=
  Nat.max (Nat.max reqCap (2 * oldCap)) (rawVecMinNonZeroCap elemSize)

theorem rawVecMinNonZeroCap_ge_four (elemSize : Nat) : 4 ≤ rawVecMinNonZeroCap elemSize := by
  unfold rawVecMinNonZeroCap; split <;> omega

theorem rawVecGrowCapGen_ge_req (elemSize oldCap reqCap : Nat) :
    reqCap ≤ rawVecGrowCapGen elemSize oldCap reqCap :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)

theorem rawVecGrowCapGen_ge_double (elemSize oldCap reqCap : Nat) :
    2 * oldCap ≤ rawVecGrowCapGen elemSize oldCap reqCap :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)

theorem rawVecGrowCapGen_ge_min (elemSize oldCap reqCap : Nat) :
    rawVecMinNonZeroCap elemSize ≤ rawVecGrowCapGen elemSize oldCap reqCap :=
  Nat.le_max_right _ _

theorem rawVecGrowCapGen_pos (elemSize oldCap reqCap : Nat) :
    1 ≤ rawVecGrowCapGen elemSize oldCap reqCap := by
  have := rawVecMinNonZeroCap_ge_four elemSize
  have := rawVecGrowCapGen_ge_min elemSize oldCap reqCap
  omega

theorem rawVecGrowCapGen_gt_old (elemSize oldCap reqCap : Nat) :
    oldCap < rawVecGrowCapGen elemSize oldCap reqCap := by
  have := rawVecGrowCapGen_ge_double elemSize oldCap reqCap
  have := rawVecGrowCapGen_pos elemSize oldCap reqCap
  omega

theorem rawVecGrowCapGen_eq_u8 : rawVecGrowCapGen 1 = Pure.rawVecGrowCap := by
  funext oldCap reqCap; rfl

theorem rawVecGrowCapGen_le_of_bounds {elemSize oldCap reqCap bound : Nat}
    (hreq : reqCap ≤ bound) (hdbl : 2 * oldCap ≤ bound)
    (hmin : rawVecMinNonZeroCap elemSize ≤ bound) :
    rawVecGrowCapGen elemSize oldCap reqCap ≤ bound :=
  Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hreq, hdbl⟩, hmin⟩

/-! ## 2. General-Layout `AbiSpec` Contracts -/

/-- Non-OOM initial-allocation contract for `RawVecInner::do_reserve_and_handle` on an empty
    `RawVecInner` (`oldCap = 0`) with arbitrary element layout `(elemAlign, elemSize)` satisfying
    `1 ≤ elemSize`, `elemAlign ≤ 16`, and `elemAlign ≤ elemSize`. -/
def doReserveFreshSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize : Nat)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost newReq ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heap physAvail slotsAvail
  post := fun rb _rb' =>
    let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗
      heap (physAvail - Mallocng.Pure.mallocPhysCost newReq)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost newReq)

#derive_abi_frames doReserveFreshSpec

/-- Non-OOM growth contract for `RawVecInner::do_reserve_and_handle` on a non-empty `RawVecInner`
    (`1 ≤ oldCap`, `oldPtr ≠ 0#64`) with arbitrary element layout `(elemAlign, elemSize)` satisfying
    `1 ≤ elemSize`, `elemAlign ≤ 16`, and `elemAlign ≤ elemSize`. -/
def doReserveGrowSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
      newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.reallocPhysCost newReq ≤ physAvail ∧
      Mallocng.Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heap physAvail slotsAvail
  post := fun rb _rb' =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - Mallocng.Pure.reallocPhysCost newReq + Mallocng.Pure.freePhysRefund oldReq)
        (slotsAvail - Mallocng.Pure.reallocSlotsCost newReq)

#derive_abi_frames doReserveGrowSpec

/-! ## 3. Arithmetic & Separation-Logic Bridge Helpers -/

private theorem newCap_le_newReq {elemSize oldCap req : Nat} (hsz : 1 ≤ elemSize) :
    rawVecGrowCapGen elemSize oldCap req ≤ elemSize * rawVecGrowCapGen elemSize oldCap req := by
  simpa using Nat.mul_le_mul_right (rawVecGrowCapGen elemSize oldCap req) hsz

private theorem elemSize_le_newReq {elemSize oldCap req : Nat} :
    elemSize ≤ elemSize * rawVecGrowCapGen elemSize oldCap req := by
  simpa using Nat.mul_le_mul_left elemSize (rawVecGrowCapGen_pos elemSize oldCap req)

private theorem cap_lt_pow64 {elemSize oldCap req : Nat} (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap req ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    rawVecGrowCapGen elemSize oldCap req < 2 ^ 64 := by
  have hle := Nat.le_trans (newCap_le_newReq hsz) hmax
  dsimp [Mallocng.Pure.MAX_MALLOC_REQ] at hle; omega

private theorem elemSize_lt_pow64 {elemSize oldCap req : Nat}
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap req ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    elemSize < 2 ^ 64 := by
  have hle := Nat.le_trans elemSize_le_newReq hmax
  dsimp [Mallocng.Pure.MAX_MALLOC_REQ] at hle; omega

private theorem req_sum_lt_pow64 {elemSize oldCap a b : Nat} (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap (a + b) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    a + b < 2 ^ 64 := by
  have := cap_lt_pow64 hsz hmax; have := rawVecGrowCapGen_ge_req elemSize oldCap (a + b); omega

private theorem oldCap_dbl_lt_pow64 {elemSize oldCap req : Nat} (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap req ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    2 * oldCap < 2 ^ 64 := by
  have := cap_lt_pow64 hsz hmax; have := rawVecGrowCapGen_ge_double elemSize oldCap req; omega

private theorem bv_max_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if BitVec.ofNat 64 y < BitVec.ofNat 64 x then BitVec.ofNat 64 x else BitVec.ofNat 64 y) =
      BitVec.ofNat 64 (Nat.max x y) := by
  have hlt_iff : (BitVec.ofNat 64 y < BitVec.ofNat 64 x) ↔ y < x := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases hlt : y < x
  · have htrue : BitVec.ofNat 64 y < BitVec.ofNat 64 x := hlt_iff.mpr hlt
    have hmax : Nat.max x y = x := Nat.max_eq_left (Nat.le_of_lt hlt)
    simp [htrue, hmax]
  · have hfalse : ¬ (BitVec.ofNat 64 y < BitVec.ofNat 64 x) := fun h => hlt (hlt_iff.mp h)
    have hmax : Nat.max x y = y := Nat.max_eq_right (Nat.le_of_not_lt hlt)
    simp [hfalse, hmax]

private theorem minCap_bv_eq {elemSize : Nat} (hsz_lt : elemSize < 2 ^ 64) :
    (if (BitVec.ofNat 64 elemSize == 1#64) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
     else
      BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) =
      BitVec.ofNat 64 (rawVecMinNonZeroCap elemSize) := by
  by_cases h1 : elemSize = 1
  · subst h1
    rfl
  · have hne : BitVec.ofNat 64 elemSize ≠ 1#64 := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt] at ht
      exact h1 ht
    have hbeq : (BitVec.ofNat 64 elemSize == 1#64) = false := beq_eq_false_iff_ne.mpr hne
    simp [rawVecMinNonZeroCap, h1, hbeq]

private theorem grow_cap_eval_gen {elemSize oldCap : Nat} {x1 x2 : BitVec 64}
    (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) ≤
      Mallocng.Pure.MAX_MALLOC_REQ) :
    let minCap := BitVec.ofNat 64 (rawVecMinNonZeroCap elemSize)
    let sum := x2 + x1
    let dbl := (BitVec.ofNat 64 oldCap) <<< 1
    let m1 := if decide (dbl < sum) = true then sum else dbl
    let m2 := if decide (minCap < m1) = true then m1 else minCap
    m2 = BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)) := by
  have hsum_lt : x1.toNat + x2.toNat < 2 ^ 64 := req_sum_lt_pow64 hsz hmax
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := oldCap_dbl_lt_pow64 hsz hmax
  have hsum_eq : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm x2.toNat x1.toNat,
      Nat.mod_eq_of_lt hsum_lt]
  have hdbl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    have hold_lt : oldCap < 2 ^ 64 := by omega
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hold_lt, Nat.shiftLeft_eq]
    have hmul2 : oldCap * 2 ^ 1 = 2 * oldCap := by omega
    rw [hmul2, Nat.mod_eq_of_lt hdbl_lt]
  dsimp only
  simp only [decide_eq_true_eq, hsum_eq, hdbl_eq]
  rw [bv_max_if hsum_lt hdbl_lt]
  have hm1_lt : Nat.max (x1.toNat + x2.toNat) (2 * oldCap) < 2 ^ 64 := by
    unfold Nat.max; omega
  have hmin_lt : rawVecMinNonZeroCap elemSize < 2 ^ 64 := by
    unfold rawVecMinNonZeroCap; split <;> decide
  rw [bv_max_if hm1_lt hmin_lt]
  rfl

private theorem grow_cap_reg_fresh {elemSize : Nat} {x1 x2 : BitVec 64}
    (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat) ≤
      Mallocng.Pure.MAX_MALLOC_REQ) :
    (let minCap := if (BitVec.ofNat 64 elemSize == 1#64) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
       else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat)) := by
  dsimp only
  rw [minCap_bv_eq (elemSize_lt_pow64 hmax)]
  exact grow_cap_eval_gen (oldCap := 0) hsz hmax

private theorem grow_cap_reg_grow {elemSize oldCap : Nat} {x1 x2 : BitVec 64}
    (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) ≤
      Mallocng.Pure.MAX_MALLOC_REQ) :
    (let minCap := if (BitVec.ofNat 64 elemSize == 1#64) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
       else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)) := by
  dsimp only
  rw [minCap_bv_eq (elemSize_lt_pow64 hmax)]
  exact grow_cap_eval_gen (oldCap := oldCap) hsz hmax

private theorem sp_out_no_wrap {sp : BitVec 64} (h64 : 64 ≤ sp.toNat) :
    ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    have hle : (64#64 : BitVec 64) ≤ sp := by
      rw [BitVec.le_def]
      change 64 ≤ sp.toNat
      exact h64
    rw [BitVec.toNat_sub_of_le hle]
    rfl
  have hadd : ((sp - 64#64) + 8#64).toNat = (sp.toNat - 64) + 8 := by
    rw [BitVec.toNat_add, hsub]
    change (sp.toNat - 64 + 8) % 2 ^ 64 = sp.toNat - 64 + 8
    exact Nat.mod_eq_of_lt (by omega)
  omega

private theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  have hlen1 : (leBytes64 a).length = 8 := by simp [leBytes64]
  have hlen2 : (leBytes64 b).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ
  exact happ.symm

private theorem out_pair_eq (sp newPtr reqBv : BitVec 64) (R : SepProp) :
    (ptsToU64 (sp - 64#64 + 16#64) .full newPtr ∗
      (ptsToU64 (sp - 64#64 + 24#64) .full reqBv ∗ R)) =
      (ptsTo (sp - 64#64 + 16#64) .full (leBytes64 newPtr ++ leBytes64 reqBv) ∗ R) := by
  rw [← sepConj_assoc]
  have ha : sp - 64#64 + 24#64 = (sp - 64#64 + 16#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha, ptsToU64_pair_eq]

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by ac_rfl
  rw [h]; exact Reaches.pure_left hk

private theorem bupd_post_ptr {ctx : SepProp} {selfPtr newPtr capBv : BitVec 64}
    {newReq : Nat} {tail : BitVec 64 → SepProp}
    (h : (ctx ∗ ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗ tail newPtr) ⊢
      |==> (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
        ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗ tail newPtr)) :
    (ctx ∗ ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗ tail newPtr) ⊢
    |==> (∃ₛ p : BitVec 64,
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + newReq ≤ USER_VA_LIMIT ∧ p.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full p ∗ tail p) :=
  Entails.trans h (bupd_mono (sepExists_intro
    (fun p =>
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + newReq ≤ USER_VA_LIMIT ∧ p.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full p ∗ tail p) newPtr))

/-! ## 4. Machine-Code Verification Theorems -/

theorem do_reserve_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id 0x54 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
      ctx (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize
        physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [doReserveFreshSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hself16, hx3, hx4, hsz1, halign16, halignSz, hreqMax, hphys, hslots⟩ => ?_
  subst hx0
  let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
  let newReq := elemSize * newCap
  have hsum_lt : rb.x1.toNat + rb.x2.toNat < 2 ^ 64 := req_sum_lt_pow64 hsz1 hreqMax
  have hcap_lt64 : newCap < 2 ^ 64 := cap_lt_pow64 hsz1 hreqMax
  have hsz_lt64 : elemSize < 2 ^ 64 := elemSize_lt_pow64 hreqMax
  have halign_lt64 : elemAlign < 2 ^ 64 := by omega
  have hreq_pos : 1 ≤ newReq := Nat.le_trans hsz1 elemSize_le_newReq
  have halign_le_req : elemAlign ≤ newReq := Nat.le_trans halignSz elemSize_le_newReq
  have hcap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  have hsz_toNat : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt64]
  have halign_toNat : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt halign_lt64]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64
  sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps
    rw [hx3, hx4, grow_cap_reg_fresh hsz1 hreqMax]
    have hout_bound : ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := sp_out_no_wrap hsp_bound
    have hmul_new : (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat = newReq := by
      rw [hsz_toNat, hcap_toNat]
    have hpure_fg :
        True ∧ (rb.sp - 64#64 + 8#64).toNat ≤ 18446744073709551592 ∧ True ∧
          1 ≤ (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
          (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          (BitVec.ofNat 64 elemAlign).toNat ≤ 16 ∧
          (BitVec.ofNat 64 elemAlign).toNat ≤ (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
          Mallocng.Pure.mallocPhysCost ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat) ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat) ≤ slotsAvail := by
      rw [hmul_new, halign_toNat]
      exact ⟨trivial, by omega, trivial, hreq_pos, hreqMax, halign16, halign_le_req, hphys, hslots⟩
    have hfg := finish_grow_fresh_atom_ok m ((rb.sp - 64#64) + 8#64) physAvail slotsAvail allocStackNeed
      hcode_fg hven_shim hven_alloc hshim halloc
    sym_call hfg
    dsimp only [newReq, newCap] at hmul_new
    rw [hmul_new, out_pair_eq]
    sym_steps
    sym_stack_free
    rw [← ptsToU64_pair_eq]
    sym_ret
    refine bupd_post_ptr (tail := fun p => ptsToUninit p newReq ∗ m.Block p newReq ∗
      m.Heap (physAvail - Mallocng.Pure.mallocPhysCost newReq)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost newReq)) ?_
    sep_frame

theorem do_reserve_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id 0x54 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
      ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
      ctx (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        physAvail slotsAvail reallocStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [doReserveGrowSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hself16, hx3, hx4, hsz1, halign16, halignSz, hold1, hold_ne, hbsOld, hreqMax, hphys, hslots⟩ => ?_
  subst hx0
  let oldReq := elemSize * oldCap
  let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
  let newReq := elemSize * newCap
  have hsum_lt : rb.x1.toNat + rb.x2.toNat < 2 ^ 64 := req_sum_lt_pow64 hsz1 hreqMax
  have hold_lt64 : oldCap < 2 ^ 64 := by have := oldCap_dbl_lt_pow64 hsz1 hreqMax; omega
  have hcap_lt64 : newCap < 2 ^ 64 := cap_lt_pow64 hsz1 hreqMax
  have hsz_lt64 : elemSize < 2 ^ 64 := elemSize_lt_pow64 hreqMax
  have halign_lt64 : elemAlign < 2 ^ 64 := by omega
  have hreq_pos : 1 ≤ newReq := Nat.le_trans hsz1 elemSize_le_newReq
  have halign_le_req : elemAlign ≤ newReq := Nat.le_trans halignSz elemSize_le_newReq
  have hold_le_new : oldCap ≤ newCap := by
    have := rawVecGrowCapGen_ge_double elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    dsimp [newCap]; omega
  have holdReq_le_newReq : oldReq ≤ newReq := Nat.mul_le_mul_left elemSize hold_le_new
  have hold_toNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt64]
  have hcap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  have hsz_toNat : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt64]
  have halign_toNat : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt halign_lt64]
  have hold_bv_ne : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro heq; have ht := congrArg BitVec.toNat heq; rw [hold_toNat] at ht
    change oldCap = 0 at ht; omega
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64
  sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps
    rw [hx3, hx4, grow_cap_reg_grow hsz1 hreqMax]
    have hout_bound : ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := sp_out_no_wrap hsp_bound
    have hmul_old : (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat = oldReq := by
      rw [hsz_toNat, hold_toNat]
    have hmul_new : (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat = newReq := by
      rw [hsz_toNat, hcap_toNat]
    have hpure_fg :
        True ∧ (rb.sp - 64#64 + 8#64).toNat ≤ 18446744073709551592 ∧ BitVec.ofNat 64 oldCap ≠ 0#64 ∧
          True ∧ oldPtr ≠ 0#64 ∧
          bs.length ≤ (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat ∧
          (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat ≤
            (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
          1 ≤ (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
          (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          (BitVec.ofNat 64 elemAlign).toNat ≤ 16 ∧
          (BitVec.ofNat 64 elemAlign).toNat ≤ (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
          Mallocng.Pure.reallocPhysCost ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat) ≤ physAvail ∧
          Mallocng.Pure.reallocSlotsCost ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat) ≤ slotsAvail := by
      rw [hmul_old, hmul_new, halign_toNat]
      exact ⟨trivial, by omega, hold_bv_ne, trivial, hold_ne, hbsOld, holdReq_le_newReq,
        hreq_pos, hreqMax, halign16, halign_le_req, hphys, hslots⟩
    have hblk_eq : m.Block oldPtr oldReq =
        m.Block oldPtr ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat) := by rw [hmul_old]
    have huninit_eq : ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) =
        ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length)
          ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat - bs.length) := by rw [hmul_old]
    sep_rw [Entails.of_eq hblk_eq]
    sep_rw [Entails.of_eq huninit_eq]
    have hfg := finish_grow_realloc_atom_ok m ((rb.sp - 64#64) + 8#64) oldPtr bs
      physAvail slotsAvail reallocStackNeed hcode_fg hven_realloc hrealloc
    sym_call hfg
    dsimp only [oldReq, newReq, newCap] at hmul_old hmul_new
    rw [hmul_old, hmul_new, out_pair_eq]
    sym_steps
    sym_stack_free
    rw [← ptsToU64_pair_eq]
    sym_ret
    refine bupd_post_ptr (tail := fun p =>
      ptsTo p .full bs ∗ ptsToUninit (p + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      m.Block p newReq ∗ m.Heap (physAvail - Mallocng.Pure.reallocPhysCost newReq +
        Mallocng.Pure.freePhysRefund oldReq) (slotsAvail - Mallocng.Pure.reallocSlotsCost newReq)) ?_
    sep_frame

@[fn_spec "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std"]
theorem do_reserve_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std" =
      pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id 0x54 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std")
      ctx (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize
        physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  exact do_reserve_fresh_atom_ok m selfPtr oldPtr elemAlign elemSize
    physAvail slotsAvail allocStackNeed hcode hcode_fg hven_fg hven_shim hven_alloc hshim halloc

@[fn_spec "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std"]
theorem do_reserve_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std" =
      pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id 0x54 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
      ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std")
      ctx (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        physAvail slotsAvail reallocStackNeed) := by
  rw [hsym]
  exact do_reserve_grow_atom_ok m selfPtr oldPtr elemAlign elemSize oldCap bs
    physAvail slotsAvail reallocStackNeed hcode hcode_fg hven_fg hven_realloc hrealloc

end VerifiedLibraries.RustStd
end
