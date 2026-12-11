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
# `RawVecInner::do_reserve_and_handle` (`VerifiedLibraries.RustStd.Proofs.Alloc.DoReserve`)

Verifies `_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std`
(`140` B) for `Vec<u8>` (`elem_align = 1#64`, `elem_size = 1#64`) in both non-OOM regimes:
1. **Initial allocation** (`oldCap = 0`), allocating `newCap = Pure.rawVecGrowCap 0 (len + additional)`
   bytes via `RawVecInner::finish_grow` (`finish_grow_fresh_atom_ok`) and storing `(newCap, newPtr)`
   into `[selfPtr .. selfPtr + 16)`.
2. **Capacity doubling / growth** (`oldCap ≥ 1`), growing an existing `(oldPtr, oldCap)` block with
   initialized prefix `bs` (`bs.length ≤ oldCap`) to `newCap = Pure.rawVecGrowCap oldCap (len + additional)`
   bytes via `RawVecInner::finish_grow` (`finish_grow_realloc_atom_ok`), storing `(newCap, newPtr)`
   into `[selfPtr .. selfPtr + 16)`, and refunding `freePhysRefund oldCap` to `m.Heap`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-- Non-OOM initial-allocation contract for `RawVecInner::do_reserve_and_handle` on an empty
    `RawVecInner` (`oldCap = 0`, `elem_align = 1#64`, `elem_size = 1#64`). -/
def doReserveFreshU8Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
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
    heap physAvail slotsAvail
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
      heap (physAvail - Mallocng.Pure.mallocPhysCost newCap)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap)

#derive_abi_frames doReserveFreshU8Spec

/-- Non-OOM growth contract for `RawVecInner::do_reserve_and_handle` on a non-empty `RawVecInner`
    (`1 ≤ oldCap`, `oldPtr ≠ 0#64`, `elem_align = 1#64`, `elem_size = 1#64`). -/
def doReserveGrowU8Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + reallocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧
      selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = 1#64 ∧
      rb.x4 = 1#64 ∧
      1 ≤ oldCap ∧
      oldPtr ≠ 0#64 ∧
      bs.length ≤ oldCap ∧
      newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.reallocPhysCost newCap ≤ physAvail ∧
      Mallocng.Pure.reallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
    ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block oldPtr oldCap ∗
    heap physAvail slotsAvail
  post := fun rb _rb' =>
    let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧
        newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗
      heap (physAvail - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund oldCap)
        (slotsAvail - Mallocng.Pure.reallocSlotsCost newCap)

#derive_abi_frames doReserveGrowU8Spec

private theorem req_sum_lt_pow64 {oldCap a b : Nat}
    (h : Pure.rawVecGrowCap oldCap (a + b) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    a + b < 2 ^ 64 := by
  have hle := Pure.rawVecGrowCap_ge_req oldCap (a + b)
  dsimp [Mallocng.Pure.MAX_MALLOC_REQ] at h
  omega

private theorem oldCap_lt_pow64 {oldCap req : Nat}
    (h : Pure.rawVecGrowCap oldCap req ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    2 * oldCap < 2 ^ 64 := by
  have hle := Pure.rawVecGrowCap_ge_double oldCap req
  dsimp [Mallocng.Pure.MAX_MALLOC_REQ] at h
  omega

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

private theorem grow_cap_eval_u8 {oldCap : Nat} {x1 x2 : BitVec 64}
    (hmax : Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    let sum := x2 + x1
    let dbl := (BitVec.ofNat 64 oldCap) <<< 1
    let m1 := if decide (dbl < sum) = true then sum else dbl
    let m2 := if decide (8#64 < m1) = true then m1 else 8#64
    m2 = BitVec.ofNat 64 (Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat)) := by
  have hsum_lt : x1.toNat + x2.toNat < 2 ^ 64 := req_sum_lt_pow64 hmax
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := oldCap_lt_pow64 hmax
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
  have hm1 := bv_max_if hsum_lt hdbl_lt
  rw [hm1]
  have hm1_lt : Nat.max (x1.toNat + x2.toNat) (2 * oldCap) < 2 ^ 64 := by
    have hle8 : Nat.max (x1.toNat + x2.toNat) (2 * oldCap) ≤
        Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat) := by
      unfold Pure.rawVecGrowCap
      exact Nat.le_max_left _ 8
    dsimp [Mallocng.Pure.MAX_MALLOC_REQ] at hmax
    omega
  have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  rw [h8, bv_max_if hm1_lt (by omega)]
  rfl

private theorem grow_cap_reg_fresh {x1 x2 : BitVec 64}
    (hmax : Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (let minCap := if (1#64 == 1#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
       else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
       else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat)) :=
  grow_cap_eval_u8 (oldCap := 0) hmax

private theorem grow_cap_reg_grow {oldCap : Nat} {x1 x2 : BitVec 64}
    (hmax : Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (let minCap := if (1#64 == 1#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
       else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then BitVec.ofNat 64 oldCap <<< 1
       else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat)) :=
  grow_cap_eval_u8 (oldCap := oldCap) hmax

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

private theorem out_pair_eq (sp newPtr capBv : BitVec 64) (R : SepProp) :
    (ptsToU64 (sp - 64#64 + 16#64) .full newPtr ∗
      (ptsToU64 (sp - 64#64 + 24#64) .full capBv ∗ R)) =
      (ptsTo (sp - 64#64 + 16#64) .full (leBytes64 newPtr ++ leBytes64 capBv) ∗ R) := by
  rw [← sepConj_assoc]
  have ha : sp - 64#64 + 24#64 = (sp - 64#64 + 16#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha, ptsToU64_pair_eq]

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by ac_rfl
  rw [h]; exact Reaches.pure_left hk

private theorem bupd_fresh_post {ctx : SepProp} {block : BitVec 64 → Nat → SepProp}
    {heap : Nat → Nat → SepProp} {selfPtr newPtr : BitVec 64}
    {newCap physRem slotsRem : Nat}
    (h : (ctx ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsToUninit newPtr newCap ∗
        block newPtr newCap ∗ heap physRem slotsRem) ⊢
      |==> (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsToUninit newPtr newCap ∗
        block newPtr newCap ∗ heap physRem slotsRem)) :
    (ctx ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsToUninit newPtr newCap ∗
      block newPtr newCap ∗ heap physRem slotsRem) ⊢
    |==> (∃ₛ p : BitVec 64,
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + newCap ≤ USER_VA_LIMIT ∧ p.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full p ∗ ptsToUninit p newCap ∗
      block p newCap ∗ heap physRem slotsRem) :=
  Entails.trans h (bupd_mono (sepExists_intro
    (fun p =>
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + newCap ≤ USER_VA_LIMIT ∧ p.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full p ∗ ptsToUninit p newCap ∗
      block p newCap ∗ heap physRem slotsRem) newPtr))

private theorem bupd_grow_post {ctx : SepProp} {block : BitVec 64 → Nat → SepProp}
    {heap : Nat → Nat → SepProp} {selfPtr newPtr : BitVec 64} {bs : List (BitVec 8)}
    {newCap physRem slotsRem : Nat}
    (h : (ctx ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsTo newPtr .full bs ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
        block newPtr newCap ∗ heap physRem slotsRem) ⊢
      |==> (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsTo newPtr .full bs ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
        block newPtr newCap ∗ heap physRem slotsRem)) :
    (ctx ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗ heap physRem slotsRem) ⊢
    |==> (∃ₛ p : BitVec 64,
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + newCap ≤ USER_VA_LIMIT ∧ p.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full p ∗ ptsTo p .full bs ∗
      ptsToUninit (p + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block p newCap ∗ heap physRem slotsRem) :=
  Entails.trans h (bupd_mono (sepExists_intro
    (fun p =>
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + newCap ≤ USER_VA_LIMIT ∧ p.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full p ∗ ptsTo p .full bs ∗
      ptsToUninit (p + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block p newCap ∗ heap physRem slotsRem) newPtr))

theorem do_reserve_fresh_u8_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg :
      pl.veneerAt
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
        0x54 = none)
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
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
      ctx
      (doReserveFreshU8Spec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [doReserveFreshU8Spec]
  refine reaches_pure_4th fun ⟨hx0, hself16, hx3, hx4, hcapMax, hphys, hslots⟩ => ?_
  subst hx0
  let newCap := Pure.rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
  have hsum_lt : rb.x1.toNat + rb.x2.toNat < 2 ^ 64 := req_sum_lt_pow64 hcapMax
  have hcap_lt64 : newCap < 2 ^ 64 := by
    dsimp [newCap]; dsimp [Mallocng.Pure.MAX_MALLOC_REQ] at hcapMax; omega
  have hcap_ge8 : 8 ≤ newCap := Pure.rawVecGrowCap_ge_eight 0 (rb.x1.toNat + rb.x2.toNat)
  have hcap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64
  sym_steps
  sym_branch hbr_ovf
  · exfalso
    simp at hbr_ovf
    omega
  · sym_steps
    rw [hx3, hx4, grow_cap_reg_fresh hcapMax]
    have hout_bound : ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := sp_out_no_wrap hsp_bound
    have h1mul : 1 * (BitVec.ofNat 64 newCap).toNat = newCap := by rw [Nat.one_mul, hcap_toNat]
    have hpure_fg :
        True ∧
          (rb.sp - 64#64 + 8#64).toNat ≤ 18446744073709551592 ∧
          True ∧
          1 ≤ 1 * (BitVec.ofNat 64 newCap).toNat ∧
          1 * (BitVec.ofNat 64 newCap).toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          True ∧
          1 ≤ 1 * (BitVec.ofNat 64 newCap).toNat ∧
          Mallocng.Pure.mallocPhysCost (1 * (BitVec.ofNat 64 newCap).toNat) ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost (1 * (BitVec.ofNat 64 newCap).toNat) ≤ slotsAvail := by
      rw [h1mul]
      exact ⟨trivial, by omega, trivial, by omega, hcapMax, trivial, by omega, hphys, hslots⟩
    have hfg := finish_grow_fresh_atom_ok m ((rb.sp - 64#64) + 8#64) physAvail slotsAvail allocStackNeed
      hcode_fg hven_shim hven_alloc hshim halloc
    sym_call hfg
    dsimp only [newCap] at h1mul
    rw [h1mul, out_pair_eq]
    sym_steps
    sym_stack_free
    rw [← ptsToU64_pair_eq]
    sym_ret
    refine bupd_fresh_post ?_
    sep_frame

theorem do_reserve_grow_u8_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg :
      pl.veneerAt
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
        0x54 = none)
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
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
      ctx
      (doReserveGrowU8Spec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail reallocStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [doReserveGrowU8Spec]
  refine reaches_pure_4th
    fun ⟨hx0, hself16, hx3, hx4, hold1, hold_ne, hbsOld, hcapMax, hphys, hslots⟩ => ?_
  subst hx0
  let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
  have hsum_lt : rb.x1.toNat + rb.x2.toNat < 2 ^ 64 := req_sum_lt_pow64 hcapMax
  have hold_lt64 : oldCap < 2 ^ 64 := by
    have := oldCap_lt_pow64 hcapMax; omega
  have hcap_lt64 : newCap < 2 ^ 64 := by
    dsimp [newCap]; dsimp [Mallocng.Pure.MAX_MALLOC_REQ] at hcapMax; omega
  have hcap_ge8 : 8 ≤ newCap := Pure.rawVecGrowCap_ge_eight oldCap (rb.x1.toNat + rb.x2.toNat)
  have hold_le_new : oldCap ≤ newCap := by
    have := Pure.rawVecGrowCap_ge_double oldCap (rb.x1.toNat + rb.x2.toNat)
    dsimp [newCap]; omega
  have hold_toNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt64]
  have hcap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  have hold_bv_ne : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro heq
    have ht := congrArg BitVec.toNat heq
    rw [hold_toNat] at ht
    change oldCap = 0 at ht
    omega
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64
  sym_steps
  sym_branch hbr_ovf
  · exfalso
    simp at hbr_ovf
    omega
  · sym_steps
    rw [hx3, hx4, grow_cap_reg_grow hcapMax]
    have hout_bound : ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := sp_out_no_wrap hsp_bound
    have h1old : 1 * (BitVec.ofNat 64 oldCap).toNat = oldCap := by rw [Nat.one_mul, hold_toNat]
    have h1new : 1 * (BitVec.ofNat 64 newCap).toNat = newCap := by rw [Nat.one_mul, hcap_toNat]
    have hpure_fg :
        True ∧
          (rb.sp - 64#64 + 8#64).toNat ≤ 18446744073709551592 ∧
          BitVec.ofNat 64 oldCap ≠ 0#64 ∧
          True ∧
          oldPtr ≠ 0#64 ∧
          bs.length ≤ 1 * (BitVec.ofNat 64 oldCap).toNat ∧
          1 * (BitVec.ofNat 64 oldCap).toNat ≤ 1 * (BitVec.ofNat 64 newCap).toNat ∧
          1 ≤ 1 * (BitVec.ofNat 64 newCap).toNat ∧
          1 * (BitVec.ofNat 64 newCap).toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          True ∧
          1 ≤ 1 * (BitVec.ofNat 64 newCap).toNat ∧
          Mallocng.Pure.reallocPhysCost (1 * (BitVec.ofNat 64 newCap).toNat) ≤ physAvail ∧
          Mallocng.Pure.reallocSlotsCost (1 * (BitVec.ofNat 64 newCap).toNat) ≤ slotsAvail := by
      rw [h1old, h1new]
      exact ⟨trivial, by omega, hold_bv_ne, trivial, hold_ne, hbsOld, hold_le_new,
        by omega, hcapMax, trivial, by omega, hphys, hslots⟩
    have hblk_eq : m.Block oldPtr oldCap = m.Block oldPtr ((1#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat) := by
      change m.Block oldPtr oldCap = m.Block oldPtr (1 * (BitVec.ofNat 64 oldCap).toNat); rw [h1old]
    have huninit_eq : ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) =
        ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) ((1#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat - bs.length) := by
      change _ = ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (1 * (BitVec.ofNat 64 oldCap).toNat - bs.length); rw [h1old]
    sep_rw [Entails.of_eq hblk_eq]
    sep_rw [Entails.of_eq huninit_eq]
    have hfg := finish_grow_realloc_atom_ok m ((rb.sp - 64#64) + 8#64) oldPtr bs
      physAvail slotsAvail reallocStackNeed hcode_fg hven_realloc hrealloc
    sym_call hfg
    dsimp only [newCap] at h1new
    rw [h1old, h1new, out_pair_eq]
    sym_steps
    sym_stack_free
    rw [← ptsToU64_pair_eq]
    sym_ret
    refine bupd_grow_post ?_
    sep_frame

@[fn_spec "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std"]
theorem do_reserve_fresh_u8_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym :
      pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std" =
        pl.atomAddr
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg :
      pl.veneerAt
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
        0x54 = none)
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
      (pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std")
      ctx
      (doReserveFreshU8Spec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  exact do_reserve_fresh_u8_atom_ok m selfPtr oldPtr physAvail slotsAvail allocStackNeed
    hcode hcode_fg hven_fg hven_shim hven_alloc hshim halloc

@[fn_spec "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std"]
theorem do_reserve_grow_u8_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym :
      pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std" =
        pl.atomAddr
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl)
    (hcode_fg :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_fg :
      pl.veneerAt
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom.id
        0x54 = none)
    (hven_realloc :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x58 = none)
    (hrealloc :
      ∀ oldReq : Nat,
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
          ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.symAddr "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3std")
      ctx
      (doReserveGrowU8Spec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail reallocStackNeed) := by
  rw [hsym]
  exact do_reserve_grow_u8_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail reallocStackNeed
    hcode hcode_fg hven_fg hven_realloc hrealloc

end VerifiedLibraries.RustStd
end
