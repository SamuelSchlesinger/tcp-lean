/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecPure

/-!
# Pure Capacity, Alignment, and Bitvector Helpers for `RawVec<T>` (`VerifiedLibraries.RustStd.Proofs.Pure.RawVecHelpersPure`)

Reusable pure arithmetic and 64-bit bitvector lemmas shared across `alloc::raw_vec::RawVecInner`
(`finish_grow`, `do_reserve_and_handle`) and `RawVec<T>::grow_one` proofs:
1. Layout-parametric capacity growth (`rawVecMinNonZeroCap`, `rawVecStdMinNonZeroCap`,
   `rawVecGrowCapGen`, `rawVecGrowOneCap`, `rawVecGrowU8Cap`) and monotonicity/bound lemmas;
2. Power-of-two alignment predicates (`IsPow2Align16`) and stack-frame `sret` slot arithmetic
   (`sp_sret_props`, `sp64_sret_props`);
3. Overflow-free 64-bit `BitVec` algebra (`bv_max_if`, `bv_add_eq_ofNat_of_lt64`,
   `bv_shl1_ofNat_eq`, `getLsbD_63_false_of_lt`, `umulh_eq_zero_of_lt64`,
   `mul_eq_ofNat_of_lt64`, `mul_toNat_of_lt64`, `not_isize_max_sub_align_lt`) and capacity-register
   evaluation (`minCap_bv_eq`, `grow_cap_eval_gen`, `grow_cap_eval_u8`, `grow_one_cap_eval`).

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.RustStd.Proofs.Pure.RawVecPure`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure

/-! ## 1. Layout-Parametric `RawVec` Capacity Growth Model -/

/-- Minimum non-zero element capacity selected by `libstd`'s compiled
    `RawVecInner::do_reserve_and_handle` (`if elemSize = 1 then 8 else 4`). -/
@[expose] def rawVecMinNonZeroCap (elemSize : Nat) : Nat :=
  if elemSize = 1 then 8 else 4

/-- Source-level `alloc::raw_vec::RawVec::MIN_NON_ZERO_CAP` (`8` for 1 B, `4` for `≤ 1024` B,
    `1` for `> 1024` B). -/
@[expose] def rawVecStdMinNonZeroCap (elemSize : Nat) : Nat :=
  if elemSize = 1 then 8 else if elemSize ≤ 1024 then 4 else 1

/-- General-layout new element capacity selected by `RawVecInner::do_reserve_and_handle`:
    `max(max(reqCap, 2 * oldCap), rawVecMinNonZeroCap elemSize)`. -/
@[expose] def rawVecGrowCapGen (elemSize oldCap reqCap : Nat) : Nat :=
  Nat.max (Nat.max reqCap (2 * oldCap)) (rawVecMinNonZeroCap elemSize)

/-- Single-element amortized growth capacity selected by `RawVec<T>::grow_one`:
    `max(minCap, 2 * oldCap)`. -/
@[expose] def rawVecGrowOneCap (minCap oldCap : Nat) : Nat :=
  Nat.max minCap (2 * oldCap)

/-- `u8` (`elemSize = 1`) capacity selected by `do_reserve_and_handle(len, additional)`:
    `rawVecGrowCap oldCap (len + additional)`. -/
@[expose] def rawVecGrowU8Cap (oldCap len additional : Nat) : Nat :=
  rawVecGrowCap oldCap (len + additional)

theorem rawVecMinNonZeroCap_one : rawVecMinNonZeroCap 1 = 8 := rfl

theorem rawVecMinNonZeroCap_ne_one {elemSize : Nat} (h : elemSize ≠ 1) :
    rawVecMinNonZeroCap elemSize = 4 := by
  unfold rawVecMinNonZeroCap
  simp [h]

theorem rawVecMinNonZeroCap_ge_four (elemSize : Nat) :
    4 ≤ rawVecMinNonZeroCap elemSize := by
  unfold rawVecMinNonZeroCap
  split <;> omega

theorem rawVecMinNonZeroCap_le_eight (elemSize : Nat) :
    rawVecMinNonZeroCap elemSize ≤ 8 := by
  unfold rawVecMinNonZeroCap
  split <;> omega

theorem rawVecStdMinNonZeroCap_eq_of_le_1024 {elemSize : Nat} (hle : elemSize ≤ 1024) :
    rawVecStdMinNonZeroCap elemSize = rawVecMinNonZeroCap elemSize := by
  unfold rawVecStdMinNonZeroCap rawVecMinNonZeroCap
  by_cases h1 : elemSize = 1
  · simp [h1]
  · simp [h1, hle]

theorem rawVecStdMinNonZeroCap_pos (elemSize : Nat) :
    1 ≤ rawVecStdMinNonZeroCap elemSize := by
  unfold rawVecStdMinNonZeroCap
  split
  · omega
  · split <;> omega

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

theorem rawVecGrowCapGen_eq_u8 : rawVecGrowCapGen 1 = rawVecGrowCap := by
  funext oldCap reqCap; rfl

theorem rawVecGrowCapGen_le_of_bounds {elemSize oldCap reqCap bound : Nat}
    (hreq : reqCap ≤ bound) (hdbl : 2 * oldCap ≤ bound)
    (hmin : rawVecMinNonZeroCap elemSize ≤ bound) :
    rawVecGrowCapGen elemSize oldCap reqCap ≤ bound :=
  Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hreq, hdbl⟩, hmin⟩

theorem rawVecGrowCapGen_mono {elemSize old1 old2 req1 req2 : Nat}
    (hold : old1 ≤ old2) (hreq : req1 ≤ req2) :
    rawVecGrowCapGen elemSize old1 req1 ≤ rawVecGrowCapGen elemSize old2 req2 := by
  refine rawVecGrowCapGen_le_of_bounds ?_ ?_ (rawVecGrowCapGen_ge_min elemSize old2 req2)
  · exact Nat.le_trans hreq (rawVecGrowCapGen_ge_req elemSize old2 req2)
  · exact Nat.le_trans (by omega) (rawVecGrowCapGen_ge_double elemSize old2 req2)

theorem rawVecGrowOneCap_ge_min (minCap oldCap : Nat) :
    minCap ≤ rawVecGrowOneCap minCap oldCap :=
  Nat.le_max_left _ _

theorem rawVecGrowOneCap_ge_double (minCap oldCap : Nat) :
    2 * oldCap ≤ rawVecGrowOneCap minCap oldCap :=
  Nat.le_max_right _ _

theorem rawVecGrowOneCap_pos {minCap : Nat} (hmin : 1 ≤ minCap) (oldCap : Nat) :
    1 ≤ rawVecGrowOneCap minCap oldCap :=
  Nat.le_trans hmin (rawVecGrowOneCap_ge_min minCap oldCap)

theorem rawVecGrowOneCap_gt_old {minCap : Nat} (hmin : 1 ≤ minCap) (oldCap : Nat) :
    oldCap < rawVecGrowOneCap minCap oldCap := by
  have h1 := rawVecGrowOneCap_pos hmin oldCap
  have h2 := rawVecGrowOneCap_ge_double minCap oldCap
  omega

theorem rawVecGrowOneCap_le_of_bounds {minCap oldCap bound : Nat}
    (hmin : minCap ≤ bound) (hdbl : 2 * oldCap ≤ bound) :
    rawVecGrowOneCap minCap oldCap ≤ bound :=
  Nat.max_le.mpr ⟨hmin, hdbl⟩

theorem rawVecGrowU8Cap_eq_max_comm (oldCap len additional : Nat) :
    rawVecGrowU8Cap oldCap len additional =
      Nat.max 8 (Nat.max (2 * oldCap) (len + additional)) := by
  unfold rawVecGrowU8Cap rawVecGrowCap MIN_NON_ZERO_CAP_U8
  dsimp only [Nat.max]
  omega

theorem rawVecGrowU8Cap_bounds (oldCap len additional : Nat) :
    8 ≤ rawVecGrowU8Cap oldCap len additional ∧
    2 * oldCap ≤ rawVecGrowU8Cap oldCap len additional ∧
    len + additional ≤ rawVecGrowU8Cap oldCap len additional := by
  rw [rawVecGrowU8Cap_eq_max_comm]
  dsimp only [Nat.max]
  omega

theorem newCap_le_elemSize_mul {elemSize oldCap req : Nat} (hsz : 1 ≤ elemSize) :
    rawVecGrowCapGen elemSize oldCap req ≤ elemSize * rawVecGrowCapGen elemSize oldCap req := by
  simpa using Nat.mul_le_mul_right (rawVecGrowCapGen elemSize oldCap req) hsz

theorem elemSize_le_elemSize_mul {elemSize oldCap req : Nat} :
    elemSize ≤ elemSize * rawVecGrowCapGen elemSize oldCap req := by
  have hpos := rawVecGrowCapGen_pos elemSize oldCap req
  simpa using Nat.mul_le_mul_left elemSize hpos

theorem req_sum_lt_pow64_of_growCap {elemSize oldCap a b : Nat} (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap (a + b) < 2 ^ 64) :
    a + b < 2 ^ 64 := by
  have h1 := rawVecGrowCapGen_ge_req elemSize oldCap (a + b)
  have h2 := newCap_le_elemSize_mul (elemSize := elemSize) (oldCap := oldCap) (req := a + b) hsz
  omega

theorem oldCap_dbl_lt_pow64_of_growCap {elemSize oldCap req : Nat} (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap req < 2 ^ 64) :
    2 * oldCap < 2 ^ 64 := by
  have h1 := rawVecGrowCapGen_ge_double elemSize oldCap req
  have h2 := newCap_le_elemSize_mul (elemSize := elemSize) (oldCap := oldCap) (req := req) hsz
  omega

/-! ## 2. Power-of-Two Alignment & Stack `sret` Slot Arithmetic -/

/-- Valid Rust fast-path alignment (`align ∈ {1, 2, 4, 8, 16}`), matching standard AArch64
    16-byte allocator guarantees. -/
@[expose] def IsPow2Align16 (align : Nat) : Prop :=
  align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16

theorem isPow2Align16_pos {align : Nat} (h : IsPow2Align16 align) : 1 ≤ align := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> omega

theorem isPow2Align16_le_16 {align : Nat} (h : IsPow2Align16 align) : align ≤ 16 := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> omega

theorem isPow2Align16_dvd_16 {align : Nat} (h : IsPow2Align16 align) : align ∣ 16 := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem mod_align_eq_zero_of_mod_16 {addr align : Nat}
    (hal : IsPow2Align16 align) (h16 : addr % 16 = 0) : addr % align = 0 := by
  rcases hal with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Non-null, 8-byte alignment, and no-wrap bounds for an `sret` slot at
    `sp - frameSize + sretOff` of size `sretSize` inside a 16-byte-aligned stack frame. -/
theorem sp_sret_props {sp : BitVec 64} {frameSize sretOff sretSize : Nat}
    (hsp_al : sp.toNat % 16 = 0)
    (hframe_le : frameSize ≤ sp.toNat)
    (hframe_al : frameSize % 16 = 0)
    (hoff_pos : 0 < sretOff)
    (hoff_al : sretOff % 8 = 0)
    (hfit : sretOff + sretSize ≤ frameSize) :
    let slot := (sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 sretOff
    slot ≠ 0#64 ∧ slot.toNat % 8 = 0 ∧ slot.toNat + sretSize ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hframe_lt : frameSize < 2 ^ 64 := by omega
  have hoff_lt : sretOff < 2 ^ 64 := by omega
  have hsub : (sp - BitVec.ofNat 64 frameSize).toNat = sp.toNat - frameSize := by
    rw [BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hframe_lt]
    · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hframe_lt]; exact hframe_le
  have hadd : ((sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 sretOff).toNat =
      (sp.toNat - frameSize) + sretOff := by
    rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt]
    exact Nat.mod_eq_of_lt (by omega)
  dsimp only []
  refine ⟨fun heq => ?_, by omega, by omega⟩
  have hz : ((sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 sretOff).toNat = 0 := by
    rw [heq]; rfl
  omega

/-- Canonical 64-byte frame / `+8` 24-byte `sret` slot (`[sp - 64 + 8 .. sp - 64 + 32)`) used by
    `RawVecInner::do_reserve_and_handle` and `RawVec<T>::grow_one`. -/
theorem sp64_sret_props {sp : BitVec 64} (hsp_al : sp.toNat % 16 = 0) (h64 : 64 ≤ sp.toNat) :
    ((sp - 64#64) + 8#64) ≠ 0#64 ∧
    ((sp - 64#64) + 8#64).toNat % 8 = 0 ∧
    ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 :=
  sp_sret_props (frameSize := 64) (sretOff := 8) (sretSize := 24)
    hsp_al h64 (by decide) (by decide) (by decide) (by decide)

/-! ## 3. Overflow-Free 64-Bit Bitvector Algebra -/

theorem bv_max_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if BitVec.ofNat 64 y < BitVec.ofNat 64 x then BitVec.ofNat 64 x else BitVec.ofNat 64 y) =
      BitVec.ofNat 64 (Nat.max x y) := by
  have hlt_iff : (BitVec.ofNat 64 y < BitVec.ofNat 64 x) ↔ y < x := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases hlt : y < x
  · simp [hlt_iff.mpr hlt, Nat.max_eq_left (Nat.le_of_lt hlt)]
  · simp [show ¬ (BitVec.ofNat 64 y < BitVec.ofNat 64 x) from fun h => hlt (hlt_iff.mp h),
      Nat.max_eq_right (Nat.le_of_not_lt hlt)]

theorem bv_add_eq_ofNat_of_lt64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    a + b = BitVec.ofNat 64 (a.toNat + b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem bv_shl1_ofNat_eq (n : Nat) :
    (BitVec.ofNat 64 n) <<< 1 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem getLsbD_63_false_of_lt {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]
  simp [Nat.testBit_lt_two_pow hn]

theorem umulh_eq_zero_of_lt64 {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have ha : (a.zeroExtend 128).toNat = a.toNat := by have := a.isLt; simp; omega
  have hb : (b.zeroExtend 128).toNat = b.toNat := by have := b.isLt; simp; omega
  have hprod : (a.zeroExtend 128 * b.zeroExtend 128).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, ha, hb, Nat.mod_eq_of_lt (by omega)]
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hprod]
  omega

theorem mul_eq_ofNat_of_lt64 {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    a * b = BitVec.ofNat 64 (a.toNat * b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem mul_toNat_of_lt64 {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

/-- General `isize::MAX + 1 - align` guard (`sz + align ≤ 2 ^ 63`) discharged by
    `RawVecInner::finish_grow`. -/
theorem not_isize_max_sub_align_lt_general {sz align : BitVec 64}
    (h : sz.toNat + align.toNat ≤ 2 ^ 63) :
    ¬ (0x8000000000000000#64 - align < sz) := by
  rw [BitVec.lt_def]
  have hal_le : align ≤ 0x8000000000000000#64 := by
    rw [BitVec.le_def]; change align.toNat ≤ 2 ^ 63; omega
  rw [BitVec.toNat_sub_of_le hal_le]
  change ¬ (2 ^ 63 - align.toNat < sz.toNat)
  omega

/-- Convenient specialization of `not_isize_max_sub_align_lt_general` for `sz ≤ 2 ^ 62` and
    `align ≤ 16`. -/
theorem not_isize_max_sub_align_lt {sz align : BitVec 64}
    (hsz : sz.toNat ≤ 2 ^ 62) (ha : align.toNat ≤ 16) :
    ¬ (0x8000000000000000#64 - align < sz) :=
  not_isize_max_sub_align_lt_general (by omega)

/-! ## 4. Pure Capacity-Register Evaluators -/

theorem minCap_bv_eq {elemSize : Nat} (hsz_lt : elemSize < 2 ^ 64) :
    (if (BitVec.ofNat 64 elemSize == 1#64) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
     else
      BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) =
      BitVec.ofNat 64 (rawVecMinNonZeroCap elemSize) := by
  have heq_iff : (BitVec.ofNat 64 elemSize == 1#64) = true ↔ elemSize = 1 := by
    rw [beq_iff_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt] at this
      exact this
    · intro h; subst h; rfl
  by_cases h1 : elemSize = 1
  · simp [rawVecMinNonZeroCap, h1]
  · simp [show ¬ ((BitVec.ofNat 64 elemSize == 1#64) = true) from fun h => h1 (heq_iff.mp h),
      rawVecMinNonZeroCap, h1]

theorem grow_cap_eval_gen {elemSize oldCap : Nat} {x1 x2 : BitVec 64}
    (hsum_lt : x1.toNat + x2.toNat < 2 ^ 64)
    (hdbl_lt : 2 * oldCap < 2 ^ 64) :
    let minCap := BitVec.ofNat 64 (rawVecMinNonZeroCap elemSize)
    let sum := x2 + x1
    let dbl := (BitVec.ofNat 64 oldCap) <<< 1
    let m1 := if decide (dbl < sum) = true then sum else dbl
    let m2 := if decide (minCap < m1) = true then m1 else minCap
    m2 = BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)) := by
  have hsum_eq : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    rw [BitVec.add_comm, bv_add_eq_ofNat_of_lt64 hsum_lt]
  have hdbl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) :=
    bv_shl1_ofNat_eq oldCap
  have hmin_lt : rawVecMinNonZeroCap elemSize < 2 ^ 64 := by
    have := rawVecMinNonZeroCap_le_eight elemSize; omega
  have hm1_lt : Nat.max (x1.toNat + x2.toNat) (2 * oldCap) < 2 ^ 64 :=
    Nat.max_lt.mpr ⟨hsum_lt, hdbl_lt⟩
  dsimp only []
  simp only [decide_eq_true_eq]
  rw [hsum_eq, hdbl_eq, bv_max_if hsum_lt hdbl_lt, bv_max_if hm1_lt hmin_lt]
  rfl

theorem grow_cap_eval_u8 {oldCap : Nat} {x1 x2 : BitVec 64}
    (hsum_lt : x1.toNat + x2.toNat < 2 ^ 64)
    (hdbl_lt : 2 * oldCap < 2 ^ 64) :
    let sum := x2 + x1
    let dbl := (BitVec.ofNat 64 oldCap) <<< 1
    let m1 := if decide (dbl < sum) = true then sum else dbl
    let m2 := if decide (8#64 < m1) = true then m1 else 8#64
    m2 = BitVec.ofNat 64 (rawVecGrowCap oldCap (x1.toNat + x2.toNat)) := by
  simpa [rawVecGrowCapGen_eq_u8, rawVecMinNonZeroCap_one] using
    grow_cap_eval_gen (elemSize := 1) (oldCap := oldCap) (x1 := x1) (x2 := x2) hsum_lt hdbl_lt

theorem grow_one_cap_eval {minCap oldCap : Nat}
    (hmin_lt : minCap < 2 ^ 64) (hdbl_lt : 2 * oldCap < 2 ^ 64) :
    let dbl := (BitVec.ofNat 64 oldCap) <<< 1
    let minBv := BitVec.ofNat 64 minCap
    (if decide (minBv < dbl) = true then dbl else minBv) =
      BitVec.ofNat 64 (rawVecGrowOneCap minCap oldCap) := by
  dsimp only []
  simp only [decide_eq_true_eq, bv_shl1_ofNat_eq, bv_max_if hdbl_lt hmin_lt]
  congr 1
  unfold rawVecGrowOneCap
  exact Nat.max_comm (2 * oldCap) minCap

end VerifiedLibraries.RustStd.Pure

end
