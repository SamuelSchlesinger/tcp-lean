/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure.SimdLanes.Core
public import ProofLib.Pure.SimdLanes.Ops

/-!
# Pure 128-Bit SIMD Fixed-Point, Narrowing, Select, & Rotate Algebra (`ProofLib.Pure.SimdLanes.Arith`)

- **Layer / Role**: Untrusted pure proof library (`ProofLib.Pure`, enforced by
  `pure-import-boundary`).
- **Purpose**: Signed saturating doubling multiply-high (`SQDMULH`/`SQRDMULH`) non-saturation
  integer bridges, multiply/shift-accumulate (`MLA`/`MLS`/`USRA`/`SSRA`), narrowing (`XTN`/`SHRN`),
  bitwise select (`BSL`/`BIT`/`BIF`), and rotate idioms.
-/

public section

namespace AtomSep.Pure

/-! ## Signed Saturating Doubling Multiply High (`SQDMULH` / `SQRDMULH`) -/

/-- Clamp mathematical integer `x` to signed 16-bit range `[-32768, 32767]` (`ASL SignedSatQ(x, 16)`). -/
@[expose] def signedSat16 (x : Int) : BitVec 16 :=
  BitVec.ofInt 16 (if 32767 < x then 32767 else if x < -32768 then -32768 else x)

/-- Clamp mathematical integer `x` to signed 32-bit range `[-2147483648, 2147483647]` (`ASL SignedSatQ(x, 32)`). -/
@[expose] def signedSat32 (x : Int) : BitVec 32 :=
  BitVec.ofInt 32 (if 2147483647 < x then 2147483647 else if x < -2147483648 then -2147483648 else x)

/-- Scalar 16-bit signed saturating doubling multiply returning high half (`SQDMULH`). -/
@[expose] def sqdmulh16 (a b : BitVec 16) : BitVec 16 :=
  signedSat16 ((2 * a.toInt * b.toInt) / 65536)

/-- Scalar 16-bit signed saturating rounding doubling multiply returning high half (`SQRDMULH`). -/
@[expose] def sqrdmulh16 (a b : BitVec 16) : BitVec 16 :=
  signedSat16 ((2 * a.toInt * b.toInt + 32768) / 65536)

/-- Whether `sqdmulh16 a b` saturates (`FPSR.QC` trigger predicate). -/
@[expose] def sqdmulh16Sat (a b : BitVec 16) : Bool :=
  let q := (2 * a.toInt * b.toInt) / 65536
  decide (32767 < q ∨ q < -32768)

/-- Whether `sqrdmulh16 a b` saturates (`FPSR.QC` trigger predicate). -/
@[expose] def sqrdmulh16Sat (a b : BitVec 16) : Bool :=
  let q := (2 * a.toInt * b.toInt + 32768) / 65536
  decide (32767 < q ∨ q < -32768)

/-- Scalar 32-bit signed saturating doubling multiply returning high half (`SQDMULH`). -/
@[expose] def sqdmulh32 (a b : BitVec 32) : BitVec 32 :=
  signedSat32 ((2 * a.toInt * b.toInt) / 4294967296)

/-- Scalar 32-bit signed saturating rounding doubling multiply returning high half (`SQRDMULH`). -/
@[expose] def sqrdmulh32 (a b : BitVec 32) : BitVec 32 :=
  signedSat32 ((2 * a.toInt * b.toInt + 2147483648) / 4294967296)

/-- Whether `sqdmulh32 a b` saturates (`FPSR.QC` trigger predicate). -/
@[expose] def sqdmulh32Sat (a b : BitVec 32) : Bool :=
  let q := (2 * a.toInt * b.toInt) / 4294967296
  decide (2147483647 < q ∨ q < -2147483648)

/-- Whether `sqrdmulh32 a b` saturates (`FPSR.QC` trigger predicate). -/
@[expose] def sqrdmulh32Sat (a b : BitVec 32) : Bool :=
  let q := (2 * a.toInt * b.toInt + 2147483648) / 4294967296
  decide (2147483647 < q ∨ q < -2147483648)

/-- Vector 16-bit lane-wise `SQDMULH` (`SQDMULH Vd.8H, Vn.8H, Vm.8H`). -/
@[expose] def simdSqdmulh16 (u v : BitVec 128) : BitVec 128 :=
  simdMap2_16 sqdmulh16 u v

/-- Vector 16-bit lane-wise `SQRDMULH` (`SQRDMULH Vd.8H, Vn.8H, Vm.8H`). -/
@[expose] def simdSqrdmulh16 (u v : BitVec 128) : BitVec 128 :=
  simdMap2_16 sqrdmulh16 u v

/-- Vector 32-bit lane-wise `SQDMULH` (`SQDMULH Vd.4S, Vn.4S, Vm.4S`). -/
@[expose] def simdSqdmulh32 (u v : BitVec 128) : BitVec 128 :=
  simdMap2_32 sqdmulh32 u v

/-- Vector 32-bit lane-wise `SQRDMULH` (`SQRDMULH Vd.4S, Vn.4S, Vm.4S`). -/
@[expose] def simdSqrdmulh32 (u v : BitVec 128) : BitVec 128 :=
  simdMap2_32 sqrdmulh32 u v

private theorem signed_mul_bounds {M u v : Int} (hM : 0 < M)
    (hu1 : -M ≤ u) (hu2 : u ≤ M - 1) (hv1 : -M ≤ v) (hv2 : v ≤ M - 1)
    (hnot : ¬(u = -M ∧ v = -M)) :
    -(M * (M - 1)) ≤ u * v ∧ u * v ≤ M * (M - 1) := by
  constructor
  · by_cases hv : 0 ≤ v
    · have h1 : 0 ≤ (u + M) * v := Int.mul_nonneg (by omega) hv
      have h2 : M * v ≤ M * (M - 1) := Int.mul_le_mul_of_nonneg_left hv2 (by omega)
      rw [Int.add_mul] at h1
      omega
    · have h1 : 0 ≤ (M - 1 - u) * (-v) := Int.mul_nonneg (by omega) (by omega)
      have h2 : (M - 1) * (-v) ≤ (M - 1) * M := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h3 : (M - 1) * M = M * (M - 1) := Int.mul_comm (M - 1) M
      rw [Int.sub_mul, Int.mul_neg, Int.mul_neg] at h1
      rw [Int.mul_neg] at h2
      omega
  · by_cases hv : 0 ≤ v
    · have h1 : 0 ≤ (M - 1 - u) * v := Int.mul_nonneg (by omega) hv
      have h2 : (M - 1) * v ≤ M * (M - 1) := by
        calc (M - 1) * v ≤ (M - 1) * (M - 1) := Int.mul_le_mul_of_nonneg_left hv2 (by omega)
          _ ≤ M * (M - 1) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.sub_mul] at h1
      omega
    · by_cases hu : u = -M
      · have hv_gt : -(M - 1) ≤ v := by omega
        subst hu
        have h2 : M * (-v) ≤ M * (M - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h3 : (-M) * v = M * (-v) := by rw [Int.neg_mul, Int.mul_neg]
        omega
      · have h1 : 0 ≤ (u + (M - 1)) * (-v) := Int.mul_nonneg (by omega) (by omega)
        have h2 : (M - 1) * (-v) ≤ (M - 1) * M :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h3 : (M - 1) * M = M * (M - 1) := Int.mul_comm (M - 1) M
        rw [Int.add_mul, Int.mul_neg, Int.mul_neg] at h1
        rw [Int.mul_neg] at h2
        omega

private theorem sqdmulh16_prod_bounds {a b : BitVec 16}
    (h : ¬(a.toInt = -32768 ∧ b.toInt = -32768)) :
    -1073709056 ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ 1073709056 := by
  have ha1 : -32768 ≤ a.toInt := BitVec.le_toInt a
  have ha2 : a.toInt < 32768 := BitVec.toInt_lt
  have hb1 : -32768 ≤ b.toInt := BitVec.le_toInt b
  have hb2 : b.toInt < 32768 := BitVec.toInt_lt
  have hm := signed_mul_bounds (M := 32768) (by omega) ha1 (by omega) hb1 (by omega) h
  omega

private theorem sqdmulh32_prod_bounds {a b : BitVec 32}
    (h : ¬(a.toInt = -2147483648 ∧ b.toInt = -2147483648)) :
    -4611686016279904256 ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ 4611686016279904256 := by
  have ha1 : -2147483648 ≤ a.toInt := BitVec.le_toInt a
  have ha2 : a.toInt < 2147483648 := BitVec.toInt_lt
  have hb1 : -2147483648 ≤ b.toInt := BitVec.le_toInt b
  have hb2 : b.toInt < 2147483648 := BitVec.toInt_lt
  have hm := signed_mul_bounds (M := 2147483648) (by omega) ha1 (by omega) hb1 (by omega) h
  omega

theorem sqdmulh16_comm (a b : BitVec 16) : sqdmulh16 a b = sqdmulh16 b a := by
  unfold sqdmulh16
  have hmul : 2 * a.toInt * b.toInt = 2 * b.toInt * a.toInt := by
    rw [Int.mul_assoc, Int.mul_comm a.toInt b.toInt, ← Int.mul_assoc]
  rw [hmul]

theorem sqrdmulh16_comm (a b : BitVec 16) : sqrdmulh16 a b = sqrdmulh16 b a := by
  unfold sqrdmulh16
  have hmul : 2 * a.toInt * b.toInt = 2 * b.toInt * a.toInt := by
    rw [Int.mul_assoc, Int.mul_comm a.toInt b.toInt, ← Int.mul_assoc]
  rw [hmul]

@[simp] theorem sqdmulh16_zero_right (a : BitVec 16) : sqdmulh16 a 0#16 = 0#16 := by
  simp [sqdmulh16, signedSat16]

@[simp] theorem sqdmulh16_zero_left (b : BitVec 16) : sqdmulh16 0#16 b = 0#16 := by
  simp [sqdmulh16, signedSat16]

@[simp] theorem sqrdmulh16_zero_right (a : BitVec 16) : sqrdmulh16 a 0#16 = 0#16 := by
  simp [sqrdmulh16, signedSat16]

@[simp] theorem sqrdmulh16_zero_left (b : BitVec 16) : sqrdmulh16 0#16 b = 0#16 := by
  simp [sqrdmulh16, signedSat16]

@[simp] theorem sqdmulh16_min_min : sqdmulh16 0x8000#16 0x8000#16 = 0x7fff#16 := by
  decide

@[simp] theorem sqrdmulh16_min_min : sqrdmulh16 0x8000#16 0x8000#16 = 0x7fff#16 := by
  decide

theorem sqdmulh16_toInt_of_not_min {a b : BitVec 16}
    (h : ¬(a.toInt = -32768 ∧ b.toInt = -32768)) :
    (sqdmulh16 a b).toInt = (2 * a.toInt * b.toInt) / 65536 := by
  obtain ⟨hlo_p, hhi_p⟩ := sqdmulh16_prod_bounds h
  have hp : 2 * a.toInt * b.toInt = 2 * (a.toInt * b.toInt) := Int.mul_assoc 2 a.toInt b.toInt
  let q := (2 * a.toInt * b.toInt) / 65536
  change (BitVec.ofInt 16 (if 32767 < q then 32767 else if q < -32768 then -32768 else q)).toInt = q
  have hq_lo : -32768 ≤ q := by omega
  have hq_hi : q ≤ 32767 := by omega
  have hclamp : (if 32767 < q then 32767 else if q < -32768 then -32768 else q) = q := by omega
  rw [hclamp]
  exact BitVec.toInt_ofInt_eq_self (by omega) hq_lo (by omega)

theorem sqdmulh16_toInt_fdiv_of_not_min {a b : BitVec 16}
    (h : ¬(a.toInt = -32768 ∧ b.toInt = -32768)) :
    (sqdmulh16 a b).toInt = (2 * a.toInt * b.toInt).fdiv 65536 := by
  rw [sqdmulh16_toInt_of_not_min h, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]

theorem sqdmulh16_toInt_shiftRight_of_not_min {a b : BitVec 16}
    (h : ¬(a.toInt = -32768 ∧ b.toInt = -32768)) :
    (sqdmulh16 a b).toInt = (2 * a.toInt * b.toInt) >>> 16 := by
  rw [sqdmulh16_toInt_of_not_min h, Int.shiftRight_eq_div_pow]
  rfl

theorem sqdmulh16_of_abs_lt {a b : BitVec 16} (hb : b.toInt.natAbs < 32768) :
    (sqdmulh16 a b).toInt = (2 * a.toInt * b.toInt) / 65536 :=
  sqdmulh16_toInt_of_not_min (by omega)

theorem sqdmulh16_of_abs_lt_left {a b : BitVec 16} (ha : a.toInt.natAbs < 32768) :
    (sqdmulh16 a b).toInt = (2 * a.toInt * b.toInt) / 65536 :=
  sqdmulh16_toInt_of_not_min (by omega)

theorem sqdmulh16_fdiv_of_abs_lt {a b : BitVec 16} (hb : b.toInt.natAbs < 32768) :
    (sqdmulh16 a b).toInt = (2 * a.toInt * b.toInt).fdiv 65536 :=
  sqdmulh16_toInt_fdiv_of_not_min (by omega)

theorem sqrdmulh16_toInt_of_not_min {a b : BitVec 16}
    (h : ¬(a.toInt = -32768 ∧ b.toInt = -32768)) :
    (sqrdmulh16 a b).toInt = (2 * a.toInt * b.toInt + 32768) / 65536 := by
  obtain ⟨hlo_p, hhi_p⟩ := sqdmulh16_prod_bounds h
  have hp : 2 * a.toInt * b.toInt = 2 * (a.toInt * b.toInt) := Int.mul_assoc 2 a.toInt b.toInt
  let q := (2 * a.toInt * b.toInt + 32768) / 65536
  change (BitVec.ofInt 16 (if 32767 < q then 32767 else if q < -32768 then -32768 else q)).toInt = q
  have hq_lo : -32768 ≤ q := by omega
  have hq_hi : q ≤ 32767 := by omega
  have hclamp : (if 32767 < q then 32767 else if q < -32768 then -32768 else q) = q := by omega
  rw [hclamp]
  exact BitVec.toInt_ofInt_eq_self (by omega) hq_lo (by omega)

theorem sqrdmulh16_toInt_fdiv_of_not_min {a b : BitVec 16}
    (h : ¬(a.toInt = -32768 ∧ b.toInt = -32768)) :
    (sqrdmulh16 a b).toInt = (2 * a.toInt * b.toInt + 32768).fdiv 65536 := by
  rw [sqrdmulh16_toInt_of_not_min h, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]

theorem sqrdmulh16_toInt_shiftRight_of_not_min {a b : BitVec 16}
    (h : ¬(a.toInt = -32768 ∧ b.toInt = -32768)) :
    (sqrdmulh16 a b).toInt = (2 * a.toInt * b.toInt + 32768) >>> 16 := by
  rw [sqrdmulh16_toInt_of_not_min h, Int.shiftRight_eq_div_pow]
  rfl

theorem sqrdmulh16_of_abs_lt {a b : BitVec 16} (hb : b.toInt.natAbs < 32768) :
    (sqrdmulh16 a b).toInt = (2 * a.toInt * b.toInt + 32768) / 65536 :=
  sqrdmulh16_toInt_of_not_min (by omega)

theorem sqrdmulh16_of_abs_lt_left {a b : BitVec 16} (ha : a.toInt.natAbs < 32768) :
    (sqrdmulh16 a b).toInt = (2 * a.toInt * b.toInt + 32768) / 65536 :=
  sqrdmulh16_toInt_of_not_min (by omega)

theorem sqrdmulh16_fdiv_of_abs_lt {a b : BitVec 16} (hb : b.toInt.natAbs < 32768) :
    (sqrdmulh16 a b).toInt = (2 * a.toInt * b.toInt + 32768).fdiv 65536 :=
  sqrdmulh16_toInt_fdiv_of_not_min (by omega)

theorem sqdmulh16Sat_eq_false_of_not_min {a b : BitVec 16}
    (h : ¬(a.toInt = -32768 ∧ b.toInt = -32768)) :
    sqdmulh16Sat a b = false := by
  obtain ⟨hlo_p, hhi_p⟩ := sqdmulh16_prod_bounds h
  have hp : 2 * a.toInt * b.toInt = 2 * (a.toInt * b.toInt) := Int.mul_assoc 2 a.toInt b.toInt
  unfold sqdmulh16Sat
  simp only [decide_eq_false_iff_not]
  omega

theorem sqrdmulh16Sat_eq_false_of_not_min {a b : BitVec 16}
    (h : ¬(a.toInt = -32768 ∧ b.toInt = -32768)) :
    sqrdmulh16Sat a b = false := by
  obtain ⟨hlo_p, hhi_p⟩ := sqdmulh16_prod_bounds h
  have hp : 2 * a.toInt * b.toInt = 2 * (a.toInt * b.toInt) := Int.mul_assoc 2 a.toInt b.toInt
  unfold sqrdmulh16Sat
  simp only [decide_eq_false_iff_not]
  omega

theorem sqdmulh16Sat_iff (a b : BitVec 16) :
    sqdmulh16Sat a b = true ↔ a.toInt = -32768 ∧ b.toInt = -32768 := by
  constructor
  · intro hsat
    apply Classical.byContradiction
    intro hnot
    rw [sqdmulh16Sat_eq_false_of_not_min hnot] at hsat
    contradiction
  · intro ⟨ha, hb⟩
    unfold sqdmulh16Sat
    rw [ha, hb]
    decide

theorem sqrdmulh16Sat_iff (a b : BitVec 16) :
    sqrdmulh16Sat a b = true ↔ a.toInt = -32768 ∧ b.toInt = -32768 := by
  constructor
  · intro hsat
    apply Classical.byContradiction
    intro hnot
    rw [sqrdmulh16Sat_eq_false_of_not_min hnot] at hsat
    contradiction
  · intro ⟨ha, hb⟩
    unfold sqrdmulh16Sat
    rw [ha, hb]
    decide

/-! ### 32-Bit `SQDMULH` / `SQRDMULH` Non-Saturation Bridge -/

theorem sqdmulh32_toInt_of_not_min {a b : BitVec 32}
    (h : ¬(a.toInt = -2147483648 ∧ b.toInt = -2147483648)) :
    (sqdmulh32 a b).toInt = (2 * a.toInt * b.toInt) / 4294967296 := by
  obtain ⟨hlo_p, hhi_p⟩ := sqdmulh32_prod_bounds h
  have hp : 2 * a.toInt * b.toInt = 2 * (a.toInt * b.toInt) := Int.mul_assoc 2 a.toInt b.toInt
  let q := (2 * a.toInt * b.toInt) / 4294967296
  change (BitVec.ofInt 32
    (if 2147483647 < q then 2147483647 else if q < -2147483648 then -2147483648 else q)).toInt = q
  have hq_lo : -2147483648 ≤ q := by omega
  have hq_hi : q ≤ 2147483647 := by omega
  have hclamp : (if 2147483647 < q then 2147483647 else if q < -2147483648 then -2147483648 else q) = q := by omega
  rw [hclamp]
  exact BitVec.toInt_ofInt_eq_self (by omega) hq_lo (by omega)

theorem sqdmulh32_of_abs_lt {a b : BitVec 32} (hb : b.toInt.natAbs < 2147483648) :
    (sqdmulh32 a b).toInt = (2 * a.toInt * b.toInt) / 4294967296 :=
  sqdmulh32_toInt_of_not_min (by omega)

theorem sqrdmulh32_toInt_of_not_min {a b : BitVec 32}
    (h : ¬(a.toInt = -2147483648 ∧ b.toInt = -2147483648)) :
    (sqrdmulh32 a b).toInt = (2 * a.toInt * b.toInt + 2147483648) / 4294967296 := by
  obtain ⟨hlo_p, hhi_p⟩ := sqdmulh32_prod_bounds h
  have hp : 2 * a.toInt * b.toInt = 2 * (a.toInt * b.toInt) := Int.mul_assoc 2 a.toInt b.toInt
  let q := (2 * a.toInt * b.toInt + 2147483648) / 4294967296
  change (BitVec.ofInt 32
    (if 2147483647 < q then 2147483647 else if q < -2147483648 then -2147483648 else q)).toInt = q
  have hq_lo : -2147483648 ≤ q := by omega
  have hq_hi : q ≤ 2147483647 := by omega
  have hclamp : (if 2147483647 < q then 2147483647 else if q < -2147483648 then -2147483648 else q) = q := by omega
  rw [hclamp]
  exact BitVec.toInt_ofInt_eq_self (by omega) hq_lo (by omega)

theorem sqrdmulh32_of_abs_lt {a b : BitVec 32} (hb : b.toInt.natAbs < 2147483648) :
    (sqrdmulh32 a b).toInt = (2 * a.toInt * b.toInt + 2147483648) / 4294967296 :=
  sqrdmulh32_toInt_of_not_min (by omega)

theorem sqdmulh32Sat_eq_false_of_not_min {a b : BitVec 32}
    (h : ¬(a.toInt = -2147483648 ∧ b.toInt = -2147483648)) :
    sqdmulh32Sat a b = false := by
  obtain ⟨hlo_p, hhi_p⟩ := sqdmulh32_prod_bounds h
  have hp : 2 * a.toInt * b.toInt = 2 * (a.toInt * b.toInt) := Int.mul_assoc 2 a.toInt b.toInt
  unfold sqdmulh32Sat
  simp only [decide_eq_false_iff_not]
  omega

theorem sqrdmulh32Sat_eq_false_of_not_min {a b : BitVec 32}
    (h : ¬(a.toInt = -2147483648 ∧ b.toInt = -2147483648)) :
    sqrdmulh32Sat a b = false := by
  obtain ⟨hlo_p, hhi_p⟩ := sqdmulh32_prod_bounds h
  have hp : 2 * a.toInt * b.toInt = 2 * (a.toInt * b.toInt) := Int.mul_assoc 2 a.toInt b.toInt
  unfold sqrdmulh32Sat
  simp only [decide_eq_false_iff_not]
  omega

theorem sqdmulh32Sat_iff (a b : BitVec 32) :
    sqdmulh32Sat a b = true ↔ a.toInt = -2147483648 ∧ b.toInt = -2147483648 := by
  constructor
  · intro hsat
    apply Classical.byContradiction
    intro hnot
    rw [sqdmulh32Sat_eq_false_of_not_min hnot] at hsat
    contradiction
  · intro ⟨ha, hb⟩
    unfold sqdmulh32Sat
    rw [ha, hb]
    decide

theorem sqrdmulh32Sat_iff (a b : BitVec 32) :
    sqrdmulh32Sat a b = true ↔ a.toInt = -2147483648 ∧ b.toInt = -2147483648 := by
  constructor
  · intro hsat
    apply Classical.byContradiction
    intro hnot
    rw [sqrdmulh32Sat_eq_false_of_not_min hnot] at hsat
    contradiction
  · intro ⟨ha, hb⟩
    unfold sqrdmulh32Sat
    rw [ha, hb]
    decide

/-! ### Vector `SQDMULH` / `SQRDMULH` Lane Indexing -/

@[simp] theorem lane16_simdSqdmulh16 (u v : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdSqdmulh16 u v) i = sqdmulh16 (lane16 u i) (lane16 v i) :=
  lane16_simdMap2_16 _ u v hi

@[simp] theorem lane16_simdSqrdmulh16 (u v : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdSqrdmulh16 u v) i = sqrdmulh16 (lane16 u i) (lane16 v i) :=
  lane16_simdMap2_16 _ u v hi

@[simp] theorem lane32_simdSqdmulh32 (u v : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdSqdmulh32 u v) i = sqdmulh32 (lane32 u i) (lane32 v i) :=
  lane32_simdMap2_32 _ u v hi

@[simp] theorem lane32_simdSqrdmulh32 (u v : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdSqrdmulh32 u v) i = sqrdmulh32 (lane32 u i) (lane32 v i) :=
  lane32_simdMap2_32 _ u v hi

theorem sLane16_simdSqdmulh16_of_abs_lt (u v : BitVec 128) {i : Nat} (hi : i < 8)
    (hb : (sLane16 v i).natAbs < 32768) :
    sLane16 (simdSqdmulh16 u v) i = (2 * sLane16 u i * sLane16 v i) / 65536 := by
  simp only [sLane16, lane16_simdSqdmulh16 u v hi]
  exact sqdmulh16_of_abs_lt hb

theorem sLane16_simdSqrdmulh16_of_abs_lt (u v : BitVec 128) {i : Nat} (hi : i < 8)
    (hb : (sLane16 v i).natAbs < 32768) :
    sLane16 (simdSqrdmulh16 u v) i = (2 * sLane16 u i * sLane16 v i + 32768) / 65536 := by
  simp only [sLane16, lane16_simdSqrdmulh16 u v hi]
  exact sqrdmulh16_of_abs_lt hb

theorem sLane32_simdSqdmulh32_of_abs_lt (u v : BitVec 128) {i : Nat} (hi : i < 4)
    (hb : (sLane32 v i).natAbs < 2147483648) :
    sLane32 (simdSqdmulh32 u v) i = (2 * sLane32 u i * sLane32 v i) / 4294967296 := by
  simp only [sLane32, lane32_simdSqdmulh32 u v hi]
  exact sqdmulh32_of_abs_lt hb

theorem sLane32_simdSqrdmulh32_of_abs_lt (u v : BitVec 128) {i : Nat} (hi : i < 4)
    (hb : (sLane32 v i).natAbs < 2147483648) :
    sLane32 (simdSqrdmulh32 u v) i = (2 * sLane32 u i * sLane32 v i + 2147483648) / 4294967296 := by
  simp only [sLane32, lane32_simdSqrdmulh32 u v hi]
  exact sqrdmulh32_of_abs_lt hb

/-! ## Multiply-Accumulate (`MLA` / `MLS`), Shift-Accumulate (`USRA` / `SSRA`),
    Narrowing (`XTN` / `XTN2`, `SHRN` / `SHRN2`), Bitwise Select (`BSL` / `BIT` / `BIF`),
    and 64-Bit Rotation Identities -/

/-- 16-lane 8-bit multiply-accumulate (`MLA Vd.16B, Vn.16B, Vm.16B`). -/
@[expose] def simdMla8 (vd vn vm : BitVec 128) : BitVec 128 :=
  ofFn8 fun i => lane8 vd i + lane8 vn i * lane8 vm i

/-- 8-lane 16-bit multiply-accumulate (`MLA Vd.8H, Vn.8H, Vm.8H`). -/
@[expose] def simdMla16 (vd vn vm : BitVec 128) : BitVec 128 :=
  ofFn16 fun i => lane16 vd i + lane16 vn i * lane16 vm i

/-- 4-lane 32-bit multiply-accumulate (`MLA Vd.4S, Vn.4S, Vm.4S`). -/
@[expose] def simdMla32 (vd vn vm : BitVec 128) : BitVec 128 :=
  ofFn32 fun i => lane32 vd i + lane32 vn i * lane32 vm i

/-- 16-lane 8-bit multiply-subtract (`MLS Vd.16B, Vn.16B, Vm.16B`). -/
@[expose] def simdMls8 (vd vn vm : BitVec 128) : BitVec 128 :=
  ofFn8 fun i => lane8 vd i - lane8 vn i * lane8 vm i

/-- 8-lane 16-bit multiply-subtract (`MLS Vd.8H, Vn.8H, Vm.8H`). -/
@[expose] def simdMls16 (vd vn vm : BitVec 128) : BitVec 128 :=
  ofFn16 fun i => lane16 vd i - lane16 vn i * lane16 vm i

/-- 4-lane 32-bit multiply-subtract (`MLS Vd.4S, Vn.4S, Vm.4S`). -/
@[expose] def simdMls32 (vd vn vm : BitVec 128) : BitVec 128 :=
  ofFn32 fun i => lane32 vd i - lane32 vn i * lane32 vm i

/-- 8-bit lane indexing for `simdMla8`. -/
@[simp] theorem lane8_simdMla8 (vd vn vm : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdMla8 vd vn vm) i = lane8 vd i + lane8 vn i * lane8 vm i :=
  lane8_ofFn8 _ hi

/-- 16-bit lane indexing for `simdMla16`. -/
@[simp] theorem lane16_simdMla16 (vd vn vm : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdMla16 vd vn vm) i = lane16 vd i + lane16 vn i * lane16 vm i :=
  lane16_ofFn16 _ hi

/-- 32-bit lane indexing for `simdMla32`. -/
@[simp] theorem lane32_simdMla32 (vd vn vm : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdMla32 vd vn vm) i = lane32 vd i + lane32 vn i * lane32 vm i :=
  lane32_ofFn32 _ hi

/-- 8-bit lane indexing for `simdMls8`. -/
@[simp] theorem lane8_simdMls8 (vd vn vm : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdMls8 vd vn vm) i = lane8 vd i - lane8 vn i * lane8 vm i :=
  lane8_ofFn8 _ hi

/-- 16-bit lane indexing for `simdMls16`. -/
@[simp] theorem lane16_simdMls16 (vd vn vm : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdMls16 vd vn vm) i = lane16 vd i - lane16 vn i * lane16 vm i :=
  lane16_ofFn16 _ hi

/-- 32-bit lane indexing for `simdMls32`. -/
@[simp] theorem lane32_simdMls32 (vd vn vm : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdMls32 vd vn vm) i = lane32 vd i - lane32 vn i * lane32 vm i :=
  lane32_ofFn32 _ hi

/-- Unsigned right shift and accumulate on 16 8-bit lanes (`USRA Vd.16B, Vn.16B, #s`). -/
@[expose] def simdUsra8 (vd vn : BitVec 128) (s : Nat) : BitVec 128 :=
  ofFn8 fun i => lane8 vd i + (lane8 vn i >>> s)

/-- Unsigned right shift and accumulate on 8 16-bit lanes (`USRA Vd.8H, Vn.8H, #s`). -/
@[expose] def simdUsra16 (vd vn : BitVec 128) (s : Nat) : BitVec 128 :=
  ofFn16 fun i => lane16 vd i + (lane16 vn i >>> s)

/-- Unsigned right shift and accumulate on 4 32-bit lanes (`USRA Vd.4S, Vn.4S, #s`). -/
@[expose] def simdUsra32 (vd vn : BitVec 128) (s : Nat) : BitVec 128 :=
  ofFn32 fun i => lane32 vd i + (lane32 vn i >>> s)

/-- Unsigned right shift and accumulate on 2 64-bit lanes (`USRA Vd.2D, Vn.2D, #s`). -/
@[expose] def simdUsra64 (vd vn : BitVec 128) (s : Nat) : BitVec 128 :=
  ofFn64 fun i => lane64 vd i + (lane64 vn i >>> s)

/-- Signed right shift and accumulate on 16 8-bit lanes (`SSRA Vd.16B, Vn.16B, #s`). -/
@[expose] def simdSsra8 (vd vn : BitVec 128) (s : Nat) : BitVec 128 :=
  ofFn8 fun i => lane8 vd i + (lane8 vn i).sshiftRight s

/-- Signed right shift and accumulate on 8 16-bit lanes (`SSRA Vd.8H, Vn.8H, #s`). -/
@[expose] def simdSsra16 (vd vn : BitVec 128) (s : Nat) : BitVec 128 :=
  ofFn16 fun i => lane16 vd i + (lane16 vn i).sshiftRight s

/-- Signed right shift and accumulate on 4 32-bit lanes (`SSRA Vd.4S, Vn.4S, #s`). -/
@[expose] def simdSsra32 (vd vn : BitVec 128) (s : Nat) : BitVec 128 :=
  ofFn32 fun i => lane32 vd i + (lane32 vn i).sshiftRight s

/-- Signed right shift and accumulate on 2 64-bit lanes (`SSRA Vd.2D, Vn.2D, #s`). -/
@[expose] def simdSsra64 (vd vn : BitVec 128) (s : Nat) : BitVec 128 :=
  ofFn64 fun i => lane64 vd i + (lane64 vn i).sshiftRight s

/-- 8-bit lane indexing for `simdUsra8`. -/
@[simp] theorem lane8_simdUsra8 (vd vn : BitVec 128) (s : Nat) {i : Nat} (hi : i < 16) :
    lane8 (simdUsra8 vd vn s) i = lane8 vd i + (lane8 vn i >>> s) :=
  lane8_ofFn8 _ hi

/-- 16-bit lane indexing for `simdUsra16`. -/
@[simp] theorem lane16_simdUsra16 (vd vn : BitVec 128) (s : Nat) {i : Nat} (hi : i < 8) :
    lane16 (simdUsra16 vd vn s) i = lane16 vd i + (lane16 vn i >>> s) :=
  lane16_ofFn16 _ hi

/-- 32-bit lane indexing for `simdUsra32`. -/
@[simp] theorem lane32_simdUsra32 (vd vn : BitVec 128) (s : Nat) {i : Nat} (hi : i < 4) :
    lane32 (simdUsra32 vd vn s) i = lane32 vd i + (lane32 vn i >>> s) :=
  lane32_ofFn32 _ hi

/-- 64-bit lane indexing for `simdUsra64`. -/
@[simp] theorem lane64_simdUsra64 (vd vn : BitVec 128) (s : Nat) {i : Nat} (hi : i < 2) :
    lane64 (simdUsra64 vd vn s) i = lane64 vd i + (lane64 vn i >>> s) :=
  lane64_ofFn64 _ hi

/-- 8-bit lane indexing for `simdSsra8`. -/
@[simp] theorem lane8_simdSsra8 (vd vn : BitVec 128) (s : Nat) {i : Nat} (hi : i < 16) :
    lane8 (simdSsra8 vd vn s) i = lane8 vd i + (lane8 vn i).sshiftRight s :=
  lane8_ofFn8 _ hi

/-- 16-bit lane indexing for `simdSsra16`. -/
@[simp] theorem lane16_simdSsra16 (vd vn : BitVec 128) (s : Nat) {i : Nat} (hi : i < 8) :
    lane16 (simdSsra16 vd vn s) i = lane16 vd i + (lane16 vn i).sshiftRight s :=
  lane16_ofFn16 _ hi

/-- 32-bit lane indexing for `simdSsra32`. -/
@[simp] theorem lane32_simdSsra32 (vd vn : BitVec 128) (s : Nat) {i : Nat} (hi : i < 4) :
    lane32 (simdSsra32 vd vn s) i = lane32 vd i + (lane32 vn i).sshiftRight s :=
  lane32_ofFn32 _ hi

/-- 64-bit lane indexing for `simdSsra64`. -/
@[simp] theorem lane64_simdSsra64 (vd vn : BitVec 128) (s : Nat) {i : Nat} (hi : i < 2) :
    lane64 (simdSsra64 vd vn s) i = lane64 vd i + (lane64 vn i).sshiftRight s :=
  lane64_ofFn64 _ hi

/-- Extract narrow 16-bit -> 8-bit low half (`XTN Vd.8B, Vn.8H`, zeroing high 64 bits). -/
@[expose] def simdXtn8 (vn : BitVec 128) : BitVec 128 :=
  ofFn8 fun i => if i < 8 then (lane16 vn i).truncate 8 else 0#8

/-- Extract narrow 32-bit -> 16-bit low half (`XTN Vd.4H, Vn.4S`, zeroing high 64 bits). -/
@[expose] def simdXtn16 (vn : BitVec 128) : BitVec 128 :=
  ofFn16 fun i => if i < 4 then (lane32 vn i).truncate 16 else 0#16

/-- Extract narrow 64-bit -> 32-bit low half (`XTN Vd.2S, Vn.2D`, zeroing high 64 bits). -/
@[expose] def simdXtn32 (vn : BitVec 128) : BitVec 128 :=
  ofFn32 fun i => if i < 2 then (lane64 vn i).truncate 32 else 0#32

/-- Extract narrow 16-bit -> 8-bit high half (`XTN2 Vd.16B, Vn.8H`, keeping low 64 bits of `vd`). -/
@[expose] def simdXtn2_8 (vd vn : BitVec 128) : BitVec 128 :=
  ofFn8 fun i => if i < 8 then lane8 vd i else (lane16 vn (i - 8)).truncate 8

/-- Extract narrow 32-bit -> 16-bit high half (`XTN2 Vd.8H, Vn.4S`, keeping low 64 bits of `vd`). -/
@[expose] def simdXtn2_16 (vd vn : BitVec 128) : BitVec 128 :=
  ofFn16 fun i => if i < 4 then lane16 vd i else (lane32 vn (i - 4)).truncate 16

/-- Extract narrow 64-bit -> 32-bit high half (`XTN2 Vd.4S, Vn.2D`, keeping low 64 bits of `vd`). -/
@[expose] def simdXtn2_32 (vd vn : BitVec 128) : BitVec 128 :=
  ofFn32 fun i => if i < 2 then lane32 vd i else (lane64 vn (i - 2)).truncate 32

/-- 8-bit lane indexing for `simdXtn8`. -/
@[simp] theorem lane8_simdXtn8 (vn : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdXtn8 vn) i = if i < 8 then (lane16 vn i).truncate 8 else 0#8 :=
  lane8_ofFn8 _ hi

/-- 16-bit lane indexing for `simdXtn16`. -/
@[simp] theorem lane16_simdXtn16 (vn : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdXtn16 vn) i = if i < 4 then (lane32 vn i).truncate 16 else 0#16 :=
  lane16_ofFn16 _ hi

/-- 32-bit lane indexing for `simdXtn32`. -/
@[simp] theorem lane32_simdXtn32 (vn : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdXtn32 vn) i = if i < 2 then (lane64 vn i).truncate 32 else 0#32 :=
  lane32_ofFn32 _ hi

/-- 8-bit lane indexing for `simdXtn2_8`. -/
@[simp] theorem lane8_simdXtn2_8 (vd vn : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdXtn2_8 vd vn) i =
      if i < 8 then lane8 vd i else (lane16 vn (i - 8)).truncate 8 :=
  lane8_ofFn8 _ hi

/-- 16-bit lane indexing for `simdXtn2_16`. -/
@[simp] theorem lane16_simdXtn2_16 (vd vn : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdXtn2_16 vd vn) i =
      if i < 4 then lane16 vd i else (lane32 vn (i - 4)).truncate 16 :=
  lane16_ofFn16 _ hi

/-- 32-bit lane indexing for `simdXtn2_32`. -/
@[simp] theorem lane32_simdXtn2_32 (vd vn : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdXtn2_32 vd vn) i =
      if i < 2 then lane32 vd i else (lane64 vn (i - 2)).truncate 32 :=
  lane32_ofFn32 _ hi

/-- Shift right narrow 16-bit -> 8-bit low half (`SHRN Vd.8B, Vn.8H, #s`). -/
@[expose] def simdShrn8 (vn : BitVec 128) (s : Nat) : BitVec 128 :=
  ofFn8 fun i => if i < 8 then (lane16 vn i >>> s).truncate 8 else 0#8

/-- Shift right narrow 32-bit -> 16-bit low half (`SHRN Vd.4H, Vn.4S, #s`). -/
@[expose] def simdShrn16 (vn : BitVec 128) (s : Nat) : BitVec 128 :=
  ofFn16 fun i => if i < 4 then (lane32 vn i >>> s).truncate 16 else 0#16

/-- Shift right narrow 64-bit -> 32-bit low half (`SHRN Vd.2S, Vn.2D, #s`). -/
@[expose] def simdShrn32 (vn : BitVec 128) (s : Nat) : BitVec 128 :=
  ofFn32 fun i => if i < 2 then (lane64 vn i >>> s).truncate 32 else 0#32

/-- Shift right narrow 16-bit -> 8-bit high half (`SHRN2 Vd.16B, Vn.8H, #s`). -/
@[expose] def simdShrn2_8 (vd vn : BitVec 128) (s : Nat) : BitVec 128 :=
  ofFn8 fun i => if i < 8 then lane8 vd i else (lane16 vn (i - 8) >>> s).truncate 8

/-- Shift right narrow 32-bit -> 16-bit high half (`SHRN2 Vd.8H, Vn.4S, #s`). -/
@[expose] def simdShrn2_16 (vd vn : BitVec 128) (s : Nat) : BitVec 128 :=
  ofFn16 fun i => if i < 4 then lane16 vd i else (lane32 vn (i - 4) >>> s).truncate 16

/-- Shift right narrow 64-bit -> 32-bit high half (`SHRN2 Vd.4S, Vn.2D, #s`). -/
@[expose] def simdShrn2_32 (vd vn : BitVec 128) (s : Nat) : BitVec 128 :=
  ofFn32 fun i => if i < 2 then lane32 vd i else (lane64 vn (i - 2) >>> s).truncate 32

/-- 8-bit lane indexing for `simdShrn8`. -/
@[simp] theorem lane8_simdShrn8 (vn : BitVec 128) (s : Nat) {i : Nat} (hi : i < 16) :
    lane8 (simdShrn8 vn s) i = if i < 8 then (lane16 vn i >>> s).truncate 8 else 0#8 :=
  lane8_ofFn8 _ hi

/-- 16-bit lane indexing for `simdShrn16`. -/
@[simp] theorem lane16_simdShrn16 (vn : BitVec 128) (s : Nat) {i : Nat} (hi : i < 8) :
    lane16 (simdShrn16 vn s) i = if i < 4 then (lane32 vn i >>> s).truncate 16 else 0#16 :=
  lane16_ofFn16 _ hi

/-- 32-bit lane indexing for `simdShrn32`. -/
@[simp] theorem lane32_simdShrn32 (vn : BitVec 128) (s : Nat) {i : Nat} (hi : i < 4) :
    lane32 (simdShrn32 vn s) i = if i < 2 then (lane64 vn i >>> s).truncate 32 else 0#32 :=
  lane32_ofFn32 _ hi

/-- 8-bit lane indexing for `simdShrn2_8`. -/
@[simp] theorem lane8_simdShrn2_8 (vd vn : BitVec 128) (s : Nat) {i : Nat} (hi : i < 16) :
    lane8 (simdShrn2_8 vd vn s) i =
      if i < 8 then lane8 vd i else (lane16 vn (i - 8) >>> s).truncate 8 :=
  lane8_ofFn8 _ hi

/-- 16-bit lane indexing for `simdShrn2_16`. -/
@[simp] theorem lane16_simdShrn2_16 (vd vn : BitVec 128) (s : Nat) {i : Nat} (hi : i < 8) :
    lane16 (simdShrn2_16 vd vn s) i =
      if i < 4 then lane16 vd i else (lane32 vn (i - 4) >>> s).truncate 16 :=
  lane16_ofFn16 _ hi

/-- 32-bit lane indexing for `simdShrn2_32`. -/
@[simp] theorem lane32_simdShrn2_32 (vd vn : BitVec 128) (s : Nat) {i : Nat} (hi : i < 4) :
    lane32 (simdShrn2_32 vd vn s) i =
      if i < 2 then lane32 vd i else (lane64 vn (i - 2) >>> s).truncate 32 :=
  lane32_ofFn32 _ hi

/-- Bitwise select (`BSL Vd.16B, Vn.16B, Vm.16B`: select `vn` where `vd` is `1`, `vm` where `0`). -/
@[expose] def simdBsl (vd vn vm : BitVec 128) : BitVec 128 :=
  (vn &&& vd) ||| (vm &&& ~~~vd)

/-- Bitwise insert if true (`BIT Vd.16B, Vn.16B, Vm.16B`: select `vn` where `vm` is `1`, `vd` where `0`). -/
@[expose] def simdBit (vd vn vm : BitVec 128) : BitVec 128 :=
  (vn &&& vm) ||| (vd &&& ~~~vm)

/-- Bitwise insert if false (`BIF Vd.16B, Vn.16B, Vm.16B`: select `vn` where `vm` is `0`, `vd` where `1`). -/
@[expose] def simdBif (vd vn vm : BitVec 128) : BitVec 128 :=
  (vn &&& ~~~vm) ||| (vd &&& vm)

/-- XOR-mask form of `BSL` equals `simdBsl`. -/
theorem simdBsl_xor_eq (vd vn vm : BitVec 128) :
    (((vn ^^^ vm) &&& vd) ^^^ vm) = simdBsl vd vn vm := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [simdBsl, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
  cases vn.getLsbD k <;> cases vm.getLsbD k <;> cases vd.getLsbD k <;> rfl

/-- XOR-mask form of `BIT` equals `simdBit`. -/
theorem simdBit_xor_eq (vd vn vm : BitVec 128) :
    (vd ^^^ ((vd ^^^ vn) &&& vm)) = simdBit vd vn vm := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [simdBit, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
  cases vd.getLsbD k <;> cases vn.getLsbD k <;> cases vm.getLsbD k <;> rfl

/-- XOR-mask form of `BIF` equals `simdBif`. -/
theorem simdBif_xor_eq (vd vn vm : BitVec 128) :
    (vd ^^^ ((vd ^^^ vn) &&& ~~~vm)) = simdBif vd vn vm := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [simdBif, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
  cases vd.getLsbD k <;> cases vn.getLsbD k <;> cases vm.getLsbD k <;> rfl

/-- Disjoint shift-add `(x <<< s) + (x >>> (64 - s))` equals `x.rotateLeft s` (`1 ≤ s ≤ 63`),
    bridging the `SHL` + `USRA` 64-bit lane rotation idiom. -/
theorem shl_add_ushr_eq_rotateLeft (x : BitVec 64) (s : Nat) (hs1 : 1 ≤ s) (hs63 : s ≤ 63) :
    (x <<< s) + (x >>> (64 - s)) = x.rotateLeft s := by
  have hor : (x <<< s) + (x >>> (64 - s)) = (x <<< s) ||| (x >>> (64 - s)) := by
    apply BitVec.add_eq_or_of_and_eq_zero
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_zero]
    by_cases hjs : j < s
    · simp [hjs]
    · have hge : 64 ≤ 64 - s + j := by omega
      rw [BitVec.getLsbD_of_ge x (64 - s + j) hge]
      simp
  rw [hor]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_rotateLeft]
  have hmod : s % 64 = s := Nat.mod_eq_of_lt (by omega)
  simp only [hj, decide_true, Bool.true_and, hmod]
  by_cases hjs : j < s
  · simp [hjs]
  · have hge : 64 ≤ 64 - s + j := by omega
    rw [BitVec.getLsbD_of_ge x (64 - s + j) hge]
    simp [hjs]

/-- `(x + x) + (x >>> 63)` equals `x.rotateLeft 1` (`ADD` + `USRA #63` 1-bit rotation idiom). -/
theorem add_self_add_ushr63_eq_rotateLeft1 (x : BitVec 64) :
    (x + x) + (x >>> 63) = x.rotateLeft 1 := by
  have h2 : x + x = x <<< 1 := by bv_omega
  rw [h2]
  exact shl_add_ushr_eq_rotateLeft x 1 (by decide) (by decide)

end AtomSep.Pure
