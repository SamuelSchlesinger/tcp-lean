/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControl
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControlOps

/-!
# Layout-Parametric & Hash-Parametric SwissTable Pure Model (`Pure.SwissTableModel`)

Pure mathematical model and structural theorems for open-addressing SwissTable hash tables,
parametric in bucket element layout `(elemSize, align)`, key/value types `(K, V)`, and the 64-bit
hash function `hash : K → BitVec 64`:
1. Layout-parametric allocation sizing (`tableAllocBytes`, `tableCtrlOffset`, `bucketOffsetFromBase`)
   and bucket-disjointness / deallocation-mask identities,
2. Load-factor capacity (`bucketToGrowthLeft` / `fullCapacity`), `capacityToBuckets`, and exact
   equivalence to the AArch64 `UMULH + CLZ` power-of-two sizing sequence,
3. Triangular probe sequence completeness (`triNum`, `triNum_surj_mod_pow2`,
   `four_window_covers_bucket`, `ge_eight_covers_bucket`, `probe_visits_all_buckets`), and
4. Generic `BucketEntry K V`, hash-parametric `SwissTableState K V`, invariant `SwissTableState.Inv`,
   key uniqueness, and guaranteed probe termination (`first_empty_group`, `first_special_group`).

Imports only `ProofLib.Pure` and sibling `Pure.SwissTableControl*`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.SwissTable

private theorem ite_pos {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

private theorem ite_neg {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

/-! ## 1. Layout-Parametric Allocation Sizing & Bucket-Offset Geometry -/

/-- Round `n` up to the next multiple of `a` (or `n` when `a = 0`). -/
@[expose] def alignUp (n a : Nat) : Nat :=
  if a = 0 then n else ((n + a - 1) / a) * a

theorem alignUp_eq_self_of_dvd {n a : Nat} (hdvd : a ∣ n) :
    alignUp n a = n := by
  unfold alignUp
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte]
    rcases hdvd with ⟨q, rfl⟩
    have ha_pos : 0 < a := by omega
    by_cases hq : q = 0
    · subst hq
      simp only [Nat.mul_zero, Nat.zero_add]
      rw [Nat.div_eq_of_lt (by omega : a - 1 < a), Nat.zero_mul]
    · have hdecomp : a * q + a - 1 = (a - 1) + a * q := by omega
      rw [hdecomp, Nat.add_mul_div_left _ _ ha_pos, Nat.div_eq_of_lt (by omega : a - 1 < a),
          Nat.zero_add, Nat.mul_comm]

theorem le_alignUp (n a : Nat) : n ≤ alignUp n a := by
  unfold alignUp
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte]
    have ha_pos : 0 < a := by omega
    have hdiv := Nat.div_add_mod (n + a - 1) a
    have hmod := Nat.mod_lt (n + a - 1) ha_pos
    rw [Nat.mul_comm] at hdiv
    omega

theorem dvd_alignUp {n a : Nat} (ha : 0 < a) : a ∣ alignUp n a := by
  unfold alignUp
  have hne : a ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact ⟨(n + a - 1) / a, by rw [Nat.mul_comm]⟩

/-- Control-array alignment `max(align, GROUP_WIDTH)` for a table storing elements of alignment
    `align` with `GROUP_WIDTH = 8` control bytes per NEON group. -/
@[expose] def tableCtrlAlign (align : Nat) : Nat :=
  Nat.max align GROUP_WIDTH

/-- Byte offset of the control array from the start of the backing allocation:
    `alignUp (elemSize * buckets) (max align GROUP_WIDTH)`. -/
@[expose] def tableCtrlOffset (elemSize align buckets : Nat) : Nat :=
  alignUp (elemSize * buckets) (tableCtrlAlign align)

/-- Total byte size of a SwissTable backing allocation for elements of size `elemSize` and
    alignment `align` across `buckets` slots:
    `alignUp (elemSize * buckets) (max align 8) + buckets + 8`. -/
@[expose] def tableAllocBytes (elemSize align buckets : Nat) : Nat :=
  tableCtrlOffset elemSize align buckets + buckets + GROUP_WIDTH

/-- Distance in bytes below `ctrl` where bucket `idx` (`0 ≤ idx < buckets`) starts:
    buckets are indexed backwards from `ctrl` at `ctrl - (idx + 1) * elemSize`. -/
@[expose] def bucketDistBelowCtrl (elemSize idx : Nat) : Nat :=
  (idx + 1) * elemSize

/-- Byte offset of bucket `idx` (`0 ≤ idx < buckets`) measured from the base of the backing
    allocation (`tableCtrlOffset - (idx + 1) * elemSize`). -/
@[expose] def bucketOffsetFromBase (elemSize align buckets idx : Nat) : Nat :=
  tableCtrlOffset elemSize align buckets - bucketDistBelowCtrl elemSize idx

theorem tableCtrlOffset_of_dvd {elemSize align buckets : Nat}
    (hdvd : tableCtrlAlign align ∣ elemSize * buckets) :
    tableCtrlOffset elemSize align buckets = elemSize * buckets :=
  alignUp_eq_self_of_dvd hdvd

theorem tableAllocBytes_of_dvd {elemSize align buckets : Nat}
    (hdvd : tableCtrlAlign align ∣ elemSize * buckets) :
    tableAllocBytes elemSize align buckets = (elemSize + 1) * buckets + 8 := by
  unfold tableAllocBytes GROUP_WIDTH
  rw [tableCtrlOffset_of_dvd hdvd]
  have hdist : (elemSize + 1) * buckets = elemSize * buckets + buckets := by
    rw [Nat.right_distrib, Nat.one_mul]
  omega

/-- Specialization to 16-byte, 8-aligned buckets (e.g., `(u64, u64)`): `17 * buckets + 8`. -/
theorem tableAllocBytes_16_8 (buckets : Nat) :
    tableAllocBytes 16 8 buckets = 17 * buckets + 8 := by
  have hdvd : tableCtrlAlign 8 ∣ 16 * buckets := ⟨2 * buckets, by
    show 16 * buckets = 8 * (2 * buckets); omega⟩
  exact tableAllocBytes_of_dvd hdvd

/-- Specialization to 48-byte, 8-aligned buckets (e.g., `(Vec<u8>, Vec<u8>)`): `49 * buckets + 8`. -/
theorem tableAllocBytes_48_8 (buckets : Nat) :
    tableAllocBytes 48 8 buckets = 49 * buckets + 8 := by
  have hdvd : tableCtrlAlign 8 ∣ 48 * buckets := ⟨6 * buckets, by
    show 48 * buckets = 8 * (6 * buckets); omega⟩
  exact tableAllocBytes_of_dvd hdvd

/-- Parametric mask-form deallocation identity:
    `elemSize * (buckets - 1) + (buckets - 1) + elemSize + 9 = tableAllocBytes elemSize align buckets`
    whenever `buckets ≥ 1` and `tableCtrlAlign align ∣ elemSize * buckets`. -/
theorem tableAllocBytes_drop_mask {elemSize align buckets : Nat} (hb : 1 ≤ buckets)
    (hdvd : tableCtrlAlign align ∣ elemSize * buckets) :
    elemSize * (buckets - 1) + (buckets - 1) + elemSize + 9 =
      tableAllocBytes elemSize align buckets := by
  rw [tableAllocBytes_of_dvd hdvd]
  have hmul : elemSize * (buckets - 1) + elemSize = elemSize * buckets := by
    have hb1 : buckets = (buckets - 1) + 1 := by omega
    conv => rhs; rw [hb1, Nat.mul_succ]
  have hdist : (elemSize + 1) * buckets = elemSize * buckets + buckets := by
    rw [Nat.right_distrib, Nat.one_mul]
  omega

/-- Parametric rehash-deallocation identity:
    `(buckets - 1) + elemSize * buckets + 9 = tableAllocBytes elemSize align buckets`. -/
theorem tableAllocBytes_rehash_mask {elemSize align buckets : Nat} (hb : 1 ≤ buckets)
    (hdvd : tableCtrlAlign align ∣ elemSize * buckets) :
    (buckets - 1) + elemSize * buckets + 9 =
      tableAllocBytes elemSize align buckets := by
  rw [tableAllocBytes_of_dvd hdvd]
  have hdist : (elemSize + 1) * buckets = elemSize * buckets + buckets := by
    rw [Nat.right_distrib, Nat.one_mul]
  omega

/-- Every in-bounds bucket `idx < buckets` fits entirely below `tableCtrlOffset`. -/
theorem bucketOffsetFromBase_add_elemSize_le {elemSize align buckets idx : Nat}
    (hidx : idx < buckets) :
    bucketOffsetFromBase elemSize align buckets idx + elemSize ≤
      tableCtrlOffset elemSize align buckets := by
  unfold bucketOffsetFromBase bucketDistBelowCtrl
  have hle : (idx + 1) * elemSize ≤ elemSize * buckets := by
    rw [Nat.mul_comm elemSize buckets]
    exact Nat.mul_le_mul_right elemSize hidx
  have halign := le_alignUp (elemSize * buckets) (tableCtrlAlign align)
  have hmul : (idx + 1) * elemSize = idx * elemSize + elemSize := Nat.succ_mul idx elemSize
  have _ : elemSize ≤ tableCtrlOffset elemSize align buckets := by
    unfold tableCtrlOffset; omega
  unfold tableCtrlOffset
  omega

/-- Distinct buckets `i < j < buckets` occupy disjoint byte intervals (higher indices lie strictly
    lower in memory because buckets grow downward from `ctrl`). -/
theorem bucketOffsetFromBase_disjoint {elemSize align buckets i j : Nat}
    (hij : i < j) (hj : j < buckets) :
    bucketOffsetFromBase elemSize align buckets j + elemSize ≤
      bucketOffsetFromBase elemSize align buckets i := by
  unfold bucketOffsetFromBase bucketDistBelowCtrl
  have hj_le : (j + 1) * elemSize ≤ elemSize * buckets := by
    rw [Nat.mul_comm elemSize buckets]
    exact Nat.mul_le_mul_right elemSize hj
  have halign := le_alignUp (elemSize * buckets) (tableCtrlAlign align)
  have hstep : (i + 1) * elemSize + elemSize ≤ (j + 1) * elemSize := by
    have h1 : (i + 1) * elemSize + elemSize = (i + 2) * elemSize := by
      rw [Nat.succ_mul (i + 1) elemSize]
    rw [h1]
    exact Nat.mul_le_mul_right elemSize (by omega)
  unfold tableCtrlOffset
  omega

/-! ## 2. Load-Factor Capacity (`bucketToGrowthLeft`) & `capacityToBuckets` -/

/-- Maximum usable `items + deleted` capacity (`bucket_mask_to_capacity`, 7/8 load factor) before
    growing or rehashing:
    - `0` when `buckets = 0`,
    - `buckets - 1` when `0 < buckets ≤ 8` (`3` for `4`, `7` for `8`),
    - `(buckets / 8) * 7` when `buckets > 8`. -/
@[expose] def bucketToGrowthLeft (buckets : Nat) : Nat :=
  if buckets = 0 then 0
  else if buckets ≤ 8 then buckets - 1
  else (buckets / 8) * 7

/-- Alias for `bucketToGrowthLeft` emphasizing maximum table occupancy. -/
abbrev fullCapacity (buckets : Nat) : Nat :=
  bucketToGrowthLeft buckets

/-- For every valid power-of-two table size `2^k` (`2 ≤ k`), `bucketToGrowthLeft (2^k) < 2^k` so
    at least one `.empty` bucket is always maintained. -/
theorem bucketToGrowthLeft_lt_pow2 {k : Nat} (hk2 : 2 ≤ k) :
    bucketToGrowthLeft (2 ^ k) < 2 ^ k := by
  unfold bucketToGrowthLeft
  by_cases hk3 : k ≤ 3
  · have hk_cases : k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl <;> simp
  · have hk4 : 4 ≤ k := by omega
    have hsplit : 2 ^ k = 8 * 2 ^ (k - 3) := by
      have hk_eq : k = 3 + (k - 3) := by omega
      conv => lhs; rw [hk_eq, Nat.pow_add]
    have hp_pos : 2 ≤ 2 ^ (k - 3) := by
      have h1 : 2 ^ 1 ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hgt8 : ¬ (2 ^ k = 0) ∧ ¬ (2 ^ k ≤ 8) := by omega
    rw [ite_neg hgt8.1, ite_neg hgt8.2]
    omega

/-- Branchless AArch64 `bucketToGrowthLeft` form computed from `buckets = 2^k`. -/
theorem bucketToGrowthLeft_of_buckets {k : Nat} (hk2 : 2 ≤ k) :
    bucketToGrowthLeft (2 ^ k) =
      if 2 ^ k < 9 then 2 ^ k - 1 else (2 ^ k / 8) * 8 - (2 ^ k / 8) := by
  unfold bucketToGrowthLeft
  have hge4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
  by_cases hlt9 : 2 ^ k < 9
  · have hle8 : 2 ^ k ≤ 8 := by omega
    have hne0 : ¬ (2 ^ k = 0) := by omega
    rw [ite_neg hne0, ite_pos hle8, ite_pos hlt9]
  · have hnle8 : ¬ (2 ^ k ≤ 8) := by omega
    have hne0 : ¬ (2 ^ k = 0) := by omega
    rw [ite_neg hne0, ite_neg hnle8, ite_neg hlt9]
    omega

/-- Branchless AArch64 `bucketToGrowthLeft` form computed from `mask = 2^k - 1`. -/
theorem bucketToGrowthLeft_of_mask {k : Nat} (hk2 : 2 ≤ k) :
    bucketToGrowthLeft (2 ^ k) =
      if 2 ^ k - 1 < 8 then 2 ^ k - 1
      else (((2 ^ k - 1) + 1) / 8) * 8 - ((2 ^ k - 1) + 1) / 8 := by
  have hge4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
  have h1 : (2 ^ k - 1) + 1 = 2 ^ k := by omega
  rw [h1, bucketToGrowthLeft_of_buckets hk2]
  by_cases h : 2 ^ k < 9
  · have h' : 2 ^ k - 1 < 8 := by omega
    rw [ite_pos h, ite_pos h']
  · have h' : ¬ (2 ^ k - 1 < 8) := by omega
    rw [ite_neg h, ite_neg h']

/-- Smallest power of two `2^k` (`k ≥ 5`, `acc ≥ 32`) satisfying `cap ≤ (acc / 8) * 7`, bounded by
    fuel `fuel`. -/
@[expose] def nextPow2BucketsAux : Nat → Nat → Nat → Nat
  | 0, acc, _ => acc
  | fuel + 1, acc, cap =>
    if cap ≤ (acc / 8) * 7 then acc
    else nextPow2BucketsAux fuel (2 * acc) cap

/-- Minimum power-of-two bucket count for requested capacity `cap` under the 7/8 load factor
    (`0` for `0`, `4` for `1..3`, `8` for `4..7`, `16` for `8..14`, and smallest `2^k ≥ 32` with
    `cap ≤ 7 * (2^k / 8)` for `cap ≥ 15`). -/
@[expose] def capacityToBuckets (cap : Nat) : Nat :=
  if cap = 0 then 0
  else if cap < 4 then 4
  else if cap < 8 then 8
  else if cap < 15 then 16
  else nextPow2BucketsAux 30 32 cap

@[simp] theorem capacityToBuckets_zero : capacityToBuckets 0 = 0 := rfl
@[simp] theorem capacityToBuckets_one : capacityToBuckets 1 = 4 := rfl

private theorem bucketToGrowthLeft_pow2_ge_five {j : Nat} (hj : 5 ≤ j) :
    bucketToGrowthLeft (2 ^ j) = 7 * 2 ^ (j - 3) := by
  unfold bucketToGrowthLeft
  have hj_eq : j = 3 + (j - 3) := by omega
  have hpow : 2 ^ j = 8 * 2 ^ (j - 3) := by
    conv => lhs; rw [hj_eq, Nat.pow_add]
  have hp_ge4 : 2 ^ 2 ≤ 2 ^ (j - 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hne0 : ¬ (2 ^ j = 0) := by omega
  have hnle8 : ¬ (2 ^ j ≤ 8) := by omega
  rw [ite_neg hne0, ite_neg hnle8]
  omega

private theorem nextPow2BucketsAux_spec :
    ∀ (fuel j cap : Nat),
      5 ≤ j →
      cap ≤ 7 * 2 ^ (j + fuel - 3) →
      ∃ k : Nat,
        j ≤ k ∧
        k ≤ j + fuel ∧
        nextPow2BucketsAux fuel (2 ^ j) cap = 2 ^ k ∧
        cap ≤ bucketToGrowthLeft (2 ^ k) ∧
        (j < k → bucketToGrowthLeft (2 ^ (k - 1)) < cap)
  | 0, j, cap, hj, hcap => by
    refine ⟨j, Nat.le_refl j, by omega, rfl, ?_, fun hlt => False.elim (by omega)⟩
    rw [bucketToGrowthLeft_pow2_ge_five hj]
    have heq : j + 0 - 3 = j - 3 := by omega
    rw [heq] at hcap
    exact hcap
  | fuel + 1, j, cap, hj, hcap => by
    unfold nextPow2BucketsAux
    have hdiv7 : (2 ^ j / 8) * 7 = 7 * 2 ^ (j - 3) := by
      have hj_eq : j = 3 + (j - 3) := by omega
      have hpow : 2 ^ j = 8 * 2 ^ (j - 3) := by
        conv => lhs; rw [hj_eq, Nat.pow_add]
      omega
    by_cases hle : cap ≤ (2 ^ j / 8) * 7
    · rw [ite_pos hle]
      refine ⟨j, Nat.le_refl j, by omega, rfl, ?_, fun hlt => False.elim (by omega)⟩
      rw [bucketToGrowthLeft_pow2_ge_five hj]
      omega
    · rw [ite_neg hle]
      have h2 : 2 * 2 ^ j = 2 ^ (j + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2]
      have hcap' : cap ≤ 7 * 2 ^ ((j + 1) + fuel - 3) := by
        have heq : (j + 1) + fuel - 3 = j + (fuel + 1) - 3 := by omega
        rw [heq]
        exact hcap
      obtain ⟨k, hjk, hkf, hout, hcap_le, hmin⟩ :=
        nextPow2BucketsAux_spec fuel (j + 1) cap (by omega) hcap'
      refine ⟨k, by omega, by omega, hout, hcap_le, ?_⟩
      intro hjk_lt
      by_cases hjk1 : k = j + 1
      · subst hjk1
        have heq : (j + 1) - 1 = j := by omega
        rw [heq, bucketToGrowthLeft_pow2_ge_five hj]
        omega
      · exact hmin (by omega)

/-- Complete `capacityToBuckets` specification across all representable non-zero capacities
    `1 ≤ cap ≤ 7 * 2^27` (`bucketToGrowthLeft (2^30)`). -/
theorem capacityToBuckets_spec {cap : Nat} (hpos : 1 ≤ cap) (hmax : cap ≤ 7 * 2 ^ 27) :
    ∃ k : Nat,
      2 ≤ k ∧
      k ≤ 30 ∧
      capacityToBuckets cap = 2 ^ k ∧
      cap ≤ bucketToGrowthLeft (2 ^ k) ∧
      (2 < k → bucketToGrowthLeft (2 ^ (k - 1)) < cap) := by
  unfold capacityToBuckets
  have hne0 : ¬ (cap = 0) := by omega
  rw [ite_neg hne0]
  by_cases h4 : cap < 4
  · rw [ite_pos h4]
    exact ⟨2, by omega, by omega, rfl, by simp [bucketToGrowthLeft]; omega,
      fun h => False.elim (by omega)⟩
  · rw [ite_neg h4]
    by_cases h8 : cap < 8
    · rw [ite_pos h8]
      exact ⟨3, by omega, by omega, rfl, by simp [bucketToGrowthLeft]; omega,
        fun _ => by simp [bucketToGrowthLeft]; omega⟩
    · rw [ite_neg h8]
      by_cases h15 : cap < 15
      · rw [ite_pos h15]
        exact ⟨4, by omega, by omega, rfl, by simp [bucketToGrowthLeft]; omega,
          fun _ => by simp [bucketToGrowthLeft]; omega⟩
      · rw [ite_neg h15]
        have h32 : (32 : Nat) = 2 ^ 5 := rfl
        rw [h32]
        have hfuel_bound : cap ≤ 7 * 2 ^ (5 + 30 - 3) := by
          have hp : 2 ^ 27 ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        obtain ⟨k, hk5, _, hout, hle_cap, hmin⟩ :=
          nextPow2BucketsAux_spec 30 5 cap (by omega) hfuel_bound
        have hk30 : k ≤ 30 := by
          apply Classical.byContradiction
          intro hgt
          have hk31 : 31 ≤ k := by omega
          have hlow := hmin (by omega)
          rw [bucketToGrowthLeft_pow2_ge_five (by omega)] at hlow
          have hp : 2 ^ 27 ≤ 2 ^ (k - 1 - 3) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        refine ⟨k, by omega, hk30, hout, hle_cap, ?_⟩
        intro _
        by_cases hk_eq5 : k = 5
        · subst hk_eq5; simp [bucketToGrowthLeft]; omega
        · exact hmin (by omega)

/-- Doubling identity: requesting `bucketToGrowthLeft (2^k) + 1` (`2 ≤ k ≤ 29`) doubles the
    bucket count to `2^(k + 1)`. -/
theorem capacityToBuckets_double {k : Nat} (hk2 : 2 ≤ k) (hk29 : k ≤ 29) :
    capacityToBuckets (bucketToGrowthLeft (2 ^ k) + 1) = 2 ^ (k + 1) := by
  by_cases hk4 : k ≤ 4
  · have hcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl <;> rfl
  · have hk5 : 5 ≤ k := by omega
    have hfc_k : bucketToGrowthLeft (2 ^ k) = 7 * 2 ^ (k - 3) :=
      bucketToGrowthLeft_pow2_ge_five hk5
    have hmax : bucketToGrowthLeft (2 ^ k) + 1 ≤ 7 * 2 ^ 27 := by
      rw [hfc_k]
      have hp : 2 ^ (k - 3) ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) (by omega)
      have hp_pos : 1 ≤ 2 ^ (k - 3) := Nat.two_pow_pos (k - 3)
      omega
    obtain ⟨k', hk'2, _, hout, hle, hmin⟩ := capacityToBuckets_spec (by omega) hmax
    have hk'_ge : k + 1 ≤ k' := by
      apply Classical.byContradiction
      intro hlt
      have hk'_le : k' ≤ k := by omega
      have hfc_le : bucketToGrowthLeft (2 ^ k') ≤ bucketToGrowthLeft (2 ^ k) := by
        by_cases hk'5 : 5 ≤ k'
        · rw [bucketToGrowthLeft_pow2_ge_five hk'5, hfc_k]
          have hp : 2 ^ (k' - 3) ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        · have hsmall : bucketToGrowthLeft (2 ^ k') ≤ 14 := by
            have hc : k' = 2 ∨ k' = 3 ∨ k' = 4 := by omega
            rcases hc with rfl | rfl | rfl <;> simp [bucketToGrowthLeft]
          have hbig : 28 ≤ bucketToGrowthLeft (2 ^ k) := by
            rw [hfc_k]
            have hp : 2 ^ 2 ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          omega
      omega
    have hk'_le : k' ≤ k + 1 := by
      have hlow := hmin (by omega)
      rw [bucketToGrowthLeft_pow2_ge_five (by omega), hfc_k] at hlow
      apply Classical.byContradiction
      intro hgt
      have hk'_ge2 : k + 2 ≤ k' := by omega
      have hp : 2 * 2 ^ (k - 3) ≤ 2 ^ (k' - 1 - 3) := by
        have h1 : (k - 3) + 1 ≤ k' - 1 - 3 := by omega
        have h2 := Nat.pow_le_pow_right (by omega : 0 < 2) h1
        rw [Nat.pow_succ, Nat.mul_comm] at h2
        exact h2
      have hp_pos : 1 ≤ 2 ^ (k - 3) := Nat.two_pow_pos (k - 3)
      omega
    have heq : k' = k + 1 := by omega
    rw [heq] at hout
    exact hout

/-- Small-capacity AArch64 sequence (`1 ≤ cap < 15`) for computing `capacityToBuckets`. -/
@[expose] def hwCapacityToBucketsSmall (cap : BitVec 64) : BitVec 64 :=
  if BitVec.ult cap 4#64 then 4#64 else (cap &&& 8#64) + 8#64

private theorem hwCapacityToBucketsSmall_fin15 :
    ∀ c : Fin 15, 1 ≤ c.val →
      hwCapacityToBucketsSmall (BitVec.ofNat 64 c.val) =
        BitVec.ofNat 64 (capacityToBuckets c.val) := by
  decide +kernel

theorem hwCapacityToBucketsSmall_eq {cap : Nat} (hlo : 1 ≤ cap) (hhi : cap < 15) :
    hwCapacityToBucketsSmall (BitVec.ofNat 64 cap) = BitVec.ofNat 64 (capacityToBuckets cap) :=
  hwCapacityToBucketsSmall_fin15 ⟨cap, hhi⟩ hlo

/-- Large-capacity AArch64 `UMULH + CLZ` sequence (`15 ≤ cap ≤ 7 * 2^27`) for `capacityToBuckets`. -/
@[expose] def hwCapacityToBucketsLarge (cap : BitVec 64) : BitVec 64 :=
  let u : BitVec 64 := cap <<< 3
  let q : BitVec 64 := BitVec.ofNat 64 ((u.toNat * 0x2492492492492493) / 2 ^ 64)
  let d : BitVec 64 := ((q + ((u - q) >>> 1)) >>> 2) - 1#64
  (0xffffffffffffffff#64 >>> clz64 d) + 1#64

private theorem granlund_div7 {u : Nat} (hu : u < 2 ^ 64) :
    let q := (u * 0x2492492492492493) / 2 ^ 64
    (q + (u - q) / 2) / 4 = u / 7 := by
  dsimp only
  have hM : 0x2492492492492493 < 2 ^ 64 := by omega
  have hq_le : (u * 0x2492492492492493) / 2 ^ 64 ≤ u := by
    have hle : u * 0x2492492492492493 ≤ u * 2 ^ 64 := Nat.mul_le_mul_left u (by omega)
    have := Nat.div_le_div_right (c := 2 ^ 64) hle
    rwa [Nat.mul_div_cancel _ (by omega)] at this
  let q := (u * 0x2492492492492493) / 2 ^ 64
  have hstep1 : (q + (u - q) / 2) / 4 = (u + q) / 8 := by omega
  rw [hstep1]
  have hstep2 : u + q = (u * (2 ^ 64 + 0x2492492492492493)) / 2 ^ 64 := by
    have hdist : u * (2 ^ 64 + 0x2492492492492493) = u * 0x2492492492492493 + 2 ^ 64 * u := by
      rw [Nat.left_distrib, Nat.mul_comm u (2 ^ 64), Nat.add_comm]
    rw [hdist, Nat.add_mul_div_left _ _ (by omega)]
    omega
  rw [hstep2, Nat.div_div_eq_div_mul]
  let Q := u / 7
  let R := u % 7
  have hu_eq : u = 7 * Q + R := (Nat.div_add_mod u 7).symm
  have hR_lt : R < 7 := Nat.mod_lt u (by omega)
  have h7M : 7 * (2 ^ 64 + 0x2492492492492493) = 8 * 2 ^ 64 + 5 := by omega
  have hprod :
      u * (2 ^ 64 + 0x2492492492492493) =
        (2 ^ 64 * 8) * Q + (5 * Q + R * (2 ^ 64 + 0x2492492492492493)) := by
    conv => lhs; rw [hu_eq]
    rw [Nat.right_distrib, Nat.mul_comm 7 Q, Nat.mul_assoc Q 7 _, h7M, Nat.left_distrib]
    have hcomm : Q * (8 * 2 ^ 64) = (2 ^ 64 * 8) * Q := by
      rw [Nat.mul_comm 8 (2 ^ 64), Nat.mul_comm]
    rw [hcomm, Nat.mul_comm Q 5, Nat.add_assoc]
  have hrem_lt : 5 * Q + R * (2 ^ 64 + 0x2492492492492493) < 2 ^ 64 * 8 := by
    have hR_le : R ≤ 6 := by omega
    have hR_mul : R * (2 ^ 64 + 0x2492492492492493) ≤ 6 * (2 ^ 64 + 0x2492492492492493) :=
      Nat.mul_le_mul_right _ hR_le
    omega
  rw [hprod, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]

private theorem allOnes_shr_add_one_fin64 :
    ∀ k : Fin 64, 1 ≤ k.val →
      (0xffffffffffffffff#64 >>> (64 - k.val)) + 1#64 = BitVec.ofNat 64 (2 ^ k.val) := by
  decide +kernel

private theorem hwCapLarge_u_eq {cap : Nat} (hmax : cap ≤ 7 * 2 ^ 27) :
    ((BitVec.ofNat 64 cap) <<< 3) = BitVec.ofNat 64 (8 * cap) ∧
    ((BitVec.ofNat 64 cap) <<< 3).toNat = 8 * cap := by
  have hcap_lt64 : cap < 2 ^ 64 := Nat.lt_of_le_of_lt hmax (by decide)
  have hu_lt64 : 8 * cap < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hmax) (by decide)
  have htoNat : ((BitVec.ofNat 64 cap) <<< 3).toNat = 8 * cap := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64,
        Nat.shiftLeft_eq]
    have hmul8 : cap * 2 ^ 3 = 8 * cap := Nat.mul_comm cap 8
    rw [hmul8]
    exact Nat.mod_eq_of_lt hu_lt64
  refine ⟨BitVec.eq_of_toNat_eq ?_, htoNat⟩
  rw [htoNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu_lt64]

private theorem bv64_granlund_step {uNat qNat : Nat}
    (hu_lt64 : uNat < 2 ^ 64)
    (hq_le_u : qNat ≤ uNat)
    (hge1 : 1 ≤ uNat / 7)
    (hdiv7 : (qNat + (uNat - qNat) / 2) / 4 = uNat / 7) :
    (((BitVec.ofNat 64 qNat + ((BitVec.ofNat 64 uNat - BitVec.ofNat 64 qNat) >>> 1)) >>> 2) - 1#64) =
      BitVec.ofNat 64 (uNat / 7 - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hu_toNat : (BitVec.ofNat 64 uNat).toNat = uNat := Nat.mod_eq_of_lt hu_lt64
  have hq_lt64 : qNat < 2 ^ 64 := Nat.lt_of_le_of_lt hq_le_u hu_lt64
  have hq_toNat : (BitVec.ofNat 64 qNat).toNat = qNat := Nat.mod_eq_of_lt hq_lt64
  have hsub_toNat : (BitVec.ofNat 64 uNat - BitVec.ofNat 64 qNat).toNat = uNat - qNat := by
    rw [BitVec.toNat_sub_of_le]
    · rw [hu_toNat, hq_toNat]
    · rw [BitVec.le_def, hu_toNat, hq_toNat]; exact hq_le_u
  have hshr1_toNat : ((BitVec.ofNat 64 uNat - BitVec.ofNat 64 qNat) >>> 1).toNat =
      (uNat - qNat) / 2 := by
    rw [BitVec.toNat_ushiftRight, hsub_toNat, Nat.shiftRight_eq_div_pow]
  have hadd_lt64 : qNat + (uNat - qNat) / 2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.add_le_add_left (Nat.div_le_self _ 2) qNat)
        (Nat.le_of_eq (Nat.add_sub_of_le hq_le_u)))
      hu_lt64
  have hadd_toNat :
      (BitVec.ofNat 64 qNat + ((BitVec.ofNat 64 uNat - BitVec.ofNat 64 qNat) >>> 1)).toNat =
        qNat + (uNat - qNat) / 2 := by
    rw [BitVec.toNat_add, hq_toNat, hshr1_toNat, Nat.mod_eq_of_lt hadd_lt64]
  have hshr2_toNat :
      ((BitVec.ofNat 64 qNat + ((BitVec.ofNat 64 uNat - BitVec.ofNat 64 qNat) >>> 1)) >>> 2).toNat =
        uNat / 7 := by
    rw [BitVec.toNat_ushiftRight, hadd_toNat, Nat.shiftRight_eq_div_pow]
    exact hdiv7
  have hdiv_lt64 : uNat / 7 - 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.div_le_self _ 7)) hu_lt64
  have hone_toNat : (1#64).toNat = 1 := rfl
  rw [BitVec.toNat_sub_of_le]
  · rw [hshr2_toNat, hone_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt64]
  · rw [BitVec.le_def, hshr2_toNat, hone_toNat]; exact hge1

private theorem hwCapLarge_d_eq {cap : Nat} (h15 : 15 ≤ cap) (hmax : cap ≤ 7 * 2 ^ 27) :
    let u : BitVec 64 := (BitVec.ofNat 64 cap) <<< 3
    let q : BitVec 64 := BitVec.ofNat 64 ((u.toNat * 0x2492492492492493) / 2 ^ 64)
    (((q + ((u - q) >>> 1)) >>> 2) - 1#64) = BitVec.ofNat 64 ((8 * cap) / 7 - 1) := by
  dsimp only
  obtain ⟨hu_bv, hu_toNat⟩ := hwCapLarge_u_eq hmax
  rw [hu_toNat, hu_bv]
  have hu_lt64 : 8 * cap < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hmax) (by decide)
  have hge1 : 1 ≤ (8 * cap) / 7 :=
    Nat.div_pos (Nat.le_trans (by decide : 7 ≤ 8 * 15) (Nat.mul_le_mul_left 8 h15)) (by decide)
  have hq_le_u : ((8 * cap) * 0x2492492492492493) / 2 ^ 64 ≤ 8 * cap := by
    have hle : (8 * cap) * 0x2492492492492493 ≤ (8 * cap) * 2 ^ 64 :=
      Nat.mul_le_mul_left _ (by decide)
    have := Nat.div_le_div_right (c := 2 ^ 64) hle
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  exact bv64_granlund_step hu_lt64 hq_le_u hge1 (granlund_div7 hu_lt64)

private theorem hwCapLarge_bounds {cap k : Nat}
    (h15 : 15 ≤ cap) (hk5 : 5 ≤ k)
    (hle_fc : cap ≤ 7 * 2 ^ (k - 3)) (hlow_fc : 7 * 2 ^ (k - 4) < cap) :
    2 ^ (k - 1) ≤ (8 * cap) / 7 - 1 ∧ (8 * cap) / 7 - 1 < 2 ^ k := by
  have hge1 : 1 ≤ (8 * cap) / 7 :=
    Nat.div_pos (Nat.le_trans (by decide : 7 ≤ 8 * 15) (Nat.mul_le_mul_left 8 h15)) (by decide)
  constructor
  · have hk_pow : 8 * 2 ^ (k - 4) = 2 ^ (k - 1) := by
      have hk_eq : k - 1 = 3 + (k - 4) := by omega
      conv => rhs; rw [hk_eq, Nat.pow_add]
    have hmul : (2 ^ (k - 1) + 1) * 7 ≤ 8 * cap := by
      clear hge1
      omega
    have hle_div : 2 ^ (k - 1) + 1 ≤ (8 * cap) / 7 := by
      have := Nat.div_le_div_right (c := 7) hmul
      rwa [Nat.mul_div_cancel _ (by decide : 0 < 7)] at this
    exact Nat.le_sub_one_of_lt hle_div
  · have hk_pow : 8 * 2 ^ (k - 3) = 2 ^ k := by
      have hk_eq : k = 3 + (k - 3) := by omega
      conv => rhs; rw [hk_eq, Nat.pow_add]
    have hmul : 8 * cap ≤ 2 ^ k * 7 := by
      clear hge1
      omega
    have hdiv_le : (8 * cap) / 7 ≤ 2 ^ k := by
      have := Nat.div_le_div_right (c := 7) hmul
      rwa [Nat.mul_div_cancel _ (by decide : 0 < 7)] at this
    exact Nat.lt_of_lt_of_le (Nat.sub_lt hge1 (by decide)) hdiv_le

/-- Exact equivalence between `hwCapacityToBucketsLarge` (`UMULH + CLZ`) and `capacityToBuckets`
    across all `15 ≤ cap ≤ 7 * 2^27`. -/
theorem hwCapacityToBucketsLarge_eq {cap : Nat} (h15 : 15 ≤ cap) (hmax : cap ≤ 7 * 2 ^ 27) :
    hwCapacityToBucketsLarge (BitVec.ofNat 64 cap) = BitVec.ofNat 64 (capacityToBuckets cap) := by
  obtain ⟨k, _, hk30, hout, hle_fc, hgt_fc⟩ := capacityToBuckets_spec (by omega) hmax
  have hk5 : 5 ≤ k := by
    apply Classical.byContradiction
    intro hlt
    have hcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl <;> simp [bucketToGrowthLeft] at hle_fc <;> omega
  rw [bucketToGrowthLeft_pow2_ge_five hk5] at hle_fc
  have hlow_fc : 7 * 2 ^ (k - 4) < cap := by
    have h := hgt_fc (by omega)
    by_cases hk5_eq : k = 5
    · subst hk5_eq; simp [bucketToGrowthLeft] at h; exact h
    · rw [bucketToGrowthLeft_pow2_ge_five (by omega)] at h
      have heq4 : k - 1 - 3 = k - 4 := by omega
      rwa [heq4] at h
  obtain ⟨hd_lo, hd_hi⟩ := hwCapLarge_bounds h15 hk5 hle_fc hlow_fc
  unfold hwCapacityToBucketsLarge
  dsimp only
  rw [hwCapLarge_d_eq h15 hmax, clz64_of_sandwiched (by omega) (by omega) hd_lo hd_hi, hout]
  have hk_lt64 : k < 64 := by omega
  have hk_ge1 : 1 ≤ (⟨k, hk_lt64⟩ : Fin 64).val := by dsimp; omega
  exact allOnes_shr_add_one_fin64 ⟨k, hk_lt64⟩ hk_ge1

/-! ## 3. Triangular Probe Sequence Completeness (`2^n`) -/

/-- `s`-th triangular number `s * (s + 1) / 2` (`0, 1, 3, 6, 10, ...`). -/
@[expose] def triNum (s : Nat) : Nat :=
  s * (s + 1) / 2

private theorem mul_succ_mod_two : ∀ (s : Nat), (s * (s + 1)) % 2 = 0
  | 0 => rfl
  | s + 1 => by
    have heq : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
      have h1 : (s + 1) * (s + 2) = (s + 1) * s + (s + 1) * 2 := Nat.left_distrib (s + 1) s 2
      have h2 : (s + 1) * s = s * (s + 1) := Nat.mul_comm (s + 1) s
      omega
    have ih := mul_succ_mod_two s
    rw [heq]
    omega

theorem two_mul_triNum (s : Nat) : 2 * triNum s = s * (s + 1) := by
  unfold triNum
  have := mul_succ_mod_two s
  omega

theorem triNum_succ (s : Nat) : triNum (s + 1) = triNum s + (s + 1) := by
  have h1 := two_mul_triNum (s + 1)
  have h2 := two_mul_triNum s
  have h3 : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
    have ha : (s + 1) * (s + 2) = (s + 1) * s + (s + 1) * 2 := Nat.left_distrib (s + 1) s 2
    have hb : (s + 1) * s = s * (s + 1) := Nat.mul_comm (s + 1) s
    omega
  rw [h3, ← h2] at h1
  omega

/-- Starting index of the `step`-th 8-byte probe group (`0, 8, 24, 48, ...`) in a table of size
    `buckets = 2^k`: `(hash.toNat + 4 * step * (step + 1)) % buckets`. -/
@[expose] def probeGroupPos (hash : BitVec 64) (buckets step : Nat) : Nat :=
  (hash.toNat + 4 * step * (step + 1)) % buckets

theorem probeGroupPos_eq_triNum (hash : BitVec 64) (buckets step : Nat) :
    probeGroupPos hash buckets step = (hash.toNat + 8 * triNum step) % buckets := by
  unfold probeGroupPos
  have h := two_mul_triNum step
  have h4 : 4 * step * (step + 1) = 8 * triNum step := by
    have ha : 4 * step * (step + 1) = 4 * (step * (step + 1)) := Nat.mul_assoc 4 step (step + 1)
    omega
  rw [h4]

@[simp] theorem probeGroupPos_zero (hash : BitVec 64) (buckets : Nat) :
    probeGroupPos hash buckets 0 = hash.toNat % buckets := by
  simp [probeGroupPos]

/-- Probe-step recurrence (`stride += 8; pos = (pos + stride) & mask`). -/
theorem probeGroupPos_succ (hash : BitVec 64) (buckets step : Nat) :
    probeGroupPos hash buckets (step + 1) =
      (probeGroupPos hash buckets step + 8 * (step + 1)) % buckets := by
  rw [probeGroupPos_eq_triNum, probeGroupPos_eq_triNum, triNum_succ]
  have hdist : 8 * (triNum step + (step + 1)) = 8 * triNum step + 8 * (step + 1) :=
    Nat.left_distrib 8 (triNum step) (step + 1)
  rw [hdist, ← Nat.add_assoc, Nat.mod_add_mod]

/-- Register-level `BitVec 64` step identity for triangular probing. -/
theorem probeGroupPos_succ_bv (hash : BitVec 64) {k step : Nat}
    (hk : k ≤ 30) (hstep : step < 2 ^ k) :
    ((BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) step) + BitVec.ofNat 64 (8 * (step + 1))) &&&
      BitVec.ofNat 64 (2 ^ k - 1)).toNat =
      probeGroupPos hash (2 ^ k) (step + 1) := by
  rw [and_bucketMask_toNat _ (by omega), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hpos_lt : probeGroupPos hash (2 ^ k) step < 2 ^ k :=
    Nat.mod_lt _ (Nat.two_pow_pos k)
  have hsum_lt : probeGroupPos hash (2 ^ k) step % 2 ^ 64 + 8 * (step + 1) % 2 ^ 64 < 2 ^ 64 := by
    have h1 : probeGroupPos hash (2 ^ k) step % 2 ^ 64 = probeGroupPos hash (2 ^ k) step :=
      Nat.mod_eq_of_lt (by omega)
    have h2 : 8 * (step + 1) % 2 ^ 64 = 8 * (step + 1) := Nat.mod_eq_of_lt (by omega)
    omega
  rw [Nat.mod_eq_of_lt hsum_lt,
      Nat.mod_eq_of_lt (by omega : probeGroupPos hash (2 ^ k) step < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * (step + 1) < 2 ^ 64),
      ← probeGroupPos_succ]

private theorem triNum_mirror_identity (s a : Nat) :
    triNum (s + 2 * a + 1) = triNum s + (s + a + 1) * (2 * a + 1) := by
  have h1 := two_mul_triNum (s + 2 * a + 1)
  have h2 := two_mul_triNum s
  have hpoly :
      (s + 2 * a + 1) * (s + 2 * a + 2) = s * (s + 1) + 2 * ((s + a + 1) * (2 * a + 1)) := by
    have e1 : (s + 2 * a + 1) * (s + 2 * a + 2) =
        s * (s + 2 * a + 2) + (2 * a + 1) * (s + 2 * a + 2) := by
      rw [Nat.add_assoc s (2 * a) 1, Nat.right_distrib]
    have e2 : s * (s + 2 * a + 2) = s * (s + 1) + s * (2 * a + 1) := by
      have : s + 2 * a + 2 = (s + 1) + (2 * a + 1) := by omega
      rw [this, Nat.left_distrib]
    have e3 : s * (2 * a + 1) + (2 * a + 1) * (s + 2 * a + 2) =
        (2 * s + 2 * a + 2) * (2 * a + 1) := by
      rw [Nat.mul_comm (2 * a + 1) (s + 2 * a + 2), ← Nat.right_distrib]
      have : s + (s + 2 * a + 2) = 2 * s + 2 * a + 2 := by omega
      rw [this]
    have e4 : (2 * s + 2 * a + 2) * (2 * a + 1) = 2 * ((s + a + 1) * (2 * a + 1)) := by
      have : 2 * s + 2 * a + 2 = 2 * (s + a + 1) := by omega
      rw [this, Nat.mul_assoc]
    omega
  rw [hpoly, ← h2] at h1
  omega

private theorem mod_two_mul (x P : Nat) (hP : 0 < P) :
    x % (2 * P) = P * ((x / P) % 2) + x % P := by
  have hdiv : x = P * (x / P) + x % P := (Nat.div_add_mod x P).symm
  have hq : x / P = 2 * ((x / P) / 2) + (x / P) % 2 := (Nat.div_add_mod (x / P) 2).symm
  have hrem_lt : x % P < P := Nat.mod_lt x hP
  have hbit_lt : (x / P) % 2 < 2 := Nat.mod_lt (x / P) (by omega)
  have hlt : P * ((x / P) % 2) + x % P < 2 * P := by
    by_cases hb : (x / P) % 2 = 0
    · rw [hb]; omega
    · have hb1 : (x / P) % 2 = 1 := by omega
      rw [hb1]; omega
  have hx_eq : x = (P * ((x / P) % 2) + x % P) + (2 * P) * ((x / P) / 2) := by
    rw [hq] at hdiv
    rw [Nat.left_distrib, ← Nat.mul_assoc, Nat.mul_comm P 2] at hdiv
    omega
  conv => lhs; rw [hx_eq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Triangular probe completeness modulo `2^n`: for every `n` and residue `r`, there exists a step
    `s < 2^n` with `triNum s % 2^n = r % 2^n`. -/
theorem triNum_surj_mod_pow2 :
    ∀ (n r : Nat), ∃ s : Nat, s < 2 ^ n ∧ triNum s % 2 ^ n = r % 2 ^ n
  | 0, r => ⟨0, by omega, by simp [Nat.mod_one]⟩
  | n + 1, r => by
    obtain ⟨s₀, hs₀, hmod₀⟩ := triNum_surj_mod_pow2 n r
    let P := 2 ^ n
    have hP_pos : 0 < P := Nat.two_pow_pos n
    have hpow_succ : 2 ^ (n + 1) = 2 * P := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow_succ]
    by_cases hpar : (triNum s₀ / P) % 2 = (r / P) % 2
    · refine ⟨s₀, by omega, ?_⟩
      rw [mod_two_mul (triNum s₀) P hP_pos, mod_two_mul r P hP_pos, hpar, hmod₀]
    · let a := P - 1 - s₀
      have hP_eq : P = s₀ + a + 1 := by omega
      let s₁ := s₀ + 2 * a + 1
      have hs₁_lt : s₁ < 2 * P := by omega
      have htri₁ : triNum s₁ = triNum s₀ + P * (2 * a + 1) := by
        have hm := triNum_mirror_identity s₀ a
        rw [← hP_eq] at hm
        exact hm
      have hmod₁_P : triNum s₁ % P = r % P := by
        rw [htri₁, Nat.add_mul_mod_self_left, hmod₀]
      have hdiv₁ : triNum s₁ / P = triNum s₀ / P + (2 * a + 1) := by
        rw [htri₁, Nat.add_comm (triNum s₀), Nat.mul_add_div hP_pos, Nat.add_comm]
      have hpar₁ : (triNum s₁ / P) % 2 = (r / P) % 2 := by
        rw [hdiv₁]
        omega
      refine ⟨s₁, hs₁_lt, ?_⟩
      rw [mod_two_mul (triNum s₁) P hP_pos, mod_two_mul r P hP_pos, hpar₁, hmod₁_P]

/-- For `buckets = 4`, every 8-byte window `[pos, pos + 8)` (`pos < 4`) contains `TAG_EMPTY` at
    padding lane `4 - pos < 8`. -/
theorem four_window_has_empty {primary : List (BitVec 8)} {pos : Nat}
    (hb : primary.length = 4) (hpos : pos < 4) :
    4 - pos < 8 ∧ groupLaneByte primary pos (4 - pos) = TAG_EMPTY :=
  ⟨by omega, groupLaneByte_of_four_pad hb (by omega) (by omega)⟩

/-- For `buckets = 4`, every 8-byte window `[pos, pos + 8)` (`pos < 4`) covers every bucket
    `idx < 4` at a non-padding lane `lane < 8`. -/
theorem four_window_covers_bucket {primary : List (BitVec 8)} {pos idx : Nat}
    (hb : primary.length = 4) (hpos : pos < 4) (hidx : idx < 4) :
    let lane := if pos ≤ idx then idx - pos else idx + 8 - pos
    lane < 8 ∧
    ¬ (4 ≤ pos + lane ∧ pos + lane < 8) ∧
    (pos + lane) % 4 = idx ∧
    groupLaneByte primary pos lane = primary[idx]'(by omega) := by
  dsimp only
  by_cases hle : pos ≤ idx
  · rw [ite_pos hle]
    have hmod : (pos + (idx - pos)) % 4 = idx := by omega
    have hpad : ¬ (4 ≤ pos + (idx - pos) ∧ pos + (idx - pos) < 8) := by omega
    refine ⟨by omega, hpad, hmod, ?_⟩
    rw [groupLaneByte_of_four_bucket hb hpad]
    congr 1
  · rw [ite_neg hle]
    have hmod : (pos + (idx + 8 - pos)) % 4 = idx := by omega
    have hpad : ¬ (4 ≤ pos + (idx + 8 - pos) ∧ pos + (idx + 8 - pos) < 8) := by omega
    refine ⟨by omega, hpad, hmod, ?_⟩
    rw [groupLaneByte_of_four_bucket hb hpad]
    congr 1

private theorem eight_mul_mod_eight_mul (t P : Nat) (hP : 0 < P) :
    (8 * t) % (8 * P) = 8 * (t % P) := by
  have ht : t = t % P + P * (t / P) := by
    have := (Nat.div_add_mod t P).symm
    omega
  have h8t : 8 * t = 8 * (t % P) + (8 * P) * (t / P) := by
    conv => lhs; rw [ht]
    rw [Nat.left_distrib, ← Nat.mul_assoc]
  have hlt : 8 * (t % P) < 8 * P := by
    have := Nat.mod_lt t hP
    omega
  rw [h8t, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- For `buckets = 2^k` (`3 ≤ k`), the first `2^(k - 3)` triangular probe groups cover every bucket
    `idx < 2^k`. -/
theorem ge_eight_covers_bucket (hash : BitVec 64) {k idx : Nat}
    (hk3 : 3 ≤ k) (hidx : idx < 2 ^ k) :
    ∃ step : Nat, step < 2 ^ (k - 3) ∧
      ∃ lane : Nat, lane < 8 ∧ (probeGroupPos hash (2 ^ k) step + lane) % 2 ^ k = idx := by
  let P := 2 ^ (k - 3)
  have hP_pos : 0 < P := Nat.two_pow_pos (k - 3)
  have hB : 2 ^ k = 8 * P := by
    have hk_eq : k = 3 + (k - 3) := by omega
    conv => lhs; rw [hk_eq, Nat.pow_add]
  let pos₀ := hash.toNat % (8 * P)
  have hpos₀ : pos₀ < 8 * P := Nat.mod_lt _ (by omega)
  let diff := (idx + 8 * P - pos₀) % (8 * P)
  have hdiff_lt : diff < 8 * P := Nat.mod_lt _ (by omega)
  let r := diff / 8
  let lane := diff % 8
  have hr_lt : r < P := by omega
  have hlane_lt : lane < 8 := Nat.mod_lt diff (by omega)
  obtain ⟨step, hstep_lt, htri_mod⟩ := triNum_surj_mod_pow2 (k - 3) r
  rw [Nat.mod_eq_of_lt hr_lt] at htri_mod
  refine ⟨step, hstep_lt, lane, hlane_lt, ?_⟩
  rw [hB, probeGroupPos_eq_triNum]
  have hstep_pos :
      (hash.toNat + 8 * triNum step) % (8 * P) = (pos₀ + 8 * r) % (8 * P) := by
    rw [Nat.add_mod, eight_mul_mod_eight_mul (triNum step) P hP_pos, htri_mod]
  rw [hstep_pos, Nat.mod_add_mod]
  have hr_lane : 8 * r + lane = diff := Nat.div_add_mod diff 8
  rw [Nat.add_assoc pos₀ (8 * r) lane, hr_lane]
  have hmod_sum : (pos₀ + diff) % (8 * P) = (pos₀ + (idx + 8 * P - pos₀)) % (8 * P) := by
    dsimp only [diff]
    rw [Nat.add_mod_mod]
  rw [hmod_sum]
  have hcancel : pos₀ + (idx + 8 * P - pos₀) = idx + 8 * P := by omega
  rw [hcancel, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Unified probe coverage across all power-of-two table sizes `2^k` (`2 ≤ k`): for any `hash` and
    any bucket index `idx < 2^k`, there exist `step ≤ 2^k / 8` (`step < 2^k`) and `lane < 8` whose
    mirrored control lane visits bucket `idx` (avoiding `buckets = 4` padding). -/
theorem probe_visits_all_buckets {k idx : Nat} {primary : List (BitVec 8)}
    (hk2 : 2 ≤ k) (hp : primary.length = 2 ^ k) (hidx : idx < 2 ^ k) (hash : BitVec 64) :
    ∃ step lane : Nat,
      step ≤ 2 ^ k / 8 ∧
      step < 2 ^ k ∧
      lane < 8 ∧
      ¬ (2 ^ k = 4 ∧
          4 ≤ probeGroupPos hash (2 ^ k) step + lane ∧
          probeGroupPos hash (2 ^ k) step + lane < 8) ∧
      (probeGroupPos hash (2 ^ k) step + lane) % 2 ^ k = idx ∧
      groupLaneByte primary (probeGroupPos hash (2 ^ k) step) lane = primary[idx]'(by omega) := by
  by_cases hk : k = 2
  · subst hk
    have hpos : probeGroupPos hash 4 0 < 4 := by
      rw [probeGroupPos_zero]; exact Nat.mod_lt _ (by omega)
    obtain ⟨hlane, hpad, hmod, hgb⟩ := four_window_covers_bucket hp hpos hidx
    exact ⟨0, _, by omega, by omega, hlane, fun h => hpad ⟨h.2.1, h.2.2⟩, hmod, hgb⟩
  · have hk3 : 3 ≤ k := by omega
    have hpow8 : 8 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hk3
      omega
    have hdiv : 2 ^ k / 8 = 2 ^ (k - 3) := by
      have hk_eq : k = (k - 3) + 3 := by omega
      have hmul : 2 ^ k = 2 ^ (k - 3) * 8 := by conv => lhs; rw [hk_eq, Nat.pow_add]
      rw [hmul, Nat.mul_div_cancel _ (by omega)]
    obtain ⟨step, hstep_lt, lane, hlane_lt, hmod⟩ := ge_eight_covers_bucket hash hk3 hidx
    refine ⟨step, lane, by omega, by omega, hlane_lt, fun h => by omega, hmod, ?_⟩
    rw [groupLaneByte_of_ge_eight (by omega : 8 ≤ primary.length)]
    congr 1
    simp only [hp, hmod]

/-! ## 4. Generic `BucketEntry K V` & Hash-Parametric `SwissTableState K V` -/

/-- Logical state of one SwissTable bucket holding optional key-value pair `(k : K, v : V)`. -/
inductive BucketEntry (K V : Type) where
  | empty
  | deleted
  | full (k : K) (v : V)
  deriving DecidableEq, Repr

namespace BucketEntry

@[expose] def isFull {K V : Type} : BucketEntry K V → Bool
  | .full _ _ => true
  | _ => false

@[expose] def isDeleted {K V : Type} : BucketEntry K V → Bool
  | .deleted => true
  | _ => false

@[expose] def isEmpty {K V : Type} : BucketEntry K V → Bool
  | .empty => true
  | _ => false

@[expose] def isSpecial {K V : Type} : BucketEntry K V → Bool
  | .full _ _ => false
  | _ => true

@[expose] def ctrlByte {K V : Type} (hash : K → BitVec 64) : BucketEntry K V → BitVec 8
  | .empty => TAG_EMPTY
  | .deleted => TAG_DELETED
  | .full k _ => h2Tag (hash k)

@[expose] def key? {K V : Type} : BucketEntry K V → Option K
  | .full k _ => some k
  | _ => none

@[expose] def kv? {K V : Type} : BucketEntry K V → Option (K × V)
  | .full k v => some (k, v)
  | _ => none

@[simp] theorem ctrlByte_getLsbD_7 {K V : Type} (hash : K → BitVec 64) (e : BucketEntry K V) :
    (e.ctrlByte hash).getLsbD 7 = e.isSpecial := by
  cases e with
  | empty => exact tagEmpty_getLsbD_7
  | deleted => exact tagDeleted_getLsbD_7
  | full k v => simp [ctrlByte, isSpecial]

@[simp] theorem ctrlByte_msb {K V : Type} (hash : K → BitVec 64) (e : BucketEntry K V) :
    (e.ctrlByte hash).msb = e.isSpecial := by
  rw [BitVec.msb_eq_getLsbD_last]
  exact ctrlByte_getLsbD_7 hash e

@[simp] theorem ctrlByte_eq_tagEmpty_iff {K V : Type} (hash : K → BitVec 64) (e : BucketEntry K V) :
    e.ctrlByte hash = TAG_EMPTY ↔ e = .empty := by
  cases e with
  | empty => simp [ctrlByte]
  | deleted =>
    simp only [ctrlByte, reduceCtorEq, iff_false]
    exact tagEmpty_ne_tagDeleted.symm
  | full k v =>
    simp only [ctrlByte, reduceCtorEq, iff_false]
    exact h2Tag_ne_tagEmpty (hash k)

@[simp] theorem ctrlByte_eq_tagDeleted_iff {K V : Type} (hash : K → BitVec 64) (e : BucketEntry K V) :
    e.ctrlByte hash = TAG_DELETED ↔ e = .deleted := by
  cases e with
  | empty =>
    simp only [ctrlByte, reduceCtorEq, iff_false]
    exact tagEmpty_ne_tagDeleted
  | deleted => simp [ctrlByte]
  | full k v =>
    simp only [ctrlByte, reduceCtorEq, iff_false]
    exact h2Tag_ne_tagDeleted (hash k)

theorem isFull_of_ctrlByte_eq_h2Tag {K V : Type} (hash : K → BitVec 64)
    {e : BucketEntry K V} {h : BitVec 64} (heq : e.ctrlByte hash = h2Tag h) :
    ∃ (k : K) (v : V), e = .full k v ∧ h2Tag (hash k) = h2Tag h := by
  cases e with
  | empty => exact False.elim (h2Tag_ne_tagEmpty h heq.symm)
  | deleted => exact False.elim (h2Tag_ne_tagDeleted h heq.symm)
  | full k v => exact ⟨k, v, rfl, heq⟩

@[simp] theorem rehashCtrlByte_ctrlByte {K V : Type} (hash : K → BitVec 64) (e : BucketEntry K V) :
    rehashCtrlByte (e.ctrlByte hash) = if e.isFull then TAG_DELETED else TAG_EMPTY := by
  cases e with
  | empty => exact rehashCtrlByte_tagEmpty
  | deleted => exact rehashCtrlByte_tagDeleted
  | full k v => simp [rehashCtrlByte, ctrlByte, isFull]

end BucketEntry

/-- Every `BucketEntry K V` is in exactly one of the three states `.empty`, `.full`, or `.deleted`. -/
theorem countP_bucketEntry_partition {K V : Type} (entries : List (BucketEntry K V)) :
    entries.countP BucketEntry.isEmpty +
      entries.countP BucketEntry.isFull +
      entries.countP BucketEntry.isDeleted = entries.length := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    cases hd <;>
      simp [List.countP_cons, List.length_cons,
        BucketEntry.isEmpty, BucketEntry.isFull, BucketEntry.isDeleted] <;>
      omega

theorem length_filterMap_key?_eq_countP_isFull {K V : Type} :
    ∀ (entries : List (BucketEntry K V)),
      (entries.filterMap BucketEntry.key?).length = entries.countP BucketEntry.isFull
  | [] => rfl
  | hd :: tl => by
    have ih := length_filterMap_key?_eq_countP_isFull tl
    cases hd <;>
      simp [List.filterMap_cons, List.countP_cons, BucketEntry.key?, BucketEntry.isFull, ih]

/-- Key uniqueness across buckets when `(entries.filterMap BucketEntry.key?).Nodup`. -/
theorem nodup_filterMap_key?_unique {K V : Type} :
    ∀ {entries : List (BucketEntry K V)},
      (entries.filterMap BucketEntry.key?).Nodup →
      ∀ {i j : Nat} {k : K} {v₁ v₂ : V},
        entries[i]? = some (.full k v₁) →
        entries[j]? = some (.full k v₂) →
        i = j ∧ v₁ = v₂
  | [], _, _, _, _, _, _, hi, _ => by simp at hi
  | hd :: tl, hnd, i, j, k, v₁, v₂, hi, hj => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero] at hi
      injection hi with hhd
      subst hhd
      simp only [List.filterMap_cons, BucketEntry.key?] at hnd
      cases hnd with
      | cons hnotmem _ =>
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero] at hj
          injection hj with hfull
          injection hfull with _ hv
          exact ⟨rfl, hv⟩
        | succ j' =>
          simp only [List.getElem?_cons_succ] at hj
          have hmem : BucketEntry.full k v₂ ∈ tl := List.mem_of_getElem? hj
          have hkmem : k ∈ tl.filterMap BucketEntry.key? :=
            List.mem_filterMap.mpr ⟨.full k v₂, hmem, rfl⟩
          exact False.elim (hnotmem k hkmem rfl)
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hi
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero] at hj
        injection hj with hhd
        subst hhd
        simp only [List.filterMap_cons, BucketEntry.key?] at hnd
        cases hnd with
        | cons hnotmem _ =>
          have hmem : BucketEntry.full k v₁ ∈ tl := List.mem_of_getElem? hi
          have hkmem : k ∈ tl.filterMap BucketEntry.key? :=
            List.mem_filterMap.mpr ⟨.full k v₁, hmem, rfl⟩
          exact False.elim (hnotmem k hkmem rfl)
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hj
        have hnd_tl : (tl.filterMap BucketEntry.key?).Nodup := by
          cases hd <;> simp only [List.filterMap_cons, BucketEntry.key?] at hnd
          · exact hnd
          · exact hnd
          · cases hnd with | cons _ htl => exact htl
        obtain ⟨hij, hv⟩ := nodup_filterMap_key?_unique hnd_tl hi hj
        exact ⟨congrArg Nat.succ hij, hv⟩

/-- Generic `countP` update identity across `List.set`. -/
theorem countP_set {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {idx : Nat} {old new : α},
      xs[idx]? = some old →
      (xs.set idx new).countP p + (if p old then 1 else 0) =
        xs.countP p + (if p new then 1 else 0)
  | [], _, _, _, h => by simp at h
  | hd :: tl, 0, old, new, h => by
    simp only [List.getElem?_cons_zero] at h
    injection h with hhd; subst hhd
    simp only [List.set_cons_zero, List.countP_cons]
    cases p hd <;> cases p new <;> omega
  | hd :: tl, idx + 1, old, new, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := countP_set p tl (new := new) h
    simp only [List.set_cons_succ, List.countP_cons]
    cases p hd <;> omega

/-- Pure logical state of a SwissTable holding `(K, V)` pairs. -/
structure SwissTableState (K V : Type) where
  entries : List (BucketEntry K V)
  growthLeft : Nat
  items : Nat
  deriving DecidableEq, Repr

namespace SwissTableState

/-- Unallocated empty table state (`entries = []`, `growthLeft = 0`, `items = 0`). -/
@[expose] def empty {K V : Type} : SwissTableState K V :=
  { entries := [], growthLeft := 0, items := 0 }

/-- Freshly allocated table with `2^k` empty buckets and `growthLeft = bucketToGrowthLeft (2^k)`. -/
@[expose] def replicateEmpty {K V : Type} (buckets : Nat) : SwissTableState K V :=
  { entries := List.replicate buckets BucketEntry.empty
    growthLeft := bucketToGrowthLeft buckets
    items := 0 }

/-- Bucket count (`0` when unallocated, `2^k` when allocated). -/
@[expose] def buckets {K V : Type} (st : SwissTableState K V) : Nat :=
  st.entries.length

/-- Primary control-byte slice (`entries.map (BucketEntry.ctrlByte hash)`). -/
@[expose] def ctrlBytes {K V : Type} (hash : K → BitVec 64) (st : SwissTableState K V) :
    List (BitVec 8) :=
  st.entries.map (BucketEntry.ctrlByte hash)

/-- Full `(buckets + 8)`-byte mirrored control slice. -/
@[expose] def mirroredCtrl {K V : Type} (hash : K → BitVec 64) (st : SwissTableState K V) :
    List (BitVec 8) :=
  mirrorCtrlBytes st.buckets (st.ctrlBytes hash)

/-- Control byte at lane `lane < 8` of the group starting at `pos` in `st`. -/
@[expose] def laneByte {K V : Type} (hash : K → BitVec 64) (st : SwissTableState K V)
    (pos lane : Nat) : BitVec 8 :=
  groupLaneByte (st.ctrlBytes hash) pos lane

/-- Hash-parametric SwissTable data-structure invariant over `(K, V)`:
    - Unallocated (`entries = []`): `growthLeft = 0 ∧ items = 0`,
    - Allocated (`entries.length = 2^k`, `2 ≤ k ≤ 30`):
      1. `items = entries.countP isFull`,
      2. `items + deleted + growthLeft = bucketToGrowthLeft (2^k)`,
      3. All full keys in `entries` are pairwise distinct (`Nodup`), and
      4. Every full entry `(key, val)` at `idx` lies on a `TAG_EMPTY`-free triangular probe chain
         from `hash key`. -/
@[expose] def Inv {K V : Type} (hash : K → BitVec 64) (st : SwissTableState K V) : Prop :=
  (st.entries = [] ∧ st.growthLeft = 0 ∧ st.items = 0) ∨
  (∃ k : Nat,
    2 ≤ k ∧ k ≤ 30 ∧
    st.entries.length = 2 ^ k ∧
    st.items = st.entries.countP BucketEntry.isFull ∧
    st.items + st.entries.countP BucketEntry.isDeleted + st.growthLeft =
      bucketToGrowthLeft (2 ^ k) ∧
    (st.entries.filterMap BucketEntry.key?).Nodup ∧
    (∀ (idx : Nat) (key : K) (val : V),
      st.entries[idx]? = some (.full key val) →
      ∃ (step lane : Nat),
        step < st.entries.length ∧
        lane < 8 ∧
        ¬ (st.entries.length = 4 ∧
            4 ≤ probeGroupPos (hash key) st.entries.length step + lane ∧
            probeGroupPos (hash key) st.entries.length step + lane < 8) ∧
        (probeGroupPos (hash key) st.entries.length step + lane) % st.entries.length = idx ∧
        (∀ s l : Nat, s < step → l < 8 →
          st.laneByte hash (probeGroupPos (hash key) st.entries.length s) l ≠ TAG_EMPTY)))

/-- Non-vacuity witness for `SwissTableState.Inv`. -/
theorem Inv_empty {K V : Type} (hash : K → BitVec 64) :
    Inv hash (empty : SwissTableState K V) :=
  Or.inl ⟨rfl, rfl, rfl⟩

/-- Initialization alias for invariant audits. -/
theorem Inv_init {K V : Type} (hash : K → BitVec 64) :
    Inv hash (empty : SwissTableState K V) :=
  Inv_empty hash

theorem Inv_replicateEmpty {K V : Type} (hash : K → BitVec 64) {k : Nat}
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    Inv hash (replicateEmpty (2 ^ k) : SwissTableState K V) := by
  right
  refine ⟨k, hk2, hk30, List.length_replicate, ?_, ?_, ?_, ?_⟩
  · simp [replicateEmpty, List.countP_replicate, BucketEntry.isFull]
  · simp [replicateEmpty, List.countP_replicate, BucketEntry.isDeleted]
  · have hnil : (List.replicate (2 ^ k) (BucketEntry.empty : BucketEntry K V)).filterMap
        BucketEntry.key? = [] := by
      induction (2 ^ k) with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, List.filterMap_cons, BucketEntry.key?, ih]
    dsimp only [replicateEmpty]
    rw [hnil]
    exact List.nodup_nil
  · intro idx key val hget
    by_cases hlt : idx < 2 ^ k
    · simp only [replicateEmpty, List.getElem?_replicate, hlt, ↓reduceIte] at hget
      cases hget
    · simp only [replicateEmpty, List.getElem?_replicate, hlt, ↓reduceIte] at hget
      cases hget

theorem Inv_of_nil {K V : Type} {hash : K → BitVec 64} {st : SwissTableState K V}
    (hinv : Inv hash st) (hnil : st.entries = []) :
    st.growthLeft = 0 ∧ st.items = 0 := by
  rcases hinv with ⟨_, h1, h2⟩ | ⟨k, hk2, _, hlen, _⟩
  · exact ⟨h1, h2⟩
  · have hge4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
    rw [hnil] at hlen
    simp only [List.length_nil] at hlen
    omega

theorem Inv_buckets_shape {K V : Type} {hash : K → BitVec 64} {st : SwissTableState K V}
    (hinv : Inv hash st) (hne : st.entries ≠ []) :
    st.entries.length = 4 ∨ 8 ≤ st.entries.length := by
  rcases hinv with ⟨h0, _⟩ | ⟨k, hk2, _, hlen, _⟩
  · exact False.elim (hne h0)
  · by_cases hk : k = 2
    · subst hk; left; omega
    · right
      have hk3 : 3 ≤ k := by omega
      have hge8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk3
      omega

theorem Inv_items_eq_countP_full {K V : Type} {hash : K → BitVec 64} {st : SwissTableState K V}
    (hinv : Inv hash st) :
    st.items = st.entries.countP BucketEntry.isFull := by
  rcases hinv with ⟨h0, _, hi⟩ | ⟨_, _, _, _, hitems, _⟩
  · rw [h0, hi]; rfl
  · exact hitems

theorem Inv_entries_ne_nil_of_items_pos {K V : Type} {hash : K → BitVec 64}
    {st : SwissTableState K V} (hinv : Inv hash st) (hpos : 0 < st.items) :
    st.entries ≠ [] := by
  intro hnil
  have ⟨_, hi⟩ := Inv_of_nil hinv hnil
  omega

theorem Inv_entries_ne_nil_of_growthLeft_pos {K V : Type} {hash : K → BitVec 64}
    {st : SwissTableState K V} (hinv : Inv hash st) (hpos : 0 < st.growthLeft) :
    st.entries ≠ [] := by
  intro hnil
  have ⟨hg, _⟩ := Inv_of_nil hinv hnil
  omega

/-- Every allocated `SwissTableState` strictly maintains at least one `.empty` bucket. -/
theorem Inv_countP_empty_pos {K V : Type} {hash : K → BitVec 64} {st : SwissTableState K V}
    (hinv : Inv hash st) (hne : st.entries ≠ []) :
    0 < st.entries.countP BucketEntry.isEmpty := by
  rcases hinv with ⟨h0, _⟩ | ⟨k, hk2, _, hlen, hitems, hcap, _⟩
  · exact False.elim (hne h0)
  · have hpart := countP_bucketEntry_partition st.entries
    have hlt := bucketToGrowthLeft_lt_pow2 hk2
    omega

private theorem exists_of_countP_pos {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, 0 < xs.countP p →
      ∃ idx : Nat, idx < xs.length ∧ ∃ x : α, xs[idx]? = some x ∧ p x = true
  | [], h => by simp at h
  | hd :: tl, h => by
    by_cases hp : p hd = true
    · exact ⟨0, by simp, hd, rfl, hp⟩
    · simp only [List.countP_cons, hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨idx, hlt, x, hx, hpx⟩ := exists_of_countP_pos h
      exact ⟨idx + 1, by simp; omega, x, hx, hpx⟩

/-- Every allocated `SwissTableState` has an in-bounds index holding `BucketEntry.empty`. -/
theorem Inv_exists_empty {K V : Type} {hash : K → BitVec 64} {st : SwissTableState K V}
    (hinv : Inv hash st) (hne : st.entries ≠ []) :
    ∃ idx : Nat, idx < st.entries.length ∧ st.entries[idx]? = some BucketEntry.empty := by
  obtain ⟨idx, hlt, x, hx, hpx⟩ := exists_of_countP_pos (Inv_countP_empty_pos hinv hne)
  cases x with
  | empty => exact ⟨idx, hlt, hx⟩
  | deleted => simp [BucketEntry.isEmpty] at hpx
  | full _ _ => simp [BucketEntry.isEmpty] at hpx

theorem Inv_key_unique {K V : Type} {hash : K → BitVec 64} {st : SwissTableState K V}
    (hinv : Inv hash st) {i j : Nat} {k : K} {v₁ v₂ : V}
    (hi : st.entries[i]? = some (.full k v₁))
    (hj : st.entries[j]? = some (.full k v₂)) :
    i = j ∧ v₁ = v₂ := by
  rcases hinv with ⟨h0, _⟩ | ⟨_, _, _, _, _, _, hnd, _⟩
  · rw [h0] at hi; simp at hi
  · exact nodup_filterMap_key?_unique hnd hi hj

private theorem first_witness_le {P : Nat → Prop} :
    ∀ {bound : Nat}, (∃ s ≤ bound, P s) → ∃ s ≤ bound, P s ∧ ∀ t < s, ¬ P t
  | 0, ⟨s, hs, hps⟩ => by
    have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨0, Nat.le_refl 0, hps, fun _ ht => False.elim (by omega)⟩
  | bound + 1, ⟨s, hs, hps⟩ => by
    by_cases hex : ∃ s' ≤ bound, P s'
    · obtain ⟨s₀, hs₀, hps₀, hmin⟩ := first_witness_le hex
      exact ⟨s₀, by omega, hps₀, hmin⟩
    · have hs_eq : s = bound + 1 := by
        apply Classical.byContradiction
        intro hne
        exact hex ⟨s, by omega, hps⟩
      subst hs_eq
      refine ⟨bound + 1, Nat.le_refl _, hps, ?_⟩
      intro t ht hpt
      exact hex ⟨t, by omega, hpt⟩

/-- Guaranteed probe termination (`TAG_EMPTY`): probing from any 64-bit hash `h` in any allocated
    `SwissTableState` reaches a first group `step ≤ buckets / 8` containing `TAG_EMPTY`. -/
theorem Inv_first_empty_group {K V : Type} {hash : K → BitVec 64} {st : SwissTableState K V}
    (hinv : Inv hash st) (hne : st.entries ≠ []) (h : BitVec 64) :
    ∃ step : Nat,
      step ≤ st.entries.length / 8 ∧
      step < st.entries.length ∧
      (∃ lane : Nat, lane < 8 ∧
        st.laneByte hash (probeGroupPos h st.entries.length step) lane = TAG_EMPTY) ∧
      (∀ s l : Nat, s < step → l < 8 →
        st.laneByte hash (probeGroupPos h st.entries.length s) l ≠ TAG_EMPTY) := by
  have hex : ∃ step ≤ st.entries.length / 8,
      ∃ lane < 8, st.laneByte hash (probeGroupPos h st.entries.length step) lane = TAG_EMPTY := by
    obtain ⟨idx, hidx_lt, hidx_emp⟩ := Inv_exists_empty hinv hne
    rcases hinv with ⟨h0, _⟩ | ⟨k, hk2, _, hlen, _⟩
    · exact False.elim (hne h0)
    · have hp : (st.ctrlBytes hash).length = 2 ^ k := by simp [ctrlBytes, hlen]
      have hidx_pow : idx < 2 ^ k := by omega
      obtain ⟨step, lane, hstep_le, _, hlane_lt, _, _, hgb⟩ :=
        probe_visits_all_buckets hk2 hp hidx_pow h
      refine ⟨step, by omega, lane, hlane_lt, ?_⟩
      unfold laneByte
      rw [hlen, hgb]
      simp only [ctrlBytes, List.getElem_map]
      have hget : st.entries[idx]'hidx_lt = .empty := by
        rw [List.getElem?_eq_getElem hidx_lt] at hidx_emp
        injection hidx_emp
      rw [hget]
      rfl
  obtain ⟨step, hstep_le, hp, hmin⟩ := first_witness_le hex
  have hlen_pos : 4 ≤ st.entries.length := by
    rcases Inv_buckets_shape hinv hne with hb4 | hb8 <;> omega
  refine ⟨step, hstep_le, by omega, hp, ?_⟩
  intro s l hs hl heq
  exact hmin s hs ⟨l, hl, heq⟩

/-- Guaranteed probe termination (`isSpecial`): probing from any 64-bit hash `h` in any allocated
    `SwissTableState` reaches a first group `step ≤ buckets / 8` containing a special byte
    (`TAG_EMPTY` or `TAG_DELETED`). -/
theorem Inv_first_special_group {K V : Type} {hash : K → BitVec 64} {st : SwissTableState K V}
    (hinv : Inv hash st) (hne : st.entries ≠ []) (h : BitVec 64) :
    ∃ step : Nat,
      step ≤ st.entries.length / 8 ∧
      step < st.entries.length ∧
      (∃ lane : Nat, lane < 8 ∧
        (st.laneByte hash (probeGroupPos h st.entries.length step) lane).getLsbD 7 = true) ∧
      (∀ s l : Nat, s < step → l < 8 →
        (st.laneByte hash (probeGroupPos h st.entries.length s) l).getLsbD 7 = false) := by
  obtain ⟨step_e, hle_e, _, ⟨lane_e, hlane_e, hemp_e⟩, _⟩ :=
    Inv_first_empty_group hinv hne h
  have hex : ∃ step ≤ st.entries.length / 8,
      ∃ lane < 8,
        (st.laneByte hash (probeGroupPos h st.entries.length step) lane).getLsbD 7 = true := by
    refine ⟨step_e, hle_e, lane_e, hlane_e, ?_⟩
    rw [hemp_e]; rfl
  obtain ⟨step, hstep_le, hp, hmin⟩ := first_witness_le hex
  have hlen_pos : 4 ≤ st.entries.length := by
    rcases Inv_buckets_shape hinv hne with hb4 | hb8 <;> omega
  refine ⟨step, hstep_le, by omega, hp, ?_⟩
  intro s l hs hl
  cases hb : (st.laneByte hash (probeGroupPos h st.entries.length s) l).getLsbD 7
  · rfl
  · exact False.elim (hmin s hs ⟨l, hl, hb⟩)

/-- Matching `h2Tag h` at lane `lane < 8` guarantees the lane is not `buckets = 4` padding and
    points to a `.full k' v'` bucket with `h2Tag (hash k') = h2Tag h`. -/
theorem entry_full_of_laneByte_eq_h2Tag {K V : Type} {hash : K → BitVec 64}
    {st : SwissTableState K V} {pos lane : Nat} {h : BitVec 64}
    (hb : st.entries.length = 4 ∨ 8 ≤ st.entries.length)
    (heq : st.laneByte hash pos lane = h2Tag h) :
    ¬ (st.entries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8) ∧
    ∃ (k' : K) (v' : V),
      st.entries[(pos + lane) % st.entries.length]? = some (.full k' v') ∧
      h2Tag (hash k') = h2Tag h := by
  have hlen_ctrl : (st.ctrlBytes hash).length = st.entries.length := by simp [ctrlBytes]
  have hpos_len : 0 < st.entries.length := by rcases hb with h4 | h8 <;> omega
  have hmod_lt : (pos + lane) % st.entries.length < st.entries.length := Nat.mod_lt _ hpos_len
  by_cases hpad : st.entries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8
  · have hpad_eq : st.laneByte hash pos lane = TAG_EMPTY :=
      groupLaneByte_of_four_pad (by omega) hpad.2.1 hpad.2.2
    rw [hpad_eq] at heq
    exact False.elim (h2Tag_ne_tagEmpty h heq.symm)
  · refine ⟨hpad, ?_⟩
    have hgb : st.laneByte hash pos lane =
        (st.entries[(pos + lane) % st.entries.length]'hmod_lt).ctrlByte hash := by
      rcases hb with h4 | h8
      · have hpad' : ¬ (4 ≤ pos + lane ∧ pos + lane < 8) := fun hc => hpad ⟨h4, hc⟩
        unfold laneByte
        rw [groupLaneByte_of_four_bucket (by omega) hpad']
        simp only [ctrlBytes, List.getElem_map, h4]
      · unfold laneByte
        rw [groupLaneByte_of_ge_eight (by omega)]
        simp only [ctrlBytes, List.getElem_map, List.length_map]
    rw [hgb] at heq
    obtain ⟨k', v', hfull, hh2⟩ := BucketEntry.isFull_of_ctrlByte_eq_h2Tag hash heq
    refine ⟨k', v', ?_, hh2⟩
    rw [List.getElem?_eq_getElem hmod_lt, hfull]

end SwissTableState

end VerifiedLibraries.RustStd.Pure.SwissTable

end
