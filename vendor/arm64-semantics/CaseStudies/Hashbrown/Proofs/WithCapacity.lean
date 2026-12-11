/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.Drop

/-!
# `hashbrown_with_capacity` Machine Proof (`CaseStudies.Hashbrown.Proofs.WithCapacity`)

Proves `hb_with_capacity_ok` (`HashbrownMapOps.with_capacity_ok`) over `hbWithCapacityAtom`
(`0x225fb8..0x2260f4`, 320 B) together with reusable pure/spatial backing-allocation initialization
lemmas (`div7_magic_u64`, `countLeadingZeros_of_pow2_range`, `hw_capacityToBuckets_ge15`,
`ptsToUninit_eq_empty_tableBucketsOwn`, `replicate_tagEmpty_eq_mirrorCtrlBytes`,
`swissTableInv_replicate_empty`, `ptsTo16_pair_eq_rawMapHdrOwn`) shared with `ReserveRehash`.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rustAllocTablePoolSpec_frameX16 rustAllocTablePoolSpec_frameX30
  MuslRust.memsetUninitSpec_frameX16 MuslRust.memsetUninitSpec_frameX30
  hbWithCapacitySpec_frameX16 hbWithCapacitySpec_frameX30

/-! ## 1. Hardware `capacity_to_buckets` & `bucket_mask_to_capacity` Arithmetic -/

/-- Exact 64-bit magic-multiply division `(8 * x) / 7` emitted by LLVM for `hashbrown`'s
    `capacity_to_buckets` (`UMULH` by `0x2492492492492493`, `SUB`, `ADD LSR #1`, `LSR #2`),
    valid for all `x.toNat < 2 ^ 60`. -/
theorem div7_magic_u64 (x : BitVec 64) (hx : x.toNat < 2 ^ 60) :
    let x8 := x <<< 3
    let magic := 0x2492492492492493#64
    let x9 := (((x8.zeroExtend 128 * magic.zeroExtend 128) >>> 64).truncate 64)
    ((x9 + ((x8 - x9) >>> 1)) >>> 2) = BitVec.ofNat 64 ((8 * x.toNat) / 7) := by
  intro x8 magic x9
  have hx8 : x8.toNat = 8 * x.toNat := by
    dsimp only [x8]
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change (x.toNat * 8) % 2 ^ 64 = 8 * x.toNat
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hmagic : magic.toNat = 2635249153387078803 := rfl
  have hx9 : x9.toNat = (x8.toNat * 2635249153387078803) / 18446744073709551616 := by
    have hx8_128 : x8.toNat % 2 ^ 128 = x8.toNat := Nat.mod_eq_of_lt (by omega)
    have hm_128 : magic.toNat % 2 ^ 128 = 2635249153387078803 := rfl
    dsimp only [x9, BitVec.zeroExtend]
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      hx8_128, hm_128, Nat.shiftRight_eq_div_pow]
    have hprod_lt : x8.toNat * 2635249153387078803 < 2 ^ 128 := by omega
    rw [Nat.mod_eq_of_lt hprod_lt]
    have hq_lt : (x8.toNat * 2635249153387078803) / 2 ^ 64 < 2 ^ 64 := by omega
    exact Nat.mod_eq_of_lt hq_lt
  have hx9_le : x9 ≤ x8 := by
    rw [BitVec.le_def]; omega
  have hsub : ((x8 - x9) >>> 1).toNat = (x8.toNat - x9.toNat) / 2 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le hx9_le, Nat.shiftRight_eq_div_pow]
  have hadd : (x9 + ((x8 - x9) >>> 1)).toNat = x9.toNat + (x8.toNat - x9.toNat) / 2 := by
    rw [BitVec.toNat_add, hsub]
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, hadd, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  change (x9.toNat + (x8.toNat - x9.toNat) / 2) / 4 = (8 * x.toNat) / 7
  omega

private theorem clz_loop_drop_high {bv : BitVec 64} {k : Nat} :
    ∀ (m : Nat), k ≤ m → (∀ j : Nat, k ≤ j → j < m → bv.getLsbD j = false) →
      countLeadingZeros.loop bv m = countLeadingZeros.loop bv k
  | 0, hk0, _ => by
    have : k = 0 := by omega
    subst this; rfl
  | m + 1, hkm, hhigh => by
    by_cases heq : k = m + 1
    · subst heq; rfl
    · have hkm' : k ≤ m := by omega
      have hbit : bv.getLsbD m = false := hhigh m hkm' (by omega)
      conv => lhs; unfold countLeadingZeros.loop
      simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      exact clz_loop_drop_high m hkm' (fun j hkj hjm => hhigh j hkj (by omega))

/-- For `1 ≤ k ≤ 64` and `2 ^ (k - 1) ≤ bv.toNat < 2 ^ k`, `countLeadingZeros bv = 64 - k`. -/
theorem countLeadingZeros_of_pow2_range {bv : BitVec 64} {k : Nat}
    (hk1 : 1 ≤ k) (hk64 : k ≤ 64)
    (hlo : 2 ^ (k - 1) ≤ bv.toNat) (hhi : bv.toNat < 2 ^ k) :
    countLeadingZeros bv = 64 - k := by
  unfold countLeadingZeros
  have hhigh : ∀ j : Nat, k ≤ j → j < 64 → bv.getLsbD j = false := by
    intro j hkj _hj64
    change bv.toNat.testBit j = false
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide : 0 < 2) hkj)
  rw [clz_loop_drop_high 64 hk64 hhigh]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold countLeadingZeros.loop
  have htop : bv.getLsbD k' = true := by
    change bv.toNat.testBit k' = true
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow_succ : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv1 : bv.toNat / 2 ^ k' = 1 := by
      rw [Nat.add_sub_cancel] at hlo
      have hp : 0 < 2 ^ k' := Nat.two_pow_pos k'
      have hhi' : bv.toNat < 2 * 2 ^ k' := by omega
      have hge1 : 1 ≤ bv.toNat / 2 ^ k' := (Nat.le_div_iff_mul_le hp).mpr (by omega)
      have hlt2 : bv.toNat / 2 ^ k' < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
      omega
    rw [hdiv1]; rfl
  simp only [htop, ↓reduceIte]
  omega

/-- Shifting `0xffffffffffffffff#64` right by `64 - k` (`1 ≤ k ≤ 63`) yields `2 ^ k - 1`. -/
theorem shift64_allOnes_sub64 {k : Nat} (hk1 : 1 ≤ k) (hk63 : k ≤ 63) :
    shift64 0xffffffffffffffff#64 .LSR (BitVec.ofNat 64 (64 - k)).toNat =
      BitVec.ofNat 64 (2 ^ k - 1) := by
  have h64k : (BitVec.ofNat 64 (64 - k)).toNat = 64 - k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hmod64 : (64 - k) % 64 = 64 - k := Nat.mod_eq_of_lt (by omega)
  unfold shift64
  rw [h64k, hmod64]
  apply BitVec.eq_of_toNat_eq
  have hall : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
  rw [BitVec.toNat_ushiftRight, hall, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have hk_lt : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide : 0 < 2) hk63
  have hk_pos : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk1
  have hpow64 : 2 ^ k * 2 ^ (64 - k) = 2 ^ 64 := by
    rw [← Nat.pow_add, show k + (64 - k) = 64 by omega]
  have hp_pos : 0 < 2 ^ (64 - k) := Nat.two_pow_pos (64 - k)
  rw [Nat.mod_eq_of_lt (by omega)]
  apply Nat.div_eq_of_lt_le
  · calc (2 ^ k - 1) * 2 ^ (64 - k)
      _ = 2 ^ k * 2 ^ (64 - k) - 2 ^ (64 - k) := Nat.sub_one_mul (2 ^ k) (2 ^ (64 - k))
      _ = 2 ^ 64 - 2 ^ (64 - k) := by rw [hpow64]
      _ ≤ 2 ^ 64 - 1 := by omega
  · calc 2 ^ 64 - 1
      _ < 2 ^ 64 := by omega
      _ = ((2 ^ k - 1) + 1) * 2 ^ (64 - k) := by
        rw [show (2 ^ k - 1) + 1 = 2 ^ k by omega, hpow64]

private theorem div8_pow2 {k : Nat} (hk3 : 3 ≤ k) :
    8 * (2 ^ k / 8) = 2 ^ k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  have hp : 2 ^ (d + 3) = 2 ^ d * 8 := by rw [Nat.pow_add]
  rw [hp, Nat.mul_div_cancel _ (by decide : 0 < 8), Nat.mul_comm]

theorem nextPow2BucketsAux_spec :
    ∀ (fuel j m c : Nat),
      5 ≤ j → j ≤ m → m ≤ j + fuel →
      (if j = 5 then 15 ≤ c else (2 ^ (j - 1) / 8) * 7 < c) →
      c ≤ (2 ^ m / 8) * 7 →
      ∃ k : Nat,
        j ≤ k ∧ k ≤ m ∧
        Pure.nextPow2BucketsAux fuel (2 ^ j) c = 2 ^ k ∧
        2 ^ (k - 1) ≤ (8 * c) / 7 - 1 ∧
        (8 * c) / 7 - 1 < 2 ^ k
  | 0, j, m, c, hj5, hjm, hmjf, hlo, hhi => by
    have hmj : m = j := by omega
    subst m
    refine ⟨j, Nat.le_refl j, Nat.le_refl j, rfl, ?_, ?_⟩
    · by_cases h5 : j = 5
      · subst h5
        simp only [↓reduceIte] at hlo
        omega
      · simp only [h5, ↓reduceIte] at hlo
        have hd : 8 * (2 ^ (j - 1) / 8) = 2 ^ (j - 1) := div8_pow2 (by omega)
        have hmul : 7 * 2 ^ (j - 1) + 8 ≤ 8 * c := by omega
        omega
    · have hc15 : 15 ≤ c := by
        by_cases h5 : j = 5
        · subst h5; simpa using hlo
        · simp only [h5, ↓reduceIte] at hlo
          have : 2 ^ 4 ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
      have hd : 8 * (2 ^ j / 8) = 2 ^ j := div8_pow2 (by omega)
      have hmul : 8 * c ≤ 7 * 2 ^ j := by omega
      omega
  | fuel + 1, j, m, c, hj5, hjm, hmjf, hlo, hhi => by
    unfold Pure.nextPow2BucketsAux
    by_cases hle : c ≤ (2 ^ j / 8) * 7
    · simp only [hle, ↓reduceIte]
      refine ⟨j, Nat.le_refl j, hjm, rfl, ?_, ?_⟩
      · by_cases h5 : j = 5
        · subst h5; simp only [↓reduceIte] at hlo; omega
        · simp only [h5, ↓reduceIte] at hlo
          have hd : 8 * (2 ^ (j - 1) / 8) = 2 ^ (j - 1) := div8_pow2 (by omega)
          omega
      · have hc15 : 15 ≤ c := by
          by_cases h5 : j = 5
          · subst h5; simpa using hlo
          · simp only [h5, ↓reduceIte] at hlo
            have : 2 ^ 4 ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            omega
        have hd : 8 * (2 ^ j / 8) = 2 ^ j := div8_pow2 (by omega)
        omega
    · simp only [hle, ↓reduceIte]
      have hgt : (2 ^ j / 8) * 7 < c := by omega
      have hmj_gt : j < m := by
        by_cases hlt : j < m
        · exact hlt
        · exfalso
          have hmj_eq : m = j := by omega
          subst hmj_eq
          exact hle hhi
      have hpow_succ : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow_succ]
      have hlo' : (if j + 1 = 5 then 15 ≤ c else (2 ^ ((j + 1) - 1) / 8) * 7 < c) := by
        have hne5 : j + 1 ≠ 5 := by omega
        simpa [hne5] using hgt
      obtain ⟨k, hjk, hkm, heq, hb1, hb2⟩ :=
        nextPow2BucketsAux_spec fuel (j + 1) m c (by omega) (by omega) (by omega) hlo' hhi
      exact ⟨k, by omega, hkm, heq, hb1, hb2⟩

/-- Unified characterization of hardware `capacity_to_buckets` for `15 ≤ x.toNat` bounded by
    `(2 ^ m / 8) * 7` (`5 ≤ m ≤ 30`). -/
theorem hw_capacityToBuckets_ge15 (x : BitVec 64) {m : Nat}
    (hm5 : 5 ≤ m) (hm30 : m ≤ 30)
    (hge15 : 15 ≤ x.toNat) (hle : x.toNat ≤ (2 ^ m / 8) * 7) :
    ∃ k : Nat,
      5 ≤ k ∧ k ≤ m ∧
      Pure.capacityToBuckets x.toNat = 2 ^ k ∧
      shift64 0xffffffffffffffff#64 .LSR
        (BitVec.ofNat 64
          (countLeadingZeros
            (((((((x <<< 3).zeroExtend 128 * (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64) +
              (((x <<< 3) -
                ((((x <<< 3).zeroExtend 128 * (0x2492492492492493#64).zeroExtend 128) >>> 64).truncate 64)) >>> 1)) >>> 2) -
              1#64))).toNat =
        BitVec.ofNat 64 (2 ^ k - 1) := by
  have hm_ub : 2 ^ m ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hm30
  have hx60 : x.toNat < 2 ^ 60 := by omega
  have hdiv7 := div7_magic_u64 x hx60
  obtain ⟨k, hk5, hkm, haux, hlo, hhi⟩ :=
    nextPow2BucketsAux_spec 30 5 m x.toNat (by decide) hm5 (by omega) (by simpa using hge15) hle
  have hcap : Pure.capacityToBuckets x.toNat = 2 ^ k := by
    unfold Pure.capacityToBuckets
    have hne0 : x.toNat ≠ 0 := by omega
    have hn4 : ¬ x.toNat < 4 := by omega
    have hn8 : ¬ x.toNat < 8 := by omega
    have hn15 : ¬ x.toNat < 15 := by omega
    simp only [hne0, hn4, hn8, hn15, ↓reduceIte]
    exact haux
  refine ⟨k, hk5, hkm, hcap, ?_⟩
  rw [hdiv7]
  have hk_ub : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hd_ge1 : 1 ≤ (8 * x.toNat) / 7 := by omega
  have hd_lt : (8 * x.toNat) / 7 < 2 ^ 64 := by omega
  have hsub1 : BitVec.ofNat 64 ((8 * x.toNat) / 7) - 1#64 =
      BitVec.ofNat 64 ((8 * x.toNat) / 7 - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hd_nat : (BitVec.ofNat 64 ((8 * x.toNat) / 7)).toNat = (8 * x.toNat) / 7 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd_lt
    have h1_nat : (1#64 : BitVec 64).toNat = 1 := rfl
    have h1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 ((8 * x.toNat) / 7) := by
      rw [BitVec.le_def, h1_nat, hd_nat]; exact hd_ge1
    rw [BitVec.toNat_sub_of_le h1, hd_nat, h1_nat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  rw [hsub1]
  have hw_nat : (BitVec.ofNat 64 ((8 * x.toNat) / 7 - 1)).toNat = (8 * x.toNat) / 7 - 1 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hclz := countLeadingZeros_of_pow2_range (bv := BitVec.ofNat 64 ((8 * x.toNat) / 7 - 1))
    (k := k) (by omega) (by omega) (by rw [hw_nat]; exact hlo) (by rw [hw_nat]; exact hhi)
  rw [hclz]
  exact shift64_allOnes_sub64 (by omega) (by omega)

/-- Small-capacity `1 ≤ cap < 15` hardware formula `(if cap < 4 then 4 else (cap & 8) + 8)` matches
    `Pure.capacityToBuckets cap.toNat` (`2 ^ k` with `2 ≤ k ≤ 4`). -/
theorem hw_capacityToBuckets_lt15 (cap : BitVec 64)
    (hge1 : 1 ≤ cap.toNat) (hlt15 : cap.toNat < 15) :
    ∃ k : Nat,
      2 ≤ k ∧ k ≤ 4 ∧
      Pure.capacityToBuckets cap.toNat = 2 ^ k ∧
      (if ConditionHolds .CC (subPState cap 4#64) then 4#64 else (cap &&& 8#64) + 8#64) =
        BitVec.ofNat 64 (2 ^ k) := by
  have hcc : ConditionHolds .CC (subPState cap 4#64) = decide (cap < 4#64) := by simp
  rw [hcc]
  by_cases h4 : cap.toNat < 4
  · refine ⟨2, by decide, by decide, ?_, ?_⟩
    · unfold Pure.capacityToBuckets
      have h0 : cap.toNat ≠ 0 := by omega
      simp [h0, h4]
    · have hlt4 : cap < 4#64 := by rw [BitVec.lt_def]; simpa using h4
      simp [hlt4]
  · by_cases h8 : cap.toNat < 8
    · refine ⟨3, by decide, by decide, ?_, ?_⟩
      · unfold Pure.capacityToBuckets
        have h0 : cap.toNat ≠ 0 := by omega
        simp [h0, h4, h8]
      · have hnlt4 : ¬ cap < 4#64 := by rw [BitVec.lt_def]; simpa using h4
        have hand : cap &&& 8#64 = 0#64 := by
          ext i hi
          simp only [BitVec.getElem_and, BitVec.getElem_zero]
          by_cases hi3 : i = 3
          · subst hi3
            have hb3 : cap[3] = false := by
              change cap.toNat.testBit 3 = false
              exact Nat.testBit_lt_two_pow h8
            simp [hb3]
          · have h8_bit : (8#64 : BitVec 64)[i] = false := by
              change (8 : Nat).testBit i = false
              revert hi3
              match i with
              | 0 | 1 | 2 => intro _; decide
              | 3 => intro h; exact False.elim (h rfl)
              | n + 4 =>
                intro _
                exact Nat.testBit_lt_two_pow (by
                  calc 8 < 16 := by decide
                    _ = 2 ^ 4 := by decide
                    _ ≤ 2 ^ (n + 4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
            simp [h8_bit]
        simp [hnlt4, hand]
    · refine ⟨4, by decide, by decide, ?_, ?_⟩
      · unfold Pure.capacityToBuckets
        have h0 : cap.toNat ≠ 0 := by omega
        simp [h0, h4, h8, hlt15]
      · have hnlt4 : ¬ cap < 4#64 := by rw [BitVec.lt_def]; simpa using h4
        have hand : cap &&& 8#64 = 8#64 := by
          ext i hi
          simp only [BitVec.getElem_and]
          by_cases hi3 : i = 3
          · subst hi3
            have hb3 : cap[3] = true := by
              change cap.toNat.testBit 3 = true
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
              have hdiv : cap.toNat / 8 = 1 := by omega
              rw [hdiv]; rfl
            simp [hb3]
          · have h8_bit : (8#64 : BitVec 64)[i] = false := by
              change (8 : Nat).testBit i = false
              revert hi3
              match i with
              | 0 | 1 | 2 => intro _; decide
              | 3 => intro h; exact False.elim (h rfl)
              | n + 4 =>
                intro _
                exact Nat.testBit_lt_two_pow (by
                  calc 8 < 16 := by decide
                    _ = 2 ^ 4 := by decide
                    _ ≤ 2 ^ (n + 4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
            simp [h8_bit]
        simp [hnlt4, hand]

/-- Hardware `bucket_mask_to_capacity` (`if buckets < 9 then buckets - 1 else ((buckets >> 3) << 3) - (buckets >> 3)`)
    matches `Pure.fullCapacity (2 ^ k)` for all `2 ≤ k ≤ 30`. -/
theorem hw_fullCapacity_pow2 {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    let b := BitVec.ofNat 64 (2 ^ k)
    (if ConditionHolds .CC (subPState b 9#64) then b - 1#64
     else (((b >>> 3) <<< 3) - (b >>> 3))) =
      BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k)) := by
  intro b
  have ⟨hb4, hb_max⟩ := pow2_bounds_of_inv hk2 hk30
  have hb_nat : b.toNat = 2 ^ k := by
    dsimp only [b]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hcc : ConditionHolds .CC (subPState b 9#64) = decide (b < 9#64) := by simp
  rw [hcc]
  by_cases hk3 : k ≤ 3
  · have hb_le8 : 2 ^ k ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) hk3
    have hlt9 : b < 9#64 := by rw [BitVec.lt_def, hb_nat]; change 2 ^ k < 9; omega
    simp only [hlt9, decide_true, ↓reduceIte]
    unfold Pure.fullCapacity
    have hne0 : 2 ^ k ≠ 0 := by omega
    simp only [hne0, hb_le8, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have h1_nat : (1#64 : BitVec 64).toNat = 1 := rfl
    have h1 : (1#64 : BitVec 64) ≤ b := by rw [BitVec.le_def, hb_nat]; change 1 ≤ 2 ^ k; omega
    rw [BitVec.toNat_sub_of_le h1, hb_nat, h1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · have hk4 : 4 ≤ k := by omega
    have hb_ge16 : 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk4
    have hnlt9 : ¬ b < 9#64 := by rw [BitVec.lt_def, hb_nat]; change ¬ 2 ^ k < 9; omega
    simp only [hnlt9, decide_false, Bool.false_eq_true, ↓reduceIte]
    unfold Pure.fullCapacity
    have hne0 : 2 ^ k ≠ 0 := by omega
    have hnle8 : ¬ 2 ^ k ≤ 8 := by omega
    simp only [hne0, hnle8, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have hlsr : (b >>> 3).toNat = 2 ^ k / 8 := by
      rw [BitVec.toNat_ushiftRight, hb_nat, Nat.shiftRight_eq_div_pow]
    have hlsl : ((b >>> 3) <<< 3).toNat = (2 ^ k / 8) * 8 := by
      rw [BitVec.toNat_shiftLeft, hlsr, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hle_sh : (b >>> 3) ≤ ((b >>> 3) <<< 3) := by
      rw [BitVec.le_def, hlsr, hlsl]; omega
    rw [BitVec.toNat_sub_of_le hle_sh, hlsl, hlsr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## 2. Spatial & Invariant Helpers for Freshly Allocated Empty Tables -/

/-- Convert `ptsToUninit (ctrl - 16 * n) (16 * n)` directly into `TableBucketsPrefixOwn` for an
    all-`.empty` table (`n ≤ buckets`, `16 * n ≤ ctrl.toNat`). -/
theorem ptsToUninit_eq_empty_tableBucketsPrefixOwn (ctrl : BitVec 64) (buckets : Nat) :
    ∀ (n : Nat), n ≤ buckets → 16 * n ≤ ctrl.toNat →
      ptsToUninit (ctrl - BitVec.ofNat 64 (16 * n)) (16 * n) =
        TableBucketsPrefixOwn ctrl (List.replicate buckets Pure.BucketEntry.empty) n
  | 0, _, _ => by
    simp [TableBucketsPrefixOwn]
  | n + 1, hnb, hn => by
    have hctrl64 : ctrl.toNat < 2 ^ 64 := ctrl.isLt
    have hn' : 16 * n ≤ ctrl.toNat := by omega
    have hih := ptsToUninit_eq_empty_tableBucketsPrefixOwn ctrl buckets n (by omega) hn'
    dsimp only [TableBucketsPrefixOwn]
    have hget : (List.replicate buckets Pure.BucketEntry.empty)[n]?.getD .empty = .empty := by
      rw [List.getElem?_replicate]
      have hlt : n < buckets := by omega
      simp [hlt]
    rw [hget, ← hih]
    dsimp only [BucketSlotOwn]
    have haddr1 : bucketSlotAddr ctrl n = ctrl - BitVec.ofNat 64 (16 * (n + 1)) := rfl
    have haddr2 :
        (ctrl - BitVec.ofNat 64 (16 * (n + 1))) + BitVec.ofNat 64 16 =
          ctrl - BitVec.ofNat 64 (16 * n) := by
      apply BitVec.eq_of_toNat_eq
      have hsub1 : (BitVec.ofNat 64 (16 * (n + 1))).toNat = 16 * (n + 1) :=
        Nat.mod_eq_of_lt (by omega)
      have hsub0 : (BitVec.ofNat 64 (16 * n)).toNat = 16 * n :=
        Nat.mod_eq_of_lt (by omega)
      have hle1 : BitVec.ofNat 64 (16 * (n + 1)) ≤ ctrl := by
        rw [BitVec.le_def, hsub1]; exact hn
      have hle0 : BitVec.ofNat 64 (16 * n) ≤ ctrl := by
        rw [BitVec.le_def, hsub0]; exact hn'
      rw [BitVec.toNat_add, BitVec.toNat_sub_of_le hle1, BitVec.toNat_sub_of_le hle0,
        hsub1, hsub0]
      change (ctrl.toNat - 16 * (n + 1) + 16) % 2 ^ 64 = ctrl.toNat - 16 * n
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [haddr1, sepConj_comm,
      ptsToUninit_remerge_eq (outCap := 16 * (n + 1)) (by omega) haddr2 (by omega)]

/-- Split `ptsToUninit ptr (17 * buckets + 8)` (`ctrl = ptr + 16 * buckets`) into
    `TableBucketsOwn ctrl (List.replicate buckets .empty) ∗ ptsToUninit ctrl (buckets + 8)`. -/
theorem split_fresh_table_uninit (ptr : BitVec 64) (buckets : Nat)
    (hbnd64 : ptr.toNat + Pure.tableAllocBytes buckets ≤ 2 ^ 64) :
    let ctrl := ptr + BitVec.ofNat 64 (16 * buckets)
    ptsToUninit ptr (Pure.tableAllocBytes buckets) =
      (TableBucketsOwn ctrl (List.replicate buckets Pure.BucketEntry.empty) ∗
        ptsToUninit ctrl (buckets + 8)) := by
  intro ctrl
  unfold Pure.tableAllocBytes at hbnd64 ⊢
  have hctrl_nat : ctrl.toNat = ptr.toNat + 16 * buckets := by
    dsimp only [ctrl]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hptr_eq : ctrl - BitVec.ofNat 64 (16 * buckets) = ptr :=
    BitVec.add_sub_cancel ptr (BitVec.ofNat 64 (16 * buckets))
  have hsum : 17 * buckets + 8 = 16 * buckets + (buckets + 8) := by omega
  rw [hsum, ptsToUninit_add (by omega)]
  dsimp only [TableBucketsOwn]
  rw [List.length_replicate, ← hptr_eq,
    ptsToUninit_eq_empty_tableBucketsPrefixOwn ctrl buckets buckets (Nat.le_refl _) (by omega),
    hptr_eq]

private theorem replicate_add_eq {α : Type _} :
    ∀ (a b : Nat) (x : α), List.replicate (a + b) x = List.replicate a x ++ List.replicate b x
  | 0, b, _ => by simp
  | a + 1, b, x => by
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append,
      replicate_add_eq a b x]

/-- `List.replicate (2^k + 8) TAG_EMPTY` equals `mirrorCtrlBytes` of an all-`.empty` table. -/
theorem replicate_tagEmpty_eq_mirrorCtrlBytes {k : Nat} (hk2 : 2 ≤ k) :
    List.replicate (2 ^ k + 8) Pure.TAG_EMPTY =
      Pure.mirrorCtrlBytes
        (List.replicate (2 ^ k) Pure.BucketEntry.empty).length
        ((List.replicate (2 ^ k) Pure.BucketEntry.empty).map Pure.BucketEntry.ctrlByte) := by
  have hmap :
      (List.replicate (2 ^ k) Pure.BucketEntry.empty).map Pure.BucketEntry.ctrlByte =
        List.replicate (2 ^ k) Pure.TAG_EMPTY := by
    rw [List.map_replicate]; rfl
  rw [List.length_replicate, hmap]
  rcases pow2_ge4_cases hk2 with h4 | h8
  · rw [h4]; decide
  · unfold Pure.mirrorCtrlBytes
    have hne4 : 2 ^ k ≠ 4 := by omega
    simp only [hne4, ↓reduceIte]
    rw [List.take_replicate, Nat.min_eq_left h8, ← replicate_add_eq]

private theorem filterMap_key_replicate_empty :
    ∀ n : Nat, (List.replicate n Pure.BucketEntry.empty).filterMap Pure.BucketEntry.key? = []
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ]
    exact filterMap_key_replicate_empty n

theorem swissTableInv_replicate_empty {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    Pure.SwissTableInv (List.replicate (2 ^ k) Pure.BucketEntry.empty)
      (Pure.fullCapacity (2 ^ k)) 0 := by
  right
  refine ⟨k, hk2, hk30, List.length_replicate, ?_, ?_, ?_, ?_⟩
  · simp [List.countP_replicate, Pure.BucketEntry.isFull]
  · simp [List.countP_replicate, Pure.BucketEntry.isDeleted]
  · rw [filterMap_key_replicate_empty]; exact List.Pairwise.nil
  · intro idx key val hget
    rw [List.getElem?_replicate] at hget
    split at hget <;> simp at hget

theorem refinesAssocMap_replicate_empty (n : Nat) :
    Pure.RefinesAssocMap (List.replicate n Pure.BucketEntry.empty) [] := by
  refine ⟨List.Pairwise.nil, ?_, fun k v => ⟨fun h => by simp [Pure.assocLookup] at h, ?_⟩⟩
  · simp [List.countP_replicate, Pure.BucketEntry.isFull]
  · rintro ⟨idx, hget⟩
    rw [List.getElem?_replicate] at hget
    split at hget <;> simp at hget

/-- Convert two adjacent 16-byte `STP` header writes into `rawMapHdrOwn mapPtr .full h`. -/
theorem ptsTo16_pair_eq_rawMapHdrOwn (mapPtr : BitVec 64) (h : RawMapHdr) :
    (ptsTo mapPtr .full (leBytes64 h.ctrl ++ leBytes64 h.bucketMask) ∗
      ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft ++ leBytes64 h.items)) =
      rawMapHdrOwn mapPtr .full h := by
  dsimp only [rawMapHdrOwn, ptsToU64]
  have hl1 : (leBytes64 h.ctrl).length = 8 := by simp
  have hl2 : (leBytes64 h.growthLeft).length = 8 := by simp
  rw [ptsTo_append (by simp), ptsTo_append (by simp), hl1, hl2]
  have h2 : (mapPtr + 16#64) + 8#64 = mapPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [h2]
  ac_rfl

/-! ## 3. Shared Allocation-Tail Continuation (`+0x9c .. +0x13c`) -/

private theorem fullCapacity_pow2_lt_u64 {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    Pure.fullCapacity (2 ^ k) < 2 ^ 64 := by
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk2 hk30
  unfold Pure.fullCapacity
  split
  · omega
  · split <;> omega

private theorem hb_with_capacity_alloc_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rb rb1 : MachineRegs) (k : Nat) (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbWithCapacityAtom pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bnd : 64 ≤ rb.sp.toNat)
    (hk2 : 2 ≤ k) (hk13 : k ≤ 13)
    (hmap_ne : rb.x8 ≠ 0#64) (hmap_al : rb.x8.toNat % 8 = 0) (hmap_bnd : rb.x8.toNat + 32 ≤ 2 ^ 64)
    (hx19 : rb1.x19 = rb.x8)
    (hx21 : rb1.x21 = BitVec.ofNat 64 (2 ^ k))
    (hsp1 : rb1.sp = rb.sp - 64#64)
    (_hx29 : rb1.x29 = rb.sp - 64#64)
    (_hx30 : rb1.x30 = rb.x30)
    (hx24 : rb1.x24 = rb.x24)
    (hx25 : rb1.x25 = rb.x25)
    (hx26 : rb1.x26 = rb.x26)
    (hx27 : rb1.x27 = rb.x27)
    (hx28 : rb1.x28 = rb.x28)
    (hsimd : rb1.simd = rb.simd)
    (hbudget :
      liveUsed + liveTableCost (List.replicate (2 ^ k) Pure.BucketEntry.empty) ≤ netBudget) :
    Reaches onExit (pl.atomAddr hbWithCapacityAtom.id + 0x9c#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 64#64) (64 + m.mallocStackNeed) ∗
        ptsTo (rb.sp - 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 64#64) + 16#64) .full (leBytes64 rb.x23) ∗
        ptsToUninit ((rb.sp - 64#64) + 24#64) 8 ∗
        ptsTo ((rb.sp - 64#64) + 32#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo ((rb.sp - 64#64) + 48#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToUninit rb.x8 32 ∗ ta.Pool netBudget liveUsed 0 sc)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp (128 + m.mallocStackNeed) ∗
          (U64MapOwn m.Block rb.x8 (List.replicate (2 ^ k) Pure.BucketEntry.empty) [] ∗
            ta.Pool netBudget
              (liveUsed + liveTableCost (List.replicate (2 ^ k) Pure.BucketEntry.empty))
              (liveTableCount (List.replicate (2 ^ k) Pure.BucketEntry.empty)) sc)) := by
  have _hven_shim := hpl_app.ven_hb_with_cap_shim
  have _hven_alloc := hpl_app.ven_hb_with_cap_alloc
  have _hven_memset := hpl_app.ven_hb_with_cap_memset
  have hubfm_t : (BitfieldOp.UBFM == BitfieldOp.UBFM && true) = true := rfl
  have hubfm_eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  have hk30 : k ≤ 30 := by omega
  have ⟨hb4, _⟩ := pow2_bounds_of_inv hk2 hk30
  have hb_le8192 : 2 ^ k ≤ 8192 := Nat.pow_le_pow_right (by decide : 0 < 2) hk13
  have hx21_nat : rb1.x21.toNat = 2 ^ k := by
    rw [hx21, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hlsl4_nat : (rb1.x21 <<< 4).toNat = 16 * 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, hx21_nat, Nat.shiftLeft_eq]
    change (2 ^ k * 2 ^ 4) % 2 ^ 64 = 16 * 2 ^ k
    omega
  have hadd8_nat : (rb1.x21 + 8#64).toNat = 2 ^ k + 8 := by
    rw [BitVec.toNat_add, hx21_nat]
    change (2 ^ k + 8) % 2 ^ 64 = 2 ^ k + 8
    exact Nat.mod_eq_of_lt (by omega)
  have hreq_nat : ((rb1.x21 + 8#64) + (rb1.x21 <<< 4)).toNat = Pure.tableAllocBytes (2 ^ k) := by
    rw [BitVec.toNat_add, hadd8_nat, hlsl4_nat]
    unfold Pure.tableAllocBytes
    change (2 ^ k + 8 + 16 * 2 ^ k) % 2 ^ 64 = 17 * 2 ^ k + 8
    omega
  let buckets := 2 ^ k
  let req := Pure.tableAllocBytes buckets
  have hsp1_al : rb1.sp.toNat % 16 = 0 := by
    rw [hsp1]
    have hle64 : (64#64 : BitVec 64) ≤ rb.sp := by
      rw [BitVec.le_def]; change 64 ≤ rb.sp.toNat; exact hsp_bnd
    rw [BitVec.toNat_sub_of_le hle64]
    change (rb.sp.toNat - 64) % 16 = 0
    omega
  conv => arg 3; rw [show StackBelow (rb.sp - 64#64) (64 + m.mallocStackNeed) =
    StackBelow rb1.sp (64 + m.mallocStackNeed) by rw [hsp1]]
  sym_steps 4
  rw [hx24, hx25, hx26, hx27, hx28, hsimd]
  sym_branch hcarry
  · exfalso
    try simp only [decide_true, ↓reduceIte] at hcarry
    try rw [hubfm_t] at hcarry
    try rw [hubfm_eq] at hcarry
    simp [hadd8_nat, hlsl4_nat] at hcarry
    omega
  · sym_steps 3
    sym_branch hhi
    · exfalso
      try simp only [decide_true, ↓reduceIte] at hhi
      try rw [hubfm_t] at hhi
      try rw [hubfm_eq] at hhi
      simp [BitVec.lt_def, hreq_nat, Pure.tableAllocBytes] at hhi
      omega
    · have hnoalloc := rust_no_alloc_shim_in_ctx (onExit := onExit) hpl_app hshim_noalloc
      sym_call hnoalloc
      sym_steps 2
      try simp only [decide_true, ↓reduceIte]
      try rw [hubfm_t]
      try rw [hubfm_eq]
      try simp only [↓reduceIte]
      have hnonempty : (List.replicate (2 ^ k) Pure.BucketEntry.empty).isEmpty = false := by
        cases hk_list : List.replicate (2 ^ k) Pure.BucketEntry.empty with
        | nil =>
          have hlen := congrArg List.length hk_list
          rw [List.length_replicate] at hlen
          have hnil : ([] : List Pure.BucketEntry).length = 0 := rfl
          rw [hnil] at hlen
          omega
        | cons _ _ => rfl
      have hcost_eq :
          liveTableCost (List.replicate buckets Pure.BucketEntry.empty) =
            Pure.tableAllocCost req := by
        change liveTableCost (List.replicate (2 ^ k) Pure.BucketEntry.empty) =
          Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ k))
        simp [liveTableCost, hnonempty]
      have hcnt_eq :
          liveTableCount (List.replicate buckets Pure.BucketEntry.empty) = 1 := by
        change liveTableCount (List.replicate (2 ^ k) Pure.BucketEntry.empty) = 1
        simp [liveTableCount, hnonempty]
      have hreq_ok : IsSwissTableReq req := ⟨k, hk2, hk30, rfl⟩
      have hbud_req : liveUsed + Pure.tableAllocCost req ≤ netBudget := hcost_eq ▸ hbudget
      have hw8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
      try rw [hw8]
      have hreq_ok' : IsSwissTableReq ((rb1.x21 + 8#64) + (rb1.x21 <<< 4)).toNat := by
        rw [hreq_nat]; exact hreq_ok
      have hbud_req' :
          liveUsed + Pure.tableAllocCost ((rb1.x21 + 8#64) + (rb1.x21 <<< 4)).toNat ≤ netBudget := by
        rw [hreq_nat]; exact hbud_req
      have halloc := rust_alloc_table_ok m ta netBudget liveUsed 0 sc
        hpl_rs hpl_app hshim_alloc hrdl_alloc hm_ctx
      sym_call halloc
      let ptr := rb_ret.x0
      apply Reaches.assert_pure
        (φ := ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + ((rb1.x21 + 8#64) + (rb1.x21 <<< 4)).toNat ≤ USER_VA_LIMIT ∧
          ptr.toNat + ((rb1.x21 + 8#64) + (rb1.x21 <<< 4)).toNat ≤ 2 ^ 64)
        (by sep_frame)
      intro ⟨hptr_ne, hptr_al, hptr_uva, hptr_u64⟩
      rw [hreq_nat] at hptr_uva hptr_u64 ⊢
      have hptr_u64' : ptr.toNat + (17 * 2 ^ k + 8) ≤ 2 ^ 64 := hptr_u64
      sym_branch hcbz
      · exfalso
        exact hptr_ne (beq_iff_eq.mp hcbz)
      · let newEntries := List.replicate buckets Pure.BucketEntry.empty
        let ctrl := ptr + BitVec.ofNat 64 (16 * buckets)
        let newMask := BitVec.ofNat 64 (buckets - 1)
        let newGl := BitVec.ofNat 64 (Pure.fullCapacity buckets)
        let hNew : RawMapHdr :=
          { ctrl := ctrl, bucketMask := newMask, growthLeft := newGl, items := 0#64 }
        have hlsl4_eq : (rb1.x21 <<< 4) = BitVec.ofNat 64 (16 * buckets) := by
          apply BitVec.eq_of_toNat_eq
          change (rb1.x21 <<< 4).toNat = (BitVec.ofNat 64 (16 * 2 ^ k)).toNat
          rw [hlsl4_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hctrl_nat : ctrl.toNat = ptr.toNat + 16 * buckets := by
          change (ptr + BitVec.ofNat 64 (16 * 2 ^ k)).toNat = ptr.toNat + 16 * 2 ^ k
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        have hctrl_add_bnd : ctrl.toNat + (rb1.x21 + 8#64).toNat ≤ 2 ^ 64 := by
          rw [hctrl_nat, hadd8_nat]
          change ptr.toNat + 16 * 2 ^ k + (2 ^ k + 8) ≤ 2 ^ 64
          omega
        refine Reaches.mono_post
          (post' := fun pc' =>
            ⌜pc' = rb.x30⌝ ∗
              ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
                regsOwn rb' ∗
                StackBelow rb.sp (128 + m.mallocStackNeed) ∗
                ptsTo rb.x8 .full (leBytes64 ctrl ++ leBytes64 newMask) ∗
                ptsTo (rb.x8 + 16#64) .full (leBytes64 newGl ++ leBytes64 0#64) ∗
                m.Block ptr req ∗
                TableBucketsOwn ctrl newEntries ∗
                ptsTo ctrl .full (List.replicate (buckets + 8) Pure.TAG_EMPTY) ∗
                ta.Pool netBudget (liveUsed + Pure.tableAllocCost req) 1 sc)
          ?_ ?_
        · intro pc'
          refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
          rw [hcost_eq, hcnt_eq]
          have hhdr_merge :
              (ptsTo rb.x8 .full (leBytes64 ctrl ++ leBytes64 newMask) ∗
                ptsTo (rb.x8 + 16#64) .full (leBytes64 newGl ++ leBytes64 0#64)) =
                rawMapHdrOwn rb.x8 .full hNew :=
            ptsTo16_pair_eq_rawMapHdrOwn rb.x8 hNew
          have halloc_base : ctrl - BitVec.ofNat 64 (16 * newEntries.length) = ptr := by
            rw [List.length_replicate]
            exact BitVec.add_sub_cancel ptr (BitVec.ofNat 64 (16 * buckets))
          have hgl_nat : newGl.toNat = Pure.fullCapacity buckets := by
            dsimp only [newGl, buckets]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fullCapacity_pow2_lt_u64 hk2 hk30)]
          have hmir_eq :
              List.replicate (buckets + 8) Pure.TAG_EMPTY =
                Pure.mirrorCtrlBytes newEntries.length (newEntries.map Pure.BucketEntry.ctrlByte) :=
            replicate_tagEmpty_eq_mirrorCtrlBytes hk2
          have hback :
              (m.Block ptr req ∗
                TableBucketsOwn ctrl newEntries ∗
                ptsTo ctrl .full (List.replicate (buckets + 8) Pure.TAG_EMPTY)) ⊢
              TableBackingOwn m.Block hNew newEntries := by
            unfold TableBackingOwn
            rw [hnonempty]
            simp only [Bool.false_eq_true, ↓reduceIte]
            dsimp only [hNew]
            rw [halloc_base, List.length_replicate, hmir_eq, List.length_replicate]
            refine pure_sepConj_intro_left ?_ Entails.rfl
            refine ⟨rfl, ?_, rfl, hptr_ne, hptr_al, hctrl_nat, hptr_uva, hptr_u64⟩
            rw [hgl_nat]
          have hinv_new : Pure.SwissTableInv newEntries hNew.growthLeft.toNat hNew.items.toNat := by
            dsimp only [newEntries, hNew, buckets]
            have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
            rw [hgl_nat, h0]
            exact swissTableInv_replicate_empty hk2 hk30
          have href_new : Pure.RefinesAssocMap newEntries [] :=
            refinesAssocMap_replicate_empty buckets
          have hreassoc :
              (⌜CalleeSavedPreserved rb rb'⌝ ∗
                regsOwn rb' ∗
                StackBelow rb.sp (128 + m.mallocStackNeed) ∗
                ptsTo rb.x8 .full (leBytes64 ctrl ++ leBytes64 newMask) ∗
                ptsTo (rb.x8 + 16#64) .full (leBytes64 newGl ++ leBytes64 0#64) ∗
                m.Block ptr req ∗
                TableBucketsOwn ctrl newEntries ∗
                ptsTo ctrl .full (List.replicate (buckets + 8) Pure.TAG_EMPTY) ∗
                ta.Pool netBudget (liveUsed + Pure.tableAllocCost req) 1 sc) =
              (⌜CalleeSavedPreserved rb rb'⌝ ∗
                regsOwn rb' ∗
                StackBelow rb.sp (128 + m.mallocStackNeed) ∗
                (((ptsTo rb.x8 .full (leBytes64 ctrl ++ leBytes64 newMask) ∗
                    ptsTo (rb.x8 + 16#64) .full (leBytes64 newGl ++ leBytes64 0#64)) ∗
                  (m.Block ptr req ∗
                    TableBucketsOwn ctrl newEntries ∗
                    ptsTo ctrl .full (List.replicate (buckets + 8) Pure.TAG_EMPTY))) ∗
                  ta.Pool netBudget (liveUsed + Pure.tableAllocCost req) 1 sc)) := by ac_rfl
          rw [hreassoc, hhdr_merge]
          have hu64 :
              (rawMapHdrOwn rb.x8 .full hNew ∗
                (m.Block ptr req ∗
                  TableBucketsOwn ctrl newEntries ∗
                  ptsTo ctrl .full (List.replicate (buckets + 8) Pure.TAG_EMPTY))) ⊢
              U64MapOwn m.Block rb.x8 newEntries [] := by
            refine Entails.trans (sepConj_mono_right _ hback) ?_
            unfold U64MapOwn
            refine Entails.trans ?_
              (sepExists_intro (Φ := fun h' =>
                ⌜rb.x8 ≠ 0#64 ∧
                  rb.x8.toNat % 8 = 0 ∧
                  rb.x8.toNat + 32 ≤ 2 ^ 64 ∧
                  Pure.SwissTableInv newEntries h'.growthLeft.toNat h'.items.toNat ∧
                  Pure.RefinesAssocMap newEntries []⌝ ∗
                rawMapHdrOwn rb.x8 .full h' ∗
                TableBackingOwn m.Block h' newEntries) hNew)
            exact pure_sepConj_intro_left ⟨hmap_ne, hmap_al, hmap_bnd, hinv_new, href_new⟩ Entails.rfl
          exact sepConj_mono_right _
            (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_left _ hu64)))
        · rw [hlsl4_eq, split_fresh_table_uninit ptr buckets hptr_u64, ← hadd8_nat]
          sym_steps 10
          sym_call hmemset
          have hff8 :
              BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 255#64)) =
                Pure.TAG_EMPTY := rfl
          rw [hadd8_nat, hff8, hsp1]
          sym_steps
          sym_stack_free
          rw [show 64 + m.mallocStackNeed + 64 = 128 + m.mallocStackNeed by omega]
          have hsub1_eq : rb1.x21 - 1#64 = newMask := by
            rw [hx21]
            apply BitVec.eq_of_toNat_eq
            have h1_nat : (1#64 : BitVec 64).toNat = 1 := rfl
            have hb_nat : (BitVec.ofNat 64 (2 ^ k)).toNat = 2 ^ k := by
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have hle1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 (2 ^ k) := by
              rw [BitVec.le_def, h1_nat, hb_nat]; omega
            rw [BitVec.toNat_sub_of_le hle1, hb_nat, h1_nat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]
          have hgl_bv :
              (if decide (rb1.x21 < 9#64) then rb1.x21 - 1#64
               else (((rb1.x21 >>> 3) <<< 3) - (rb1.x21 >>> 3))) = newGl := by
            have hfull := hw_fullCapacity_pow2 hk2 hk30
            dsimp only at hfull
            have hcc : ConditionHolds .CC (subPState (BitVec.ofNat 64 (2 ^ k)) 9#64) =
                decide (BitVec.ofNat 64 (2 ^ k) < 9#64) := by simp
            rw [hcc] at hfull
            rw [hx21]
            exact hfull
          sym_ret
          try simp only [decide_true, ↓reduceIte]
          try rw [hubfm_t]
          try rw [hubfm_eq]
          try simp only [↓reduceIte]
          rw [hgl_bv, hsub1_eq]
          change ctx ∗
              (ptsTo (rb.x8 + 16#64) .full (leBytes64 newGl ++ leBytes64 0#64) ∗
                ptsTo rb.x8 .full (leBytes64 ctrl ++ leBytes64 newMask)) ⊢
              |==> (ptsTo rb.x8 .full (leBytes64 ctrl ++ leBytes64 newMask) ∗
                ptsTo (rb.x8 + 16#64) .full (leBytes64 newGl ++ leBytes64 0#64))
          refine Entails.trans (sepConj_elim_right ctx _) ?_
          rw [sepConj_comm]
          exact bupd_intro _

/-! ## 4. Top-Level `hashbrown_with_capacity` Proofs (`hb_with_capacity_atom_ok`, `hb_with_capacity_ok`) -/

private theorem reaches_apply_alloc_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R1 R2 : SepProp} {rb1 : MachineRegs} {post : BitVec 64 → SepProp}
    (hframe : R1 ⊢ R2)
    (htail : Reaches onExit pc (ctx ∗ regsOwn rb1 ∗ R2) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb1 ∗ R1) post :=
  Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb1) hframe)) htail

private theorem hbEmptyCtrlDataAtom_ptsTo' (pl : LinkPlacement) :
    RODataAtomLoaded hbEmptyCtrlDataAtom pl ⊢
      ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 Pure.TAG_EMPTY) := by
  have heq : hbEmptyCtrlDataAtom.bytes = List.replicate 8 Pure.TAG_EMPTY := rfl
  rw [← heq]
  exact roDataAtomLoaded_noRelocs (atom := hbEmptyCtrlDataAtom) (pl := pl)

/-- Atom-level proof of `hbWithCapacityAtom`. -/
theorem hb_with_capacity_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr cap : BitVec 64) (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbWithCapacityAtom pl)
    (hempty : ctx ⊢ RODataAtomLoaded hbEmptyCtrlDataAtom pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr hbWithCapacityAtom.id) ctx
      (hbWithCapacitySpec ta.Pool m.Block mapPtr cap netBudget liveUsed sc m.mallocStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [hbWithCapacitySpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = cap ∧
      rb.x8 = mapPtr ∧
      cap.toNat ≤ MaxWithCapacity ∧
      mapPtr ≠ 0#64 ∧
      mapPtr.toNat % 8 = 0 ∧
      mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
      liveUsed + liveTableCost (List.replicate (Pure.capacityToBuckets cap.toNat) Pure.BucketEntry.empty) ≤
        netBudget)
    (by sep_frame)
  intro ⟨hx0, hx8, hcap_max, hmap_ne, hmap_al, hmap_bnd, hbudget⟩
  subst cap mapPtr
  sym_stack_alloc 64
  have hsp_bnd : 64 ≤ rb.sp.toNat := hsp_bound
  rw [show (128 + m.mallocStackNeed) - 64 = 64 + m.mallocStackNeed by omega]
  sym_steps 6
  sym_branch hcbz0
  · -- `cap = 0`: unallocated empty map referencing `hbEmptyCtrlDataAtom`
    have hcap0 : rb.x0 = 0#64 := beq_iff_eq.mp hcbz0
    have hcap_nat0 : rb.x0.toNat = 0 := by rw [hcap0]; rfl
    have hbuckets0 : Pure.capacityToBuckets rb.x0.toNat = 0 := by
      rw [hcap_nat0]; rfl
    have hempty_pts : ctx ⊢
        ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 Pure.TAG_EMPTY) :=
      Entails.trans hempty (hbEmptyCtrlDataAtom_ptsTo' pl)
    let h0 : RawMapHdr :=
      { ctrl := pl.atomAddr hbEmptyCtrlDataAtom.id
        bucketMask := 0#64
        growthLeft := 0#64
        items := 0#64 }
    refine Reaches.mono_post
      (post' := fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp (128 + m.mallocStackNeed) ∗
            ptsTo rb.x8 .full (leBytes64 (pl.atomAddr hbEmptyCtrlDataAtom.id) ++ leBytes64 0#64) ∗
            ptsTo (rb.x8 + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
            ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 Pure.TAG_EMPTY) ∗
            ta.Pool netBudget liveUsed 0 sc)
      ?_ ?_
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
      rw [hbuckets0]
      change _ ⊢
        ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp (128 + m.mallocStackNeed) ∗
          (U64MapOwn m.Block rb.x8 [] [] ∗ ta.Pool netBudget (liveUsed + 0) 0 sc)
      rw [Nat.add_zero]
      have hhdr_merge :
          (ptsTo rb.x8 .full (leBytes64 (pl.atomAddr hbEmptyCtrlDataAtom.id) ++ leBytes64 0#64) ∗
            ptsTo (rb.x8 + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64)) =
            rawMapHdrOwn rb.x8 .full h0 :=
        ptsTo16_pair_eq_rawMapHdrOwn rb.x8 h0
      have hinv0 : Pure.SwissTableInv [] h0.growthLeft.toNat h0.items.toNat :=
        Or.inl ⟨rfl, rfl, rfl⟩
      have href0 : Pure.RefinesAssocMap [] [] := refinesAssocMap_replicate_empty 0
      have hback0 :
          ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 Pure.TAG_EMPTY) ⊢
            TableBackingOwn m.Block h0 [] := by
        unfold TableBackingOwn
        dsimp only [h0, List.isEmpty_nil, ↓reduceIte]
        exact pure_sepConj_intro_left
          ⟨rfl, rfl, rfl, rfl, hpl_app.empty_ctrl_nonnull,
            hpl_app.empty_ctrl_align, hpl_app.empty_ctrl_bound⟩
          Entails.rfl
      have hreassoc :
          (⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp (128 + m.mallocStackNeed) ∗
            ptsTo rb.x8 .full (leBytes64 (pl.atomAddr hbEmptyCtrlDataAtom.id) ++ leBytes64 0#64) ∗
            ptsTo (rb.x8 + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
            ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 Pure.TAG_EMPTY) ∗
            ta.Pool netBudget liveUsed 0 sc) =
          (⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb.sp (128 + m.mallocStackNeed) ∗
            (((ptsTo rb.x8 .full (leBytes64 (pl.atomAddr hbEmptyCtrlDataAtom.id) ++ leBytes64 0#64) ∗
                ptsTo (rb.x8 + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64)) ∗
              ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 Pure.TAG_EMPTY)) ∗
              ta.Pool netBudget liveUsed 0 sc)) := by ac_rfl
      rw [hreassoc, hhdr_merge]
      have hu64 :
          (rawMapHdrOwn rb.x8 .full h0 ∗
            ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 Pure.TAG_EMPTY)) ⊢
          U64MapOwn m.Block rb.x8 [] [] := by
        refine Entails.trans (sepConj_mono_right _ hback0) ?_
        unfold U64MapOwn
        refine Entails.trans ?_
          (sepExists_intro (Φ := fun h' =>
            ⌜rb.x8 ≠ 0#64 ∧
              rb.x8.toNat % 8 = 0 ∧
              rb.x8.toNat + 32 ≤ 2 ^ 64 ∧
              Pure.SwissTableInv [] h'.growthLeft.toNat h'.items.toNat ∧
              Pure.RefinesAssocMap [] []⌝ ∗
            rawMapHdrOwn rb.x8 .full h' ∗
            TableBackingOwn m.Block h' []) h0)
        exact pure_sepConj_intro_left ⟨hmap_ne, hmap_al, hmap_bnd, hinv0, href0⟩ Entails.rfl
      exact sepConj_mono_right _
        (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_left _ hu64)))
    · have hdup_ctx : ctx ⊢ ctx ∗
          ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 Pure.TAG_EMPTY) := by
        have hd : ctx ⊢ ctx ∗ ctx := by sep_cancel
        exact Entails.trans hd (sepConj_mono Entails.rfl hempty_pts)
      refine Reaches.mono_pre (sepConj_mono_left _ hdup_ctx) ?_
      sym_steps
      sym_stack_free
      rw [show 64 + m.mallocStackNeed + 64 = 128 + m.mallocStackNeed by omega]
      sym_ret
  · -- `1 ≤ cap ≤ 4096`
    have hsp_off24 : rb.sp - 64#64 + 16#64 + 8#64 = rb.sp - 64#64 + 24#64 := by
      rw [BitVec.add_assoc]; rfl
    have hsp_off48 : rb.sp - 64#64 + 24#64 + 24#64 = rb.sp - 64#64 + 48#64 := by
      rw [BitVec.add_assoc]; rfl
    have hcap_ne0 : rb.x0 ≠ 0#64 := by
      intro hz; simp [hz] at hcbz0
    have hcap_ge1 : 1 ≤ rb.x0.toNat := by
      by_cases h0 : rb.x0.toNat = 0
      · exfalso; exact hcap_ne0 (BitVec.eq_of_toNat_eq h0)
      · omega
    have hmax_val : MaxWithCapacity = 4096 := rfl
    sym_steps 1
    sym_branch hge15
    · -- `15 ≤ cap ≤ 4096` (`+0x50`)
      have hcap15 : 15 ≤ rb.x0.toNat := by
        simp only [decide_eq_true_eq, BitVec.le_def] at hge15
        exact hge15
      sym_steps 1
      sym_branch hlsr61
      · exfalso
        have hz : (rb.x0 >>> 61) = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          change rb.x0.toNat / 2 ^ 61 = 0
          omega
        rw [hz] at hlsr61
        exact Bool.noConfusion hlsr61
      · obtain ⟨k, hk5, hk13, hcap_eq, hclz_eq⟩ :=
          hw_capacityToBuckets_ge15 rb.x0 (m := 13) (by decide) (by decide) hcap15 (by omega)
        sym_steps 15
        have hc_mul : BitVec.setWidth 128 0x2492492492492493#64 = 0x2492492492492493#128 := rfl
        have hclz_raw :
            0xffffffffffffffff#64 >>>
              ((BitVec.ofNat 64
                (countLeadingZeros
                  (((((((rb.x0 <<< 3).setWidth 128 * 0x2492492492492493#128) >>> 64).setWidth 64) +
                    (((rb.x0 <<< 3) -
                      ((((rb.x0 <<< 3).setWidth 128 * 0x2492492492492493#128) >>> 64).setWidth 64)) >>> 1)) >>> 2) -
                    1#64))).toNat % 64) =
              BitVec.ofNat 64 (2 ^ k - 1) := by
          have h := hclz_eq
          simp only [shift64, BitVec.truncate, BitVec.zeroExtend, hc_mul] at h
          exact h
        have hubfm_t : (BitfieldOp.UBFM == BitfieldOp.UBFM && true) = true := rfl
        have hubfm_eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
        sym_branch hhi_mask
        · exfalso
          try simp only [decide_true] at hhi_mask
          try rw [hubfm_t] at hhi_mask
          try rw [hubfm_eq] at hhi_mask
          simp only [↓reduceIte, BitVec.truncate, BitVec.zeroExtend] at hhi_mask
          rw [hclz_raw] at hhi_mask
          simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat] at hhi_mask
          have : 2 ^ k ≤ 8192 := Nat.pow_le_pow_right (by decide : 0 < 2) hk13
          omega
        · sym_steps 1
          rw [hcap_eq] at hbudget ⊢
          refine reaches_apply_alloc_tail (by simp only [hsp_off24, hsp_off48]; sep_cancel)
            (hb_with_capacity_alloc_tail m ta rb _ k netBudget liveUsed sc
              hpl_rs hpl_app hcode hshim_noalloc hshim_alloc hrdl_alloc hm_ctx hmemset
              hsp hsp_bnd (by omega) hk13 hmap_ne hmap_al hmap_bnd
              rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl hbudget)
          try simp only [decide_true]
          try rw [hubfm_t]
          try rw [hubfm_eq]
          simp only [↓reduceIte, BitVec.truncate, BitVec.zeroExtend]
          rw [hclz_raw]
          apply BitVec.eq_of_toNat_eq
          have hk_le : 2 ^ k ≤ 8192 := Nat.pow_le_pow_right (by decide : 0 < 2) hk13
          have hk_ge : 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk5
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          change ((2 ^ k - 1) % 2 ^ 64 + 1) % 2 ^ 64 = (2 ^ k) % 2 ^ 64
          omega
    · -- `1 ≤ cap < 15` (`+0x24`)
      have hcap_lt15 : rb.x0.toNat < 15 := by
        simp only [decide_eq_false_iff_not, BitVec.le_def] at hge15
        change ¬ 15 ≤ rb.x0.toNat at hge15
        omega
      obtain ⟨k, hk2, hk4, hcap_eq, hlt15_eq⟩ :=
        hw_capacityToBuckets_lt15 rb.x0 hcap_ge1 hcap_lt15
      sym_steps 6
      rw [hcap_eq] at hbudget ⊢
      refine reaches_apply_alloc_tail (by simp only [hsp_off24, hsp_off48]; sep_cancel)
        (hb_with_capacity_alloc_tail m ta rb _ k netBudget liveUsed sc
          hpl_rs hpl_app hcode hshim_noalloc hshim_alloc hrdl_alloc hm_ctx hmemset
          hsp hsp_bnd hk2 (by omega) hmap_ne hmap_al hmap_bnd
          rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl hbudget)
      have hw4 : BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) = 4#64 := rfl
      rw [hw4]
      have hcc : ConditionHolds .CC (subPState rb.x0 4#64) = decide (rb.x0 < 4#64) := by simp
      rw [hcc] at hlt15_eq
      exact hlt15_eq

/-- Public symbol-level proof of `hashbrown_with_capacity` matching
    `HashbrownMapOps.with_capacity_ok`. -/
@[fn_spec "hashbrown_with_capacity"]
theorem hb_with_capacity_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr cap : BitVec 64) (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbWithCapacityAtom pl)
    (hempty : ctx ⊢ RODataAtomLoaded hbEmptyCtrlDataAtom pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr "hashbrown_with_capacity") ctx
      (hbWithCapacitySpec ta.Pool m.Block mapPtr cap netBudget liveUsed sc m.mallocStackNeed) := by
  rw [hpl_app.sym_hb_with_cap]
  exact hb_with_capacity_atom_ok m ta mapPtr cap netBudget liveUsed sc
    hpl_rs hpl_app hcode hempty hshim_noalloc hshim_alloc hrdl_alloc hm_ctx hmemset

end CaseStudies.Hashbrown

end