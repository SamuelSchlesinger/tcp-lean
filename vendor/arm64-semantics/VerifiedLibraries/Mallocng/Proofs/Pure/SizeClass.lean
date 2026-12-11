/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Mallocng.Proofs.Pure.Constants

/-!
# Pure `size_to_class` & Trailing-Zeros Arithmetic (`VerifiedLibraries.Mallocng.Proofs.Pure.SizeClass`)

Models the exact AArch64 bit-smearing + De Bruijn `size_to_class` sequence and `-mask & mask`
trailing-zeros (`a_ctz_32`) extraction compiled into `__libc_malloc_impl`, `alloc_slot`,
`__libc_free`, `nontrivial_free`, and `__libc_realloc`.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.Constants`
(`pure-import-boundary`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Pure

/-- Exact 32-bit bit-smear step executed on `w1 = q + 1` when `q > 9`:
    smears the highest set bit of `w1 >>> 1` across bits `0 .. k - 1`, yielding `w0 = 2^k - 1`,
    and returns `(w0 + 1) &&& ~~~w0 = 2^k`. -/
def sizeClassBitSmear (w1 : BitVec 32) : BitVec 32 :=
  let w0 := (w1 >>> 2) ||| (w1 >>> 1)
  let w0 := w0 ||| (w0 >>> 2)
  let w0 := w0 ||| (w0 >>> 4)
  w0 ||| (w0 >>> 8)

def sizeClassBitSmearP2 (w1 : BitVec 32) : BitVec 32 :=
  let w0 := sizeClassBitSmear w1
  (w0 + 1#32) &&& (~~~w0)

def sizeClassDebruijnIdx (w1 : BitVec 32) : Nat :=
  ((sizeClassBitSmearP2 w1 * 0x076be629#32) >>> 27).toNat

/-- Pure model of `size_to_class` parameterized by `q = (n + 3) / 16` (`0 ≤ q ≤ 8190`). -/
def sizeToClassFromQ (q : Nat) : Nat :=
  if q ≤ 9 then
    q
  else
    let uNeed := q + 1
    let w1 : BitVec 32 := BitVec.ofNat 32 uNeed
    let idx := sizeClassDebruijnIdx w1
    let k := (debruijn32Bytes.getD idx 0#8).toNat
    let base := (k - 1) * 4
    let cur := if sizeClassUnits (base + 1) < uNeed then base + 2 else base
    if sizeClassUnits cur < uNeed then cur + 1 else cur

/-- Pure `size_to_class(n)` for `0 ≤ n < MMAP_THRESHOLD` (`131052`). -/
def sizeToClass (n : Nat) : Nat :=
  sizeToClassFromQ ((n + 3) / 16)

/-- Floor base-2 logarithm bucket `k ∈ 3..12` for `11 ≤ u ≤ 8191` (`2^k ≤ u < 2^(k+1)`). -/
private def log2Bucket (u : Nat) : Nat :=
  if u < 16 then 3
  else if u < 32 then 4
  else if u < 64 then 5
  else if u < 128 then 6
  else if u < 256 then 7
  else if u < 512 then 8
  else if u < 1024 then 9
  else if u < 2048 then 10
  else if u < 4096 then 11
  else 12

private theorem log2Bucket_spec {u : Nat} (hlo : 11 ≤ u) (hhi : u ≤ 8191) :
    3 ≤ log2Bucket u ∧ log2Bucket u ≤ 12 ∧ 2 ^ log2Bucket u ≤ u ∧ u < 2 ^ (log2Bucket u + 1) := by
  unfold log2Bucket
  by_cases h1 : u < 16
  · simp [h1]; omega
  · by_cases h2 : u < 32
    · simp [h1, h2]; omega
    · by_cases h3 : u < 64
      · simp [h1, h2, h3]; omega
      · by_cases h4 : u < 128
        · simp [h1, h2, h3, h4]; omega
        · by_cases h5 : u < 256
          · simp [h1, h2, h3, h4, h5]; omega
          · by_cases h6 : u < 512
            · simp [h1, h2, h3, h4, h5, h6]; omega
            · by_cases h7 : u < 1024
              · simp [h1, h2, h3, h4, h5, h6, h7]; omega
              · by_cases h8 : u < 2048
                · simp [h1, h2, h3, h4, h5, h6, h7, h8]; omega
                · by_cases h9 : u < 4096
                  · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]; omega
                  · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]; omega

/-- For any `u` with `2^k ≤ u < 2^(k+1)` and `1 ≤ k ≤ 15`, smearing `BitVec.ofNat 32 u >>> 1`
    across `1, 2, 4, 8` bit shifts yields `BitVec.ofNat 32 (2^k - 1)`. -/
private theorem sizeClassBitSmear_eq_mask {u k : Nat}
    (hk_lo : 1 ≤ k) (hk_hi : k ≤ 15)
    (hlo : 2 ^ k ≤ u) (hhi : u < 2 ^ (k + 1)) :
    sizeClassBitSmear (BitVec.ofNat 32 u) = BitVec.ofNat 32 (2 ^ k - 1) := by
  have hlsb_k : (BitVec.ofNat 32 u).getLsbD k = true := by
    simp only [BitVec.getLsbD_ofNat, show k < 32 by omega, decide_true, Bool.true_and,
      Nat.testBit_eq_decide_div_mod_eq]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hge1 : 1 ≤ u / 2 ^ k := Nat.div_pos hlo hpos
    have hlt2 : u / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
    have hdiv : u / 2 ^ k = 1 := by omega
    simp [hdiv]
  have hlsb_gt : ∀ m, k < m → (BitVec.ofNat 32 u).getLsbD m = false := by
    intro m hm
    by_cases hm32 : m < 32
    · simp only [BitVec.getLsbD_ofNat, hm32, decide_true, Bool.true_and,
        Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      have hdiv : u / 2 ^ m = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    · exact BitVec.getLsbD_of_ge _ m (by omega)
  have hmask_lt : ∀ i (hi : i < 32),
      (BitVec.ofNat 32 (2 ^ k - 1))[i]'hi = decide (i < k) := by
    intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and]
    exact Nat.testBit_two_pow_sub_one k i
  ext i hi
  rw [hmask_lt i hi, ← BitVec.getLsbD_eq_getElem hi]
  unfold sizeClassBitSmear
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
  by_cases hik : i < k
  · simp only [hik, decide_true, Bool.or_eq_true]
    have hd : k - i = 1 ∨ k - i = 2 ∨ k - i = 3 ∨ k - i = 4 ∨ k - i = 5 ∨
        k - i = 6 ∨ k - i = 7 ∨ k - i = 8 ∨ k - i = 9 ∨ k - i = 10 ∨
        k - i = 11 ∨ k - i = 12 ∨ k - i = 13 ∨ k - i = 14 ∨ k - i = 15 := by omega
    rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · left; left; left; right; exact (congrArg _ (by omega)).trans hlsb_k
    · left; left; left; left; exact (congrArg _ (by omega)).trans hlsb_k
    · left; left; right; right; exact (congrArg _ (by omega)).trans hlsb_k
    · left; left; right; left; exact (congrArg _ (by omega)).trans hlsb_k
    · left; right; left; right; exact (congrArg _ (by omega)).trans hlsb_k
    · left; right; left; left; exact (congrArg _ (by omega)).trans hlsb_k
    · left; right; right; right; exact (congrArg _ (by omega)).trans hlsb_k
    · left; right; right; left; exact (congrArg _ (by omega)).trans hlsb_k
    · right; left; left; right; exact (congrArg _ (by omega)).trans hlsb_k
    · right; left; left; left; exact (congrArg _ (by omega)).trans hlsb_k
    · right; left; right; right; exact (congrArg _ (by omega)).trans hlsb_k
    · right; left; right; left; exact (congrArg _ (by omega)).trans hlsb_k
    · right; right; left; right; exact (congrArg _ (by omega)).trans hlsb_k
    · right; right; left; left; exact (congrArg _ (by omega)).trans hlsb_k
    · right; right; right; right; exact (congrArg _ (by omega)).trans hlsb_k
  · simp only [hik, decide_false, Bool.or_eq_false_iff]
    refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩,
            ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩ <;>
      exact hlsb_gt _ (by omega)

/-- Checking the 10 buckets `k ∈ 3..12` (`i : Fin 10`, `k = i.val + 3`):
    `(mask + 1) &&& ~~~mask = 1 <<< k`, `debruijn32` returns `k`, `base + 3 < 48`,
    `sizeClassUnits (base + 3) = 2^(k+1) - 1`, and `base..base+3` units are monotonic! -/
private def bucketTableOk (i : Fin 10) : Bool :=
  let k := i.val + 3
  let mask := BitVec.ofNat 32 (2 ^ k - 1)
  let p2 := (mask + 1#32) &&& (~~~mask)
  let idx := ((p2 * 0x076be629#32) >>> 27).toNat
  let kOut := (debruijn32Bytes.getD idx 0#8).toNat
  let base := (k - 1) * 4
  (p2 == (1#32 <<< k)) &&
  decide (idx < 32) &&
  (kOut == k) &&
  decide (base + 3 < 48) &&
  decide (sizeClassUnits base ≤ sizeClassUnits (base + 1)) &&
  decide (sizeClassUnits (base + 1) ≤ sizeClassUnits (base + 2)) &&
  decide (sizeClassUnits (base + 2) ≤ sizeClassUnits (base + 3)) &&
  (sizeClassUnits (base + 3) == 2 ^ (k + 1) - 1)

private theorem bucketTableOk_all (i : Fin 10) : bucketTableOk i = true := by
  revert i; decide

theorem sizeToClassFromQ_large_bounds {q : Nat} (hq_lo : 9 < q) (hq : q < 8191) :
    let w1 : BitVec 32 := BitVec.ofNat 32 (q + 1)
    let idx := sizeClassDebruijnIdx w1
    let k := (debruijn32Bytes.getD idx 0#8).toNat
    idx < 32 ∧ 3 ≤ k ∧ k ≤ 12 ∧ (k - 1) * 4 + 3 < 48 ∧
    sizeToClassFromQ q < 48 ∧ q + 1 ≤ sizeClassUnits (sizeToClassFromQ q) := by
  have hbk := log2Bucket_spec (u := q + 1) (by omega) (by omega)
  let k0 := log2Bucket (q + 1)
  change 3 ≤ k0 ∧ k0 ≤ 12 ∧ 2 ^ k0 ≤ q + 1 ∧ q + 1 < 2 ^ (k0 + 1) at hbk
  rcases hbk with ⟨hk_lo, hk_hi, hpow_lo, hpow_hi⟩
  have hsmear := sizeClassBitSmear_eq_mask (u := q + 1) (k := k0) (by omega) (by omega) hpow_lo hpow_hi
  have htab := bucketTableOk_all ⟨k0 - 3, by omega⟩
  unfold bucketTableOk at htab
  simp only [show k0 - 3 + 3 = k0 by omega, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htab
  rcases htab with ⟨⟨⟨⟨⟨⟨⟨hp2, hidx⟩, hkOut⟩, hbase⟩, hm01⟩, hm12⟩, hm23⟩, hu3⟩
  have hp2_eq : sizeClassBitSmearP2 (BitVec.ofNat 32 (q + 1)) = 1#32 <<< k0 := by
    unfold sizeClassBitSmearP2
    rw [hsmear, hp2]
  have hidx_eq : sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1)) =
      (((1#32 <<< k0) * 0x076be629#32) >>> 27).toNat := by
    unfold sizeClassDebruijnIdx
    rw [hp2_eq]
  have hidx_lt : sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1)) < 32 := by
    rw [hidx_eq]; rw [hp2] at hidx; exact hidx
  have hk_eq : (debruijn32Bytes.getD (sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1))) 0#8).toNat = k0 := by
    rw [hidx_eq]; rw [hp2] at hkOut; exact hkOut
  have hng : ¬ (q ≤ 9) := by omega
  have hsc_def : sizeToClassFromQ q =
      let base := (k0 - 1) * 4
      let cur := if sizeClassUnits (base + 1) < q + 1 then base + 2 else base
      if sizeClassUnits cur < q + 1 then cur + 1 else cur := by
    unfold sizeToClassFromQ
    simp only [hng, ↓reduceIte, hk_eq]
  refine ⟨hidx_lt, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · rw [hsc_def]; dsimp only
    split <;> split <;> omega
  · rw [hsc_def]; dsimp only
    have hp2_pow : 2 ^ (k0 + 1) = 2 * 2 ^ k0 := by rw [Nat.pow_succ]; omega
    by_cases h1 : sizeClassUnits ((k0 - 1) * 4 + 1) < q + 1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : sizeClassUnits ((k0 - 1) * 4 + 2) < q + 1
      · simp only [h2, ↓reduceIte, show (k0 - 1) * 4 + 2 + 1 = (k0 - 1) * 4 + 3 by omega, hu3]
        omega
      · simp only [h2, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]
      by_cases h0 : sizeClassUnits ((k0 - 1) * 4) < q + 1
      · simp only [h0, ↓reduceIte]; omega
      · simp only [h0, ↓reduceIte]; omega

private theorem small_q_units (i : Fin 10) :
    i.val + 1 ≤ sizeClassUnits i.val := by
  revert i; decide

theorem sizeToClassFromQ_lt_48 {q : Nat} (hq : q < 8191) :
    sizeToClassFromQ q < 48 := by
  by_cases hle : q ≤ 9
  · unfold sizeToClassFromQ; simp [hle]; omega
  · exact (sizeToClassFromQ_large_bounds (by omega) hq).2.2.2.2.1

theorem sizeToClassFromQ_units_ge {q : Nat} (hq : q < 8191) :
    q + 1 ≤ sizeClassUnits (sizeToClassFromQ q) := by
  by_cases hle : q ≤ 9
  · unfold sizeToClassFromQ; simp [hle]
    exact small_q_units ⟨q, by omega⟩
  · exact (sizeToClassFromQ_large_bounds (by omega) hq).2.2.2.2.2

theorem sizeToClass_lt_48 {n : Nat} (hn : n < MMAP_THRESHOLD) :
    sizeToClass n < 48 := by
  unfold sizeToClass MMAP_THRESHOLD at *
  exact sizeToClassFromQ_lt_48 (by omega)

theorem sizeToClass_stride_ge {n : Nat} (hn : n < MMAP_THRESHOLD) :
    n + 4 ≤ sizeClassStride (sizeToClass n) := by
  unfold sizeToClass sizeClassStride UNIT
  unfold MMAP_THRESHOLD at hn
  have hq : (n + 3) / 16 < 8191 := by omega
  have hu := sizeToClassFromQ_units_ge hq
  omega

/-! ## Trailing-Zeros (`a_ctz_32`) via `-mask & mask` and `debruijn32` -/

def ctz32DebruijnIdx (mask : BitVec 32) : Nat :=
  ((((0#32 - mask) &&& mask) * 0x076be629#32) >>> 27).toNat

def ctz32Pure (mask : BitVec 32) : Nat :=
  (debruijn32Bytes.getD (ctz32DebruijnIdx mask) 0#8).toNat

theorem ctz32DebruijnIdx_lt_32 (mask : BitVec 32) :
    ctz32DebruijnIdx mask < 32 := by
  unfold ctz32DebruijnIdx
  rw [BitVec.toNat_ushiftRight]
  have hlt : (((0#32 - mask) &&& mask) * 0x076be629#32).toNat < 2 ^ 32 := BitVec.isLt _
  have hsh : (((0#32 - mask) &&& mask) * 0x076be629#32).toNat >>> 27 =
      (((0#32 - mask) &&& mask) * 0x076be629#32).toNat / 2 ^ 27 := Nat.shiftRight_eq_div_pow _ _
  omega

theorem ctz32Pure_lt_32 (mask : BitVec 32) : ctz32Pure mask < 32 := by
  unfold ctz32Pure
  have hi := ctz32DebruijnIdx_lt_32 mask
  have hfin : ∀ j : Fin 32, (debruijn32Bytes.getD j.val 0#8).toNat < 32 := by decide
  exact hfin ⟨ctz32DebruijnIdx mask, hi⟩

theorem ctz32Pure_pow2 {k : Nat} (hk : k < 32) :
    ctz32Pure (1#32 <<< k) = k := by
  have hfin : ∀ j : Fin 32, ctz32Pure (1#32 <<< j.val) = j.val := by decide
  exact hfin ⟨k, hk⟩

private theorem exists_odd_shift_aux {mask : BitVec 32} (hne : mask ≠ 0#32) :
    ∀ (fuel : Nat) (n : Nat), n + fuel = 32 →
      (∀ j, j < n → mask.getLsbD j = false) →
      ∃ k : Nat, k < 32 ∧ mask.getLsbD k = true ∧
        ∃ m : BitVec 32, m.getLsbD 0 = true ∧ mask = m <<< k
  | 0, n, hsum, hzero => by
    exfalso; apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hzero i (by omega)]
    simp
  | fuel + 1, n, hsum, hzero => by
    have hlt : n < 32 := by omega
    by_cases hb : mask.getLsbD n = true
    · refine ⟨n, hlt, hb, mask >>> n, ?_, ?_⟩
      · simp [hb]
      · apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_shiftLeft]
        by_cases hin : i < n
        · simp [hin, hzero i hin]
        · have hi32 : decide (i < 32) = true := decide_eq_true hi
          simp only [hin, decide_false, Bool.not_false, hi32, Bool.true_and,
            BitVec.getLsbD_ushiftRight]
          congr 1
          omega
    · have hbf : mask.getLsbD n = false := Bool.eq_false_iff.mpr hb
      exact exists_odd_shift_aux hne fuel (n + 1) (by omega) fun j hjn1 => by
        by_cases hjn : j < n
        · exact hzero j hjn
        · have : j = n := by omega
          subst this; exact hbf

private theorem one32_getLsbD_succ (j : Nat) :
    (1#32 : BitVec 32).getLsbD (j + 1) = false := by
  by_cases hj : j + 1 < 32
  · simp only [BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and,
      Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ≤ 2 ^ (j + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have hdiv : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

private theorem shiftLeft1_and_one (x : BitVec 32) : (x <<< 1) &&& 1#32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  cases i with
  | zero => simp
  | succ j => simp [one32_getLsbD_succ j]

private theorem lsb_odd_32 {m : BitVec 32} (hm : m.getLsbD 0 = true) :
    (0#32 - m) &&& m = 1#32 := by
  have hm_or : m = ((m >>> 1) <<< 1) ||| 1#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => simp [hm]
    | succ j =>
      have hj1 : decide (j + 1 < 32) = true := decide_eq_true hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        one32_getLsbD_succ j, hj1, Bool.or_false]
      have hlt : ¬ (j + 1 < 1) := by omega
      simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
      congr 1
      omega
  have hnot : ~~~m = (~~~(m >>> 1)) <<< 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => simp [hm]
    | succ j =>
      have hj1 : decide (j + 1 < 32) = true := decide_eq_true hi
      simp only [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hj1]
      have hlt : ¬ (j + 1 < 1) := by omega
      simp only [hlt, decide_false, Bool.not_false, Bool.true_and,
        decide_eq_true (show j + 1 - 1 < 32 by omega)]
      congr 1; congr 1; omega
  have hneg : 0#32 - m = ~~~m + 1#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_not]
    have hlt : m.toNat < 2 ^ 32 := m.isLt
    omega
  rw [hneg, hnot, BitVec.add_eq_or_of_and_eq_zero _ _ (shiftLeft1_and_one _)]
  conv => lhs; rhs; rw [hm_or]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero => simp
  | succ j =>
    have hj1 : decide (j + 1 < 32) = true := decide_eq_true hi
    simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, one32_getLsbD_succ j, hj1]

private theorem shiftLeft_eq_mul_one_shiftLeft (x : BitVec 32) (k : Nat) :
    x <<< k = x * (1#32 <<< k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_mod]
  simp

private theorem neg_shiftLeft_32 (m : BitVec 32) (k : Nat) :
    0#32 - (m <<< k) = (0#32 - m) <<< k := by
  let p := 1#32 <<< k
  rw [shiftLeft_eq_mul_one_shiftLeft m k, shiftLeft_eq_mul_one_shiftLeft (0#32 - m) k]
  have hsum : (0#32 - m) * p + m * p = 0#32 := by
    rw [← BitVec.add_mul]
    have hz : (0#32 - m) + m = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have hlt : m.toNat < 2 ^ 32 := m.isLt
      omega
    rw [hz, BitVec.zero_mul]
  calc
    0#32 - m * p = ((0#32 - m) * p + m * p) - m * p := by rw [hsum]
    _ = (0#32 - m) * p := BitVec.add_sub_cancel _ _

theorem lsb_eq_shiftLeft_ctz32 {mask : BitVec 32} (hne : mask ≠ 0#32) :
    (0#32 - mask) &&& mask = 1#32 <<< ctz32Pure mask ∧
    mask.getLsbD (ctz32Pure mask) = true := by
  obtain ⟨k, hk, hbit, m, hm0, hmask⟩ :=
    exists_odd_shift_aux hne 32 0 rfl (fun _ hj => absurd hj (Nat.not_lt_zero _))
  have hlsb : (0#32 - mask) &&& mask = 1#32 <<< k := by
    rw [hmask, neg_shiftLeft_32, ← BitVec.shiftLeft_and_distrib, lsb_odd_32 hm0]
  have hctz : ctz32Pure mask = k := by
    unfold ctz32Pure ctz32DebruijnIdx
    rw [hlsb]
    have hp := ctz32Pure_pow2 hk
    unfold ctz32Pure ctz32DebruijnIdx at hp
    have h1 : (0#32 - (1#32 <<< k)) &&& (1#32 <<< k) = 1#32 <<< k := by
      have hod : (1#32 : BitVec 32).getLsbD 0 = true := rfl
      rw [neg_shiftLeft_32, ← BitVec.shiftLeft_and_distrib, lsb_odd_32 hod]
    rw [h1] at hp
    exact hp
  rw [hctz]
  exact ⟨hlsb, hbit⟩

end VerifiedLibraries.Mallocng.Pure
end
