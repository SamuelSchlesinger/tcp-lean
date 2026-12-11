/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Mallocng.Proofs.Pure.Constants
public import VerifiedLibraries.Mallocng.Proofs.Pure.SizeClass
public import VerifiedLibraries.Mallocng.Proofs.Pure.Enframe
public import VerifiedLibraries.Mallocng.Proofs.Pure.Model
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocMetaPure

/-!
# Bitmask, Budget & Ring-Rotation Lemmas for `alloc_slot` (`VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask`)

Pure 32-bit slot-mask arithmetic (`fullSlotMask32`, `popLowestBit32`, `activateMask_props`),
bounded recursion depth & physical budget inequalities (`allocSlotMaxDepth`, `allocSlotPhysNeed`),
and counter / circular-ring rotation invariants (`updateAuxCounters_inv`, `rotateActiveRing_inv`).
Only imports `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Bitmask & `ctz32Pure` Pop / Activation Arithmetic -/

/-- Full `(lastIdx + 1)`-slot mask `(2 << lastIdx) - 1` in 32-bit arithmetic. -/
def fullSlotMask32 (lastIdx : Nat) : BitVec 32 :=
  (2#32 <<< BitVec.ofNat 32 lastIdx) - 1#32

/-- Clear lowest set bit of `mask` (`bic mask, -mask` = `mask - (-mask & mask)`). -/
def popLowestBit32 (mask : BitVec 32) : BitVec 32 :=
  mask &&& ~~~(0#32 - mask)

theorem fullSlotMask32_ne_zero {lastIdx : Nat} (h : lastIdx < 32) :
    fullSlotMask32 lastIdx ≠ 0#32 := by
  have hfin : ∀ j : Fin 32, fullSlotMask32 j.val ≠ 0#32 := by decide
  exact hfin ⟨lastIdx, h⟩

theorem fullSlotMask32_toNat {lastIdx : Nat} (h : lastIdx < 32) :
    (fullSlotMask32 lastIdx).toNat = 2 ^ (lastIdx + 1) - 1 := by
  have hfin : ∀ j : Fin 32, (fullSlotMask32 j.val).toNat = 2 ^ (j.val + 1) - 1 := by decide
  exact hfin ⟨lastIdx, h⟩

theorem fullSlotMask32_getLsbD {lastIdx : Nat} (h : lastIdx < 32) (i : Nat) :
    (fullSlotMask32 lastIdx).getLsbD i = decide (i ≤ lastIdx) := by
  by_cases hi32 : i < 32
  · have hfin : ∀ (j : Fin 32) (k : Fin 32),
        (fullSlotMask32 j.val).getLsbD k.val = decide (k.val ≤ j.val) := by decide
    exact hfin ⟨lastIdx, h⟩ ⟨i, hi32⟩
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp [show ¬ (i ≤ lastIdx) by omega]

theorem neg_two_shift_eq_not_fullSlotMask32 {lastIdx : Nat} (h : lastIdx < 32) :
    0#32 - (2#32 <<< BitVec.ofNat 32 lastIdx) = ~~~(fullSlotMask32 lastIdx) := by
  have hfin : ∀ j : Fin 32,
      0#32 - (2#32 <<< BitVec.ofNat 32 j.val) = ~~~(fullSlotMask32 j.val) := by decide
  exact hfin ⟨lastIdx, h⟩

theorem lsb_idempotent32 {mask : BitVec 32} (hne : mask ≠ 0#32) :
    let lsb := (0#32 - mask) &&& mask
    lsb ≠ 0#32 ∧ (0#32 - lsb) &&& lsb = lsb ∧ ctz32Pure lsb = ctz32Pure mask := by
  obtain ⟨hlsb, _⟩ := lsb_eq_shiftLeft_ctz32 hne
  have hk : ctz32Pure mask < 32 := ctz32Pure_lt_32 mask
  dsimp only
  rw [hlsb]
  have hfin : ∀ j : Fin 32,
      (1#32 <<< j.val) ≠ 0#32 ∧
      (0#32 - (1#32 <<< j.val)) &&& (1#32 <<< j.val) = (1#32 <<< j.val) ∧
      ctz32Pure (1#32 <<< j.val) = j.val := by decide
  exact hfin ⟨ctz32Pure mask, hk⟩

private theorem and_not_add_and_eq32 (a b : BitVec 32) :
    (a &&& ~~~b) + (b &&& a) = a := by
  have hand : (a &&& ~~~b) &&& (b &&& a) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem popLowestBit32_eq_sub (mask : BitVec 32) :
    popLowestBit32 mask = mask - ((0#32 - mask) &&& mask) := by
  unfold popLowestBit32
  have h := and_not_add_and_eq32 mask (0#32 - mask)
  calc
    mask &&& ~~~(0#32 - mask)
      = ((mask &&& ~~~(0#32 - mask)) + ((0#32 - mask) &&& mask)) - ((0#32 - mask) &&& mask) :=
        (BitVec.add_sub_cancel _ _).symm
    _ = mask - ((0#32 - mask) &&& mask) := by rw [h]

theorem popLowestBit32_eq_clear_ctz {mask : BitVec 32} (hne : mask ≠ 0#32) :
    popLowestBit32 mask = mask &&& ~~~(1#32 <<< ctz32Pure mask) := by
  obtain ⟨hlsb, hbit⟩ := lsb_eq_shiftLeft_ctz32 hne
  have hk : ctz32Pure mask < 32 := ctz32Pure_lt_32 mask
  rw [popLowestBit32_eq_sub, hlsb]
  have hb_and : (1#32 <<< ctz32Pure mask) &&& mask = 1#32 <<< ctz32Pure mask := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases hik : i = ctz32Pure mask
    · subst hik; simp [hi, hbit]
    · by_cases hlt : i < ctz32Pure mask
      · simp [hlt]
      · have hpos : 0 < i - ctz32Pure mask := by omega
        have hfin : ∀ d : Fin 32, 0 < d.val → (1#32 : BitVec 32).getLsbD d.val = false := by decide
        have h1 : (1#32 : BitVec 32).getLsbD (i - ctz32Pure mask) = false :=
          hfin ⟨i - ctz32Pure mask, by omega⟩ hpos
        simp [hlt, hi, h1]
  have hsum := and_not_add_and_eq32 mask (1#32 <<< ctz32Pure mask)
  rw [hb_and] at hsum
  calc
    mask - (1#32 <<< ctz32Pure mask)
      = ((mask &&& ~~~(1#32 <<< ctz32Pure mask)) + (1#32 <<< ctz32Pure mask)) -
          (1#32 <<< ctz32Pure mask) := by rw [hsum]
    _ = mask &&& ~~~(1#32 <<< ctz32Pure mask) := BitVec.add_sub_cancel _ _

theorem getLsbD_false_of_toNat_lt_pow32 {x : BitVec 32} {n i : Nat}
    (hlt : x.toNat < 2 ^ n) (hge : n ≤ i) :
    x.getLsbD i = false := by
  by_cases hi32 : i < 32
  · rw [BitVec.getLsbD_eq_getElem hi32]
    change x.toNat.testBit i = false
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hge))
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem toNat_lt_pow32_of_getLsbD_false {x : BitVec 32} {n : Nat}
    (h : ∀ i, n ≤ i → i < 32 → x.getLsbD i = false) :
    x.toNat < 2 ^ n := by
  by_cases hn : 32 ≤ n
  · exact Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hn)
  · apply Classical.byContradiction
    intro hge
    have hge' : 2 ^ n ≤ x.toNat := by omega
    have hx_ne : x.toNat ≠ 0 := by
      have : 0 < 2 ^ n := Nat.two_pow_pos n
      omega
    let m := Nat.log2 x.toNat
    have hm_ge : n ≤ m := (Nat.le_log2 hx_ne).mpr hge'
    have hm_lt : m < 32 := by
      have : x.toNat < 2 ^ 32 := x.isLt
      exact (Nat.log2_lt hx_ne).mpr this
    have hbit : x.toNat.testBit m = true := Nat.testBit_log2 hx_ne
    have hf : x.getLsbD m = false := h m hm_ge hm_lt
    rw [BitVec.getLsbD_eq_getElem hm_lt] at hf
    change x.toNat.testBit m = false at hf
    rw [hbit] at hf
    contradiction

theorem popLowestBit32_props {mask freed : BitVec 32} {activeIdx lastIdx : Nat}
    (hne : mask ≠ 0#32)
    (hact_le : activeIdx ≤ lastIdx)
    (_hlast : lastIdx < 32)
    (hbound : mask.toNat < 2 ^ (activeIdx + 1))
    (hdisj : (mask &&& freed) = 0#32) :
    let idx := ctz32Pure mask
    let mask' := popLowestBit32 mask
    idx ≤ activeIdx ∧
    idx ≤ lastIdx ∧
    idx < 32 ∧
    mask.getLsbD idx = true ∧
    freed.getLsbD idx = false ∧
    (mask' &&& freed) = 0#32 ∧
    mask'.toNat < 2 ^ (activeIdx + 1) ∧
    mask'.toNat < 2 ^ (lastIdx + 1) ∧
    (mask' ||| freed).getLsbD idx = false ∧
    (∀ j, j ≠ idx → (mask' ||| freed).getLsbD j = (mask ||| freed).getLsbD j) := by
  dsimp only
  obtain ⟨_, hbit⟩ := lsb_eq_shiftLeft_ctz32 hne
  have hk32 : ctz32Pure mask < 32 := ctz32Pure_lt_32 mask
  have hk_le_act : ctz32Pure mask ≤ activeIdx := by
    apply Classical.byContradiction
    intro hgt
    have hf := getLsbD_false_of_toNat_lt_pow32 hbound (show activeIdx + 1 ≤ ctz32Pure mask by omega)
    rw [hbit] at hf
    contradiction
  have hfreed_idx : freed.getLsbD (ctz32Pure mask) = false := by
    have h0 : (mask &&& freed).getLsbD (ctz32Pure mask) = false := by rw [hdisj]; simp
    simpa [BitVec.getLsbD_and, hbit] using h0
  have hclr := popLowestBit32_eq_clear_ctz hne
  have hpow_bit : ∀ j : Nat, (1#32 <<< ctz32Pure mask).getLsbD j = decide (j = ctz32Pure mask) := by
    intro j
    by_cases hj32 : j < 32
    · have hfin : ∀ (a b : Fin 32), (1#32 <<< a.val).getLsbD b.val = decide (b.val = a.val) := by
        decide
      simpa [eq_comm] using hfin ⟨ctz32Pure mask, hk32⟩ ⟨j, hj32⟩
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      simp [show j ≠ ctz32Pure mask by omega]
  have hdisj' : (popLowestBit32 mask &&& freed) = 0#32 := by
    rw [hclr]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have h0 : (mask &&& freed).getLsbD i = false := by rw [hdisj]; simp
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero] at h0 ⊢
    cases hmi : mask.getLsbD i <;> cases hfi : freed.getLsbD i <;> simp_all
  have hlt_act : (popLowestBit32 mask).toNat < 2 ^ (activeIdx + 1) := by
    rw [hclr]
    apply toNat_lt_pow32_of_getLsbD_false
    intro i hge _
    rw [BitVec.getLsbD_and, getLsbD_false_of_toNat_lt_pow32 hbound hge, Bool.false_and]
  have hlt_last : (popLowestBit32 mask).toNat < 2 ^ (lastIdx + 1) :=
    Nat.lt_of_lt_of_le hlt_act (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨hk_le_act, by omega, hk32, hbit, hfreed_idx, hdisj', hlt_act, hlt_last, ?_, ?_⟩
  · rw [hclr, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hpow_bit]
    simp [hfreed_idx]
  · intro j hj
    by_cases hj32 : j < 32
    · rw [hclr, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hpow_bit,
        BitVec.getLsbD_or]
      simp [hj, hj32]
    · rw [BitVec.getLsbD_or, BitVec.getLsbD_or,
        BitVec.getLsbD_of_ge _ _ (by omega),
        BitVec.getLsbD_of_ge _ _ (by omega),
        BitVec.getLsbD_of_ge _ _ (by omega)]

theorem activateMask_props {freed : BitVec 32} {activeIdx' lastIdx : Nat}
    (hact_le : activeIdx' ≤ lastIdx)
    (hlast : lastIdx < 32)
    (hfbound : freed.toNat < 2 ^ (lastIdx + 1))
    (hne : (fullSlotMask32 activeIdx' &&& freed) ≠ 0#32) :
    let avail' := fullSlotMask32 activeIdx' &&& freed
    let freed' := freed &&& (0#32 - (2#32 <<< BitVec.ofNat 32 activeIdx'))
    avail' ≠ 0#32 ∧
    (avail' &&& freed') = 0#32 ∧
    (avail' ||| freed') = freed ∧
    avail'.toNat < 2 ^ (activeIdx' + 1) ∧
    avail'.toNat < 2 ^ (lastIdx + 1) ∧
    freed'.toNat < 2 ^ (lastIdx + 1) ∧
    (∀ idx, activeIdx' < idx → idx ≤ lastIdx →
      freed.getLsbD idx = true → freed'.getLsbD idx = true) := by
  dsimp only
  have hact32 : activeIdx' < 32 := by omega
  have hneg := neg_two_shift_eq_not_fullSlotMask32 hact32
  rw [hneg]
  have hdisj : ((fullSlotMask32 activeIdx' &&& freed) &&& (freed &&& ~~~(fullSlotMask32 activeIdx'))) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true]
    cases (fullSlotMask32 activeIdx').getLsbD i <;> cases freed.getLsbD i <;> rfl
  have hor : ((fullSlotMask32 activeIdx' &&& freed) ||| (freed &&& ~~~(fullSlotMask32 activeIdx'))) = freed := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true]
    cases (fullSlotMask32 activeIdx').getLsbD i <;> cases freed.getLsbD i <;> rfl
  have hav_lt : (fullSlotMask32 activeIdx' &&& freed).toNat < 2 ^ (activeIdx' + 1) := by
    apply toNat_lt_pow32_of_getLsbD_false
    intro i hge _
    rw [BitVec.getLsbD_and, fullSlotMask32_getLsbD hact32]
    simp [show ¬ (i ≤ activeIdx') by omega]
  have hfr_lt : (freed &&& ~~~(fullSlotMask32 activeIdx')).toNat < 2 ^ (lastIdx + 1) := by
    apply toNat_lt_pow32_of_getLsbD_false
    intro i hge _
    rw [BitVec.getLsbD_and, getLsbD_false_of_toNat_lt_pow32 hfbound hge, Bool.false_and]
  refine ⟨hne, hdisj, hor, hav_lt,
    Nat.lt_of_lt_of_le hav_lt (Nat.pow_le_pow_right (by omega) (by omega)), hfr_lt, ?_⟩
  intro idx hgt hle hfi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, fullSlotMask32_getLsbD hact32, hfi]
  simp [show ¬ (idx ≤ activeIdx') by omega, show idx < 32 by omega]

theorem bumpActiveIdx_mask_ne_zero {freed : BitVec 32} {oldActive newActive lastIdx : Nat}
    (hlt : oldActive < newActive)
    (hle : newActive ≤ lastIdx)
    (hlast : lastIdx < 32)
    (hvirgin : ∀ idx, oldActive < idx → idx ≤ lastIdx → freed.getLsbD idx = true) :
    (fullSlotMask32 newActive &&& freed) ≠ 0#32 := by
  intro hz
  have hbit : (fullSlotMask32 newActive &&& freed).getLsbD (oldActive + 1) = true := by
    rw [BitVec.getLsbD_and, fullSlotMask32_getLsbD (by omega),
      hvirgin (oldActive + 1) (by omega) (by omega)]
    simp [show oldActive + 1 ≤ newActive by omega]
  rw [hz] at hbit
  simp at hbit

/-! ## 2. Recursion Depth & Budget Inequalities (`allocSlotMaxDepth`, `allocSlotPhysNeed`) -/

/-- Tight upper bound (`0 .. 6`) on recursive `alloc_slot` calls starting at size class `sc < 48`
    (since `cnt ≥ 2` sends `u ↦ u' ≥ 2 * u + 1` at each step and stops by `sc ≥ 20`). -/
def allocSlotMaxDepth (sc : Nat) : Nat :=
  if sc ≥ 20 then 0
  else if sc ≥ 16 then 1
  else if sc ≥ 12 then 2
  else if sc ≥ 8 then 3
  else if sc ≥ 4 then 4
  else if sc ≥ 1 then 5
  else 6

theorem allocSlotMaxDepth_le_6 (sc : Nat) : allocSlotMaxDepth sc ≤ 6 := by
  unfold allocSlotMaxDepth
  if h1 : sc ≥ 20 then simp [h1]
  else if h2 : sc ≥ 16 then simp [h1, h2]
  else if h3 : sc ≥ 12 then simp [h1, h2, h3]
  else if h4 : sc ≥ 8 then simp [h1, h2, h3, h4]
  else if h5 : sc ≥ 4 then simp [h1, h2, h3, h4, h5]
  else if h6 : sc ≥ 1 then simp [h1, h2, h3, h4, h5, h6]
  else simp [h1, h2, h3, h4, h5, h6]

/-- Whenever `alloc_slot(sc, req)` recurses (`2 ≤ cnt ≤ 32` and `cnt * sizeClassStride sc + 16 ≤ 2048`),
    `parentSc := sizeToClass (cnt * sizeClassStride sc + 12)` satisfies `sc < parentSc ≤ 23` and
    `allocSlotMaxDepth parentSc < allocSlotMaxDepth sc`. -/
theorem allocSlotMaxDepth_rec {sc cnt : Nat}
    (hsc : sc < 48) (hcnt2 : 2 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hfit : cnt * sizeClassStride sc + 16 ≤ 2048) :
    let parentSc := sizeToClass (cnt * sizeClassStride sc + 12)
    sc < parentSc ∧
    parentSc ≤ 23 ∧
    allocSlotMaxDepth parentSc < allocSlotMaxDepth sc := by
  have hfin : ∀ (s : Fin 48) (c : Fin 33),
      2 ≤ c.val → c.val * sizeClassStride s.val + 16 ≤ 2048 →
      let p := sizeToClass (c.val * sizeClassStride s.val + 12)
      s.val < p ∧ p ≤ 23 ∧ allocSlotMaxDepth p < allocSlotMaxDepth s.val := by
    decide
  exact hfin ⟨sc, hsc⟩ ⟨cnt, by omega⟩ hcnt2 hfit

/-- Physical-memory reserve required at `alloc_slot(sc, req)` entry (`sc < 48`). -/
def allocSlotPhysNeed (sc req : Nat) : Nat :=
  if sc ≤ 24 then 94208 + 4096 * allocSlotMaxDepth sc
  else Nat.min 1081344
    (16384 + Arm64.Process.pageAlignUp (Nat.max (req + 20) (32 * sizeClassStride sc + 16)))

/-- `vaSlots` reserve required at `alloc_slot(sc, req)` entry (`sc < 48`). -/
def allocSlotSlotsNeed (sc : Nat) : Nat :=
  4 + 2 * allocSlotMaxDepth sc

theorem allocSlotSlotsNeed_le_mallocSlotsCost (sc req : Nat) (hreq : req < MMAP_THRESHOLD) :
    allocSlotSlotsNeed sc ≤ mallocSlotsCost req := by
  unfold allocSlotSlotsNeed mallocSlotsCost
  have hd := allocSlotMaxDepth_le_6 sc
  simp [hreq]
  omega

theorem allocSlotPhysNeed_ge_16384 (sc req : Nat) :
    16384 ≤ allocSlotPhysNeed sc req := by
  unfold allocSlotPhysNeed
  split
  · omega
  · unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    simp only [Nat.min_def]
    split <;> omega

theorem allocSlotPhysNeed_rec {sc cnt req : Nat}
    (hsc : sc < 48) (hcnt2 : 2 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hfit : cnt * sizeClassStride sc + 16 ≤ 2048) :
    let preq := cnt * sizeClassStride sc + 12
    let parentSc := sizeToClass preq
    allocSlotPhysNeed parentSc preq + 4096 ≤ allocSlotPhysNeed sc req ∧
    allocSlotSlotsNeed parentSc + 2 ≤ allocSlotSlotsNeed sc := by
  obtain ⟨hlt, hp23, hd_lt⟩ := allocSlotMaxDepth_rec hsc hcnt2 hcnt32 hfit
  have hsc24 : sc ≤ 24 := by omega
  have hp24 : sizeToClass (cnt * sizeClassStride sc + 12) ≤ 24 := by omega
  dsimp only
  unfold allocSlotPhysNeed allocSlotSlotsNeed
  simp only [hsc24, hp24, ↓reduceIte]
  omega

private theorem sizeClassUnits_prev_ratio_fin (s : Fin 48) :
    24 ≤ s.val →
    2 * sizeClassUnits s.val ≤ 3 * sizeClassUnits (s.val - 1) + 2 ∧
    (s.val + 1 < 48 → 2 * sizeClassUnits (s.val + 1) ≤ 3 * sizeClassUnits (s.val - 1) + 2) := by
  revert s; decide

/-- Key unit bound for `24 ≤ sizeToClassFromQ q` (`q ≤ 8190`): `sizeClassUnits (s - 1) ≤ q`,
    hence `2 * sizeClassUnits s ≤ 3 * q + 2` and `2 * sizeClassUnits (s + 1) ≤ 3 * q + 2`. -/
private theorem sizeClassUnits_le_three_halves_q {q : Nat} (hq : q ≤ 8190) :
    let s := sizeToClassFromQ q
    (24 ≤ s → 2 * sizeClassUnits s ≤ 3 * q + 2) ∧
    (24 ≤ s → s + 1 < 48 → 2 * sizeClassUnits (s + 1) ≤ 3 * q + 2) := by
  dsimp only
  have hprev_le : 24 ≤ sizeToClassFromQ q → sizeClassUnits (sizeToClassFromQ q - 1) ≤ q := by
    intro hs24
    have hq9 : 9 < q := by
      by_cases hle9 : q ≤ 9
      · unfold sizeToClassFromQ at hs24; simp [hle9] at hs24; omega
      · omega
    obtain ⟨hidx, hk_lo, hk_hi, _, _, _⟩ := sizeToClassFromQ_large_bounds hq9 (by omega)
    let w1 : BitVec 32 := BitVec.ofNat 32 (q + 1)
    let k := (debruijn32Bytes.getD (sizeClassDebruijnIdx w1) 0#8).toNat
    change 3 ≤ k at hk_lo
    change k ≤ 12 at hk_hi
    have hng : ¬ (q ≤ 9) := by omega
    have hs_eq : sizeToClassFromQ q =
        let base := (k - 1) * 4
        let cur := if sizeClassUnits (base + 1) < q + 1 then base + 2 else base
        if sizeClassUnits cur < q + 1 then cur + 1 else cur := by
      unfold sizeToClassFromQ
      simp only [hng, ↓reduceIte]; rfl
    have hk7 : 7 ≤ k := by
      rw [hs_eq] at hs24; dsimp only at hs24
      split at hs24 <;> split at hs24 <;> omega
    have h2k : 2 ^ k ≤ q + 1 := by
      have hk0_ex : ∃ k0, 3 ≤ k0 ∧ k0 ≤ 12 ∧ 2 ^ k0 ≤ q + 1 ∧ q + 1 < 2 ^ (k0 + 1) := by
        if h1 : q + 1 < 16 then exact ⟨3, by omega, by omega, by omega, h1⟩
        else if h2 : q + 1 < 32 then exact ⟨4, by omega, by omega, by omega, h2⟩
        else if h3 : q + 1 < 64 then exact ⟨5, by omega, by omega, by omega, h3⟩
        else if h4 : q + 1 < 128 then exact ⟨6, by omega, by omega, by omega, h4⟩
        else if h5 : q + 1 < 256 then exact ⟨7, by omega, by omega, by omega, h5⟩
        else if h6 : q + 1 < 512 then exact ⟨8, by omega, by omega, by omega, h6⟩
        else if h7 : q + 1 < 1024 then exact ⟨9, by omega, by omega, by omega, h7⟩
        else if h8 : q + 1 < 2048 then exact ⟨10, by omega, by omega, by omega, h8⟩
        else if h9 : q + 1 < 4096 then exact ⟨11, by omega, by omega, by omega, h9⟩
        else exact ⟨12, by omega, by omega, by omega, by omega⟩
      obtain ⟨k0, hk0_lo, hk0_hi, hlo0, hhi0⟩ := hk0_ex
      have hsm_lt : (sizeClassBitSmear w1).toNat < 2 ^ k0 := by
        apply toNat_lt_pow32_of_getLsbD_false
        intro i hge _
        unfold sizeClassBitSmear
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, Bool.or_eq_false_iff]
        have hw1_lt : w1.toNat < 2 ^ (k0 + 1) := by
          dsimp [w1]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hhi0
        have hf : ∀ m, k0 + 1 ≤ m → w1.getLsbD m = false := fun m hm =>
          getLsbD_false_of_toNat_lt_pow32 hw1_lt hm
        refine ⟨⟨⟨⟨hf _ (by omega), hf _ (by omega)⟩, ⟨hf _ (by omega), hf _ (by omega)⟩⟩,
                ⟨⟨hf _ (by omega), hf _ (by omega)⟩, ⟨hf _ (by omega), hf _ (by omega)⟩⟩⟩,
                ⟨⟨⟨hf _ (by omega), hf _ (by omega)⟩, ⟨hf _ (by omega), hf _ (by omega)⟩⟩,
                ⟨⟨hf _ (by omega), hf _ (by omega)⟩, ⟨hf _ (by omega), hf _ (by omega)⟩⟩⟩⟩
      have hsm_ge : ∀ j, j < k0 → (sizeClassBitSmear w1).getLsbD j = true := by
        intro j hj
        have hbit_k0 : w1.getLsbD k0 = true := by
          dsimp [w1]
          simp only [BitVec.getLsbD_ofNat, show k0 < 32 by omega, decide_true, Bool.true_and,
            Nat.testBit_eq_decide_div_mod_eq]
          have hp : 0 < 2 ^ k0 := Nat.two_pow_pos k0
          have h1d : 1 ≤ (q + 1) / 2 ^ k0 := Nat.div_pos hlo0 hp
          have h2d : (q + 1) / 2 ^ k0 < 2 :=
            (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.pow_succ] at hhi0; omega)
          have hd1 : (q + 1) / 2 ^ k0 = 1 := by omega
          simp [hd1]
        unfold sizeClassBitSmear
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, Bool.or_eq_true]
        have hd : k0 - j = 1 ∨ k0 - j = 2 ∨ k0 - j = 3 ∨ k0 - j = 4 ∨ k0 - j = 5 ∨
            k0 - j = 6 ∨ k0 - j = 7 ∨ k0 - j = 8 ∨ k0 - j = 9 ∨ k0 - j = 10 ∨
            k0 - j = 11 ∨ k0 - j = 12 := by omega
        rcases hd with h | h | h | h | h | h | h | h | h | h | h | h
        · left; left; left; right; exact (congrArg _ (by omega)).trans hbit_k0
        · left; left; left; left; exact (congrArg _ (by omega)).trans hbit_k0
        · left; left; right; right; exact (congrArg _ (by omega)).trans hbit_k0
        · left; left; right; left; exact (congrArg _ (by omega)).trans hbit_k0
        · left; right; left; right; exact (congrArg _ (by omega)).trans hbit_k0
        · left; right; left; left; exact (congrArg _ (by omega)).trans hbit_k0
        · left; right; right; right; exact (congrArg _ (by omega)).trans hbit_k0
        · left; right; right; left; exact (congrArg _ (by omega)).trans hbit_k0
        · right; left; left; right; exact (congrArg _ (by omega)).trans hbit_k0
        · right; left; left; left; exact (congrArg _ (by omega)).trans hbit_k0
        · right; left; right; right; exact (congrArg _ (by omega)).trans hbit_k0
        · right; left; right; left; exact (congrArg _ (by omega)).trans hbit_k0
      have hsm_eq : sizeClassBitSmear w1 = fullSlotMask32 (k0 - 1) := by
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        rw [fullSlotMask32_getLsbD (by omega)]
        by_cases hik0 : i < k0
        · rw [hsm_ge i hik0]; simp [show i ≤ k0 - 1 by omega]
        · rw [getLsbD_false_of_toNat_lt_pow32 hsm_lt (by omega)]
          simp [show ¬ (i ≤ k0 - 1) by omega]
      have hk_eq_k0 : k = k0 := by
        have hfin : ∀ j : Fin 10,
            let kj := j.val + 3
            let m := fullSlotMask32 (kj - 1)
            let p2 := (m + 1#32) &&& ~~~m
            (debruijn32Bytes.getD (((p2 * 0x076be629#32) >>> 27).toNat) 0#8).toNat = kj := by decide
        have hf := hfin ⟨k0 - 3, by omega⟩
        dsimp only at hf
        simp only [show k0 - 3 + 3 = k0 by omega] at hf
        dsimp [k, sizeClassDebruijnIdx, sizeClassBitSmearP2]
        rw [hsm_eq]
        exact hf
      rw [hk_eq_k0]; exact hlo0
    rw [hs_eq]
    dsimp only
    by_cases h1 : sizeClassUnits ((k - 1) * 4 + 1) < q + 1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : sizeClassUnits ((k - 1) * 4 + 2) < q + 1
      · simp only [h2, ↓reduceIte, show (k - 1) * 4 + 2 + 1 - 1 = (k - 1) * 4 + 2 by omega]; omega
      · simp only [h2, ↓reduceIte, show (k - 1) * 4 + 2 - 1 = (k - 1) * 4 + 1 by omega]; omega
    · simp only [h1, ↓reduceIte]
      by_cases h0 : sizeClassUnits ((k - 1) * 4) < q + 1
      · simp only [h0, ↓reduceIte, show (k - 1) * 4 + 1 - 1 = (k - 1) * 4 by omega]; omega
      · simp only [h0, ↓reduceIte]
        have hprev2k : ∀ j : Fin 6,
            sizeClassUnits ((j.val + 7 - 1) * 4 - 1) = 2 ^ (j.val + 7) - 1 := by decide
        have hp := hprev2k ⟨k - 7, by omega⟩
        simp only [show k - 7 + 7 = k by omega] at hp
        omega
  have hs48 : sizeToClassFromQ q < 48 := sizeToClassFromQ_lt_48 (by omega)
  have hrat := sizeClassUnits_prev_ratio_fin ⟨sizeToClassFromQ q, hs48⟩
  dsimp only at hrat
  refine ⟨fun hs24 => ?_, fun hs24 hs1 => ?_⟩
  · have h1 := (hrat hs24).1
    have h2 := hprev_le hs24
    omega
  · have h1 := (hrat hs24).2 hs1
    have h2 := hprev_le hs24
    omega

theorem allocSlotPhysNeed_le_mallocPhysCost {req sc : Nat}
    (hreq1 : 1 ≤ req) (hreq_lt : req < MMAP_THRESHOLD)
    (hsc48 : sc < 48)
    (hsc_choice : sc = sizeToClass req ∨ sc = sizeToClass req + 1) :
    allocSlotPhysNeed sc req ≤ mallocPhysCost req := by
  unfold allocSlotPhysNeed mallocPhysCost
  simp only [hreq_lt, ↓reduceIte]
  by_cases hsc24 : sc ≤ 24
  · simp only [hsc24, ↓reduceIte, Nat.min_def]
    have hd := allocSlotMaxDepth_le_6 sc
    split <;> omega
  · simp only [hsc24, ↓reduceIte]
    have hq_le : (req + 3) / 16 ≤ 8190 := by
      unfold MMAP_THRESHOLD at hreq_lt; omega
    obtain ⟨hb0, hb1⟩ := sizeClassUnits_le_three_halves_q hq_le
    have h2u : 2 * sizeClassUnits sc ≤ 3 * ((req + 3) / 16) + 2 := by
      unfold sizeToClass at hsc_choice
      rcases hsc_choice with rfl | rfl
      · exact hb0 (by omega)
      · by_cases hs24 : 24 ≤ sizeToClassFromQ ((req + 3) / 16)
        · exact hb1 hs24 hsc48
        · omega
    have hstr : 32 * sizeClassStride sc ≤ 48 * req + 656 := by
      unfold sizeClassStride UNIT
      have hq16 : 16 * ((req + 3) / 16) ≤ req + 3 := Nat.mul_div_le (req + 3) 16
      omega
    have hmax_le : Nat.max (req + 20) (32 * sizeClassStride sc + 16) ≤ 48 * req + 672 := by
      simp only [Nat.max_def]; split <;> omega
    have halign_le :
        Arm64.Process.pageAlignUp (Nat.max (req + 20) (32 * sizeClassStride sc + 16)) ≤
          48 * req + 4767 := by
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
      omega
    simp only [Nat.min_def]
    split <;> split <;> omega

/-- Leaf `mmap` budget check in `alloc_slot`: after `__malloc_alloc_meta` consumes `≤ 4096` B
    from `physBudget ≥ allocSlotPhysNeed sc req`, any `pgLen = mapPages * 4096` chosen by
    `alloc_slot`'s `mmap` path (`pgLen ≤ 1048576` and `pgLen ≤ pageAlignUp (max (req + 20) (32 * stride + 16))`,
    with `pgLen ≤ 77824` when `sc ≤ 24`) fits within the remaining `physBudget' ≥ physBudget - 4096`! -/
theorem allocSlotPhysNeed_mmap {sc req pgLen : Nat}
    (hpg_1m : pgLen ≤ 1048576)
    (hpg_24 : sc ≤ 24 → pgLen ≤ 77824)
    (hpg_hi : 24 < sc →
      pgLen ≤ Arm64.Process.pageAlignUp (Nat.max (req + 20) (32 * sizeClassStride sc + 16))) :
    pgLen + 4096 ≤ allocSlotPhysNeed sc req := by
  unfold allocSlotPhysNeed
  by_cases hsc24 : sc ≤ 24
  · simp only [hsc24, ↓reduceIte]
    have h := hpg_24 hsc24
    omega
  · simp only [hsc24, ↓reduceIte, Nat.min_def]
    have h := hpg_hi (by omega)
    split <;> omega

/-! ## 3. Counter Updates & Circular-Ring Rotation (`updateAuxCounters_inv`, `rotateActiveRing_inv`) -/

/-- Updating `bounces`, `unmapSeq`, `seq`, `mmapCounter` (mod `2^32`), and `usageByClass`
    preserves `MallocngStateInv` and `allocTable` whenever array lengths stay `(48, 32, 32)`. -/
theorem updateAuxCounters_inv {st : MallocngState}
    (hinv : MallocngStateInv st)
    {mmapCnt' : Nat} {usage' : List (BitVec 64)}
    {unmap' bounces' : List (BitVec 8)} {seq' : BitVec 8}
    (hmc : mmapCnt' < 2 ^ 32)
    (husg : usage'.length = 48)
    (hunm : unmap'.length = 32)
    (hbnc : bounces'.length = 32) :
    let st' := { st with
      mmapCounter := mmapCnt'
      usageByClass := usage'
      unmapSeq := unmap'
      bounces := bounces'
      seq := seq' }
    MallocngStateInv st' ∧ st'.allocTable = st.allocTable := by
  dsimp only
  refine ⟨?_, rfl⟩
  unfold MallocngStateInv at hinv ⊢
  obtain ⟨h1, _, h3, h4, _, _, _, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩ := hinv
  exact ⟨h1, hmc, h3, h4, husg, hunm, hbnc, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26,
    (fun g hg => h27 g hg),
    h28, h29, h30, h31, h32⟩

/-- Rotating a circular address list `a :: rest` to `rest ++ [a]` preserves `ringPrev`/`ringNext`
    at shifted indices (`i < rest.length ↦ i + 1`, `rest.length ↦ 0`). -/
theorem ringPrev_rotate (a : BitVec 64) (rest : List (BitVec 64)) (i : Nat)
    (hi : i < (rest ++ [a]).length) :
    ringPrev (rest ++ [a]) i =
      ringPrev (a :: rest) (if i < rest.length then i + 1 else 0) := by
  have hlen : (rest ++ [a]).length = rest.length + 1 := by simp
  have hlen_c : (a :: rest).length = rest.length + 1 := rfl
  unfold ringPrev
  have hne1 : (rest ++ [a]).isEmpty = false := by
    cases rest <;> rfl
  have hne2 : (a :: rest).isEmpty = false := rfl
  rw [hne1, hne2]
  simp only [Bool.false_eq_true, ↓reduceIte, hlen, hlen_c]
  by_cases hilt : i < rest.length
  · simp only [hilt, ↓reduceIte]
    by_cases hi0 : i = 0
    · subst hi0
      have hm1 : (0 + (rest.length + 1) - 1) % (rest.length + 1) = rest.length := by
        rw [Nat.zero_add, Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (1 + (rest.length + 1) - 1) % (rest.length + 1) = 0 := by
        have : 1 + (rest.length + 1) - 1 = rest.length + 1 := by omega
        rw [this, Nat.mod_self]
      rw [hm1, hm2]
      simp
    · have hm1 : (i + (rest.length + 1) - 1) % (rest.length + 1) = i - 1 := by
        have hsum : i + (rest.length + 1) - 1 = (i - 1) + (rest.length + 1) := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (i + 1 + (rest.length + 1) - 1) % (rest.length + 1) = i := by
        have hsum : i + 1 + (rest.length + 1) - 1 = i + (rest.length + 1) := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hm2]
      have hij : i - 1 < rest.length := by omega
      have hi1 : i = (i - 1) + 1 := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hij, List.getElem?_eq_getElem hij]
      conv => rhs; rw [hi1, List.getD_eq_getElem?_getD]
      simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hij, Option.getD_some]
  · have hieq : i = rest.length := by omega
    subst hieq
    simp only [Nat.lt_irrefl, ↓reduceIte]
    cases rest with
    | nil => simp
    | cons b tail =>
      simp only [List.length_cons]
      have hm1 : (tail.length + 1 + (tail.length + 1 + 1) - 1) % (tail.length + 1 + 1) = tail.length := by
        have hsum : tail.length + 1 + (tail.length + 1 + 1) - 1 = tail.length + (tail.length + 2) := by
          omega
        rw [hsum, show tail.length + 1 + 1 = tail.length + 2 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (0 + (tail.length + 1 + 1) - 1) % (tail.length + 1 + 1) = tail.length + 1 := by
        rw [Nat.zero_add, show tail.length + 1 + 1 - 1 = tail.length + 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hm2]
      have hlt : tail.length < (b :: tail).length := by simp
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      simp

theorem ringNext_rotate (a : BitVec 64) (rest : List (BitVec 64)) (i : Nat)
    (hi : i < (rest ++ [a]).length) :
    ringNext (rest ++ [a]) i =
      ringNext (a :: rest) (if i < rest.length then i + 1 else 0) := by
  have hlen : (rest ++ [a]).length = rest.length + 1 := by simp
  have hlen_c : (a :: rest).length = rest.length + 1 := rfl
  unfold ringNext
  have hne1 : (rest ++ [a]).isEmpty = false := by cases rest <;> rfl
  have hne2 : (a :: rest).isEmpty = false := rfl
  rw [hne1, hne2]
  simp only [Bool.false_eq_true, ↓reduceIte, hlen, hlen_c]
  by_cases hilt : i < rest.length
  · simp only [hilt, ↓reduceIte]
    by_cases hilast : i + 1 = rest.length
    · have hm1 : (i + 1) % (rest.length + 1) = rest.length := by
        rw [hilast, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (i + 1 + 1) % (rest.length + 1) = 0 := by
        rw [show i + 1 + 1 = rest.length + 1 by omega, Nat.mod_self]
      rw [hm1, hm2]
      simp
    · have hm1 : (i + 1) % (rest.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (i + 1 + 1) % (rest.length + 1) = i + 2 := Nat.mod_eq_of_lt (by omega)
      rw [hm1, hm2]
      have hij : i + 1 < rest.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hij, List.getElem?_eq_getElem hij]
      conv => rhs; rw [List.getD_eq_getElem?_getD]
      simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hij, Option.getD_some]
  · have hieq : i = rest.length := by omega
    subst hieq
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.mod_self]
    cases rest with
    | nil => simp
    | cons b tail =>
      simp only [List.length_cons]
      have hm2 : (0 + 1) % (tail.length + 1 + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm2]
      simp

/-- Pure ring rotation `activeRings[sc] := rest ++ [gid]` when head group `gid` has
    `availMask = 0#32` and `freedMask ≠ 0#32` (`alloc_slot+0xa0`, `+0xf8`, `+0x138`). -/
def rotateActiveRingState (st : MallocngState) (sc : Nat) (gid : Nat) (rest : List Nat) :
    MallocngState :=
  { st with activeRings := st.activeRings.set sc (rest ++ [gid]) }

theorem rotateActiveRing_inv {st : MallocngState}
    (hinv : MallocngStateInv st)
    {sc : Nat} (hsc : sc < 48)
    {gid : Nat} {rest : List Nat}
    (hring : st.activeRings[sc]? = some (gid :: rest))
    (hhead_masks : ∀ g ∈ st.groups, g.groupId = gid → g.availMask = 0#32 ∧ g.freedMask ≠ 0#32) :
    let st' := rotateActiveRingState st sc gid rest
    MallocngStateInv st' ∧
    st'.allocTable = st.allocTable ∧
    st'.groups = st.groups := by
  dsimp only [rotateActiveRingState]
  refine ⟨?_, rfl, rfl⟩
  unfold MallocngStateInv at hinv ⊢
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, hrings, hunq, h31, h32⟩ := hinv
  have hsc_len : sc < st.activeRings.length := by rw [h8]; exact hsc
  have hring_elem : st.activeRings[sc]'hsc_len = gid :: rest := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hsc_len, hring]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, (by simp [h8]),
    (fun h0 => by
      obtain ⟨_, _, _, _, _, _, hr0⟩ := h9 h0
      have hget : st.activeRings[sc]? = some (gid :: rest) := hring
      rw [hr0, List.getElem?_replicate] at hget
      simp only [hsc, ↓reduceIte] at hget
      nomatch hget),
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26,
    (fun g hg => ?_), h28, ?_, ?_, h31, h32⟩
  · have hwf := h27 g hg
    unfold GroupWf at hwf ⊢
    exact hwf
  · intro sc' hsc'
    have hsc'_old : sc' < st.activeRings.length := by simpa using hsc'
    by_cases heq : sc' = sc
    · subst heq
      simp only [List.getElem_set_self]
      obtain ⟨hnd, hmem, hdrop, hlinks⟩ := hrings sc' hsc'_old
      rw [hring_elem] at hnd hmem hdrop hlinks
      obtain ⟨hgid_not_rest, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hnd' : (rest ++ [gid]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hrest_nd, by simp, fun a ha b hb hab => ?_⟩
        simp only [List.mem_singleton] at hb
        rw [hab, hb] at ha
        exact hgid_not_rest ha
      refine ⟨hnd', ?_, ?_, ?_⟩
      · intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hxeq
        · exact hmem x (List.mem_cons_of_mem _ hx)
        · rw [hxeq]; exact hmem gid List.mem_cons_self
      · intro x hx g hg hgx
        cases rest with
        | nil => simp at hx
        | cons r0 rtail =>
          simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.mem_append,
            List.mem_singleton] at hx
          rcases hx with hx | hxeq
          · exact hdrop x (List.mem_cons_of_mem r0 hx) g hg hgx
          · rw [hxeq] at hgx; exact hhead_masks g hg hgx
      · intro i hi g hg hgi
        let f := fun id =>
          match st.groups.find? (fun x => x.groupId == id) with
          | some x => x.metaAddr
          | none => 0#64
        change g.prevMeta = ringPrev (List.map f (rest ++ [gid])) i ∧
          g.nextMeta = ringNext (List.map f (rest ++ [gid])) i
        have hmap_rot : List.map f (rest ++ [gid]) = List.map f rest ++ [f gid] := List.map_append
        have hi_map : i < (List.map f rest ++ [f gid]).length := by simpa using hi
        rw [hmap_rot, ringPrev_rotate (f gid) (List.map f rest) i hi_map,
          ringNext_rotate (f gid) (List.map f rest) i hi_map]
        have hlen_f : (List.map f rest).length = rest.length := List.length_map _
        rw [hlen_f]
        by_cases hilt : i < rest.length
        · simp only [hilt, ↓reduceIte]
          have hgi' : g.groupId = (gid :: rest)[i + 1]'(by simp; omega) := by
            rw [hgi, List.getElem_append_left hilt]; rfl
          exact hlinks (i + 1) (by simp; omega) g hg hgi'
        · have hieq : i = rest.length := by simp at hi; omega
          subst hieq
          simp only [Nat.lt_irrefl, ↓reduceIte]
          have hgi' : g.groupId = (gid :: rest)[0]'(by simp) := by
            rw [hgi]; simp
          exact hlinks 0 (by simp) g hg hgi'
    · simp only [List.getElem_set_ne (Ne.symm heq)]
      exact hrings sc' hsc'_old
  · refine ⟨hunq.1, fun g hg hcond => ?_⟩
    apply hunq.2 g hg
    rcases hcond with hge | hall
    · exact Or.inl hge
    · refine Or.inr fun hsc_g => ?_
      have hsc_g' : g.sc < (st.activeRings.set sc (rest ++ [gid])).length := by
        simpa using hsc_g
      have hnot := hall hsc_g'
      by_cases heq : g.sc = sc
      · subst heq
        simp only [List.getElem_set_self, List.mem_append, List.mem_singleton] at hnot
        rw [hring_elem, List.mem_cons]
        rintro (rfl | hmem)
        · exact hnot (Or.inr rfl)
        · exact hnot (Or.inl hmem)
      · simp only [List.getElem_set_ne (Ne.symm heq)] at hnot
        exact hnot

end VerifiedLibraries.Mallocng.Pure

end
