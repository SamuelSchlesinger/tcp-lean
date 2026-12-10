/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControl

/-!
# Pure 8-Lane AArch64 NEON Control-Group Mask & Bitmask Operations (`Pure.SwissTableControlOps`)

Pure bitvector models and kernel-checked identities for 8-byte AArch64 NEON SwissTable control-group
matching, bitmask iteration, and `rehash_in_place` conversion:
1. Pure evaluators (`rbit64`, `clz64`, `clz8`, `lowestSetBit8`, `mkByte8`, `packMask8`,
   `expandByteMask`, `expandHighBitMask`, `pureMapSimdLanes`, `pureZipSimdLanes`,
   `pureCmltZero8b`, `pureCmgeZero8b`, `pureUmaxv8b`),
2. High-level control-group match predicates (`matchByte`, `matchEmpty`, `matchEmptyOrDeleted`,
   `matchFull`) and their equivalence to NEON `CMEQ`, `CMLT #0`, `CMGE #0`, and `UMAXV`,
3. Bitmask iteration (`rbit64`, `clz64`, `(m - 1) &&& m`) and leading/trailing empty-count
   identities, plus `clz64_of_sandwiched` for power-of-two rounding,
4. 8-byte NEON `CMLT + ORR #0x80` control-byte conversion (`rehashCtrlWord64_leBytes64`).

Imports only `ProofLib.Pure` and `VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControl`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.SwissTable

/-! ## 1. Pure 8-Lane NEON & Bitmask Evaluators -/

/-- Pure 64-bit bit-reverse (`RBIT Xd, Xn`, matching `Arm64.reverseBits`). -/
@[expose] def rbit64 (bv : BitVec 64) : BitVec 64 :=
  Id.run do
    let mut acc : BitVec 64 := 0
    for i in [0:64] do
      if bv.getLsbD i then
        acc := acc ||| (BitVec.ofNat 64 1 <<< (64 - 1 - i))
    return acc

/-- Pure 64-bit count-leading-zeros (`CLZ Xd, Xn`, matching `Arm64.countLeadingZeros`). -/
@[expose] def clz64 (bv : BitVec 64) : Nat :=
  let rec loop (k : Nat) : Nat :=
    match k with
    | 0 => 64
    | k' + 1 =>
      if bv.getLsbD k' then 64 - 1 - k'
      else loop k'
  loop 64

/-- Pure 8-bit count-leading-zeros (`0..8`) for 8-lane summary masks. -/
@[expose] def clz8 (m8 : BitVec 8) : Nat :=
  if m8.getLsbD 7 then 0
  else if m8.getLsbD 6 then 1
  else if m8.getLsbD 5 then 2
  else if m8.getLsbD 4 then 3
  else if m8.getLsbD 3 then 4
  else if m8.getLsbD 2 then 5
  else if m8.getLsbD 1 then 6
  else if m8.getLsbD 0 then 7
  else 8

/-- Lowest set bit (`0..7`) of an 8-bit lane mask, or `8` when `m8 = 0#8`. -/
@[expose] def lowestSetBit8 (m8 : BitVec 8) : Nat :=
  if m8.getLsbD 0 then 0
  else if m8.getLsbD 1 then 1
  else if m8.getLsbD 2 then 2
  else if m8.getLsbD 3 then 3
  else if m8.getLsbD 4 then 4
  else if m8.getLsbD 5 then 5
  else if m8.getLsbD 6 then 6
  else if m8.getLsbD 7 then 7
  else 8

/-- Pack 8 booleans (`b7` MSB .. `b0` LSB) into an 8-bit mask. -/
@[expose] def mkByte8 (b7 b6 b5 b4 b3 b2 b1 b0 : Bool) : BitVec 8 :=
  BitVec.ofBool b7 ++ BitVec.ofBool b6 ++
  BitVec.ofBool b5 ++ BitVec.ofBool b4 ++
  BitVec.ofBool b3 ++ BitVec.ofBool b2 ++
  BitVec.ofBool b1 ++ BitVec.ofBool b0

/-- Pack a lane predicate `0..7 → Bool` into an 8-bit mask (`bit i = pred i`). -/
@[expose] def packMask8 (pred : Nat → Bool) : BitVec 8 :=
  mkByte8 (pred 7) (pred 6) (pred 5) (pred 4) (pred 3) (pred 2) (pred 1) (pred 0)

/-- Expand an 8-bit lane mask to 8 bytes of `0xff` / `0x00` (`CMEQ` / `CMLT` / `CMGE` output). -/
@[expose] def expandByteMask (m8 : BitVec 8) : BitVec 64 :=
  (if m8.getLsbD 7 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 6 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 5 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 4 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 3 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 2 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 1 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 0 then 0xff#8 else 0x00#8)

/-- Expand an 8-bit lane mask to 8 bytes of `0x80` / `0x00` (`& BITMASK_MASK`). -/
@[expose] def expandHighBitMask (m8 : BitVec 8) : BitVec 64 :=
  (if m8.getLsbD 7 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 6 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 5 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 4 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 3 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 2 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 1 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 0 then 0x80#8 else 0x00#8)

/-- Pure unary SIMD lane mapper (matching `Arm64.mapSimdLanes`). -/
@[expose] def pureMapSimdLanes (q : Bool) (esize : Nat) (v : BitVec 128)
    (f : BitVec 128 → BitVec 128) : BitVec 128 :=
  let totalBits := if q then 128 else 64
  let numLanes := totalBits / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:numLanes] do
      let lane := (v >>> (i * esize)) &&& mask
      let outLane := (f lane) &&& mask
      acc := acc ||| (outLane <<< (i * esize))
    return acc

/-- Pure binary SIMD lane zipper (matching `Arm64.zipSimdLanes`). -/
@[expose] def pureZipSimdLanes (q : Bool) (esize : Nat) (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) : BitVec 128 :=
  let totalBits := if q then 128 else 64
  let numLanes := totalBits / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:numLanes] do
      let a := (vn >>> (i * esize)) &&& mask
      let b := (vm >>> (i * esize)) &&& mask
      let outLane := (f a b) &&& mask
      acc := acc ||| (outLane <<< (i * esize))
    return acc

/-- Pure 128-bit `CMLT Vd.8B, Vn.8B, #0` (upper 64 bits zeroed). -/
@[expose] def pureCmltZero8b (vn : BitVec 128) : BitVec 128 :=
  pureMapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)

/-- Pure 128-bit `CMGE Vd.8B, Vn.8B, #0` (upper 64 bits zeroed). -/
@[expose] def pureCmgeZero8b (vn : BitVec 128) : BitVec 128 :=
  pureMapSimdLanes false 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128)

/-- Pure 128-bit `UMAXV Bd, Vn.8B` (unsigned maximum across lanes `0..7`, upper 120 bits zeroed). -/
@[expose] def pureUmaxv8b (vn : BitVec 128) : BitVec 128 :=
  Id.run do
    let mut cur : BitVec 128 := 0#128
    for i in [0:8] do
      let lane := (vn >>> (i * 8)) &&& 0xff#128
      if BitVec.ult cur lane then
        cur := lane
    return cur

/-! ## 2. High-Level Control-Group Match Predicates -/

/-- 8-bit lane mask selecting all lanes of group word `w` equal to `tag`. -/
@[expose] def matchByte (w : BitVec 64) (tag : BitVec 8) : BitVec 8 :=
  packMask8 (fun i => byteLane64 w i == tag)

/-- 8-bit lane mask selecting all `TAG_EMPTY` (`0xff`) lanes of group word `w`. -/
@[expose] def matchEmpty (w : BitVec 64) : BitVec 8 :=
  matchByte w TAG_EMPTY

/-- 8-bit lane mask selecting all special (`TAG_EMPTY` or `TAG_DELETED`, bit 7 set) lanes of `w`. -/
@[expose] def matchEmptyOrDeleted (w : BitVec 64) : BitVec 8 :=
  packMask8 (fun i => (byteLane64 w i).getLsbD 7)

/-- 8-bit lane mask selecting all full (bit 7 clear) lanes of `w`. -/
@[expose] def matchFull (w : BitVec 64) : BitVec 8 :=
  packMask8 (fun i => !(byteLane64 w i).getLsbD 7)

private theorem mkByte8_getLsbD_fin :
    ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 0 = b0 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 1 = b1 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 2 = b2 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 3 = b3 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 4 = b4 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 5 = b5 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 6 = b6 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 7 = b7 := by decide

private theorem mkByte8_surj (m8 : BitVec 8) :
    m8 = mkByte8 (m8.getLsbD 7) (m8.getLsbD 6) (m8.getLsbD 5) (m8.getLsbD 4)
                 (m8.getLsbD 3) (m8.getLsbD 2) (m8.getLsbD 1) (m8.getLsbD 0) := by
  have h := mkByte8_getLsbD_fin
    (m8.getLsbD 7) (m8.getLsbD 6) (m8.getLsbD 5) (m8.getLsbD 4)
    (m8.getLsbD 3) (m8.getLsbD 2) (m8.getLsbD 1) (m8.getLsbD 0)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  match i, hi with
  | 0, _ => exact h.1.symm
  | 1, _ => exact h.2.1.symm
  | 2, _ => exact h.2.2.1.symm
  | 3, _ => exact h.2.2.2.1.symm
  | 4, _ => exact h.2.2.2.2.1.symm
  | 5, _ => exact h.2.2.2.2.2.1.symm
  | 6, _ => exact h.2.2.2.2.2.2.1.symm
  | 7, _ => exact h.2.2.2.2.2.2.2.symm

theorem packMask8_getLsbD (pred : Nat → Bool) {i : Nat} (hi : i < 8) :
    (packMask8 pred).getLsbD i = pred i := by
  have h := mkByte8_getLsbD_fin
    (pred 7) (pred 6) (pred 5) (pred 4) (pred 3) (pred 2) (pred 1) (pred 0)
  unfold packMask8
  match i, hi with
  | 0, _ => exact h.1
  | 1, _ => exact h.2.1
  | 2, _ => exact h.2.2.1
  | 3, _ => exact h.2.2.2.1
  | 4, _ => exact h.2.2.2.2.1
  | 5, _ => exact h.2.2.2.2.2.1
  | 6, _ => exact h.2.2.2.2.2.2.1
  | 7, _ => exact h.2.2.2.2.2.2.2

theorem packMask8_eq_zero_iff (pred : Nat → Bool) :
    packMask8 pred = 0#8 ↔ ∀ i : Nat, i < 8 → pred i = false := by
  constructor
  · intro h i hi
    have hb := congrArg (fun x => x.getLsbD i) h
    simpa [packMask8_getLsbD pred hi] using hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [packMask8_getLsbD pred hi, h i hi]
    simp

theorem packMask8_ne_zero_iff (pred : Nat → Bool) :
    packMask8 pred ≠ 0#8 ↔ ∃ i : Nat, i < 8 ∧ pred i = true := by
  constructor
  · intro hne
    exact Classical.byContradiction fun hall =>
      hne ((packMask8_eq_zero_iff pred).mpr fun i hi =>
        match hp : pred i with
        | false => rfl
        | true => False.elim (hall ⟨i, hi, hp⟩))
  · rintro ⟨i, hi, hp⟩ h0
    have hf := (packMask8_eq_zero_iff pred).mp h0 i hi
    rw [hp] at hf
    exact Bool.noConfusion hf

theorem matchByte_getLsbD (w : BitVec 64) (tag : BitVec 8) {i : Nat} (hi : i < 8) :
    (matchByte w tag).getLsbD i = (byteLane64 w i == tag) :=
  packMask8_getLsbD _ hi

theorem matchEmpty_getLsbD (w : BitVec 64) {i : Nat} (hi : i < 8) :
    (matchEmpty w).getLsbD i = (byteLane64 w i == TAG_EMPTY) :=
  matchByte_getLsbD w TAG_EMPTY hi

theorem matchEmptyOrDeleted_getLsbD (w : BitVec 64) {i : Nat} (hi : i < 8) :
    (matchEmptyOrDeleted w).getLsbD i = (byteLane64 w i).getLsbD 7 :=
  packMask8_getLsbD _ hi

theorem matchFull_getLsbD (w : BitVec 64) {i : Nat} (hi : i < 8) :
    (matchFull w).getLsbD i = !(byteLane64 w i).getLsbD 7 :=
  packMask8_getLsbD _ hi

theorem matchByte_ne_zero_iff (w : BitVec 64) (tag : BitVec 8) :
    matchByte w tag ≠ 0#8 ↔ ∃ i : Nat, i < 8 ∧ byteLane64 w i = tag := by
  rw [matchByte, packMask8_ne_zero_iff]
  constructor
  · rintro ⟨i, hi, heq⟩; exact ⟨i, hi, eq_of_beq heq⟩
  · rintro ⟨i, hi, heq⟩; exact ⟨i, hi, by simp [heq]⟩

theorem matchEmpty_ne_zero_iff (w : BitVec 64) :
    matchEmpty w ≠ 0#8 ↔ ∃ i : Nat, i < 8 ∧ byteLane64 w i = TAG_EMPTY :=
  matchByte_ne_zero_iff w TAG_EMPTY

theorem matchEmptyOrDeleted_ne_zero_iff (w : BitVec 64) :
    matchEmptyOrDeleted w ≠ 0#8 ↔ ∃ i : Nat, i < 8 ∧ isSpecialTag (byteLane64 w i) = true :=
  packMask8_ne_zero_iff _

theorem matchFull_ne_zero_iff (w : BitVec 64) :
    matchFull w ≠ 0#8 ↔ ∃ i : Nat, i < 8 ∧ isFullTag (byteLane64 w i) = true :=
  packMask8_ne_zero_iff _

theorem matchFull_eq_not_matchEmptyOrDeleted (w : BitVec 64) :
    matchFull w = ~~~(matchEmptyOrDeleted w) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [matchFull_getLsbD w hi, BitVec.getLsbD_not, matchEmptyOrDeleted_getLsbD w hi]
  simp [hi]

/-! ## 3. NEON Instruction-to-Mask Equivalence (`CMEQ`, `CMLT #0`, `CMGE #0`, `UMAXV`) -/

@[simp] theorem expandByteMask_and_bitmask (m8 : BitVec 8) :
    expandByteMask m8 &&& BITMASK_MASK = expandHighBitMask m8 := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      expandByteMask (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0) &&& BITMASK_MASK =
        expandHighBitMask (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0) := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

@[simp] theorem expandByteMask_eq_zero_iff (m8 : BitVec 8) :
    expandByteMask m8 = 0#64 ↔ m8 = 0#8 := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      (expandByteMask (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0) = 0#64) ↔
        (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0 = 0#8) := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

@[simp] theorem expandHighBitMask_eq_zero_iff (m8 : BitVec 8) :
    expandHighBitMask m8 = 0#64 ↔ m8 = 0#8 := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      (expandHighBitMask (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0) = 0#64) ↔
        (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0 = 0#8) := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

private theorem pureMapSimdLanes_false8_unroll (v : BitVec 128) (f : BitVec 128 → BitVec 128) :
    pureMapSimdLanes false 8 v f =
      let m : BitVec 128 := 0xff#128
      let laneOut (i : Nat) := ((f ((v >>> (i * 8)) &&& m)) &&& m) <<< (i * 8)
      (((((((laneOut 0 ||| laneOut 1) ||| laneOut 2) ||| laneOut 3) |||
          laneOut 4) ||| laneOut 5) ||| laneOut 6) ||| laneOut 7) := by
  have h8 : pureMapSimdLanes false 8 v f =
      Id.run (forIn (List.range' 0 8 1) 0#128 (fun i acc =>
        let lane := (v >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128)
        let outLane := (f lane) &&& ((1#128 <<< 8) - 1#128)
        Pure.pure (ForInStep.yield (acc ||| (outLane <<< (i * 8)))))) := by
    unfold pureMapSimdLanes
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
    rfl
  have hm : (1#128 <<< 8) - 1#128 = 0xff#128 := rfl
  rw [h8]
  simp only [hm, List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil,
             Id.run, pure, Pure.pure, bind, Bind.bind, BitVec.zero_or]

private theorem pureZipSimdLanes_false8_unroll (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) :
    pureZipSimdLanes false 8 vn vm f =
      let m : BitVec 128 := 0xff#128
      let laneOut (i : Nat) :=
        ((f ((vn >>> (i * 8)) &&& m) ((vm >>> (i * 8)) &&& m)) &&& m) <<< (i * 8)
      (((((((laneOut 0 ||| laneOut 1) ||| laneOut 2) ||| laneOut 3) |||
          laneOut 4) ||| laneOut 5) ||| laneOut 6) ||| laneOut 7) := by
  have h8 : pureZipSimdLanes false 8 vn vm f =
      Id.run (forIn (List.range' 0 8 1) 0#128 (fun i acc =>
        let a := (vn >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128)
        let b := (vm >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128)
        let outLane := (f a b) &&& ((1#128 <<< 8) - 1#128)
        Pure.pure (ForInStep.yield (acc ||| (outLane <<< (i * 8)))))) := by
    unfold pureZipSimdLanes
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
    rfl
  have hm : (1#128 <<< 8) - 1#128 = 0xff#128 := rfl
  rw [h8]
  simp only [hm, List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil,
             Id.run, pure, Pure.pure, bind, Bind.bind, BitVec.zero_or]

private theorem lane128_of_zeroExtend64 (w : BitVec 64) {i : Nat} (hi : i < 8) :
    ((w.zeroExtend 128) >>> (i * 8)) &&& 0xff#128 = (byteLane64 w i).zeroExtend 128 := by
  have _ := hi
  unfold byteLane64
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases hj8 : j < 8
  · have h8_128 : (0xff#128).getLsbD j = true := by
      have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
      rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [hj, hj8]
    have hadd : i * 8 + j < 128 := by omega
    simp only [hj, hj8, hadd, h8_128, decide_true, Bool.true_and, Bool.and_true]
  · have h8_128 : (0xff#128).getLsbD j = false := by
      have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
      rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [hj, hj8]
    simp only [hj, hj8, h8_128, decide_false, Bool.false_and, Bool.and_false]

private theorem or_lanes_eq_expandByteMask (p0 p1 p2 p3 p4 p5 p6 p7 : Bool) :
    let f (b : Bool) (sh : Nat) : BitVec 128 :=
      (((if b then 0xff#128 else 0#128) &&& 0xff#128) <<< sh)
    (((((((f p0 0 ||| f p1 8) ||| f p2 16) ||| f p3 24) |||
        f p4 32) ||| f p5 40) ||| f p6 48) ||| f p7 56) =
      (expandByteMask (mkByte8 p7 p6 p5 p4 p3 p2 p1 p0)).zeroExtend 128 := by
  revert p0 p1 p2 p3 p4 p5 p6 p7
  decide +kernel

/-- `CMEQ Vd.8B, Vn.8B, Vm.8B` against `DUP Vm.8B, tag` produces `expandByteMask (matchByte w tag)`. -/
theorem cmeq_dup8b_eq_expandByteMask (w : BitVec 64) (tag : BitVec 8) :
    let dupTag := pureMapSimdLanes false 8 0#128 (fun _ => tag.zeroExtend 128)
    pureZipSimdLanes false 8 (w.zeroExtend 128) dupTag
      (fun a b =>
        let cond := if true then a == b else (a &&& b) != 0#128
        if cond then (1#128 <<< 8) - 1#128 else 0#128) =
      (expandByteMask (matchByte w tag)).zeroExtend 128 := by
  dsimp only [matchByte]
  have hdup_lane : ∀ i : Nat, i < 8 →
      ((pureMapSimdLanes false 8 0#128 (fun _ => tag.zeroExtend 128)) >>> (i * 8)) &&& 0xff#128 =
        tag.zeroExtend 128 := by
    have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
        let t := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
        let m : BitVec 128 := 0xff#128
        let laneOut (k : Nat) := ((t.zeroExtend 128) &&& m) <<< (k * 8)
        let d := (((((((laneOut 0 ||| laneOut 1) ||| laneOut 2) ||| laneOut 3) |||
                     laneOut 4) ||| laneOut 5) ||| laneOut 6) ||| laneOut 7)
        ((d >>> 0) &&& 0xff#128 = t.zeroExtend 128) ∧
        ((d >>> 8) &&& 0xff#128 = t.zeroExtend 128) ∧
        ((d >>> 16) &&& 0xff#128 = t.zeroExtend 128) ∧
        ((d >>> 24) &&& 0xff#128 = t.zeroExtend 128) ∧
        ((d >>> 32) &&& 0xff#128 = t.zeroExtend 128) ∧
        ((d >>> 40) &&& 0xff#128 = t.zeroExtend 128) ∧
        ((d >>> 48) &&& 0xff#128 = t.zeroExtend 128) ∧
        ((d >>> 56) &&& 0xff#128 = t.zeroExtend 128) := by decide +kernel
    intro i hi
    rw [pureMapSimdLanes_false8_unroll, mkByte8_surj tag]
    have h := aux (tag.getLsbD 7) (tag.getLsbD 6) (tag.getLsbD 5) (tag.getLsbD 4)
      (tag.getLsbD 3) (tag.getLsbD 2) (tag.getLsbD 1) (tag.getLsbD 0)
    match i, hi with
    | 0, _ => exact h.1
    | 1, _ => exact h.2.1
    | 2, _ => exact h.2.2.1
    | 3, _ => exact h.2.2.2.1
    | 4, _ => exact h.2.2.2.2.1
    | 5, _ => exact h.2.2.2.2.2.1
    | 6, _ => exact h.2.2.2.2.2.2.1
    | 7, _ => exact h.2.2.2.2.2.2.2
  have hbeq128 : ∀ x y : BitVec 8, (x.zeroExtend 128 == y.zeroExtend 128) = (x == y) := by
    intro x y
    cases hxy : (x == y) with
    | true =>
      rw [eq_of_beq hxy]; simp
    | false =>
      have hne : x ≠ y := fun he => by simp [he] at hxy
      apply beq_false_of_ne
      intro he128
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbit := congrArg (fun v => v.getLsbD j) he128
      simpa [BitVec.zeroExtend_eq_setWidth, hj, show j < 128 by omega] using hbit
  rw [pureZipSimdLanes_false8_unroll]
  dsimp only [↓reduceIte]
  have hm : (1#128 <<< 8) - 1#128 = 0xff#128 := rfl
  simp only [hm,
    lane128_of_zeroExtend64 w (by omega : 0 < 8), lane128_of_zeroExtend64 w (by omega : 1 < 8),
    lane128_of_zeroExtend64 w (by omega : 2 < 8), lane128_of_zeroExtend64 w (by omega : 3 < 8),
    lane128_of_zeroExtend64 w (by omega : 4 < 8), lane128_of_zeroExtend64 w (by omega : 5 < 8),
    lane128_of_zeroExtend64 w (by omega : 6 < 8), lane128_of_zeroExtend64 w (by omega : 7 < 8),
    hdup_lane 0 (by omega), hdup_lane 1 (by omega), hdup_lane 2 (by omega), hdup_lane 3 (by omega),
    hdup_lane 4 (by omega), hdup_lane 5 (by omega), hdup_lane 6 (by omega), hdup_lane 7 (by omega),
    hbeq128]
  exact or_lanes_eq_expandByteMask _ _ _ _ _ _ _ _

/-- `CMEQ Vd.8B, Vn.8B, Vm.8B` against `MOVI Vm.2D, #0xffffffffffffffff` produces
    `expandByteMask (matchEmpty w)`. -/
theorem cmeq_allOnes8b_eq_expandByteMask (w : BitVec 64) (allOnes : BitVec 128)
    (hall : allOnes.truncate 64 = 0xffffffffffffffff#64) :
    pureZipSimdLanes false 8 (w.zeroExtend 128) allOnes
      (fun a b =>
        let cond := if true then a == b else (a &&& b) != 0#128
        if cond then (1#128 <<< 8) - 1#128 else 0#128) =
      (expandByteMask (matchEmpty w)).zeroExtend 128 := by
  dsimp only [matchEmpty, matchByte]
  have hb_lane : ∀ i : Nat, i < 8 → ((allOnes >>> (i * 8)) &&& 0xff#128) = TAG_EMPTY.zeroExtend 128 := by
    intro i hi
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
    by_cases hj8 : j < 8
    · have hlt64 : i * 8 + j < 64 := by omega
      have hbit := congrArg (fun v => v.getLsbD (i * 8 + j)) hall
      rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth] at hbit
      simp only [hlt64, decide_true, Bool.true_and] at hbit
      have h1 : (0xffffffffffffffff#64).getLsbD (i * 8 + j) = true := by
        have heq : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
        rw [heq, BitVec.getLsbD_allOnes]; simp [hlt64]
      have h2 : (0xff#128).getLsbD j = true := by
        have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hj, hj8]
      have h3 : TAG_EMPTY.getLsbD j = true := by
        have heq : TAG_EMPTY = BitVec.allOnes 8 := rfl
        rw [heq, BitVec.getLsbD_allOnes]; simp [hj8]
      rw [h1] at hbit
      simp only [hj, hbit, h2, h3, decide_true, Bool.true_and]
    · have h2 : (0xff#128).getLsbD j = false := by
        have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hj, hj8]
      have h3 : TAG_EMPTY.getLsbD j = false := BitVec.getLsbD_of_ge TAG_EMPTY j (by omega)
      simp only [hj, h2, h3, Bool.and_false]
  have hbeq128 : ∀ x : BitVec 8, (x.zeroExtend 128 == TAG_EMPTY.zeroExtend 128) = (x == TAG_EMPTY) := by
    intro x
    cases hx : (x == TAG_EMPTY) with
    | true => rw [eq_of_beq hx]; simp
    | false =>
      have hne : x ≠ TAG_EMPTY := fun he => by simp [he] at hx
      apply beq_false_of_ne
      intro he128
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbit := congrArg (fun v => v.getLsbD j) he128
      simpa [BitVec.zeroExtend_eq_setWidth, hj, show j < 128 by omega] using hbit
  rw [pureZipSimdLanes_false8_unroll]
  dsimp only [↓reduceIte]
  have hm : (1#128 <<< 8) - 1#128 = 0xff#128 := rfl
  simp only [hm,
    lane128_of_zeroExtend64 w (by omega : 0 < 8), lane128_of_zeroExtend64 w (by omega : 1 < 8),
    lane128_of_zeroExtend64 w (by omega : 2 < 8), lane128_of_zeroExtend64 w (by omega : 3 < 8),
    lane128_of_zeroExtend64 w (by omega : 4 < 8), lane128_of_zeroExtend64 w (by omega : 5 < 8),
    lane128_of_zeroExtend64 w (by omega : 6 < 8), lane128_of_zeroExtend64 w (by omega : 7 < 8),
    hb_lane 0 (by omega), hb_lane 1 (by omega), hb_lane 2 (by omega), hb_lane 3 (by omega),
    hb_lane 4 (by omega), hb_lane 5 (by omega), hb_lane 6 (by omega), hb_lane 7 (by omega),
    hbeq128]
  exact or_lanes_eq_expandByteMask _ _ _ _ _ _ _ _

/-- `CMLT Vd.8B, Vn.8B, #0` produces `expandByteMask (matchEmptyOrDeleted (vn.truncate 64))`. -/
theorem pureCmltZero8b_eq_expandByteMask (vn : BitVec 128) :
    pureCmltZero8b vn =
      (expandByteMask (matchEmptyOrDeleted (vn.truncate 64))).zeroExtend 128 := by
  have ha_lane : ∀ i : Nat, i < 8 →
      (((vn >>> (i * 8)) &&& 0xff#128).getLsbD 7) =
        (byteLane64 (vn.truncate 64) i).getLsbD 7 := by
    intro i hi
    unfold byteLane64
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    have hlt64 : i * 8 + 7 < 64 := by omega
    have h7 : (0xff#128).getLsbD 7 = true := by decide
    simp only [hlt64, h7, show (7 : Nat) < 8 by omega, decide_true, Bool.true_and, Bool.and_true]
  unfold pureCmltZero8b matchEmptyOrDeleted
  rw [pureMapSimdLanes_false8_unroll]
  dsimp only
  rw [ha_lane 0 (by omega), ha_lane 1 (by omega), ha_lane 2 (by omega), ha_lane 3 (by omega),
      ha_lane 4 (by omega), ha_lane 5 (by omega), ha_lane 6 (by omega), ha_lane 7 (by omega)]
  exact or_lanes_eq_expandByteMask _ _ _ _ _ _ _ _

/-- `CMGE Vd.8B, Vn.8B, #0` produces `expandByteMask (matchFull (vn.truncate 64))`. -/
theorem pureCmgeZero8b_eq_expandByteMask (vn : BitVec 128) :
    pureCmgeZero8b vn =
      (expandByteMask (matchFull (vn.truncate 64))).zeroExtend 128 := by
  have ha_lane : ∀ i : Nat, i < 8 →
      (((vn >>> (i * 8)) &&& 0xff#128).getLsbD 7) =
        (byteLane64 (vn.truncate 64) i).getLsbD 7 := by
    intro i hi
    unfold byteLane64
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    have hlt64 : i * 8 + 7 < 64 := by omega
    have h7 : (0xff#128).getLsbD 7 = true := by decide
    simp only [hlt64, h7, show (7 : Nat) < 8 by omega, decide_true, Bool.true_and, Bool.and_true]
  unfold pureCmgeZero8b matchFull
  rw [pureMapSimdLanes_false8_unroll]
  dsimp only
  rw [ha_lane 0 (by omega), ha_lane 1 (by omega), ha_lane 2 (by omega), ha_lane 3 (by omega),
      ha_lane 4 (by omega), ha_lane 5 (by omega), ha_lane 6 (by omega), ha_lane 7 (by omega)]
  exact or_lanes_eq_expandByteMask _ _ _ _ _ _ _ _

@[simp] theorem truncate64_zeroExtend128 (v : BitVec 64) :
    (v.zeroExtend 128).truncate 64 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  simp only [hi, show i < 128 by omega, decide_true, Bool.true_and]

private theorem pureUmaxv8b_eq_range' (vn : BitVec 128) :
    pureUmaxv8b vn =
      Id.run (forIn (List.range' 0 8 1) 0#128 (fun i cur =>
        let lane := (vn >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then
          Pure.pure (ForInStep.yield lane)
        else
          Pure.pure (ForInStep.yield cur))) := by
  unfold pureUmaxv8b
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
  rfl

private theorem rbit64_eq_range' (bv : BitVec 64) :
    rbit64 bv =
      Id.run (forIn (List.range' 0 64 1) 0#64 (fun i acc =>
        if bv.getLsbD i then
          Pure.pure (ForInStep.yield (acc ||| (BitVec.ofNat 64 1 <<< (64 - 1 - i))))
        else
          Pure.pure (ForInStep.yield acc))) := by
  unfold rbit64
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
  rfl

/-- `UMAXV Bd, Vn.8B` on an `expandByteMask` returns `0xff#128` iff `m8 ≠ 0#8`, else `0#128`. -/
@[simp] theorem pureUmaxv8b_expandByteMask (m8 : BitVec 8) :
    pureUmaxv8b ((expandByteMask m8).zeroExtend 128) =
      if m8 == 0#8 then 0#128 else 0xff#128 := by
  rw [pureUmaxv8b_eq_range']
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      let vn := (expandByteMask m).zeroExtend 128
      Id.run (forIn (List.range' 0 8 1) 0#128 (fun i cur =>
        let lane := (vn >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then
          Pure.pure (ForInStep.yield lane)
        else
          Pure.pure (ForInStep.yield cur))) =
        if m == 0#8 then 0#128 else 0xff#128 := by decide +kernel
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

/-- `TBNZ Wd, #0` after `UMAXV Bd, Vn.8B; FMOV Wd, Sd` tests `m8 ≠ 0#8`. -/
theorem umaxv_expandByteMask_bit0_iff (m8 : BitVec 8) :
    (((pureUmaxv8b ((expandByteMask m8).zeroExtend 128)).truncate 32).zeroExtend 64).getLsbD 0 = true ↔
      m8 ≠ 0#8 := by
  rw [pureUmaxv8b_expandByteMask]
  cases hm : (m8 == 0#8)
  · have hne : m8 ≠ 0#8 := fun h => by simp [h] at hm
    simp [hne]
  · rw [eq_of_beq hm]
    simp

/-! ## 4. Bitmask Iteration, Leading/Trailing Counts, & 8-Byte Rehash Conversion -/

@[simp] theorem clz64_rbit64_expandHighBitMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (clz64 (rbit64 (expandHighBitMask m8)))) >>> 3 =
      BitVec.ofNat 64 (lowestSetBit8 m8) := by
  rw [rbit64_eq_range']
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      let bv := expandHighBitMask m
      let rb := Id.run (forIn (List.range' 0 64 1) 0#64 (fun i acc =>
        if bv.getLsbD i then
          Pure.pure (ForInStep.yield (acc ||| (BitVec.ofNat 64 1 <<< (64 - 1 - i))))
        else
          Pure.pure (ForInStep.yield acc)))
      (BitVec.ofNat 64 (clz64 rb)) >>> 3 =
        BitVec.ofNat 64 (lowestSetBit8 m) := by decide +kernel
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

@[simp] theorem clz64_rbit64_expandByteMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (clz64 (rbit64 (expandByteMask m8)))) >>> 3 =
      BitVec.ofNat 64 (lowestSetBit8 m8) := by
  rw [rbit64_eq_range']
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      let bv := expandByteMask m
      let rb := Id.run (forIn (List.range' 0 64 1) 0#64 (fun i acc =>
        if bv.getLsbD i then
          Pure.pure (ForInStep.yield (acc ||| (BitVec.ofNat 64 1 <<< (64 - 1 - i))))
        else
          Pure.pure (ForInStep.yield acc)))
      (BitVec.ofNat 64 (clz64 rb)) >>> 3 =
        BitVec.ofNat 64 (lowestSetBit8 m) := by decide +kernel
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

@[simp] theorem clz64_expandByteMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (clz64 (expandByteMask m8))) >>> 3 =
      BitVec.ofNat 64 (clz8 m8) := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      (BitVec.ofNat 64 (clz64 (expandByteMask m))) >>> 3 =
        BitVec.ofNat 64 (clz8 m) := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

@[simp] theorem clearLowest_expandHighBitMask (m8 : BitVec 8) :
    (expandHighBitMask m8 - 1#64) &&& expandHighBitMask m8 =
      expandHighBitMask ((m8 - 1#8) &&& m8) := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      (expandHighBitMask m - 1#64) &&& expandHighBitMask m =
        expandHighBitMask ((m - 1#8) &&& m) := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

theorem lowestSetBit8_spec {m8 : BitVec 8} (hne : m8 ≠ 0#8) :
    lowestSetBit8 m8 < 8 ∧
    m8.getLsbD (lowestSetBit8 m8) = true ∧
    (∀ j : Nat, j < lowestSetBit8 m8 → m8.getLsbD j = false) := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      m ≠ 0#8 →
      lowestSetBit8 m < 8 ∧
      m.getLsbD (lowestSetBit8 m) = true ∧
      (∀ j : Fin 8, j.val < lowestSetBit8 m → m.getLsbD j.val = false) := by decide
  have hm := mkByte8_surj m8
  have hne' : mkByte8 (m8.getLsbD 7) (m8.getLsbD 6) (m8.getLsbD 5) (m8.getLsbD 4)
      (m8.getLsbD 3) (m8.getLsbD 2) (m8.getLsbD 1) (m8.getLsbD 0) ≠ 0#8 := hm ▸ hne
  obtain ⟨h1, h2, h3⟩ := aux _ _ _ _ _ _ _ _ hne'
  rw [← hm] at h1 h2 h3
  exact ⟨h1, h2, fun j hj => h3 ⟨j, by omega⟩ hj⟩

@[simp] theorem lowestSetBit8_zero : lowestSetBit8 0#8 = 8 := by decide

theorem lowestSetBit8_le_eight (m8 : BitVec 8) : lowestSetBit8 m8 ≤ 8 := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      lowestSetBit8 (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0) ≤ 8 := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

theorem lowestSetBit8_eq_eight_iff (m8 : BitVec 8) :
    lowestSetBit8 m8 = 8 ↔ m8 = 0#8 := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      lowestSetBit8 m = 8 ↔ m = 0#8 := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

theorem clearLowest8_spec {m8 : BitVec 8} (hne : m8 ≠ 0#8) :
    ((m8 - 1#8) &&& m8).toNat < m8.toNat ∧
    ∀ i : Nat, i < 8 →
      ((m8 - 1#8) &&& m8).getLsbD i = (decide (i ≠ lowestSetBit8 m8) && m8.getLsbD i) := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      m ≠ 0#8 →
      ((m - 1#8) &&& m).toNat < m.toNat ∧
      ∀ i : Fin 8,
        ((m - 1#8) &&& m).getLsbD i.val = (decide (i.val ≠ lowestSetBit8 m) && m.getLsbD i.val) := by
    decide
  have hm := mkByte8_surj m8
  have hne' : mkByte8 (m8.getLsbD 7) (m8.getLsbD 6) (m8.getLsbD 5) (m8.getLsbD 4)
      (m8.getLsbD 3) (m8.getLsbD 2) (m8.getLsbD 1) (m8.getLsbD 0) ≠ 0#8 := hm ▸ hne
  obtain ⟨h1, h2⟩ := aux _ _ _ _ _ _ _ _ hne'
  rw [← hm] at h1 h2
  exact ⟨h1, fun i hi => h2 ⟨i, hi⟩⟩

theorem clz8_le_eight (m8 : BitVec 8) : clz8 m8 ≤ 8 := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      clz8 (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0) ≤ 8 := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

@[simp] theorem clz8_zero : clz8 0#8 = 8 := by decide

theorem clz8_eq_eight_iff (m8 : BitVec 8) :
    clz8 m8 = 8 ↔ m8 = 0#8 := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      clz8 m = 8 ↔ m = 0#8 := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

theorem clz8_spec {m8 : BitVec 8} (hne : m8 ≠ 0#8) :
    clz8 m8 < 8 ∧
    m8.getLsbD (7 - clz8 m8) = true ∧
    (∀ j : Nat, j < clz8 m8 → m8.getLsbD (7 - j) = false) := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      m ≠ 0#8 →
      clz8 m < 8 ∧
      m.getLsbD (7 - clz8 m) = true ∧
      (∀ j : Fin 8, j.val < clz8 m → m.getLsbD (7 - j.val) = false) := by decide
  have hm := mkByte8_surj m8
  have hne' : mkByte8 (m8.getLsbD 7) (m8.getLsbD 6) (m8.getLsbD 5) (m8.getLsbD 4)
      (m8.getLsbD 3) (m8.getLsbD 2) (m8.getLsbD 1) (m8.getLsbD 0) ≠ 0#8 := hm ▸ hne
  obtain ⟨h1, h2, h3⟩ := aux _ _ _ _ _ _ _ _ hne'
  rw [← hm] at h1 h2 h3
  exact ⟨h1, h2, fun j hj => h3 ⟨j, by omega⟩ hj⟩

private theorem clz64_loop_of_topBit (bv : BitVec 64) {k : Nat}
    (hk1 : 1 ≤ k) (hset : bv.getLsbD (k - 1) = true) :
    ∀ m : Nat, k ≤ m → (∀ j : Nat, k ≤ j → j < m → bv.getLsbD j = false) →
      clz64.loop bv m = 64 - k
  | 0, hkm, _ => False.elim (by omega)
  | m' + 1, hkm, hzero => by
    unfold clz64.loop
    by_cases hm : m' + 1 = k
    · have hm' : m' = k - 1 := by omega
      rw [hm', hset]
      simp only [↓reduceIte]
      omega
    · have hkm' : k ≤ m' := by omega
      have hzf : bv.getLsbD m' = false := hzero m' hkm' (by omega)
      rw [hzf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact clz64_loop_of_topBit bv hk1 hset m' hkm' (fun j hkj hjm => hzero j hkj (by omega))

/-- Exact `clz64` value for any integer `d` sandwiched between `2^(k - 1)` and `2^k`. -/
theorem clz64_of_sandwiched {d k : Nat}
    (hk1 : 1 ≤ k) (hk63 : k ≤ 63) (hlo : 2 ^ (k - 1) ≤ d) (hhi : d < 2 ^ k) :
    clz64 (BitVec.ofNat 64 d) = 64 - k := by
  unfold clz64
  apply clz64_loop_of_topBit (BitVec.ofNat 64 d) hk1
  · rw [BitVec.getLsbD_ofNat]
    have hlt64 : decide (k - 1 < 64) = true := decide_eq_true (by omega)
    rw [hlt64, Bool.true_and]
    have hd_split : d = 2 ^ (k - 1) + (d - 2 ^ (k - 1)) := by omega
    have hrem_lt : d - 2 ^ (k - 1) < 2 ^ (k - 1) := by
      have htwo : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv => lhs; rw [hk_eq, Nat.pow_succ, Nat.mul_comm]
      omega
    rw [hd_split, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hrem_lt]
    rfl
  · omega
  · intro j hkj hj64
    rw [BitVec.getLsbD_ofNat]
    have hlt_j : d < 2 ^ j :=
      Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by omega) hkj)
    rw [Nat.testBit_lt_two_pow hlt_j, Bool.and_false]

/-- 8-byte NEON `CMLT Vd.8B, Vn.8B, #0; ORR Vd.8B, Vd.8B, Vmask.8B` (`Vmask.8B = BITMASK_MASK`)
    maps `rehashCtrlByte` lane-wise across all 8 bytes of `w`. -/
theorem rehashCtrlWord64_leBytes64 (w : BitVec 64) :
    Arm64.leBytes64 (((pureCmltZero8b (w.zeroExtend 128)).truncate 64) ||| BITMASK_MASK) =
      (Arm64.leBytes64 w).map rehashCtrlByte := by
  rw [pureCmltZero8b_eq_expandByteMask, truncate64_zeroExtend128, truncate64_zeroExtend128]
  have hor : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      Arm64.leBytes64 (expandByteMask (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0) ||| BITMASK_MASK) =
        [if b0 then TAG_EMPTY else TAG_DELETED,
         if b1 then TAG_EMPTY else TAG_DELETED,
         if b2 then TAG_EMPTY else TAG_DELETED,
         if b3 then TAG_EMPTY else TAG_DELETED,
         if b4 then TAG_EMPTY else TAG_DELETED,
         if b5 then TAG_EMPTY else TAG_DELETED,
         if b6 then TAG_EMPTY else TAG_DELETED,
         if b7 then TAG_EMPTY else TAG_DELETED] := by decide
  unfold matchEmptyOrDeleted packMask8
  rw [hor]
  unfold Arm64.leBytes64 rehashCtrlByte
  simp only [List.map_cons, List.map_nil,
    byteLane64_eq_extractLsb' w 0, byteLane64_eq_extractLsb' w 1,
    byteLane64_eq_extractLsb' w 2, byteLane64_eq_extractLsb' w 3,
    byteLane64_eq_extractLsb' w 4, byteLane64_eq_extractLsb' w 5,
    byteLane64_eq_extractLsb' w 6, byteLane64_eq_extractLsb' w 7]

end VerifiedLibraries.RustStd.Pure.SwissTable

end
