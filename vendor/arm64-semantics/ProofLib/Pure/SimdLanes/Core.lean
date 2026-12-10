/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Pure
public import ProofLib.Pure.Bytes

/-!
# Pure 128-Bit SIMD Lane Extraction, Packing, & LE Memory Bridges (`ProofLib.Pure.SimdLanes.Core`)

- **Layer / Role**: Untrusted pure proof library (`ProofLib.Pure`, `Init` + `Arm64.Trusted.Pure` +
  `ProofLib.Pure.Bytes` only, enforced by `pure-import-boundary`).
- **Purpose**: `BitVec 128` lane extraction (`lane{8,16,32,64}`, `sLane*`), extensionality,
  packing (`ofFn*`, `lanes*`, `ofLanes*`), and 16-byte little-endian memory bridges to
  `Arm64.leBytes128` / `Arm64.word128OfBytesLE`.
-/

public section

namespace AtomSep.Pure

/-! ## Lane Extraction (`8x16`, `16x8`, `32x4`, `64x2`) -/

/-- Extract 8-bit lane `i` (`0 ≤ i < 16`, or `0#8` when `16 ≤ i`) from a 128-bit SIMD vector. -/
@[expose] def lane8 (v : BitVec 128) (i : Nat) : BitVec 8 :=
  (v >>> (i * 8)).setWidth 8

/-- Extract 16-bit lane `i` (`0 ≤ i < 8`, or `0#16` when `8 ≤ i`) from a 128-bit SIMD vector. -/
@[expose] def lane16 (v : BitVec 128) (i : Nat) : BitVec 16 :=
  (v >>> (i * 16)).setWidth 16

/-- Extract 32-bit lane `i` (`0 ≤ i < 4`, or `0#32` when `4 ≤ i`) from a 128-bit SIMD vector. -/
@[expose] def lane32 (v : BitVec 128) (i : Nat) : BitVec 32 :=
  (v >>> (i * 32)).setWidth 32

/-- Extract 64-bit lane `i` (`0 ≤ i < 2`, or `0#64` when `2 ≤ i`) from a 128-bit SIMD vector. -/
@[expose] def lane64 (v : BitVec 128) (i : Nat) : BitVec 64 :=
  (v >>> (i * 64)).setWidth 64

/-- Extract signed two's-complement 8-bit lane `i` as an `Int` (`[-128, 127]`). -/
@[expose] def sLane8 (v : BitVec 128) (i : Nat) : Int :=
  (lane8 v i).toInt

/-- Extract signed two's-complement 16-bit lane `i` as an `Int` (`[-32768, 32767]`). -/
@[expose] def sLane16 (v : BitVec 128) (i : Nat) : Int :=
  (lane16 v i).toInt

/-- Extract signed two's-complement 32-bit lane `i` as an `Int` (`[-2^31, 2^31 - 1]`). -/
@[expose] def sLane32 (v : BitVec 128) (i : Nat) : Int :=
  (lane32 v i).toInt

/-- Extract signed two's-complement 64-bit lane `i` as an `Int` (`[-2^63, 2^63 - 1]`). -/
@[expose] def sLane64 (v : BitVec 128) (i : Nat) : Int :=
  (lane64 v i).toInt

/-! ### Bit-Level Characterization and Basic Properties of `lane*` -/

theorem getLsbD_lane8 (v : BitVec 128) (i k : Nat) (hk : k < 8) :
    (lane8 v i).getLsbD k = v.getLsbD (i * 8 + k) := by
  simp [lane8, hk]

theorem getLsbD_lane16 (v : BitVec 128) (i k : Nat) (hk : k < 16) :
    (lane16 v i).getLsbD k = v.getLsbD (i * 16 + k) := by
  simp [lane16, hk]

theorem getLsbD_lane32 (v : BitVec 128) (i k : Nat) (hk : k < 32) :
    (lane32 v i).getLsbD k = v.getLsbD (i * 32 + k) := by
  simp [lane32, hk]

theorem getLsbD_lane64 (v : BitVec 128) (i k : Nat) (hk : k < 64) :
    (lane64 v i).getLsbD k = v.getLsbD (i * 64 + k) := by
  simp [lane64, hk]

theorem lane8_eq_extractLsb' (v : BitVec 128) (i : Nat) :
    lane8 v i = v.extractLsb' (i * 8) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane8, hk]

theorem lane16_eq_extractLsb' (v : BitVec 128) (i : Nat) :
    lane16 v i = v.extractLsb' (i * 16) 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane16, hk]

theorem lane32_eq_extractLsb' (v : BitVec 128) (i : Nat) :
    lane32 v i = v.extractLsb' (i * 32) 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane32, hk]

theorem lane64_eq_extractLsb' (v : BitVec 128) (i : Nat) :
    lane64 v i = v.extractLsb' (i * 64) 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane64, hk]

@[simp] theorem lane8_zero (i : Nat) : lane8 0#128 i = 0#8 := by
  simp [lane8]

@[simp] theorem lane16_zero (i : Nat) : lane16 0#128 i = 0#16 := by
  simp [lane16]

@[simp] theorem lane32_zero (i : Nat) : lane32 0#128 i = 0#32 := by
  simp [lane32]

@[simp] theorem lane64_zero (i : Nat) : lane64 0#128 i = 0#64 := by
  simp [lane64]

theorem lane8_of_ge (v : BitVec 128) {i : Nat} (hi : 16 ≤ i) : lane8 v i = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_lane8 v i k hk]
  simp [BitVec.getLsbD_of_ge v (i * 8 + k) (by omega)]

theorem lane16_of_ge (v : BitVec 128) {i : Nat} (hi : 8 ≤ i) : lane16 v i = 0#16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_lane16 v i k hk]
  simp [BitVec.getLsbD_of_ge v (i * 16 + k) (by omega)]

theorem lane32_of_ge (v : BitVec 128) {i : Nat} (hi : 4 ≤ i) : lane32 v i = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_lane32 v i k hk]
  simp [BitVec.getLsbD_of_ge v (i * 32 + k) (by omega)]

theorem lane64_of_ge (v : BitVec 128) {i : Nat} (hi : 2 ≤ i) : lane64 v i = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_lane64 v i k hk]
  simp [BitVec.getLsbD_of_ge v (i * 64 + k) (by omega)]

theorem sLane8_bounds (v : BitVec 128) (i : Nat) :
    -128 ≤ sLane8 v i ∧ sLane8 v i < 128 :=
  ⟨BitVec.le_toInt (lane8 v i), BitVec.toInt_lt⟩

theorem sLane16_bounds (v : BitVec 128) (i : Nat) :
    -32768 ≤ sLane16 v i ∧ sLane16 v i < 32768 :=
  ⟨BitVec.le_toInt (lane16 v i), BitVec.toInt_lt⟩

theorem sLane32_bounds (v : BitVec 128) (i : Nat) :
    -2147483648 ≤ sLane32 v i ∧ sLane32 v i < 2147483648 :=
  ⟨BitVec.le_toInt (lane32 v i), BitVec.toInt_lt⟩

theorem sLane64_bounds (v : BitVec 128) (i : Nat) :
    -(2 ^ 63 : Int) ≤ sLane64 v i ∧ sLane64 v i < (2 ^ 63 : Int) :=
  ⟨BitVec.le_toInt (lane64 v i), BitVec.toInt_lt⟩

/-! ### Cross-Width Lane Decomposition -/

theorem lane16_eq_append_lane8 (v : BitVec 128) (i : Nat) :
    lane16 v i = lane8 v (2 * i + 1) ++ lane8 v (2 * i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_lane16 v i k hk, BitVec.getLsbD_append]
  by_cases hk8 : k < 8
  · simp only [hk8, ↓reduceIte]
    rw [getLsbD_lane8 v (2 * i) k hk8]
    congr 1; omega
  · have hk' : k - 8 < 8 := by omega
    simp only [hk8, ↓reduceIte]
    rw [getLsbD_lane8 v (2 * i + 1) (k - 8) hk']
    congr 1; omega

theorem lane32_eq_append_lane16 (v : BitVec 128) (i : Nat) :
    lane32 v i = lane16 v (2 * i + 1) ++ lane16 v (2 * i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_lane32 v i k hk, BitVec.getLsbD_append]
  by_cases hk16 : k < 16
  · simp only [hk16, ↓reduceIte]
    rw [getLsbD_lane16 v (2 * i) k hk16]
    congr 1; omega
  · have hk' : k - 16 < 16 := by omega
    simp only [hk16, ↓reduceIte]
    rw [getLsbD_lane16 v (2 * i + 1) (k - 16) hk']
    congr 1; omega

theorem lane64_eq_append_lane32 (v : BitVec 128) (i : Nat) :
    lane64 v i = lane32 v (2 * i + 1) ++ lane32 v (2 * i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_lane64 v i k hk, BitVec.getLsbD_append]
  by_cases hk32 : k < 32
  · simp only [hk32, ↓reduceIte]
    rw [getLsbD_lane32 v (2 * i) k hk32]
    congr 1; omega
  · have hk' : k - 32 < 32 := by omega
    simp only [hk32, ↓reduceIte]
    rw [getLsbD_lane32 v (2 * i + 1) (k - 32) hk']
    congr 1; omega

@[simp] theorem append_lane64 (v : BitVec 128) :
    lane64 v 1 ++ lane64 v 0 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_append]
  by_cases hk64 : k < 64
  · simp only [hk64, ↓reduceIte]
    rw [getLsbD_lane64 v 0 k hk64]
    simp
  · have hk' : k - 64 < 64 := by omega
    simp only [hk64, ↓reduceIte]
    rw [getLsbD_lane64 v 1 (k - 64) hk']
    congr 1; omega

/-! ### Lane Extensionality -/

theorem eq_of_lane8_eq {u v : BitVec 128} (h : ∀ i < 16, lane8 u i = lane8 v i) : u = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hi : b / 8 < 16 := by omega
  have hk : b % 8 < 8 := by omega
  have hdecomp : (b / 8) * 8 + b % 8 = b := by omega
  have heq := congrArg (fun x => x.getLsbD (b % 8)) (h (b / 8) hi)
  rwa [getLsbD_lane8 u (b / 8) (b % 8) hk, getLsbD_lane8 v (b / 8) (b % 8) hk, hdecomp] at heq

theorem eq_of_lane16_eq {u v : BitVec 128} (h : ∀ i < 8, lane16 u i = lane16 v i) : u = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hi : b / 16 < 8 := by omega
  have hk : b % 16 < 16 := by omega
  have hdecomp : (b / 16) * 16 + b % 16 = b := by omega
  have heq := congrArg (fun x => x.getLsbD (b % 16)) (h (b / 16) hi)
  rwa [getLsbD_lane16 u (b / 16) (b % 16) hk, getLsbD_lane16 v (b / 16) (b % 16) hk, hdecomp] at heq

theorem eq_of_lane32_eq {u v : BitVec 128} (h : ∀ i < 4, lane32 u i = lane32 v i) : u = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hi : b / 32 < 4 := by omega
  have hk : b % 32 < 32 := by omega
  have hdecomp : (b / 32) * 32 + b % 32 = b := by omega
  have heq := congrArg (fun x => x.getLsbD (b % 32)) (h (b / 32) hi)
  rwa [getLsbD_lane32 u (b / 32) (b % 32) hk, getLsbD_lane32 v (b / 32) (b % 32) hk, hdecomp] at heq

theorem eq_of_lane64_eq {u v : BitVec 128} (h : ∀ i < 2, lane64 u i = lane64 v i) : u = v := by
  rw [← append_lane64 u, ← append_lane64 v, h 0 (by omega), h 1 (by omega)]

/-! ## Lane Packing (`ofFn*`, `lanes*`, `ofLanes*`) -/

/-- Pack 2 64-bit lanes (`f 0` at LSB, `f 1` at MSB) into a 128-bit SIMD vector. -/
@[expose] def ofFn64 (f : Nat → BitVec 64) : BitVec 128 :=
  f 1 ++ f 0

/-- Pack 4 32-bit lanes (`f 0` at LSB .. `f 3` at MSB) into a 128-bit SIMD vector. -/
@[expose] def ofFn32 (f : Nat → BitVec 32) : BitVec 128 :=
  (f 3 ++ f 2) ++ (f 1 ++ f 0)

/-- Pack 8 16-bit lanes (`f 0` at LSB .. `f 7` at MSB) into a 128-bit SIMD vector. -/
@[expose] def ofFn16 (f : Nat → BitVec 16) : BitVec 128 :=
  ((f 7 ++ f 6) ++ (f 5 ++ f 4)) ++ ((f 3 ++ f 2) ++ (f 1 ++ f 0))

/-- Pack 16 byte lanes (`f 0` at LSB .. `f 15` at MSB) into a 128-bit SIMD vector. -/
@[expose] def ofFn8 (f : Nat → BitVec 8) : BitVec 128 :=
  (((f 15 ++ f 14) ++ (f 13 ++ f 12)) ++ ((f 11 ++ f 10) ++ (f 9 ++ f 8))) ++
  (((f 7 ++ f 6) ++ (f 5 ++ f 4)) ++ ((f 3 ++ f 2) ++ (f 1 ++ f 0)))

/-- Extract all 16 8-bit lanes of `v` in little-endian lane order (`lane8 v 0` .. `lane8 v 15`). -/
@[expose] def lanes8 (v : BitVec 128) : List (BitVec 8) :=
  (List.range 16).map (lane8 v)

/-- Extract all 8 16-bit lanes of `v` in little-endian lane order (`lane16 v 0` .. `lane16 v 7`). -/
@[expose] def lanes16 (v : BitVec 128) : List (BitVec 16) :=
  (List.range 8).map (lane16 v)

/-- Extract all 4 32-bit lanes of `v` in little-endian lane order (`lane32 v 0` .. `lane32 v 3`). -/
@[expose] def lanes32 (v : BitVec 128) : List (BitVec 32) :=
  (List.range 4).map (lane32 v)

/-- Extract both 64-bit lanes of `v` in little-endian lane order (`[lane64 v 0, lane64 v 1]`). -/
@[expose] def lanes64 (v : BitVec 128) : List (BitVec 64) :=
  (List.range 2).map (lane64 v)

/-- Pack up to 16 8-bit lanes from `xs` (zero-padded if `xs.length < 16`) into `BitVec 128`. -/
@[expose] def ofLanes8 (xs : List (BitVec 8)) : BitVec 128 :=
  ofFn8 (fun i => xs.getD i 0#8)

/-- Pack up to 8 16-bit lanes from `xs` (zero-padded if `xs.length < 8`) into `BitVec 128`. -/
@[expose] def ofLanes16 (xs : List (BitVec 16)) : BitVec 128 :=
  ofFn16 (fun i => xs.getD i 0#16)

/-- Pack up to 4 32-bit lanes from `xs` (zero-padded if `xs.length < 4`) into `BitVec 128`. -/
@[expose] def ofLanes32 (xs : List (BitVec 32)) : BitVec 128 :=
  ofFn32 (fun i => xs.getD i 0#32)

/-- Pack up to 2 64-bit lanes from `xs` (zero-padded if `xs.length < 2`) into `BitVec 128`. -/
@[expose] def ofLanes64 (xs : List (BitVec 64)) : BitVec 128 :=
  ofFn64 (fun i => xs.getD i 0#64)

/-- Extract the low `w`-bit half of `hi ++ lo`. -/
theorem append_extract_lo {w : Nat} (hi lo : BitVec w) :
    (hi ++ lo).extractLsb' 0 w = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hk]

/-- Extract the high `w`-bit half of `hi ++ lo`. -/
theorem append_extract_hi {w : Nat} (hi lo : BitVec w) :
    (hi ++ lo).extractLsb' w w = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have hlt : ¬ (w + k < w) := by omega
  have hsub : w + k - w = k := by omega
  simp [hk, hlt, hsub]

@[simp] theorem lane64_append_zero (hi lo : BitVec 64) :
    lane64 (hi ++ lo) 0 = lo := by
  rw [lane64_eq_extractLsb', Nat.zero_mul, append_extract_lo]

@[simp] theorem lane64_append_one (hi lo : BitVec 64) :
    lane64 (hi ++ lo) 1 = hi := by
  rw [lane64_eq_extractLsb', Nat.one_mul, append_extract_hi]

@[simp] theorem lane64_ofFn64 (f : Nat → BitVec 64) {i : Nat} (hi : i < 2) :
    lane64 (ofFn64 f) i = f i := by
  unfold ofFn64
  match i with
  | 0 => exact lane64_append_zero (f 1) (f 0)
  | 1 => exact lane64_append_one (f 1) (f 0)

@[simp] theorem lane32_ofFn32 (f : Nat → BitVec 32) {i : Nat} (hi : i < 4) :
    lane32 (ofFn32 f) i = f i := by
  have h64 : lane64 (ofFn32 f) (i / 2) = f (2 * (i / 2) + 1) ++ f (2 * (i / 2)) :=
    lane64_ofFn64 (fun j => f (2 * j + 1) ++ f (2 * j)) (by omega)
  rw [lane64_eq_append_lane32] at h64
  by_cases heven : i % 2 = 0
  · have hidx : 2 * (i / 2) = i := by omega
    have hlo := congrArg (fun x => x.extractLsb' 0 32) h64
    rwa [append_extract_lo, append_extract_lo, hidx] at hlo
  · have hidx : 2 * (i / 2) + 1 = i := by omega
    have hhi := congrArg (fun x => x.extractLsb' 32 32) h64
    rwa [append_extract_hi, append_extract_hi, hidx] at hhi

@[simp] theorem lane16_ofFn16 (f : Nat → BitVec 16) {i : Nat} (hi : i < 8) :
    lane16 (ofFn16 f) i = f i := by
  have h32 : lane32 (ofFn16 f) (i / 2) = f (2 * (i / 2) + 1) ++ f (2 * (i / 2)) :=
    lane32_ofFn32 (fun j => f (2 * j + 1) ++ f (2 * j)) (by omega)
  rw [lane32_eq_append_lane16] at h32
  by_cases heven : i % 2 = 0
  · have hidx : 2 * (i / 2) = i := by omega
    have hlo := congrArg (fun x => x.extractLsb' 0 16) h32
    rwa [append_extract_lo, append_extract_lo, hidx] at hlo
  · have hidx : 2 * (i / 2) + 1 = i := by omega
    have hhi := congrArg (fun x => x.extractLsb' 16 16) h32
    rwa [append_extract_hi, append_extract_hi, hidx] at hhi

@[simp] theorem lane8_ofFn8 (f : Nat → BitVec 8) {i : Nat} (hi : i < 16) :
    lane8 (ofFn8 f) i = f i := by
  have h16 : lane16 (ofFn8 f) (i / 2) = f (2 * (i / 2) + 1) ++ f (2 * (i / 2)) :=
    lane16_ofFn16 (fun j => f (2 * j + 1) ++ f (2 * j)) (by omega)
  rw [lane16_eq_append_lane8] at h16
  by_cases heven : i % 2 = 0
  · have hidx : 2 * (i / 2) = i := by omega
    have hlo := congrArg (fun x => x.extractLsb' 0 8) h16
    rwa [append_extract_lo, append_extract_lo, hidx] at hlo
  · have hidx : 2 * (i / 2) + 1 = i := by omega
    have hhi := congrArg (fun x => x.extractLsb' 8 8) h16
    rwa [append_extract_hi, append_extract_hi, hidx] at hhi

@[simp] theorem ofFn8_lane8 (v : BitVec 128) : ofFn8 (lane8 v) = v :=
  eq_of_lane8_eq (fun _ hi => lane8_ofFn8 (lane8 v) hi)

@[simp] theorem ofFn16_lane16 (v : BitVec 128) : ofFn16 (lane16 v) = v :=
  eq_of_lane16_eq (fun _ hi => lane16_ofFn16 (lane16 v) hi)

@[simp] theorem ofFn32_lane32 (v : BitVec 128) : ofFn32 (lane32 v) = v :=
  eq_of_lane32_eq (fun _ hi => lane32_ofFn32 (lane32 v) hi)

@[simp] theorem ofFn64_lane64 (v : BitVec 128) : ofFn64 (lane64 v) = v :=
  eq_of_lane64_eq (fun _ hi => lane64_ofFn64 (lane64 v) hi)

/-! ### `lanes*` / `ofLanes*` Lengths and Roundtrips -/

@[simp] theorem lanes8_length (v : BitVec 128) : (lanes8 v).length = 16 := by
  simp [lanes8]

@[simp] theorem lanes16_length (v : BitVec 128) : (lanes16 v).length = 8 := by
  simp [lanes16]

@[simp] theorem lanes32_length (v : BitVec 128) : (lanes32 v).length = 4 := by
  simp [lanes32]

@[simp] theorem lanes64_length (v : BitVec 128) : (lanes64 v).length = 2 := by
  simp [lanes64]

@[simp] theorem getElem_lanes8 (v : BitVec 128) (i : Nat) (hi : i < (lanes8 v).length) :
    (lanes8 v)[i] = lane8 v i := by
  unfold lanes8 at hi ⊢; simp

@[simp] theorem getElem_lanes16 (v : BitVec 128) (i : Nat) (hi : i < (lanes16 v).length) :
    (lanes16 v)[i] = lane16 v i := by
  unfold lanes16 at hi ⊢; simp

@[simp] theorem getElem_lanes32 (v : BitVec 128) (i : Nat) (hi : i < (lanes32 v).length) :
    (lanes32 v)[i] = lane32 v i := by
  unfold lanes32 at hi ⊢; simp

@[simp] theorem getElem_lanes64 (v : BitVec 128) (i : Nat) (hi : i < (lanes64 v).length) :
    (lanes64 v)[i] = lane64 v i := by
  unfold lanes64 at hi ⊢; simp

@[simp] theorem getD_lanes8 (v : BitVec 128) {i : Nat} (hi : i < 16) :
    (lanes8 v).getD i 0#8 = lane8 v i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
  simp

@[simp] theorem getD_lanes16 (v : BitVec 128) {i : Nat} (hi : i < 8) :
    (lanes16 v).getD i 0#16 = lane16 v i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
  simp

@[simp] theorem getD_lanes32 (v : BitVec 128) {i : Nat} (hi : i < 4) :
    (lanes32 v).getD i 0#32 = lane32 v i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
  simp

@[simp] theorem getD_lanes64 (v : BitVec 128) {i : Nat} (hi : i < 2) :
    (lanes64 v).getD i 0#64 = lane64 v i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
  simp

@[simp] theorem lane8_ofLanes8 (xs : List (BitVec 8)) {i : Nat} (hi : i < 16) :
    lane8 (ofLanes8 xs) i = xs.getD i 0#8 :=
  lane8_ofFn8 (fun k => xs.getD k 0#8) hi

@[simp] theorem lane16_ofLanes16 (xs : List (BitVec 16)) {i : Nat} (hi : i < 8) :
    lane16 (ofLanes16 xs) i = xs.getD i 0#16 :=
  lane16_ofFn16 (fun k => xs.getD k 0#16) hi

@[simp] theorem lane32_ofLanes32 (xs : List (BitVec 32)) {i : Nat} (hi : i < 4) :
    lane32 (ofLanes32 xs) i = xs.getD i 0#32 :=
  lane32_ofFn32 (fun k => xs.getD k 0#32) hi

@[simp] theorem lane64_ofLanes64 (xs : List (BitVec 64)) {i : Nat} (hi : i < 2) :
    lane64 (ofLanes64 xs) i = xs.getD i 0#64 :=
  lane64_ofFn64 (fun k => xs.getD k 0#64) hi

@[simp] theorem ofLanes8_lanes8 (v : BitVec 128) : ofLanes8 (lanes8 v) = v := by
  apply eq_of_lane8_eq
  intro i hi
  simp [hi]

@[simp] theorem ofLanes16_lanes16 (v : BitVec 128) : ofLanes16 (lanes16 v) = v := by
  apply eq_of_lane16_eq
  intro i hi
  simp [hi]

@[simp] theorem ofLanes32_lanes32 (v : BitVec 128) : ofLanes32 (lanes32 v) = v := by
  apply eq_of_lane32_eq
  intro i hi
  simp [hi]

@[simp] theorem ofLanes64_lanes64 (v : BitVec 128) : ofLanes64 (lanes64 v) = v := by
  apply eq_of_lane64_eq
  intro i hi
  simp [hi]

theorem lanes8_ofLanes8 {xs : List (BitVec 8)} (h : xs.length = 16) :
    lanes8 (ofLanes8 xs) = xs := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    have hi : i < 16 := by simpa using h1
    simp [lanes8, hi, List.getD_eq_getElem?_getD, h2]

theorem lanes16_ofLanes16 {xs : List (BitVec 16)} (h : xs.length = 8) :
    lanes16 (ofLanes16 xs) = xs := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    have hi : i < 8 := by simpa using h1
    simp [lanes16, hi, List.getD_eq_getElem?_getD, h2]

theorem lanes32_ofLanes32 {xs : List (BitVec 32)} (h : xs.length = 4) :
    lanes32 (ofLanes32 xs) = xs := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    have hi : i < 4 := by simpa using h1
    simp [lanes32, hi, List.getD_eq_getElem?_getD, h2]

theorem lanes64_ofLanes64 {xs : List (BitVec 64)} (h : xs.length = 2) :
    lanes64 (ofLanes64 xs) = xs := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    have hi : i < 2 := by simpa using h1
    simp [lanes64, hi, List.getD_eq_getElem?_getD, h2]

/-! ## Little-Endian 16-Byte Memory Packing Bridges (`leBytes128` / `word128OfBytesLE`) -/

/-- Nested `extractLsb'` collapses to a single `extractLsb'` when `s₂ + l₂ ≤ l₁`. -/
theorem extractLsb'_extractLsb'_of_le {w : Nat} (v : BitVec w) (s₁ l₁ s₂ l₂ : Nat)
    (h : s₂ + l₂ ≤ l₁) :
    (v.extractLsb' s₁ l₁).extractLsb' s₂ l₂ = v.extractLsb' (s₁ + s₂) l₂ := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  have hk1 : s₂ + k < l₁ := by omega
  have hadd : s₁ + (s₂ + k) = s₁ + s₂ + k := by omega
  simp [hk, hk1, hadd]

/-- Reassociate 4 concatenated bytes into two 16-bit halfwords. -/
theorem append4_bytes_assoc (b3 b2 b1 b0 : BitVec 8) :
    b3 ++ b2 ++ b1 ++ b0 = (b3 ++ b2) ++ (b1 ++ b0) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  repeat rw [BitVec.getLsbD_append]
  by_cases h8 : k < 8
  · have h16 : k < 8 + 8 := by omega
    simp only [h8, h16, ↓reduceIte]
  · by_cases h16 : k < 8 + 8
    · have hk8 : k - 8 < 8 := by omega
      simp only [h8, h16, hk8, ↓reduceIte]
    · by_cases h24 : k < 24
      · have hn8 : ¬ (k - 8 < 8) := by omega
        have hk16 : k - (8 + 8) < 8 := by omega
        have hsub : k - 8 - 8 = k - (8 + 8) := by omega
        simp only [h8, h16, hn8, hk16, ↓reduceIte, hsub]
      · have hn8 : ¬ (k - 8 < 8) := by omega
        have hn88 : ¬ (k - 8 - 8 < 8) := by omega
        have hn16 : ¬ (k - (8 + 8) < 8) := by omega
        have hsub : k - 8 - 8 - 8 = k - (8 + 8) - 8 := by omega
        simp only [h8, h16, hn8, hn88, hn16, ↓reduceIte, hsub]

theorem leBytes128_eq_lanes8 (v : BitVec 128) :
    Arm64.leBytes128 v = lanes8 v := by
  have h0  := extractLsb'_extractLsb'_of_le v 0  64 0  8 (by omega)
  have h8  := extractLsb'_extractLsb'_of_le v 0  64 8  8 (by omega)
  have h16 := extractLsb'_extractLsb'_of_le v 0  64 16 8 (by omega)
  have h24 := extractLsb'_extractLsb'_of_le v 0  64 24 8 (by omega)
  have h32 := extractLsb'_extractLsb'_of_le v 0  64 32 8 (by omega)
  have h40 := extractLsb'_extractLsb'_of_le v 0  64 40 8 (by omega)
  have h48 := extractLsb'_extractLsb'_of_le v 0  64 48 8 (by omega)
  have h56 := extractLsb'_extractLsb'_of_le v 0  64 56 8 (by omega)
  have g0  := extractLsb'_extractLsb'_of_le v 64 64 0  8 (by omega)
  have g8  := extractLsb'_extractLsb'_of_le v 64 64 8  8 (by omega)
  have g16 := extractLsb'_extractLsb'_of_le v 64 64 16 8 (by omega)
  have g24 := extractLsb'_extractLsb'_of_le v 64 64 24 8 (by omega)
  have g32 := extractLsb'_extractLsb'_of_le v 64 64 32 8 (by omega)
  have g40 := extractLsb'_extractLsb'_of_le v 64 64 40 8 (by omega)
  have g48 := extractLsb'_extractLsb'_of_le v 64 64 48 8 (by omega)
  have g56 := extractLsb'_extractLsb'_of_le v 64 64 56 8 (by omega)
  change [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] =
    [lane8 v 0, lane8 v 1, lane8 v 2, lane8 v 3, lane8 v 4, lane8 v 5, lane8 v 6, lane8 v 7,
     lane8 v 8, lane8 v 9, lane8 v 10, lane8 v 11, lane8 v 12, lane8 v 13, lane8 v 14, lane8 v 15]
  simp only [h0, h8, h16, h24, h32, h40, h48, h56,
             g0, g8, g16, g24, g32, g40, g48, g56, lane8_eq_extractLsb']

theorem word128OfBytesLE_eq_ofFn8 (bs : List (BitVec 8)) (off : Nat) :
    Arm64.word128OfBytesLE bs off = ofFn8 (fun i => bs.getD (off + i) 0#8) := by
  unfold Arm64.word128OfBytesLE Arm64.word64OfBytesLE Arm64.word32OfBytesLE ofFn8
  simp only [append4_bytes_assoc, Nat.add_zero, Nat.add_assoc]

theorem ofLanes8_eq_word128OfBytesLE (bs : List (BitVec 8)) :
    ofLanes8 bs = Arm64.word128OfBytesLE bs 0 := by
  rw [word128OfBytesLE_eq_ofFn8]
  unfold ofLanes8
  simp only [Nat.zero_add]

@[simp] theorem lane8_word128OfBytesLE (bs : List (BitVec 8)) (off : Nat) {i : Nat} (hi : i < 16) :
    lane8 (Arm64.word128OfBytesLE bs off) i = bs.getD (off + i) 0#8 := by
  rw [word128OfBytesLE_eq_ofFn8, lane8_ofFn8 _ hi]

@[simp] theorem lane16_word128OfBytesLE (bs : List (BitVec 8)) (off : Nat) {i : Nat} (hi : i < 8) :
    lane16 (Arm64.word128OfBytesLE bs off) i = Arm64.word16OfBytesLE bs (off + 2 * i) := by
  rw [lane16_eq_append_lane8,
      lane8_word128OfBytesLE bs off (by omega),
      lane8_word128OfBytesLE bs off (by omega)]
  unfold Arm64.word16OfBytesLE
  have h1 : off + (2 * i + 1) = off + 2 * i + 1 := by omega
  rw [h1]

@[simp] theorem lane32_word128OfBytesLE (bs : List (BitVec 8)) (off : Nat) {i : Nat} (hi : i < 4) :
    lane32 (Arm64.word128OfBytesLE bs off) i = Arm64.word32OfBytesLE bs (off + 4 * i) := by
  rw [lane32_eq_append_lane16,
      lane16_word128OfBytesLE bs off (by omega),
      lane16_word128OfBytesLE bs off (by omega)]
  unfold Arm64.word16OfBytesLE Arm64.word32OfBytesLE
  have h1 : off + 2 * (2 * i + 1) + 1 = off + 4 * i + 3 := by omega
  have h2 : off + 2 * (2 * i + 1) = off + 4 * i + 2 := by omega
  have h3 : off + 2 * (2 * i) + 1 = off + 4 * i + 1 := by omega
  have h4 : off + 2 * (2 * i) = off + 4 * i := by omega
  rw [h1, h2, h3, h4, append4_bytes_assoc]

@[simp] theorem lane64_word128OfBytesLE (bs : List (BitVec 8)) (off : Nat) {i : Nat} (hi : i < 2) :
    lane64 (Arm64.word128OfBytesLE bs off) i = Arm64.word64OfBytesLE bs (off + 8 * i) := by
  rw [lane64_eq_append_lane32,
      lane32_word128OfBytesLE bs off (by omega),
      lane32_word128OfBytesLE bs off (by omega)]
  unfold Arm64.word64OfBytesLE
  have h1 : off + 4 * (2 * i + 1) = off + 8 * i + 4 := by omega
  have h2 : off + 4 * (2 * i) = off + 8 * i := by omega
  rw [h1, h2]

@[simp] theorem getD_leBytes128 (v : BitVec 128) (i : Nat) :
    (Arm64.leBytes128 v).getD i 0#8 = lane8 v i := by
  rw [leBytes128_eq_lanes8]
  by_cases hi : i < 16
  · exact getD_lanes8 v hi
  · rw [lane8_of_ge v (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega)]
    rfl

@[simp] theorem word16OfBytesLE_leBytes128 (v : BitVec 128) (i : Nat) :
    Arm64.word16OfBytesLE (Arm64.leBytes128 v) (2 * i) = lane16 v i := by
  unfold Arm64.word16OfBytesLE
  rw [getD_leBytes128, getD_leBytes128, ← lane16_eq_append_lane8]

@[simp] theorem word32OfBytesLE_leBytes128 (v : BitVec 128) (i : Nat) :
    Arm64.word32OfBytesLE (Arm64.leBytes128 v) (4 * i) = lane32 v i := by
  by_cases hi : i < 4
  · have h := lane32_word128OfBytesLE (Arm64.leBytes128 v) 0 hi
    simpa using h.symm
  · unfold Arm64.word32OfBytesLE
    rw [getD_leBytes128, getD_leBytes128, getD_leBytes128, getD_leBytes128,
        lane8_of_ge v (by omega), lane8_of_ge v (by omega),
        lane8_of_ge v (by omega), lane8_of_ge v (by omega),
        lane32_of_ge v (by omega)]
    rfl

@[simp] theorem word64OfBytesLE_leBytes128 (v : BitVec 128) (i : Nat) :
    Arm64.word64OfBytesLE (Arm64.leBytes128 v) (8 * i) = lane64 v i := by
  by_cases hi : i < 2
  · have h := lane64_word128OfBytesLE (Arm64.leBytes128 v) 0 hi
    simpa using h.symm
  · unfold Arm64.word64OfBytesLE
    have hlo : 8 * i = 4 * (2 * i) := by omega
    have hhi : 8 * i + 4 = 4 * (2 * i + 1) := by omega
    rw [hhi, hlo, word32OfBytesLE_leBytes128, word32OfBytesLE_leBytes128,
        lane32_of_ge v (by omega), lane32_of_ge v (by omega),
        lane64_of_ge v (by omega)]
    rfl


end AtomSep.Pure
