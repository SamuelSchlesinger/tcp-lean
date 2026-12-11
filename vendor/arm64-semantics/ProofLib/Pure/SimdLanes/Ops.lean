/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure.SimdLanes.Core

/-!
# Pure 128-Bit SIMD Lane Combinators, Bitwise, Arithmetic, & Shifts (`ProofLib.Pure.SimdLanes.Ops`)

- **Layer / Role**: Untrusted pure proof library (`ProofLib.Pure`, enforced by
  `pure-import-boundary`).
- **Purpose**: Broadcast (`simdDup*`), lane-wise map combinators (`simdMap1_*`, `simdMap2_*`),
  bitwise operations (`simdAnd`/`simdOrr`/`simdEor`/`simdBic`/`simdNot`), modular lane arithmetic
  (`simdAdd*`/`simdSub*`/`simdMul*`), and lane shifts (`simdShl*`/`simdUshr*`/`simdSshr*`).
-/

public section

namespace AtomSep.Pure

/-! ## Lane-Wise Combinators, Broadcast, Bitwise, Arithmetic, and Shifts -/

/-- Broadcast an 8-bit scalar across all 16 lanes (`DUP Vd.16B, Wn` / `MOVI Vd.16B, #imm`). -/
@[expose] def simdDup8 (x : BitVec 8) : BitVec 128 :=
  ofFn8 (fun _ => x)

/-- Broadcast a 16-bit scalar across all 8 lanes (`DUP Vd.8H, Wn` / `MOVI Vd.8H, #imm`). -/
@[expose] def simdDup16 (x : BitVec 16) : BitVec 128 :=
  ofFn16 (fun _ => x)

/-- Broadcast a 32-bit scalar across all 4 lanes (`DUP Vd.4S, Wn` / `MOVI Vd.4S, #imm`). -/
@[expose] def simdDup32 (x : BitVec 32) : BitVec 128 :=
  ofFn32 (fun _ => x)

/-- Broadcast a 64-bit scalar across both lanes (`DUP Vd.2D, Xn` / `MOVI Vd.2D, #imm`). -/
@[expose] def simdDup64 (x : BitVec 64) : BitVec 128 :=
  ofFn64 (fun _ => x)

/-- Unary lane-wise map across `16B` (`8x16`). -/
@[expose] def simdMap1_8 (f : BitVec 8 → BitVec 8) (v : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i => f (lane8 v i))

/-- Unary lane-wise map across `8H` (`16x8`). -/
@[expose] def simdMap1_16 (f : BitVec 16 → BitVec 16) (v : BitVec 128) : BitVec 128 :=
  ofFn16 (fun i => f (lane16 v i))

/-- Unary lane-wise map across `4S` (`32x4`). -/
@[expose] def simdMap1_32 (f : BitVec 32 → BitVec 32) (v : BitVec 128) : BitVec 128 :=
  ofFn32 (fun i => f (lane32 v i))

/-- Unary lane-wise map across `2D` (`64x2`). -/
@[expose] def simdMap1_64 (f : BitVec 64 → BitVec 64) (v : BitVec 128) : BitVec 128 :=
  ofFn64 (fun i => f (lane64 v i))

/-- Binary lane-wise map across `16B` (`8x16`). -/
@[expose] def simdMap2_8 (f : BitVec 8 → BitVec 8 → BitVec 8) (u v : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i => f (lane8 u i) (lane8 v i))

/-- Binary lane-wise map across `8H` (`16x8`). -/
@[expose] def simdMap2_16 (f : BitVec 16 → BitVec 16 → BitVec 16) (u v : BitVec 128) : BitVec 128 :=
  ofFn16 (fun i => f (lane16 u i) (lane16 v i))

/-- Binary lane-wise map across `4S` (`32x4`). -/
@[expose] def simdMap2_32 (f : BitVec 32 → BitVec 32 → BitVec 32) (u v : BitVec 128) : BitVec 128 :=
  ofFn32 (fun i => f (lane32 u i) (lane32 v i))

/-- Binary lane-wise map across `2D` (`64x2`). -/
@[expose] def simdMap2_64 (f : BitVec 64 → BitVec 64 → BitVec 64) (u v : BitVec 128) : BitVec 128 :=
  ofFn64 (fun i => f (lane64 u i) (lane64 v i))

@[simp] theorem lane8_simdDup8 (x : BitVec 8) {i : Nat} (hi : i < 16) :
    lane8 (simdDup8 x) i = x :=
  lane8_ofFn8 (fun _ => x) hi

@[simp] theorem lane16_simdDup16 (x : BitVec 16) {i : Nat} (hi : i < 8) :
    lane16 (simdDup16 x) i = x :=
  lane16_ofFn16 (fun _ => x) hi

@[simp] theorem lane32_simdDup32 (x : BitVec 32) {i : Nat} (hi : i < 4) :
    lane32 (simdDup32 x) i = x :=
  lane32_ofFn32 (fun _ => x) hi

@[simp] theorem lane64_simdDup64 (x : BitVec 64) {i : Nat} (hi : i < 2) :
    lane64 (simdDup64 x) i = x :=
  lane64_ofFn64 (fun _ => x) hi

@[simp] theorem sLane8_simdDup8 (x : BitVec 8) {i : Nat} (hi : i < 16) :
    sLane8 (simdDup8 x) i = x.toInt := by
  simp [sLane8, hi]

@[simp] theorem sLane16_simdDup16 (x : BitVec 16) {i : Nat} (hi : i < 8) :
    sLane16 (simdDup16 x) i = x.toInt := by
  simp [sLane16, hi]

@[simp] theorem sLane32_simdDup32 (x : BitVec 32) {i : Nat} (hi : i < 4) :
    sLane32 (simdDup32 x) i = x.toInt := by
  simp [sLane32, hi]

@[simp] theorem sLane64_simdDup64 (x : BitVec 64) {i : Nat} (hi : i < 2) :
    sLane64 (simdDup64 x) i = x.toInt := by
  simp [sLane64, hi]

@[simp] theorem lane8_simdMap1_8 (f : BitVec 8 → BitVec 8) (v : BitVec 128)
    {i : Nat} (hi : i < 16) :
    lane8 (simdMap1_8 f v) i = f (lane8 v i) :=
  lane8_ofFn8 _ hi

@[simp] theorem lane16_simdMap1_16 (f : BitVec 16 → BitVec 16) (v : BitVec 128)
    {i : Nat} (hi : i < 8) :
    lane16 (simdMap1_16 f v) i = f (lane16 v i) :=
  lane16_ofFn16 _ hi

@[simp] theorem lane32_simdMap1_32 (f : BitVec 32 → BitVec 32) (v : BitVec 128)
    {i : Nat} (hi : i < 4) :
    lane32 (simdMap1_32 f v) i = f (lane32 v i) :=
  lane32_ofFn32 _ hi

@[simp] theorem lane64_simdMap1_64 (f : BitVec 64 → BitVec 64) (v : BitVec 128)
    {i : Nat} (hi : i < 2) :
    lane64 (simdMap1_64 f v) i = f (lane64 v i) :=
  lane64_ofFn64 _ hi

@[simp] theorem lane8_simdMap2_8 (f : BitVec 8 → BitVec 8 → BitVec 8) (u v : BitVec 128)
    {i : Nat} (hi : i < 16) :
    lane8 (simdMap2_8 f u v) i = f (lane8 u i) (lane8 v i) :=
  lane8_ofFn8 _ hi

@[simp] theorem lane16_simdMap2_16 (f : BitVec 16 → BitVec 16 → BitVec 16) (u v : BitVec 128)
    {i : Nat} (hi : i < 8) :
    lane16 (simdMap2_16 f u v) i = f (lane16 u i) (lane16 v i) :=
  lane16_ofFn16 _ hi

@[simp] theorem lane32_simdMap2_32 (f : BitVec 32 → BitVec 32 → BitVec 32) (u v : BitVec 128)
    {i : Nat} (hi : i < 4) :
    lane32 (simdMap2_32 f u v) i = f (lane32 u i) (lane32 v i) :=
  lane32_ofFn32 _ hi

@[simp] theorem lane64_simdMap2_64 (f : BitVec 64 → BitVec 64 → BitVec 64) (u v : BitVec 128)
    {i : Nat} (hi : i < 2) :
    lane64 (simdMap2_64 f u v) i = f (lane64 u i) (lane64 v i) :=
  lane64_ofFn64 _ hi

/-! ### Bitwise Vector Operations (`AND`, `ORR`, `EOR`, `BIC`, `NOT`) -/

/-- 128-bit vector bitwise `AND` (`AND Vd.16B, Vn.16B, Vm.16B`). -/
@[expose] def simdAnd (u v : BitVec 128) : BitVec 128 := u &&& v

/-- 128-bit vector bitwise `ORR` (`ORR Vd.16B, Vn.16B, Vm.16B`). -/
@[expose] def simdOrr (u v : BitVec 128) : BitVec 128 := u ||| v

/-- 128-bit vector bitwise `EOR` (`EOR Vd.16B, Vn.16B, Vm.16B`). -/
@[expose] def simdEor (u v : BitVec 128) : BitVec 128 := u ^^^ v

/-- 128-bit vector bitwise bit-clear `BIC` (`BIC Vd.16B, Vn.16B, Vm.16B`). -/
@[expose] def simdBic (u v : BitVec 128) : BitVec 128 := u &&& ~~~v

/-- 128-bit vector bitwise `NOT` (`MVN` / `NOT Vd.16B, Vn.16B`). -/
@[expose] def simdNot (v : BitVec 128) : BitVec 128 := ~~~v

@[simp] theorem lane8_and (u v : BitVec 128) (i : Nat) :
    lane8 (u &&& v) i = lane8 u i &&& lane8 v i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane8, hk]

@[simp] theorem lane16_and (u v : BitVec 128) (i : Nat) :
    lane16 (u &&& v) i = lane16 u i &&& lane16 v i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane16, hk]

@[simp] theorem lane32_and (u v : BitVec 128) (i : Nat) :
    lane32 (u &&& v) i = lane32 u i &&& lane32 v i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane32, hk]

@[simp] theorem lane64_and (u v : BitVec 128) (i : Nat) :
    lane64 (u &&& v) i = lane64 u i &&& lane64 v i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane64, hk]

@[simp] theorem lane8_orr (u v : BitVec 128) (i : Nat) :
    lane8 (u ||| v) i = lane8 u i ||| lane8 v i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane8, hk]

@[simp] theorem lane16_orr (u v : BitVec 128) (i : Nat) :
    lane16 (u ||| v) i = lane16 u i ||| lane16 v i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane16, hk]

@[simp] theorem lane32_orr (u v : BitVec 128) (i : Nat) :
    lane32 (u ||| v) i = lane32 u i ||| lane32 v i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane32, hk]

@[simp] theorem lane64_orr (u v : BitVec 128) (i : Nat) :
    lane64 (u ||| v) i = lane64 u i ||| lane64 v i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane64, hk]

@[simp] theorem lane8_eor (u v : BitVec 128) (i : Nat) :
    lane8 (u ^^^ v) i = lane8 u i ^^^ lane8 v i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane8, hk]

@[simp] theorem lane16_eor (u v : BitVec 128) (i : Nat) :
    lane16 (u ^^^ v) i = lane16 u i ^^^ lane16 v i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane16, hk]

@[simp] theorem lane32_eor (u v : BitVec 128) (i : Nat) :
    lane32 (u ^^^ v) i = lane32 u i ^^^ lane32 v i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane32, hk]

@[simp] theorem lane64_eor (u v : BitVec 128) (i : Nat) :
    lane64 (u ^^^ v) i = lane64 u i ^^^ lane64 v i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [lane64, hk]

@[simp] theorem lane8_not (v : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (~~~v) i = ~~~(lane8 v i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hb : i * 8 + k < 128 := by omega
  simp [lane8, hk, hb]

@[simp] theorem lane16_not (v : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (~~~v) i = ~~~(lane16 v i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hb : i * 16 + k < 128 := by omega
  simp [lane16, hk, hb]

@[simp] theorem lane32_not (v : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (~~~v) i = ~~~(lane32 v i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hb : i * 32 + k < 128 := by omega
  simp [lane32, hk, hb]

@[simp] theorem lane64_not (v : BitVec 128) {i : Nat} (hi : i < 2) :
    lane64 (~~~v) i = ~~~(lane64 v i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hb : i * 64 + k < 128 := by omega
  simp [lane64, hk, hb]

theorem lane8_bic (u v : BitVec 128) (i : Nat) :
    lane8 (u &&& ~~~v) i = lane8 u i &&& ~~~(lane8 v i) := by
  by_cases hi : i < 16
  · simp [hi]
  · rw [lane8_and, lane8_of_ge u (by omega), lane8_of_ge v (by omega)]
    simp

theorem lane16_bic (u v : BitVec 128) (i : Nat) :
    lane16 (u &&& ~~~v) i = lane16 u i &&& ~~~(lane16 v i) := by
  by_cases hi : i < 8
  · simp [hi]
  · rw [lane16_and, lane16_of_ge u (by omega), lane16_of_ge v (by omega)]
    simp

theorem lane32_bic (u v : BitVec 128) (i : Nat) :
    lane32 (u &&& ~~~v) i = lane32 u i &&& ~~~(lane32 v i) := by
  by_cases hi : i < 4
  · simp [hi]
  · rw [lane32_and, lane32_of_ge u (by omega), lane32_of_ge v (by omega)]
    simp

theorem lane64_bic (u v : BitVec 128) (i : Nat) :
    lane64 (u &&& ~~~v) i = lane64 u i &&& ~~~(lane64 v i) := by
  by_cases hi : i < 2
  · simp [hi]
  · rw [lane64_and, lane64_of_ge u (by omega), lane64_of_ge v (by omega)]
    simp

@[simp] theorem lane8_simdAnd (u v : BitVec 128) (i : Nat) :
    lane8 (simdAnd u v) i = lane8 u i &&& lane8 v i :=
  lane8_and u v i

@[simp] theorem lane16_simdAnd (u v : BitVec 128) (i : Nat) :
    lane16 (simdAnd u v) i = lane16 u i &&& lane16 v i :=
  lane16_and u v i

@[simp] theorem lane32_simdAnd (u v : BitVec 128) (i : Nat) :
    lane32 (simdAnd u v) i = lane32 u i &&& lane32 v i :=
  lane32_and u v i

@[simp] theorem lane64_simdAnd (u v : BitVec 128) (i : Nat) :
    lane64 (simdAnd u v) i = lane64 u i &&& lane64 v i :=
  lane64_and u v i

@[simp] theorem lane8_simdOrr (u v : BitVec 128) (i : Nat) :
    lane8 (simdOrr u v) i = lane8 u i ||| lane8 v i :=
  lane8_orr u v i

@[simp] theorem lane16_simdOrr (u v : BitVec 128) (i : Nat) :
    lane16 (simdOrr u v) i = lane16 u i ||| lane16 v i :=
  lane16_orr u v i

@[simp] theorem lane32_simdOrr (u v : BitVec 128) (i : Nat) :
    lane32 (simdOrr u v) i = lane32 u i ||| lane32 v i :=
  lane32_orr u v i

@[simp] theorem lane64_simdOrr (u v : BitVec 128) (i : Nat) :
    lane64 (simdOrr u v) i = lane64 u i ||| lane64 v i :=
  lane64_orr u v i

@[simp] theorem lane8_simdEor (u v : BitVec 128) (i : Nat) :
    lane8 (simdEor u v) i = lane8 u i ^^^ lane8 v i :=
  lane8_eor u v i

@[simp] theorem lane16_simdEor (u v : BitVec 128) (i : Nat) :
    lane16 (simdEor u v) i = lane16 u i ^^^ lane16 v i :=
  lane16_eor u v i

@[simp] theorem lane32_simdEor (u v : BitVec 128) (i : Nat) :
    lane32 (simdEor u v) i = lane32 u i ^^^ lane32 v i :=
  lane32_eor u v i

@[simp] theorem lane64_simdEor (u v : BitVec 128) (i : Nat) :
    lane64 (simdEor u v) i = lane64 u i ^^^ lane64 v i :=
  lane64_eor u v i

@[simp] theorem lane8_simdBic (u v : BitVec 128) (i : Nat) :
    lane8 (simdBic u v) i = lane8 u i &&& ~~~(lane8 v i) :=
  lane8_bic u v i

@[simp] theorem lane16_simdBic (u v : BitVec 128) (i : Nat) :
    lane16 (simdBic u v) i = lane16 u i &&& ~~~(lane16 v i) :=
  lane16_bic u v i

@[simp] theorem lane32_simdBic (u v : BitVec 128) (i : Nat) :
    lane32 (simdBic u v) i = lane32 u i &&& ~~~(lane32 v i) :=
  lane32_bic u v i

@[simp] theorem lane64_simdBic (u v : BitVec 128) (i : Nat) :
    lane64 (simdBic u v) i = lane64 u i &&& ~~~(lane64 v i) :=
  lane64_bic u v i

@[simp] theorem lane8_simdNot (v : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdNot v) i = ~~~(lane8 v i) :=
  lane8_not v hi

@[simp] theorem lane16_simdNot (v : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdNot v) i = ~~~(lane16 v i) :=
  lane16_not v hi

@[simp] theorem lane32_simdNot (v : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdNot v) i = ~~~(lane32 v i) :=
  lane32_not v hi

@[simp] theorem lane64_simdNot (v : BitVec 128) {i : Nat} (hi : i < 2) :
    lane64 (simdNot v) i = ~~~(lane64 v i) :=
  lane64_not v hi

/-! ### Lane-Wise Modular Arithmetic (`ADD`, `SUB`, `MUL`) -/

/-- Lane-wise wrapping 8-bit addition (`ADD Vd.16B, Vn.16B, Vm.16B`). -/
@[expose] def simdAdd8 (u v : BitVec 128) : BitVec 128 := simdMap2_8 (· + ·) u v

/-- Lane-wise wrapping 16-bit addition (`ADD Vd.8H, Vn.8H, Vm.8H`). -/
@[expose] def simdAdd16 (u v : BitVec 128) : BitVec 128 := simdMap2_16 (· + ·) u v

/-- Lane-wise wrapping 32-bit addition (`ADD Vd.4S, Vn.4S, Vm.4S`). -/
@[expose] def simdAdd32 (u v : BitVec 128) : BitVec 128 := simdMap2_32 (· + ·) u v

/-- Lane-wise wrapping 64-bit addition (`ADD Vd.2D, Vn.2D, Vm.2D`). -/
@[expose] def simdAdd64 (u v : BitVec 128) : BitVec 128 := simdMap2_64 (· + ·) u v

/-- Lane-wise wrapping 8-bit subtraction (`SUB Vd.16B, Vn.16B, Vm.16B`). -/
@[expose] def simdSub8 (u v : BitVec 128) : BitVec 128 := simdMap2_8 (· - ·) u v

/-- Lane-wise wrapping 16-bit subtraction (`SUB Vd.8H, Vn.8H, Vm.8H`). -/
@[expose] def simdSub16 (u v : BitVec 128) : BitVec 128 := simdMap2_16 (· - ·) u v

/-- Lane-wise wrapping 32-bit subtraction (`SUB Vd.4S, Vn.4S, Vm.4S`). -/
@[expose] def simdSub32 (u v : BitVec 128) : BitVec 128 := simdMap2_32 (· - ·) u v

/-- Lane-wise wrapping 64-bit subtraction (`SUB Vd.2D, Vn.2D, Vm.2D`). -/
@[expose] def simdSub64 (u v : BitVec 128) : BitVec 128 := simdMap2_64 (· - ·) u v

/-- Lane-wise wrapping 8-bit multiplication (`MUL Vd.16B, Vn.16B, Vm.16B`). -/
@[expose] def simdMul8 (u v : BitVec 128) : BitVec 128 := simdMap2_8 (· * ·) u v

/-- Lane-wise wrapping 16-bit multiplication (`MUL Vd.8H, Vn.8H, Vm.8H`). -/
@[expose] def simdMul16 (u v : BitVec 128) : BitVec 128 := simdMap2_16 (· * ·) u v

/-- Lane-wise wrapping 32-bit multiplication (`MUL Vd.4S, Vn.4S, Vm.4S`). -/
@[expose] def simdMul32 (u v : BitVec 128) : BitVec 128 := simdMap2_32 (· * ·) u v

/-- Lane-wise wrapping 64-bit multiplication (`64x2`). -/
@[expose] def simdMul64 (u v : BitVec 128) : BitVec 128 := simdMap2_64 (· * ·) u v

@[simp] theorem lane8_simdAdd8 (u v : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdAdd8 u v) i = lane8 u i + lane8 v i :=
  lane8_simdMap2_8 _ u v hi

@[simp] theorem lane16_simdAdd16 (u v : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdAdd16 u v) i = lane16 u i + lane16 v i :=
  lane16_simdMap2_16 _ u v hi

@[simp] theorem lane32_simdAdd32 (u v : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdAdd32 u v) i = lane32 u i + lane32 v i :=
  lane32_simdMap2_32 _ u v hi

@[simp] theorem lane64_simdAdd64 (u v : BitVec 128) {i : Nat} (hi : i < 2) :
    lane64 (simdAdd64 u v) i = lane64 u i + lane64 v i :=
  lane64_simdMap2_64 _ u v hi

@[simp] theorem lane8_simdSub8 (u v : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdSub8 u v) i = lane8 u i - lane8 v i :=
  lane8_simdMap2_8 _ u v hi

@[simp] theorem lane16_simdSub16 (u v : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdSub16 u v) i = lane16 u i - lane16 v i :=
  lane16_simdMap2_16 _ u v hi

@[simp] theorem lane32_simdSub32 (u v : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdSub32 u v) i = lane32 u i - lane32 v i :=
  lane32_simdMap2_32 _ u v hi

@[simp] theorem lane64_simdSub64 (u v : BitVec 128) {i : Nat} (hi : i < 2) :
    lane64 (simdSub64 u v) i = lane64 u i - lane64 v i :=
  lane64_simdMap2_64 _ u v hi

@[simp] theorem lane8_simdMul8 (u v : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdMul8 u v) i = lane8 u i * lane8 v i :=
  lane8_simdMap2_8 _ u v hi

@[simp] theorem lane16_simdMul16 (u v : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdMul16 u v) i = lane16 u i * lane16 v i :=
  lane16_simdMap2_16 _ u v hi

@[simp] theorem lane32_simdMul32 (u v : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdMul32 u v) i = lane32 u i * lane32 v i :=
  lane32_simdMap2_32 _ u v hi

@[simp] theorem lane64_simdMul64 (u v : BitVec 128) {i : Nat} (hi : i < 2) :
    lane64 (simdMul64 u v) i = lane64 u i * lane64 v i :=
  lane64_simdMap2_64 _ u v hi

/-! ### Lane-Wise Immediate Shifts (`SHL`, `USHR`, `SSHR`) -/

/-- Lane-wise logical shift left on 8-bit lanes (`SHL Vd.16B, Vn.16B, #s`). -/
@[expose] def simdShl8 (v : BitVec 128) (s : Nat) : BitVec 128 :=
  simdMap1_8 (fun x => x <<< s) v

/-- Lane-wise logical shift left on 16-bit lanes (`SHL Vd.8H, Vn.8H, #s`). -/
@[expose] def simdShl16 (v : BitVec 128) (s : Nat) : BitVec 128 :=
  simdMap1_16 (fun x => x <<< s) v

/-- Lane-wise logical shift left on 32-bit lanes (`SHL Vd.4S, Vn.4S, #s`). -/
@[expose] def simdShl32 (v : BitVec 128) (s : Nat) : BitVec 128 :=
  simdMap1_32 (fun x => x <<< s) v

/-- Lane-wise logical shift left on 64-bit lanes (`SHL Vd.2D, Vn.2D, #s`). -/
@[expose] def simdShl64 (v : BitVec 128) (s : Nat) : BitVec 128 :=
  simdMap1_64 (fun x => x <<< s) v

/-- Lane-wise unsigned logical shift right on 8-bit lanes (`USHR Vd.16B, Vn.16B, #s`). -/
@[expose] def simdUshr8 (v : BitVec 128) (s : Nat) : BitVec 128 :=
  simdMap1_8 (fun x => x >>> s) v

/-- Lane-wise unsigned logical shift right on 16-bit lanes (`USHR Vd.8H, Vn.8H, #s`). -/
@[expose] def simdUshr16 (v : BitVec 128) (s : Nat) : BitVec 128 :=
  simdMap1_16 (fun x => x >>> s) v

/-- Lane-wise unsigned logical shift right on 32-bit lanes (`USHR Vd.4S, Vn.4S, #s`). -/
@[expose] def simdUshr32 (v : BitVec 128) (s : Nat) : BitVec 128 :=
  simdMap1_32 (fun x => x >>> s) v

/-- Lane-wise unsigned logical shift right on 64-bit lanes (`USHR Vd.2D, Vn.2D, #s`). -/
@[expose] def simdUshr64 (v : BitVec 128) (s : Nat) : BitVec 128 :=
  simdMap1_64 (fun x => x >>> s) v

/-- Lane-wise signed arithmetic shift right on 8-bit lanes (`SSHR Vd.16B, Vn.16B, #s`). -/
@[expose] def simdSshr8 (v : BitVec 128) (s : Nat) : BitVec 128 :=
  simdMap1_8 (fun x => x.sshiftRight s) v

/-- Lane-wise signed arithmetic shift right on 16-bit lanes (`SSHR Vd.8H, Vn.8H, #s`). -/
@[expose] def simdSshr16 (v : BitVec 128) (s : Nat) : BitVec 128 :=
  simdMap1_16 (fun x => x.sshiftRight s) v

/-- Lane-wise signed arithmetic shift right on 32-bit lanes (`SSHR Vd.4S, Vn.4S, #s`). -/
@[expose] def simdSshr32 (v : BitVec 128) (s : Nat) : BitVec 128 :=
  simdMap1_32 (fun x => x.sshiftRight s) v

/-- Lane-wise signed arithmetic shift right on 64-bit lanes (`SSHR Vd.2D, Vn.2D, #s`). -/
@[expose] def simdSshr64 (v : BitVec 128) (s : Nat) : BitVec 128 :=
  simdMap1_64 (fun x => x.sshiftRight s) v

@[simp] theorem lane8_simdShl8 (v : BitVec 128) (s : Nat) {i : Nat} (hi : i < 16) :
    lane8 (simdShl8 v s) i = lane8 v i <<< s :=
  lane8_simdMap1_8 _ v hi

@[simp] theorem lane16_simdShl16 (v : BitVec 128) (s : Nat) {i : Nat} (hi : i < 8) :
    lane16 (simdShl16 v s) i = lane16 v i <<< s :=
  lane16_simdMap1_16 _ v hi

@[simp] theorem lane32_simdShl32 (v : BitVec 128) (s : Nat) {i : Nat} (hi : i < 4) :
    lane32 (simdShl32 v s) i = lane32 v i <<< s :=
  lane32_simdMap1_32 _ v hi

@[simp] theorem lane64_simdShl64 (v : BitVec 128) (s : Nat) {i : Nat} (hi : i < 2) :
    lane64 (simdShl64 v s) i = lane64 v i <<< s :=
  lane64_simdMap1_64 _ v hi

@[simp] theorem lane8_simdUshr8 (v : BitVec 128) (s : Nat) {i : Nat} (hi : i < 16) :
    lane8 (simdUshr8 v s) i = lane8 v i >>> s :=
  lane8_simdMap1_8 _ v hi

@[simp] theorem lane16_simdUshr16 (v : BitVec 128) (s : Nat) {i : Nat} (hi : i < 8) :
    lane16 (simdUshr16 v s) i = lane16 v i >>> s :=
  lane16_simdMap1_16 _ v hi

@[simp] theorem lane32_simdUshr32 (v : BitVec 128) (s : Nat) {i : Nat} (hi : i < 4) :
    lane32 (simdUshr32 v s) i = lane32 v i >>> s :=
  lane32_simdMap1_32 _ v hi

@[simp] theorem lane64_simdUshr64 (v : BitVec 128) (s : Nat) {i : Nat} (hi : i < 2) :
    lane64 (simdUshr64 v s) i = lane64 v i >>> s :=
  lane64_simdMap1_64 _ v hi

@[simp] theorem lane8_simdSshr8 (v : BitVec 128) (s : Nat) {i : Nat} (hi : i < 16) :
    lane8 (simdSshr8 v s) i = (lane8 v i).sshiftRight s :=
  lane8_simdMap1_8 _ v hi

@[simp] theorem lane16_simdSshr16 (v : BitVec 128) (s : Nat) {i : Nat} (hi : i < 8) :
    lane16 (simdSshr16 v s) i = (lane16 v i).sshiftRight s :=
  lane16_simdMap1_16 _ v hi

@[simp] theorem lane32_simdSshr32 (v : BitVec 128) (s : Nat) {i : Nat} (hi : i < 4) :
    lane32 (simdSshr32 v s) i = (lane32 v i).sshiftRight s :=
  lane32_simdMap1_32 _ v hi

@[simp] theorem lane64_simdSshr64 (v : BitVec 128) (s : Nat) {i : Nat} (hi : i < 2) :
    lane64 (simdSshr64 v s) i = (lane64 v i).sshiftRight s :=
  lane64_simdMap1_64 _ v hi

theorem toInt_sshiftRight_eq_ediv {w : Nat} (x : BitVec w) (s : Nat) :
    (x.sshiftRight s).toInt = x.toInt / (2 ^ s : Int) := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  rfl

@[simp] theorem sLane8_simdSshr8 (v : BitVec 128) (s : Nat) {i : Nat} (hi : i < 16) :
    sLane8 (simdSshr8 v s) i = sLane8 v i / (2 ^ s : Int) := by
  simp only [sLane8, lane8_simdSshr8 v s hi, toInt_sshiftRight_eq_ediv]

@[simp] theorem sLane16_simdSshr16 (v : BitVec 128) (s : Nat) {i : Nat} (hi : i < 8) :
    sLane16 (simdSshr16 v s) i = sLane16 v i / (2 ^ s : Int) := by
  simp only [sLane16, lane16_simdSshr16 v s hi, toInt_sshiftRight_eq_ediv]

@[simp] theorem sLane32_simdSshr32 (v : BitVec 128) (s : Nat) {i : Nat} (hi : i < 4) :
    sLane32 (simdSshr32 v s) i = sLane32 v i / (2 ^ s : Int) := by
  simp only [sLane32, lane32_simdSshr32 v s hi, toInt_sshiftRight_eq_ediv]

@[simp] theorem sLane64_simdSshr64 (v : BitVec 128) (s : Nat) {i : Nat} (hi : i < 2) :
    sLane64 (simdSshr64 v s) i = sLane64 v i / (2 ^ s : Int) := by
  simp only [sLane64, lane64_simdSshr64 v s hi, toInt_sshiftRight_eq_ediv]


end AtomSep.Pure
