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
# Pure 128-Bit SIMD Permutes, Table Lookup, `REV64`, & `EXT` (`ProofLib.Pure.SimdLanes.Permute`)

- **Layer / Role**: Untrusted pure proof library (`ProofLib.Pure`, enforced by
  `pure-import-boundary`).
- **Purpose**: `ZIP1`/`ZIP2`/`UZP1`/`UZP2`/`TRN1`/`TRN2` vector permutes and 16-bit inverses,
  byte table lookups (`TBL`/`TBX`), `REV64` in-doubleword reversals, and `EXT` byte-pair extraction.
-/

public section

namespace AtomSep.Pure

/-! ## Vector Permutes (`ZIP1`, `ZIP2`, `UZP1`, `UZP2`, `TRN1`, `TRN2`) -/

/-- Interleave low-half 8-bit lanes (`ZIP1 Vd.16B, Vn.16B, Vm.16B`). -/
@[expose] def simdZip1_8 (u v : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i => if i % 2 = 0 then lane8 u (i / 2) else lane8 v (i / 2))

/-- Interleave low-half 16-bit lanes (`ZIP1 Vd.8H, Vn.8H, Vm.8H`). -/
@[expose] def simdZip1_16 (u v : BitVec 128) : BitVec 128 :=
  ofFn16 (fun i => if i % 2 = 0 then lane16 u (i / 2) else lane16 v (i / 2))

/-- Interleave low-half 32-bit lanes (`ZIP1 Vd.4S, Vn.4S, Vm.4S`). -/
@[expose] def simdZip1_32 (u v : BitVec 128) : BitVec 128 :=
  ofFn32 (fun i => if i % 2 = 0 then lane32 u (i / 2) else lane32 v (i / 2))

/-- Interleave low-half 64-bit lanes (`ZIP1 Vd.2D, Vn.2D, Vm.2D`). -/
@[expose] def simdZip1_64 (u v : BitVec 128) : BitVec 128 :=
  ofFn64 (fun i => if i % 2 = 0 then lane64 u (i / 2) else lane64 v (i / 2))

/-- Interleave high-half 8-bit lanes (`ZIP2 Vd.16B, Vn.16B, Vm.16B`). -/
@[expose] def simdZip2_8 (u v : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i => if i % 2 = 0 then lane8 u (8 + i / 2) else lane8 v (8 + i / 2))

/-- Interleave high-half 16-bit lanes (`ZIP2 Vd.8H, Vn.8H, Vm.8H`). -/
@[expose] def simdZip2_16 (u v : BitVec 128) : BitVec 128 :=
  ofFn16 (fun i => if i % 2 = 0 then lane16 u (4 + i / 2) else lane16 v (4 + i / 2))

/-- Interleave high-half 32-bit lanes (`ZIP2 Vd.4S, Vn.4S, Vm.4S`). -/
@[expose] def simdZip2_32 (u v : BitVec 128) : BitVec 128 :=
  ofFn32 (fun i => if i % 2 = 0 then lane32 u (2 + i / 2) else lane32 v (2 + i / 2))

/-- Interleave high-half 64-bit lanes (`ZIP2 Vd.2D, Vn.2D, Vm.2D`). -/
@[expose] def simdZip2_64 (u v : BitVec 128) : BitVec 128 :=
  ofFn64 (fun i => if i % 2 = 0 then lane64 u (1 + i / 2) else lane64 v (1 + i / 2))

/-- Deinterleave even-indexed 8-bit lanes (`UZP1 Vd.16B, Vn.16B, Vm.16B`). -/
@[expose] def simdUzp1_8 (u v : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i => if i < 8 then lane8 u (2 * i) else lane8 v (2 * (i - 8)))

/-- Deinterleave even-indexed 16-bit lanes (`UZP1 Vd.8H, Vn.8H, Vm.8H`). -/
@[expose] def simdUzp1_16 (u v : BitVec 128) : BitVec 128 :=
  ofFn16 (fun i => if i < 4 then lane16 u (2 * i) else lane16 v (2 * (i - 4)))

/-- Deinterleave even-indexed 32-bit lanes (`UZP1 Vd.4S, Vn.4S, Vm.4S`). -/
@[expose] def simdUzp1_32 (u v : BitVec 128) : BitVec 128 :=
  ofFn32 (fun i => if i < 2 then lane32 u (2 * i) else lane32 v (2 * (i - 2)))

/-- Deinterleave even-indexed 64-bit lanes (`UZP1 Vd.2D, Vn.2D, Vm.2D`). -/
@[expose] def simdUzp1_64 (u v : BitVec 128) : BitVec 128 :=
  ofFn64 (fun i => if i < 1 then lane64 u (2 * i) else lane64 v (2 * (i - 1)))

/-- Deinterleave odd-indexed 8-bit lanes (`UZP2 Vd.16B, Vn.16B, Vm.16B`). -/
@[expose] def simdUzp2_8 (u v : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i => if i < 8 then lane8 u (2 * i + 1) else lane8 v (2 * (i - 8) + 1))

/-- Deinterleave odd-indexed 16-bit lanes (`UZP2 Vd.8H, Vn.8H, Vm.8H`). -/
@[expose] def simdUzp2_16 (u v : BitVec 128) : BitVec 128 :=
  ofFn16 (fun i => if i < 4 then lane16 u (2 * i + 1) else lane16 v (2 * (i - 4) + 1))

/-- Deinterleave odd-indexed 32-bit lanes (`UZP2 Vd.4S, Vn.4S, Vm.4S`). -/
@[expose] def simdUzp2_32 (u v : BitVec 128) : BitVec 128 :=
  ofFn32 (fun i => if i < 2 then lane32 u (2 * i + 1) else lane32 v (2 * (i - 2) + 1))

/-- Deinterleave odd-indexed 64-bit lanes (`UZP2 Vd.2D, Vn.2D, Vm.2D`). -/
@[expose] def simdUzp2_64 (u v : BitVec 128) : BitVec 128 :=
  ofFn64 (fun i => if i < 1 then lane64 u (2 * i + 1) else lane64 v (2 * (i - 1) + 1))

/-- Transpose even-indexed 8-bit lane pairs (`TRN1 Vd.16B, Vn.16B, Vm.16B`). -/
@[expose] def simdTrn1_8 (u v : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i => if i % 2 = 0 then lane8 u i else lane8 v (i - 1))

/-- Transpose even-indexed 16-bit lane pairs (`TRN1 Vd.8H, Vn.8H, Vm.8H`). -/
@[expose] def simdTrn1_16 (u v : BitVec 128) : BitVec 128 :=
  ofFn16 (fun i => if i % 2 = 0 then lane16 u i else lane16 v (i - 1))

/-- Transpose even-indexed 32-bit lane pairs (`TRN1 Vd.4S, Vn.4S, Vm.4S`). -/
@[expose] def simdTrn1_32 (u v : BitVec 128) : BitVec 128 :=
  ofFn32 (fun i => if i % 2 = 0 then lane32 u i else lane32 v (i - 1))

/-- Transpose even-indexed 64-bit lane pairs (`TRN1 Vd.2D, Vn.2D, Vm.2D`). -/
@[expose] def simdTrn1_64 (u v : BitVec 128) : BitVec 128 :=
  ofFn64 (fun i => if i % 2 = 0 then lane64 u i else lane64 v (i - 1))

/-- Transpose odd-indexed 8-bit lane pairs (`TRN2 Vd.16B, Vn.16B, Vm.16B`). -/
@[expose] def simdTrn2_8 (u v : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i => if i % 2 = 0 then lane8 u (i + 1) else lane8 v i)

/-- Transpose odd-indexed 16-bit lane pairs (`TRN2 Vd.8H, Vn.8H, Vm.8H`). -/
@[expose] def simdTrn2_16 (u v : BitVec 128) : BitVec 128 :=
  ofFn16 (fun i => if i % 2 = 0 then lane16 u (i + 1) else lane16 v i)

/-- Transpose odd-indexed 32-bit lane pairs (`TRN2 Vd.4S, Vn.4S, Vm.4S`). -/
@[expose] def simdTrn2_32 (u v : BitVec 128) : BitVec 128 :=
  ofFn32 (fun i => if i % 2 = 0 then lane32 u (i + 1) else lane32 v i)

/-- Transpose odd-indexed 64-bit lane pairs (`TRN2 Vd.2D, Vn.2D, Vm.2D`). -/
@[expose] def simdTrn2_64 (u v : BitVec 128) : BitVec 128 :=
  ofFn64 (fun i => if i % 2 = 0 then lane64 u (i + 1) else lane64 v i)

@[simp] theorem lane8_zip1 (u v : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdZip1_8 u v) i = if i % 2 = 0 then lane8 u (i / 2) else lane8 v (i / 2) :=
  lane8_ofFn8 _ hi

@[simp] theorem lane16_zip1 (u v : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdZip1_16 u v) i = if i % 2 = 0 then lane16 u (i / 2) else lane16 v (i / 2) :=
  lane16_ofFn16 _ hi

@[simp] theorem lane32_zip1 (u v : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdZip1_32 u v) i = if i % 2 = 0 then lane32 u (i / 2) else lane32 v (i / 2) :=
  lane32_ofFn32 _ hi

@[simp] theorem lane64_zip1 (u v : BitVec 128) {i : Nat} (hi : i < 2) :
    lane64 (simdZip1_64 u v) i = if i % 2 = 0 then lane64 u (i / 2) else lane64 v (i / 2) :=
  lane64_ofFn64 _ hi

@[simp] theorem lane8_zip2 (u v : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdZip2_8 u v) i = if i % 2 = 0 then lane8 u (8 + i / 2) else lane8 v (8 + i / 2) :=
  lane8_ofFn8 _ hi

@[simp] theorem lane16_zip2 (u v : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdZip2_16 u v) i = if i % 2 = 0 then lane16 u (4 + i / 2) else lane16 v (4 + i / 2) :=
  lane16_ofFn16 _ hi

@[simp] theorem lane32_zip2 (u v : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdZip2_32 u v) i = if i % 2 = 0 then lane32 u (2 + i / 2) else lane32 v (2 + i / 2) :=
  lane32_ofFn32 _ hi

@[simp] theorem lane64_zip2 (u v : BitVec 128) {i : Nat} (hi : i < 2) :
    lane64 (simdZip2_64 u v) i = if i % 2 = 0 then lane64 u (1 + i / 2) else lane64 v (1 + i / 2) :=
  lane64_ofFn64 _ hi

@[simp] theorem lane8_uzp1 (u v : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdUzp1_8 u v) i = if i < 8 then lane8 u (2 * i) else lane8 v (2 * (i - 8)) :=
  lane8_ofFn8 _ hi

@[simp] theorem lane16_uzp1 (u v : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdUzp1_16 u v) i = if i < 4 then lane16 u (2 * i) else lane16 v (2 * (i - 4)) :=
  lane16_ofFn16 _ hi

@[simp] theorem lane32_uzp1 (u v : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdUzp1_32 u v) i = if i < 2 then lane32 u (2 * i) else lane32 v (2 * (i - 2)) :=
  lane32_ofFn32 _ hi

@[simp] theorem lane64_uzp1 (u v : BitVec 128) {i : Nat} (hi : i < 2) :
    lane64 (simdUzp1_64 u v) i = if i < 1 then lane64 u (2 * i) else lane64 v (2 * (i - 1)) :=
  lane64_ofFn64 _ hi

@[simp] theorem lane8_uzp2 (u v : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdUzp2_8 u v) i =
      if i < 8 then lane8 u (2 * i + 1) else lane8 v (2 * (i - 8) + 1) :=
  lane8_ofFn8 _ hi

@[simp] theorem lane16_uzp2 (u v : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdUzp2_16 u v) i =
      if i < 4 then lane16 u (2 * i + 1) else lane16 v (2 * (i - 4) + 1) :=
  lane16_ofFn16 _ hi

@[simp] theorem lane32_uzp2 (u v : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdUzp2_32 u v) i =
      if i < 2 then lane32 u (2 * i + 1) else lane32 v (2 * (i - 2) + 1) :=
  lane32_ofFn32 _ hi

@[simp] theorem lane64_uzp2 (u v : BitVec 128) {i : Nat} (hi : i < 2) :
    lane64 (simdUzp2_64 u v) i =
      if i < 1 then lane64 u (2 * i + 1) else lane64 v (2 * (i - 1) + 1) :=
  lane64_ofFn64 _ hi

@[simp] theorem lane8_trn1 (u v : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdTrn1_8 u v) i = if i % 2 = 0 then lane8 u i else lane8 v (i - 1) :=
  lane8_ofFn8 _ hi

@[simp] theorem lane16_trn1 (u v : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdTrn1_16 u v) i = if i % 2 = 0 then lane16 u i else lane16 v (i - 1) :=
  lane16_ofFn16 _ hi

@[simp] theorem lane32_trn1 (u v : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdTrn1_32 u v) i = if i % 2 = 0 then lane32 u i else lane32 v (i - 1) :=
  lane32_ofFn32 _ hi

@[simp] theorem lane64_trn1 (u v : BitVec 128) {i : Nat} (hi : i < 2) :
    lane64 (simdTrn1_64 u v) i = if i % 2 = 0 then lane64 u i else lane64 v (i - 1) :=
  lane64_ofFn64 _ hi

@[simp] theorem lane8_trn2 (u v : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdTrn2_8 u v) i = if i % 2 = 0 then lane8 u (i + 1) else lane8 v i :=
  lane8_ofFn8 _ hi

@[simp] theorem lane16_trn2 (u v : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdTrn2_16 u v) i = if i % 2 = 0 then lane16 u (i + 1) else lane16 v i :=
  lane16_ofFn16 _ hi

@[simp] theorem lane32_trn2 (u v : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdTrn2_32 u v) i = if i % 2 = 0 then lane32 u (i + 1) else lane32 v i :=
  lane32_ofFn32 _ hi

@[simp] theorem lane64_trn2 (u v : BitVec 128) {i : Nat} (hi : i < 2) :
    lane64 (simdTrn2_64 u v) i = if i % 2 = 0 then lane64 u (i + 1) else lane64 v i :=
  lane64_ofFn64 _ hi

/-! ### `ZIP` / `UZP` Inverse Identities -/

@[simp] theorem simdUzp1_16_zip1_zip2 (u v : BitVec 128) :
    simdUzp1_16 (simdZip1_16 u v) (simdZip2_16 u v) = u := by
  apply eq_of_lane16_eq
  intro i hi
  by_cases h4 : i < 4
  · have h2 : 2 * i < 8 := by omega
    simp [hi, h4, h2]
  · have h2 : 2 * (i - 4) < 8 := by omega
    have hsub : 4 + (i - 4) = i := by omega
    simp [hi, h4, h2, hsub]

@[simp] theorem simdUzp2_16_zip1_zip2 (u v : BitVec 128) :
    simdUzp2_16 (simdZip1_16 u v) (simdZip2_16 u v) = v := by
  apply eq_of_lane16_eq
  intro i hi
  by_cases h4 : i < 4
  · have h2 : 2 * i + 1 < 8 := by omega
    have hdiv : (2 * i + 1) / 2 = i := by omega
    simp [hi, h4, h2, hdiv]
  · have h2 : 2 * (i - 4) + 1 < 8 := by omega
    have hdiv : 4 + (2 * (i - 4) + 1) / 2 = i := by omega
    simp [hi, h4, h2, hdiv]

@[simp] theorem simdZip1_16_uzp1_uzp2 (u v : BitVec 128) :
    simdZip1_16 (simdUzp1_16 u v) (simdUzp2_16 u v) = u := by
  apply eq_of_lane16_eq
  intro i hi
  have hd8 : i / 2 < 8 := by omega
  have hd4 : i / 2 < 4 := by omega
  by_cases hev : i % 2 = 0
  · have hmul : 2 * (i / 2) = i := by omega
    simp [hi, hd8, hd4, hev, hmul]
  · have hmul : 2 * (i / 2) + 1 = i := by omega
    simp [hi, hd8, hd4, hev, hmul]

@[simp] theorem simdZip2_16_uzp1_uzp2 (u v : BitVec 128) :
    simdZip2_16 (simdUzp1_16 u v) (simdUzp2_16 u v) = v := by
  apply eq_of_lane16_eq
  intro i hi
  have hd8 : 4 + i / 2 < 8 := by omega
  have hnd4 : ¬ (4 + i / 2 < 4) := by omega
  have hsub : 4 + i / 2 - 4 = i / 2 := by omega
  by_cases hev : i % 2 = 0
  · have hmul : 2 * (i / 2) = i := by omega
    simp [hi, hd8, hnd4, hsub, hev, hmul]
  · have hmul : 2 * (i / 2) + 1 = i := by omega
    simp [hi, hd8, hnd4, hsub, hev, hmul]

/-! ## Byte Table Lookup (`TBL` / `TBX`), `REV64`, and `EXT` -/

/-- 1-register byte table lookup (`TBL Vd.16B, {Vn.16B}, Vm.16B`); indices `≥ 16` yield `0#8`. -/
@[expose] def simdTbl1 (tbl idx : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i =>
    let k := (lane8 idx i).toNat
    if k < 16 then lane8 tbl k else 0#8)

/-- 2-register byte table lookup (`TBL Vd.16B, {Vn.16B, Vn+1.16B}, Vm.16B`); indices `≥ 32` yield `0#8`. -/
@[expose] def simdTbl2 (t0 t1 idx : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i =>
    let k := (lane8 idx i).toNat
    if k < 16 then lane8 t0 k
    else if k < 32 then lane8 t1 (k - 16)
    else 0#8)

/-- 3-register byte table lookup (`TBL Vd.16B, {Vn..Vn+2.16B}, Vm.16B`); indices `≥ 48` yield `0#8`. -/
@[expose] def simdTbl3 (t0 t1 t2 idx : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i =>
    let k := (lane8 idx i).toNat
    if k < 16 then lane8 t0 k
    else if k < 32 then lane8 t1 (k - 16)
    else if k < 48 then lane8 t2 (k - 32)
    else 0#8)

/-- 4-register byte table lookup (`TBL Vd.16B, {Vn..Vn+3.16B}, Vm.16B`); indices `≥ 64` yield `0#8`. -/
@[expose] def simdTbl4 (t0 t1 t2 t3 idx : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i =>
    let k := (lane8 idx i).toNat
    if k < 16 then lane8 t0 k
    else if k < 32 then lane8 t1 (k - 16)
    else if k < 48 then lane8 t2 (k - 32)
    else if k < 64 then lane8 t3 (k - 48)
    else 0#8)

/-- 1-register byte table lookup with destination merge (`TBX Vd.16B, {Vn.16B}, Vm.16B`);
    indices `≥ 16` preserve `lane8 vd i`. -/
@[expose] def simdTbx1 (vd tbl idx : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i =>
    let k := (lane8 idx i).toNat
    if k < 16 then lane8 tbl k else lane8 vd i)

/-- 2-register byte table lookup with destination merge (`TBX Vd.16B, {Vn, Vn+1}, Vm.16B`). -/
@[expose] def simdTbx2 (vd t0 t1 idx : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i =>
    let k := (lane8 idx i).toNat
    if k < 16 then lane8 t0 k
    else if k < 32 then lane8 t1 (k - 16)
    else lane8 vd i)

/-- 3-register byte table lookup with destination merge (`TBX Vd.16B, {Vn..Vn+2}, Vm.16B`). -/
@[expose] def simdTbx3 (vd t0 t1 t2 idx : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i =>
    let k := (lane8 idx i).toNat
    if k < 16 then lane8 t0 k
    else if k < 32 then lane8 t1 (k - 16)
    else if k < 48 then lane8 t2 (k - 32)
    else lane8 vd i)

/-- 4-register byte table lookup with destination merge (`TBX Vd.16B, {Vn..Vn+3}, Vm.16B`). -/
@[expose] def simdTbx4 (vd t0 t1 t2 t3 idx : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i =>
    let k := (lane8 idx i).toNat
    if k < 16 then lane8 t0 k
    else if k < 32 then lane8 t1 (k - 16)
    else if k < 48 then lane8 t2 (k - 32)
    else if k < 64 then lane8 t3 (k - 48)
    else lane8 vd i)

@[simp] theorem lane8_tbl1 (tbl idx : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdTbl1 tbl idx) i =
      if (lane8 idx i).toNat < 16 then lane8 tbl (lane8 idx i).toNat else 0#8 :=
  lane8_ofFn8 _ hi

@[simp] theorem lane8_tbl2 (t0 t1 idx : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdTbl2 t0 t1 idx) i =
      let k := (lane8 idx i).toNat
      if k < 16 then lane8 t0 k
      else if k < 32 then lane8 t1 (k - 16)
      else 0#8 :=
  lane8_ofFn8 _ hi

@[simp] theorem lane8_tbl3 (t0 t1 t2 idx : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdTbl3 t0 t1 t2 idx) i =
      let k := (lane8 idx i).toNat
      if k < 16 then lane8 t0 k
      else if k < 32 then lane8 t1 (k - 16)
      else if k < 48 then lane8 t2 (k - 32)
      else 0#8 :=
  lane8_ofFn8 _ hi

@[simp] theorem lane8_tbl4 (t0 t1 t2 t3 idx : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdTbl4 t0 t1 t2 t3 idx) i =
      let k := (lane8 idx i).toNat
      if k < 16 then lane8 t0 k
      else if k < 32 then lane8 t1 (k - 16)
      else if k < 48 then lane8 t2 (k - 32)
      else if k < 64 then lane8 t3 (k - 48)
      else 0#8 :=
  lane8_ofFn8 _ hi

@[simp] theorem lane8_tbx1 (vd tbl idx : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdTbx1 vd tbl idx) i =
      if (lane8 idx i).toNat < 16 then lane8 tbl (lane8 idx i).toNat else lane8 vd i :=
  lane8_ofFn8 _ hi

@[simp] theorem lane8_tbx2 (vd t0 t1 idx : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdTbx2 vd t0 t1 idx) i =
      let k := (lane8 idx i).toNat
      if k < 16 then lane8 t0 k
      else if k < 32 then lane8 t1 (k - 16)
      else lane8 vd i :=
  lane8_ofFn8 _ hi

@[simp] theorem lane8_tbx3 (vd t0 t1 t2 idx : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdTbx3 vd t0 t1 t2 idx) i =
      let k := (lane8 idx i).toNat
      if k < 16 then lane8 t0 k
      else if k < 32 then lane8 t1 (k - 16)
      else if k < 48 then lane8 t2 (k - 32)
      else lane8 vd i :=
  lane8_ofFn8 _ hi

@[simp] theorem lane8_tbx4 (vd t0 t1 t2 t3 idx : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdTbx4 vd t0 t1 t2 t3 idx) i =
      let k := (lane8 idx i).toNat
      if k < 16 then lane8 t0 k
      else if k < 32 then lane8 t1 (k - 16)
      else if k < 48 then lane8 t2 (k - 32)
      else if k < 64 then lane8 t3 (k - 48)
      else lane8 vd i :=
  lane8_ofFn8 _ hi

/-- Reverse 8-bit lanes within each 64-bit doubleword (`REV64 Vd.16B, Vn.16B`). -/
@[expose] def simdRev64_8 (v : BitVec 128) : BitVec 128 :=
  ofFn8 (fun i => lane8 v (if i < 8 then 7 - i else 23 - i))

/-- Reverse 16-bit lanes within each 64-bit doubleword (`REV64 Vd.8H, Vn.8H`). -/
@[expose] def simdRev64_16 (v : BitVec 128) : BitVec 128 :=
  ofFn16 (fun i => lane16 v (if i < 4 then 3 - i else 11 - i))

/-- Reverse 32-bit lanes within each 64-bit doubleword (`REV64 Vd.4S, Vn.4S`). -/
@[expose] def simdRev64_32 (v : BitVec 128) : BitVec 128 :=
  ofFn32 (fun i => lane32 v (if i < 2 then 1 - i else 5 - i))

@[simp] theorem lane8_simdRev64_8 (v : BitVec 128) {i : Nat} (hi : i < 16) :
    lane8 (simdRev64_8 v) i = lane8 v (if i < 8 then 7 - i else 23 - i) :=
  lane8_ofFn8 _ hi

@[simp] theorem lane16_simdRev64_16 (v : BitVec 128) {i : Nat} (hi : i < 8) :
    lane16 (simdRev64_16 v) i = lane16 v (if i < 4 then 3 - i else 11 - i) :=
  lane16_ofFn16 _ hi

@[simp] theorem lane32_simdRev64_32 (v : BitVec 128) {i : Nat} (hi : i < 4) :
    lane32 (simdRev64_32 v) i = lane32 v (if i < 2 then 1 - i else 5 - i) :=
  lane32_ofFn32 _ hi

@[simp] theorem simdRev64_8_involutive (v : BitVec 128) :
    simdRev64_8 (simdRev64_8 v) = v := by
  apply eq_of_lane8_eq
  intro i hi
  by_cases h8 : i < 8
  · have hsub16 : 7 - i < 16 := by omega
    have hsub8 : 7 - i < 8 := by omega
    have hinv : 7 - (7 - i) = i := by omega
    simp [hi, h8, hsub16, hsub8, hinv]
  · have hsub16 : 23 - i < 16 := by omega
    have hnsub8 : ¬ (23 - i < 8) := by omega
    have hinv : 23 - (23 - i) = i := by omega
    simp [hi, h8, hsub16, hnsub8, hinv]

@[simp] theorem simdRev64_16_involutive (v : BitVec 128) :
    simdRev64_16 (simdRev64_16 v) = v := by
  apply eq_of_lane16_eq
  intro i hi
  by_cases h4 : i < 4
  · have hsub8 : 3 - i < 8 := by omega
    have hsub4 : 3 - i < 4 := by omega
    have hinv : 3 - (3 - i) = i := by omega
    simp [hi, h4, hsub8, hsub4, hinv]
  · have hsub8 : 11 - i < 8 := by omega
    have hnsub4 : ¬ (11 - i < 4) := by omega
    have hinv : 11 - (11 - i) = i := by omega
    simp [hi, h4, hsub8, hnsub4, hinv]

@[simp] theorem simdRev64_32_involutive (v : BitVec 128) :
    simdRev64_32 (simdRev64_32 v) = v := by
  apply eq_of_lane32_eq
  intro i hi
  by_cases h2 : i < 2
  · have hsub4 : 1 - i < 4 := by omega
    have hsub2 : 1 - i < 2 := by omega
    have hinv : 1 - (1 - i) = i := by omega
    simp [hi, h2, hsub4, hsub2, hinv]
  · have hsub4 : 5 - i < 4 := by omega
    have hnsub2 : ¬ (5 - i < 2) := by omega
    have hinv : 5 - (5 - i) = i := by omega
    simp [hi, h2, hsub4, hnsub2, hinv]

/-- Extract a 128-bit window at byte offset `imm` from `v ++ u` (`EXT Vd.16B, Vn.16B, Vm.16B, #imm`). -/
@[expose] def simdExt (u v : BitVec 128) (imm : Nat) : BitVec 128 :=
  ((v ++ u) >>> (imm * 8)).setWidth 128

@[simp] theorem lane8_simdExt (u v : BitVec 128) (imm : Nat) {i : Nat} (hi : i < 16) :
    lane8 (simdExt u v imm) i =
      if i + imm < 16 then lane8 u (i + imm) else lane8 v (i + imm - 16) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_lane8 _ i k hk]
  have hb : i * 8 + k < 128 := by omega
  simp only [simdExt, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and,
             BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  by_cases hlt : i + imm < 16
  · have h128 : imm * 8 + (i * 8 + k) < 128 := by omega
    have hidx : imm * 8 + (i * 8 + k) = (i + imm) * 8 + k := by omega
    simp only [hlt, h128, ↓reduceIte]
    rw [hidx, getLsbD_lane8 u (i + imm) k hk]
  · have hn128 : ¬ (imm * 8 + (i * 8 + k) < 128) := by omega
    have hidx : imm * 8 + (i * 8 + k) - 128 = (i + imm - 16) * 8 + k := by omega
    simp only [hlt, hn128, ↓reduceIte]
    rw [hidx, getLsbD_lane8 v (i + imm - 16) k hk]


end AtomSep.Pure
