/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module


/-!
# Pure Bit-Vector Width-Cast & `ofNat` Arithmetic (`ProofLib.Pure.BitOps.Arith`)

- **Layer / Role**: Untrusted pure proof library (`ProofLib.Pure`, `Init` only, enforced by
  `pure-import-boundary`).
- **Purpose**: Lightweight 8/16/32/64-bit truncation/zero-extension round-trips (`trunc8_zext64`,
  `trunc16_zext64`, `trunc8_zext32`, `trunc32_zext64`, `trunc32_ofNat64`, `mov_w_orr_wzr_eq`) and
  64-bit `BitVec.ofNat` offset arithmetic (`bv64_add_ofNat`, `bv64_sub_ofNat`, `bv64_ofNat_sub`).
-/

public section

set_option autoImplicit false

namespace AtomSep.Pure

/-! ## 8/16/32/64-Bit Width Casts -/

/-- Truncating a zero-extended 8-bit byte back to 8 bits recovers the original byte. -/
@[simp] theorem trunc8_zext64 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- Truncating a zero-extended 16-bit halfword back to 16 bits recovers the original halfword. -/
@[simp] theorem trunc16_zext64 (w : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 w) = w := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- Truncating a zero-extended 8-bit byte from 32 bits back to 8 bits recovers the original byte. -/
@[simp] theorem trunc8_zext32 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 b) = b := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- Truncating a zero-extended 32-bit word back to 32 bits recovers the original word. -/
theorem trunc32_zext64 (w : BitVec 32) :
    (w.zeroExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- Truncating `BitVec.ofNat 64 n` to 32 bits yields `BitVec.ofNat 32 n`. -/
theorem trunc32_ofNat64 (n : Nat) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n :=
  BitVec.setWidth_ofNat_of_le (by omega) n

/-- AArch64 `MOV Wd, Wm` (`ORR Wd, WZR, Wm`) simplifies to zero-extending the low 32 bits of `v`. -/
theorem mov_w_orr_wzr_eq (v : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
         BitVec.zeroExtend 64 (BitVec.truncate 32 v))) =
    BitVec.zeroExtend 64 (v.truncate 32) := by
  have hz : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := rfl
  rw [hz, BitVec.zero_or, trunc32_zext64]

/-! ## 64-Bit `BitVec.ofNat` Offset Arithmetic -/

/-- Re-associate two natural-number additions on a 64-bit bit-vector into a single `BitVec.ofNat 64` offset. -/
theorem bv64_add_ofNat (a : BitVec 64) (m n : Nat) :
    (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- Subtract two `BitVec.ofNat 64` values when `b ≤ a` (no `< 2 ^ 64` upper bound required). -/
theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have ha : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
  rw [ha, BitVec.add_sub_cancel]

/-- Alias for `bv64_sub_ofNat`: subtract two `BitVec.ofNat 64` values when `b ≤ a`. -/
theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) :=
  bv64_sub_ofNat hle

end AtomSep.Pure
