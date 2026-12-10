/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import ProofLib.BV.BitOpsEval

/-!
# Pure BitOps, Multi-Limb, & Scalar ISA Bridge Regression Tests (`ProofLib.Testing.BitOpsLimbsTests`)

- **Layer / Role**: Untrusted regression test suite (`ProofLib:Testing`, kernel-checked proofs
  only, standard axioms only).
- **Purpose**: Exercises `ProofLib.Pure.BitOps`, `ProofLib.Pure.Limbs`, and the generic scalar
  ISA-to-Pure bridges in `ProofLib.BV.BitOpsEval`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.BitOpsLimbsTests

open AtomSep.Pure
open AtomSep.BV

/-! ## 1. `BitOps`: Endianness, Byte-Swap, Rotations, SWAR Bit-Reversal, CT Primitives -/

theorem bitops_be_roundtrip (w32 : BitVec 32) (w64 : BitVec 64) (w128 : BitVec 128)
    (bs : List (BitVec 8)) (h : bs.length = 8) :
    word32OfBytesBE (beBytes32 w32) 0 = w32 ∧
    word64OfBytesBE (beBytes64 w64) 0 = w64 ∧
    word128OfBytesBE (beBytes128 w128) 0 = w128 ∧
    beBytes64 (word64OfBytesBE bs 0) = bs := by
  refine ⟨word32OfBytesBE_beBytes32 w32, word64OfBytesBE_beBytes64 w64,
    word128OfBytesBE_beBytes128 w128, ?_⟩
  have htake : bs.take 8 = bs := List.take_of_length_le (Nat.le_of_eq h)
  simpa [htake] using beBytes64_word64OfBytesBE (xs := bs) (off := 0) (by omega)

theorem bitops_bswap_and_endian_bridge (v32 : BitVec 32) (v64 : BitVec 64)
    (xs : List (BitVec 8)) (off : Nat) :
    bswap32 (bswap32 v32) = v32 ∧
    bswap64 (bswap64 v64) = v64 ∧
    Arm64.leBytes64 (bswap64 v64) = beBytes64 v64 ∧
    word64OfBytesBE xs off = bswap64 (Arm64.word64OfBytesLE xs off) :=
  ⟨bswap32_bswap32 v32, bswap64_bswap64 v64, leBytes64_bswap64 v64,
    word64OfBytesBE_eq_bswap64_le xs off⟩

theorem bitops_rotate_idioms (x32 : BitVec 32) (x64 : BitVec 64) :
    ((x32 <<< 13) ||| (x32 >>> 19)) = x32.rotateLeft 13 ∧
    ((x64 >>> 25) ||| (x64 <<< 39)) = x64.rotateRight 25 ∧
    ((x64 ++ x64) >>> 17).truncate 64 = x64.rotateRight 17 :=
  ⟨shl_or_ushr_eq_rotateLeft32 x32 (k := 13) (by omega) (by omega),
    ushr_or_shl_eq_rotateRight64 x64 (k := 25) (by omega) (by omega),
    extr_self_eq_rotateRight x64 (k := 17) (by omega)⟩

theorem bitops_swar_and_ct (x m a b : BitVec 64) :
    swarBitRev64 x = x.reverse ∧
    ctSelect m a b = ctSelectXor m a b ∧
    (let p := ctSwap m a b; ctSwap m p.1 p.2 = (a, b)) :=
  ⟨swarBitRev64_eq_reverse x, ctSelect_eq_ctSelectXor m a b, ctSwap_involutive m a b⟩

theorem bitops_arith_and_bytes_helpers (b8 : BitVec 8) (w16 : BitVec 16) (w32 : BitVec 32)
    (a q1 q0 : BitVec 64) (m n : Nat) (hle : n ≤ m) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b8) = b8 ∧
    BitVec.truncate 16 (BitVec.zeroExtend 64 w16) = w16 ∧
    BitVec.truncate 8 (BitVec.zeroExtend 32 b8) = b8 ∧
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
         BitVec.zeroExtend 64 (BitVec.truncate 32 q0))) =
      BitVec.zeroExtend 64 (q0.truncate 32) ∧
    (w32.zeroExtend 64).truncate 32 = w32 ∧
    (BitVec.ofNat 64 m).truncate 32 = BitVec.ofNat 32 m ∧
    (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) ∧
    BitVec.ofNat 64 m - BitVec.ofNat 64 n = BitVec.ofNat 64 (m - n) ∧
    BitVec.ofNat 64 m - BitVec.ofNat 64 n = BitVec.ofNat 64 (m - n) ∧
    Arm64.leBytes128 (q1 ++ q0) = Arm64.leBytes64 q0 ++ Arm64.leBytes64 q1 ∧
    (Arm64.leBytes32 w32).length = 4 ∧
    (Arm64.leBytes64 q0).length = 8 :=
  ⟨trunc8_zext64 b8, trunc16_zext64 w16, trunc8_zext32 b8, mov_w_orr_wzr_eq q0,
    trunc32_zext64 w32, trunc32_ofNat64 m, bv64_add_ofNat a m n,
    bv64_sub_ofNat hle, bv64_ofNat_sub hle, leBytes128_append64 q1 q0,
    leBytes32_len w32, leBytes64_len q0⟩

theorem bitops_arith_simp_roundtrips (b8 : BitVec 8) (w16 : BitVec 16) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b8) = b8 ∧
    BitVec.truncate 16 (BitVec.zeroExtend 64 w16) = w16 ∧
    BitVec.truncate 8 (BitVec.zeroExtend 32 b8) = b8 := by
  simp

/-! ## 2. `Limbs`: Carry/Borrow, Wide Mul, Magic/Barrett Div, Limb Chains, Unaligned BE -/

theorem limbs_single_word_ops (acc a b c : BitVec 64) (flag : Bool) :
    (adc64 a b flag).1.toNat + (adc64 a b flag).2.toNat * 2 ^ 64 =
      a.toNat + b.toNat + flag.toNat ∧
    (sbb64 a b flag).1.toNat + b.toNat + flag.toNat =
      a.toNat + (sbb64 a b flag).2.toNat * 2 ^ 64 ∧
    (umulh64 a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 ∧
    (macCarry64 acc a b c).1.toNat + (macCarry64 acc a b c).2.toNat * 2 ^ 64 =
      acc.toNat + a.toNat * b.toNat + c.toNat :=
  ⟨adc64_val a b flag, sbb64_val a b flag, umulh64_toNat a b, macCarry64_val acc a b c⟩

/-- Exact magic-multiplier division by `d = 136` over all 64-bit unsigned dividends. -/
theorem limbs_magic_div_136 (n : BitVec 64) :
    (umulh64 n 0xf0f0f0f0f0f0f0f1#64 >>> 7).toNat = n.toNat / 136 := by
  have hn := n.isLt
  have hm : (0xf0f0f0f0f0f0f0f1#64).toNat = 0xf0f0f0f0f0f0f0f1 := by
    simp [BitVec.toNat_ofNat]
  exact magicDiv_umulh64 n 0xf0f0f0f0f0f0f0f1#64 136 7 (by omega)
    (by rw [hm]; omega) (by rw [hm]; omega)

/-- Exact Barrett reduction modulo `d = 65521` for all `n ≤ 2 ^ 32`. -/
theorem limbs_barrett_65521 (n : Nat) (hn : n ≤ 2 ^ 32) :
    let q := (n * (2 ^ 32 / 65521)) / 2 ^ 32
    let r0 := n - q * 65521
    (if 65521 ≤ r0 then r0 - 65521 else r0) = n % 65521 :=
  barrettRed_of_div n 65521 32 (by omega) hn

theorem limbs_multiword_and_28byte_be (xs ys acc : List (BitVec 64))
    (hxy : xs.length = ys.length) (hax : acc.length = xs.length)
    (k carry : BitVec 64) (bs28 : List (BitVec 8)) (h28 : bs28.length = 28)
    (rs : List Nat) (rc : Nat) :
    limbs64Val (addLimbs64 xs ys false).1 +
        (addLimbs64 xs ys false).2.toNat * (2 ^ 64) ^ xs.length =
      limbs64Val xs + limbs64Val ys ∧
    limbs64Val (mulAddLimbs64 acc xs k carry).1 +
        (mulAddLimbs64 acc xs k carry).2.toNat * (2 ^ 64) ^ acc.length =
      limbs64Val acc + limbs64Val xs * k.toNat + carry.toNat ∧
    bytesBEOfNat 28 (natOfBytesBE bs28) = bs28 ∧
    limbsVal (2 ^ 51) (carryChainRadix 51 rs rc).1 +
        (carryChainRadix 51 rs rc).2 * (2 ^ 51) ^ rs.length =
      limbsVal (2 ^ 51) rs + rc := by
  refine ⟨by simpa using addLimbs64_val hxy false, mulAddLimbs64_val hax k carry, ?_,
    carryChainRadix_val 51 rs rc⟩
  simpa [h28] using bytesBEOfNat_natOfBytesBE bs28

/-! ## 3. `BV.BitOpsEval`: Scalar ISA-to-Pure Bridges -/

theorem bv_bitops_eval_bridges (a b : BitVec 64) (flag : Bool) :
    (Arm64.AddWithCarry64 a b flag).1.toNat +
        (Arm64.AddWithCarry64 a b flag).2.c.toNat * 2 ^ 64 =
      a.toNat + b.toNat + flag.toNat ∧
    (Arm64.AddWithCarry64 a (~~~b) (!flag)).1.toNat + b.toNat + flag.toNat =
      a.toNat + (!(Arm64.AddWithCarry64 a (~~~b) (!flag)).2.c).toNat * 2 ^ 64 ∧
    Arm64.rev64 a = bswap64 a ∧
    (Arm64.rev32_64 a).truncate 32 = bswap32 (a.truncate 32) ∧
    (Arm64.rev16_64 a).truncate 16 = bswap16 (a.truncate 16) ∧
    Arm64.reverseBits a = a.reverse :=
  ⟨addWithCarry64_val a b flag, addWithCarry64_sub_val a b flag, rev64_eq_bswap64 a,
    truncate32_rev32_64 a, truncate16_rev16_64 a, reverseBits_eq_reverse a⟩

end ProofLib.Testing.BitOpsLimbsTests
