/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.BV.BvSmt
public import ProofLib.BV.Flags
import ProofLib.BV.Solve

/-!
# End-to-End Proof-Producing `bv_smt` Test Suite (`ProofLib.Testing.BvSmtTest`)

Exercises the full Rust `bv-smt --proof --proof-format json` → hybrid zero-TCB Lean 4 proof
reconstructor pipeline (`BvSmt.lean`, `BvSmtLeaves.lean`, `BvSmtEncode.lean`, `BvSmtLemmas.lean`,
`CertCheck.lean`, `BitSliceCert.lean`, `KernelSat.lean`) across:
- F1–F9 BitVector + LIA + KnownBits + BitSlice + Bitwise + SWAR obligations,
- Hard theory-combination obligations (EUF congruence + `ite` + LIA branch-and-bound + BV-LIA),
- Default Tier 6 `bv_solve` integration without opt-in flags,
- Condition flag normalization (`AddWithCarry` / `PState` / `ConditionHolds`),
- `UInt8` / `UInt16` / `UInt32` / `UInt64`, collection lengths, `Fin.val`, `min`, `Int.natAbs` / `Int.toNat`,
- Real-world BV patterns (`signExtend` injectivity, multi-width casts, `extractLsb'`/`++`, `msb`/`getLsbD`/`extractLsb`, `cond`/`dite`, `Nat`-argument UF, n-ary `IntMul` Farkas),
- Negative `#guard_msgs` counterexample, lossy-abstraction, & missing-binary checks,
- Strict `#print axioms` checks confirming `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.BvSmtTest

/-! ## 1. F1 — Modular Pointer & Stack Arithmetic (`ModLin` + `LiaFarkas` + `Bv2Nat`) -/

theorem f1_sp_sub_nowrap (sp : BitVec 64)
    (_halign : sp.toNat % 16 = 0) (hlo : 64 ≤ sp.toNat) :
    (sp - 64#64).toNat = sp.toNat - 64 := by
  bv_smt

theorem f1_sub_add_offset_lt (base : BitVec 64) (len : BitVec 64)
    (h1 : len.toNat ≤ 4096) (h2 : base.toNat + 4096 < 2 ^ 64) :
    (base + len).toNat = base.toNat + len.toNat := by
  bv_smt

theorem f1_modlin_ring (x y : BitVec 64) :
    (x + y) - y = x := by
  bv_smt

/-! ## 2. F2 — Narrowing / Widening / Masking (`BitSlice`) -/

theorem f2_zext64_and_0xfff32 (x : BitVec 64) :
    ((x.truncate 32 &&& 0xfff#32).zeroExtend 64) = (x &&& 0xfff#64) := by
  bv_smt

theorem f2_setWidth32_and_ff (x : BitVec 64) :
    (x.setWidth 32 &&& 0xff#32).setWidth 64 = (x &&& 0xff#64) := by
  bv_smt

/-! ## 3. F3 — Shifts, Rotates, & Bit-Field Extraction (`BitSlice`) -/

theorem f3_and2_eq_asr1_and1 (x : BitVec 64) :
    ((x &&& 2#64) >>> 1) = ((x >>> 1) &&& 1#64) := by
  bv_smt

theorem f3_extr32_rotateRight_7 (x : BitVec 32) :
    (x.rotateRight 7).rotateLeft 7 = x := by
  bv_smt

/-! ## 4. F5 — Known-Bits Disjoint-OR, Alignment, & SWAR (`KnownBits` + `BvRewrite` + `BvBitblastLeaf`) -/

theorem f5_page_add_lo12 (base : BitVec 64) (off : BitVec 64)
    (halign : base.toNat % 4096 = 0) (hoff : off.toNat < 4096) :
    (base ||| (off &&& 0xfff#64)) = base + off := by
  bv_smt

theorem f5_orr_add_aligned (p : BitVec 64) (halign : p.toNat % 16 = 0) :
    (p ||| 8#64) = p + 8#64 := by
  bv_smt

theorem f5_align8_up (x : BitVec 64) (hbound : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~(7#64)).toNat = ((x.toNat + 7) / 8) * 8 := by
  bv_smt

theorem f5_and_add_or (x y : BitVec 64) :
    (x &&& y) + (x ||| y) = x + y := by
  bv_smt

theorem f5_mycroft_zero_byte (w : BitVec 64)
    (hb0 : w.extractLsb' 0 8 ≠ 0#8)
    (hb1 : w.extractLsb' 8 8 ≠ 0#8)
    (hb2 : w.extractLsb' 16 8 ≠ 0#8)
    (hb3 : w.extractLsb' 24 8 ≠ 0#8)
    (hb4 : w.extractLsb' 32 8 ≠ 0#8)
    (hb5 : w.extractLsb' 40 8 ≠ 0#8)
    (hb6 : w.extractLsb' 48 8 ≠ 0#8)
    (hb7 : w.extractLsb' 56 8 ≠ 0#8) :
    ((w - 0x0101010101010101#64) &&& ~~~w &&& 0x8080808080808080#64) = 0#64 := by
  bv_smt

/-! ## 5. F6 — Multi-Byte Pack / Unpack (`BitSlice`) -/

theorem f6_le32_or_shifts_eq_append (b0 b1 b2 b3 : BitVec 8) :
    (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) |||
     (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24)) =
    (b3 ++ b2 ++ b1 ++ b0) := by
  bv_smt

theorem f6_le32_roundtrip (x : BitVec 32) :
    let b0 := x.extractLsb' 0 8
    let b1 := x.extractLsb' 8 8
    let b2 := x.extractLsb' 16 8
    let b3 := x.extractLsb' 24 8
    (b3 ++ b2 ++ b1 ++ b0) = x := by
  bv_smt

/-! ## 6. F7 — Signed Comparisons & Sign Extension (`BvCmpBridge` + `Bv2NatSignExtSplit`) -/

theorem f7_zero_slt_ofNat64 (x : BitVec 64) (h1 : 0 < x.toNat) (h2 : x.toNat < 2 ^ 63) :
    BitVec.slt 0#64 x = true := by
  bv_smt

theorem f7_sext_nonneg (x : BitVec 32) (h : x.toNat < 2 ^ 31) :
    (x.signExtend 64).toNat = x.toNat := by
  bv_smt

/-! ## 7. F8 — Magic Reciprocal Division (`Bv2NatMulConst` + `IntDivModEuclid` + `LiaFarkas`) -/

theorem f8_magic_div100 (n : BitVec 32) (h : n.toNat < 1000) :
    (((n.zeroExtend 64 * (0x51eb851f#32).zeroExtend 64) >>> 37).truncate 32).toNat =
    n.toNat / 100 := by
  bv_smt

/-! ## 8. F9 — 128-Bit SIMD Uniform Bitwise Identity (`BitwiseEq` in `O(1)`!) -/

theorem f9_simd_bsl_xor (m a b : BitVec 128) :
    ((a &&& m) ||| (b &&& ~~~m)) = (b ^^^ ((a ^^^ b) &&& m)) := by
  bv_smt

/-! ## 9. Hard Theory-Combination Goals (EUF + `ite` + LIA B&B + BV-LIA) -/

theorem hard_orr_msb_toNat (x : BitVec 64) :
    (x ||| 0x8000000000000000#64).toNat =
    if x.toNat < 2 ^ 63 then x.toNat + 2 ^ 63 else x.toNat := by
  bv_smt

theorem hard_slide_step_val (v : BitVec 16) :
    ((if v.toNat < 32768 then 0#16 else v - 32768#16).toNat) =
    if v.toNat < 32768 then 0 else v.toNat - 32768 := by
  bv_smt

theorem hard_uf_ite_bv_lia (f : BitVec 64 → Int) (sp : BitVec 64) (y z : Int)
    (b : Prop) [Decidable b]
    (halign : sp.toNat % 16 = 0)
    (hf : f ((sp + 0x90#64) ||| 4#64) = y)
    (hz : z = if b then y + 1 else f (sp + 0x94#64) + 1) :
    z = y + 1 := by
  bv_smt

theorem hard_euf_congruence_chain (f : Int → Int) (a b c : Int)
    (h1 : a ≤ b) (h2 : b ≤ a) (h3 : b = c)
    (h4 : f (f a) ≠ f (f c)) : False := by
  bv_smt

theorem hard_lia_branch_and_bound (x y : Int)
    (h1 : 2 * x + 2 * y = 5) : False := by
  bv_smt

theorem hard_pop_lowest_bit32 (x : BitVec 32) (hne : x ≠ 0#32) :
    (x &&& (x - 1#32)) < x := by
  bv_smt

theorem tier6_bv_solve_uf_ite_bv_lia (f : BitVec 64 → Int) (sp : BitVec 64) (y z : Int)
    (b : Prop) [Decidable b]
    (halign : sp.toNat % 16 = 0)
    (hf : f ((sp + 0x90#64) ||| 4#64) = y)
    (hz : z = if b then y + 1 else f (sp + 0x94#64) + 1) :
    z = y + 1 := by
  bv_solve

/-! ## 10. Condition Flags (`AddWithCarry` / `PState` / `ConditionHolds`) -/

theorem flags_hi_addPState_ofNat_nowrap (pos k : Nat)
    (h : pos + k ≤ 2 ^ 64) :
    Arm64.ConditionHolds .HI
      (AtomSep.addPState (BitVec.ofNat 64 pos) (BitVec.ofNat 64 k)) = true → False := by
  bv_smt

theorem flags_hi_addPState_imm3 (x : BitVec 64)
    (h : x.toNat + 2 < 2 ^ 64) :
    Arm64.ConditionHolds .HI (AtomSep.addPState x 3#64) = false := by
  bv_smt

theorem flags_ge_addPState_one (x : BitVec 64) (hx : x.toNat < 2 ^ 63) :
    Arm64.ConditionHolds .GE (AtomSep.addPState x 1#64) = true := by
  bv_smt

theorem flags_vs_addPState_no_signed_overflow (x y : BitVec 64)
    (hlo : -(2 ^ 63 : Int) ≤ x.toInt + y.toInt)
    (hhi : x.toInt + y.toInt < (2 ^ 63 : Int)) :
    Arm64.ConditionHolds .VS (AtomSep.addPState x y) = false := by
  bv_smt

theorem flags_cc_subPState_iff (x y : BitVec 64) :
    (Arm64.ConditionHolds .CC (AtomSep.subPState x y) = true) ↔ x.toNat < y.toNat := by
  bv_smt

theorem flags_addWithCarry_fst_and_carry (x y : BitVec 64) :
    (AtomSep.AddWithCarry x y false).1 = x + y ∧
    ((AtomSep.AddWithCarry x y false).2.c = true ↔ 2 ^ 64 ≤ x.toNat + y.toNat) := by
  bv_smt

/-! ## 11. Fixed-Width Unsigned Integers (`UInt8` / `UInt16` / `UInt32` / `UInt64`) -/

theorem uint16_zext64_eq_ofNat (u16 : UInt16) :
    u16.toBitVec.zeroExtend 64 = BitVec.ofNat 64 u16.toNat := by
  bv_smt

theorem uint8_mask_or_toBitVec (b : UInt8) :
    ((b &&& 0x7F) ||| 0x40).toBitVec = (b.toBitVec &&& 0x7f#8) ||| 0x40#8 := by
  bv_smt

theorem uint64_add_one_gt (u : UInt64) (h : u.toNat < 2 ^ 64 - 1) :
    u + 1 > u := by
  bv_smt

theorem uint32_shr8_mask_ff_toNat (u : UInt32) :
    ((u >>> 8) &&& 0xFF).toNat = (u.toNat / 256) % 256 := by
  bv_smt

theorem uint64_shr8_mask_ff_toNat (u : UInt64) :
    ((u >>> 8) &&& 0xFF).toNat = (u.toNat / 256) % 256 := by
  bv_smt

theorem uint16_ofNat_append_bytes (b0 b1 : UInt8) :
    (UInt16.ofNat (b1.toNat * 256 + b0.toNat)).toBitVec = b1.toBitVec ++ b0.toBitVec := by
  bv_smt

/-! ## 12. Collection Lengths, `Fin`, `min`, `Int.natAbs`, & `Int.toNat` -/

theorem list_length_setWidth32 (xs : List UInt8) :
    (BitVec.ofNat 64 xs.length).setWidth 32 = BitVec.ofNat 32 xs.length := by
  bv_smt

theorem list_length_roundtrip_32_64 (xs : List UInt8) (h : xs.length < 2 ^ 32) :
    ((BitVec.ofNat 32 xs.length).setWidth 64).toNat = xs.length := by
  bv_smt

/-- Small-buffer length unpack from a shifted 8-bit tag byte. -/
theorem fin23_shift_mask_unpack (k : Fin 23) :
    ((BitVec.ofNat 8 (2 * k.val)).setWidth 64 >>> 1) = BitVec.ofNat 64 k.val := by
  bv_smt

theorem min_bv_array_bytearray_size (n : BitVec 64) (arr : Array UInt8) (ba : ByteArray)
    (h1 : n.toNat ≤ arr.size) (h2 : arr.size ≤ ba.size) :
    min n.toNat (min arr.size ba.size) = n.toNat := by
  bv_smt

theorem nat_min_bv_toNat_bound (x y : BitVec 64) (arr : Array Nat)
    (h : x.toNat ≤ arr.size) :
    Nat.min x.toNat y.toNat ≤ arr.size := by
  bv_smt

theorem int_toNat_eq_natAbs_of_nonneg (a : Int) (h : 0 ≤ a) :
    a.toNat = a.natAbs := by
  bv_smt

theorem int_natAbs_neg_bound (a : Int) (h1 : -100 ≤ a) (h2 : a ≤ 100) :
    a.natAbs ≤ 100 := by
  bv_smt

/-! ## 13. Real-World BV Patterns (`signExtend`, Casts, Bit-Slices, `cond`/`dite`, `Nat`-UF, Farkas) -/

/-- Sign-extension injectivity from 32 bits to 64 bits. -/
theorem sext32_to_64_injective (v1 v2 : BitVec 32)
    (h : v1.signExtend 64 = v2.signExtend 64) : v1 = v2 := by
  bv_smt

theorem ofNat_shr8_mask7f_eq_div256 (d : Nat) (h : d < 2 ^ 15) :
    ((BitVec.ofNat 64 d >>> 8) &&& 0x7f#64) = BitVec.ofNat 64 (d / 256) := by
  bv_smt

theorem ofNat_mask511_eq_mod512 (d : Nat) :
    (BitVec.ofNat 64 d &&& 511#64) = BitVec.ofNat 64 (d % 512) := by
  bv_smt

theorem zext64_shr2_mask3fff_trunc32 (w : BitVec 32) :
    ((w.zeroExtend 64 >>> 2) &&& 0x3fff#64).truncate 32 = (w >>> 2) &&& 0x3fff#32 := by
  bv_smt

theorem append_extractLsb'_32_32 (a b : BitVec 32) :
    (b ++ a).extractLsb' 0 32 = a ∧ (b ++ a).extractLsb' 32 32 = b := by
  bv_smt

theorem msb_iff_ge_pow63 (x : BitVec 64) :
    (x.msb = true) ↔ (2 ^ 63 ≤ x.toNat) := by
  bv_smt

theorem getLsbD0_iff_mod2 (x : BitVec 64) :
    (x.getLsbD 0 = true) ↔ (x.toNat % 2 = 1) := by
  bv_smt

theorem extractLsb_hi_lo_eq (x : BitVec 32) :
    x.extractLsb 15 8 = x.extractLsb' 8 8 := by
  bv_smt

theorem cond_dite_nat_uf_congr (g : Nat → BitVec 64) (a b : Nat) (flag : Bool)
    (hab : a = b) :
    (cond flag (dite (a < 10) (fun _ => g a) (fun _ => g b)) (g a)) = g b := by
  bv_smt

theorem nary_intMul_farkas (x y : Int) (h : 2 * (3 * x) + 6 * y = 7) : False := by
  bv_smt

/-! ## 14. Negative Tests (Falsifiable Goal, Lossy Abstraction, & Missing Binary) -/

/--
error: bv_smt: goal is falsifiable (SAT counterexample):
-/
#guard_msgs (substring := true) in
theorem neg_false_bv (x : BitVec 64) : x + 1#64 = x := by
  bv_smt

/--
error: bv_smt: unknown (goal contains abstracted terms; SAT model may be spurious)
-/
#guard_msgs in
theorem neg_lossy_abstraction (x : BitVec 64) :
    BitVec.udiv x 1#64 = x := by
  bv_smt

/--
error: bv_smt: configured `proofLib.bv.smtPath` does not exist: `/nonexistent/bv-smt-path`
-/
#guard_msgs in
set_option proofLib.bv.smtPath "/nonexistent/bv-smt-path" in
theorem neg_bad_path (x : BitVec 64) : x = x := by
  bv_smt

/-! ## 15. Strict Zero-TCB Axiom Verification (`[propext, Classical.choice, Quot.sound]` Only) -/

/--
info: 'ProofLib.Testing.BvSmtTest.f1_sp_sub_nowrap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms f1_sp_sub_nowrap

/--
info: 'ProofLib.Testing.BvSmtTest.f2_zext64_and_0xfff32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms f2_zext64_and_0xfff32

/--
info: 'ProofLib.Testing.BvSmtTest.f5_page_add_lo12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms f5_page_add_lo12

/--
info: 'ProofLib.Testing.BvSmtTest.f5_mycroft_zero_byte' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms f5_mycroft_zero_byte

/--
info: 'ProofLib.Testing.BvSmtTest.f8_magic_div100' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms f8_magic_div100

/--
info: 'ProofLib.Testing.BvSmtTest.f9_simd_bsl_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms f9_simd_bsl_xor

/--
info: 'ProofLib.Testing.BvSmtTest.hard_uf_ite_bv_lia' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hard_uf_ite_bv_lia

/--
info: 'ProofLib.Testing.BvSmtTest.hard_euf_congruence_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hard_euf_congruence_chain

/--
info: 'ProofLib.Testing.BvSmtTest.hard_lia_branch_and_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hard_lia_branch_and_bound

/--
info: 'ProofLib.Testing.BvSmtTest.tier6_bv_solve_uf_ite_bv_lia' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tier6_bv_solve_uf_ite_bv_lia

/--
info: 'ProofLib.Testing.BvSmtTest.flags_hi_addPState_ofNat_nowrap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms flags_hi_addPState_ofNat_nowrap

/--
info: 'ProofLib.Testing.BvSmtTest.flags_ge_addPState_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms flags_ge_addPState_one

/--
info: 'ProofLib.Testing.BvSmtTest.flags_vs_addPState_no_signed_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flags_vs_addPState_no_signed_overflow

/--
info: 'ProofLib.Testing.BvSmtTest.flags_cc_subPState_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms flags_cc_subPState_iff

/--
info: 'ProofLib.Testing.BvSmtTest.uint16_zext64_eq_ofNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms uint16_zext64_eq_ofNat

/--
info: 'ProofLib.Testing.BvSmtTest.uint64_add_one_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms uint64_add_one_gt

/--
info: 'ProofLib.Testing.BvSmtTest.list_length_roundtrip_32_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms list_length_roundtrip_32_64

/--
info: 'ProofLib.Testing.BvSmtTest.fin23_shift_mask_unpack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fin23_shift_mask_unpack

/--
info: 'ProofLib.Testing.BvSmtTest.sext32_to_64_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sext32_to_64_injective

end ProofLib.Testing.BvSmtTest
