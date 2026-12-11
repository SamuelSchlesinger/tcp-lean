/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.BV.Solve
public import ProofLib.BV.SmtOracle

/-!
# Tiered Kernel `BitVec` Solver & SMT Oracle Regression Suite (`ProofLib.Testing.BvRedesignTest`)

- **Layer / Role**: Hermetic positive and negative (`#guard_msgs`) regression test suite
  (`ProofLib:Testing`).
- **Purpose**: Exercises the tiered purely-kernel `BitVec` solver (`bv_solve`, `bv_solve_fast`),
  individual tiers (`bv_norm`, `bv_bits`, `bv_arith`, `bv_kernel`), AArch64 flag and alignment
  characterizations (`ConditionHolds`, `subPState`, `addPState`, `logicalPState`, `pageOf`,
  `lo12Of`), strict axiom-cone regression guards (`#print axioms`), and hermetic negative
  failure checks (including nonexistent `atomsep.bvOracle.z3Path` diagnostics for `bv_smt_check`
  and `bv_oracle`).
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.BvRedesign

open Arm64 AtomSep

/-! ## 1. Benchmark Positive Suite (25 Goals Across Families F1–F9, One-Line `bv_solve`) -/

-- F1: 64-bit pointer add/sub wraparound & bounds

theorem f1_sp_sub_nowrap (sp : BitVec 64) (n : Nat)
    (hsp : 320 ≤ sp.toNat) (hn : n ≤ 256) :
    (sp - 320#64).toNat + n ≤ 2 ^ 64 := by
  bv_solve

theorem f1_sub_add_offset_lt (a addr : BitVec 64) (m n : Nat) (hmn : m + n ≤ 2 ^ 64) :
    ((a - (addr + BitVec.ofNat 64 m)).toNat < n ↔
      (m ≤ (a - addr).toNat ∧ (a - addr).toNat < m + n)) := by
  bv_solve

-- F2: Width casts (`setWidth` / `zeroExtend` / `truncate`) + `.toNat`

theorem f2_zext64_and_0xfff32 (z : BitVec 64) :
    (z.setWidth 32 &&& 0xfff#32).zeroExtend 64 = z &&& 0xfff#64 := by
  bv_solve

theorem f2_setWidth32_and_ff (x : BitVec 64) :
    (BitVec.setWidth 32 x &&& 255#32) = (x.truncate 8).zeroExtend 32 := by
  bv_solve

theorem f2_depth_max_byte (dn dm : Nat) (hn : dn < 256) (hm : dm < 256) :
    BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (if decide (BitVec.zeroExtend 32 (BitVec.ofNat 8 dm) <
            BitVec.zeroExtend 32 (BitVec.ofNat 8 dn)) = true
          then BitVec.zeroExtend 64 (BitVec.ofNat 8 dn)
          else BitVec.zeroExtend 64 (BitVec.ofNat 8 dm)) +
        BitVec.truncate 32 1#64)) =
    BitVec.ofNat 8 ((max dn dm + 1) % 256) := by
  bv_solve

-- F3: Shifts, masks, bitfield extraction & rotations

theorem f3_and2_eq_asr1_and1 (x : BitVec 64) :
    (x &&& 2#64 != 0#64) = (x.sshiftRight 1 &&& 1#64 != 0#64) := by
  bv_solve

theorem f3_ascii_z_case_mask (b : BitVec 8) :
    (b.zeroExtend 32 &&& 0xffffffdf#32 = 0x5a#32) ↔ (b = 0x5a#8 ∨ b = 0x7a#8) := by
  bv_solve

theorem f3_extr32_rotateRight (x : BitVec 32) (k : Nat) (_ : 0 < k) (hk32 : k < 32) :
    ((x ++ x : BitVec 64) >>> k).truncate 32 = x.rotateRight k := by
  bv_solve

-- F4: AArch64 AddWithCarry / NZCV flags

theorem f4_sub64_flags_slt (x y : BitVec 64) :
    (1#65 + ((~~~y).signExtend 65 + x.signExtend 65)).msb = BitVec.slt x y := by
  bv_solve

theorem f4_sub64_carry_le (x y : BitVec 64) :
    (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb = decide (y ≤ x) := by
  bv_solve

-- F5: Mixed bitwise + arithmetic & alignment

theorem f5_page_add_lo12 (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + (x &&& 0xfff#64) = x := by
  bv_solve

theorem f5_orr_add_aligned (sp : BitVec 64) (hsp : sp.toNat % 16 = 0) :
    (sp + 0x90#64) ||| 4#64 = sp + 0x94#64 := by
  bv_solve

theorem f5_align8_up (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64).toNat = ((x.toNat + 7) / 8) * 8 := by
  bv_solve

theorem f5_and_add_or (x y : BitVec 64) :
    (x &&& y) + (x ||| y) = x + y := by
  bv_solve

theorem f5_mycroft_zero_byte (w : BitVec 64) :
    (((w - 0x0101010101010101#64) &&& ~~~w) &&& 0x8080808080808080#64 = 0#64) ↔
    (∀ i : Fin 8, w.extractLsb' (8 * i.1) 8 ≠ 0#8) := by
  bv_solve

-- F6: Little-endian byte pack / unpack

theorem f6_le32_or_shifts_eq_append (b0 b1 b2 b3 : BitVec 8) :
    (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) |||
      (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24)) =
    b3 ++ b2 ++ b1 ++ b0 := by
  bv_solve

theorem f6_le32_roundtrip (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  bv_solve

theorem f6_bitbuf_or_shift (bitBuf bitsIn b l : Nat)
    (h1 : bitsIn < 8) (h2 : bitBuf < 2 ^ bitsIn) (h3 : l ≤ 16) (h4 : b < 2 ^ l) :
    (BitVec.ofNat 32 bitBuf ||| (BitVec.ofNat 32 b <<< bitsIn)).toNat =
      bitBuf + b * 2 ^ bitsIn := by
  bv_solve

-- F7: Signed 16 <-> 32 <-> 64 (`toInt`, `signExtend`, `slt` / `sle`)

theorem f7_offset_neg_sext32 (off : BitVec 16)
    (hlo : -1439 ≤ off.toInt) (hhi : off.toInt < 0) :
    BitVec.signExtend 32 off = BitVec.ofNat 32 (4294967296 - off.toInt.natAbs) := by
  bv_solve

theorem f7_zero_slt_ofNat64 (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 256) :
    BitVec.slt 0#64 (BitVec.ofNat 64 n) = true := by
  bv_solve

theorem f7_f32_nonfinite_exp (x : BitVec 32)
    (h : (x &&& 0x7fffffff#32).sle 0x7f7fffff#32 = false) :
    (x >>> 23) &&& 0xff#32 = 0xff#32 := by
  bv_solve

-- F8: Nonlinear mul / div / mod / high-multiply

theorem f8_magic_div100 (c : Nat) (hc : c < 10000) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c)) *
      BitVec.zeroExtend 64 (BitVec.truncate 32 0x51eb851f#64)) >>> 37 =
    BitVec.ofNat 64 (c / 100) := by
  bv_solve

theorem f8_umulh64_toNat (x y : BitVec 64) :
    (BitVec.truncate 64 ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64)).toNat =
      x.toNat * y.toNat / 2 ^ 64 := by
  bv_solve

-- F9: 128-bit SIMD lane ops & bitwise select

theorem f9_simd_bsl_xor (vd vn vm : BitVec 128) :
    (((vn ^^^ vm) &&& vd) ^^^ vm) = ((vn &&& vd) ||| (vm &&& ~~~vd)) := by
  bv_solve

theorem f9_simd_lane8_bic (u v : BitVec 128) (i : Nat) :
    (((u &&& ~~~v) >>> (i * 8)).setWidth 8) =
    ((u >>> (i * 8)).setWidth 8) &&& ~~~((v >>> (i * 8)).setWidth 8) := by
  bv_solve

/-! ## 2. Direct `bv_kernel` Tests (AIG + Trimmed-LRAT Kernel Reconstructor) -/

theorem kernel_and_add_or_64 (x y : BitVec 64) :
    (x &&& y) + (x ||| y) = x + y := by
  bv_kernel

theorem kernel_add_eq_xor_plus_carry_64 (x y : BitVec 64) :
    x + y = (x ^^^ y) + ((x &&& y) <<< 1) := by
  bv_kernel

theorem kernel_mycroft_zero_byte_64 (w : BitVec 64) :
    (((w - 0x0101010101010101#64) &&& ~~~w) &&& 0x8080808080808080#64 = 0#64) ↔
    (∀ i : Fin 8, w.extractLsb' (8 * i.1) 8 ≠ 0#8) := by
  bv_kernel

theorem kernel_f32_nonfinite_exp (x : BitVec 32)
    (h : (x &&& 0x7fffffff#32).sle 0x7f7fffff#32 = false) :
    (x >>> 23) &&& 0xff#32 = 0xff#32 := by
  bv_kernel

theorem kernel_mul_const10_64 (x : BitVec 64) :
    x * 10#64 = (x <<< 3) + (x <<< 1) := by
  bv_kernel

theorem kernel_barrel_shl_and_32 (x y s : BitVec 32) :
    (x &&& y) <<< s = (x <<< s) &&& (y <<< s) := by
  bv_kernel

/-! ## 3. Direct Tier Tactics (`bv_norm`, `bv_bits`, `bv_arith`, `bv_solve_fast`) & AArch64 Flags -/

theorem tier_ground_eq :
    (0xdeadbeef#32 &&& 0x00ff00ff#32) = 0x00ad00ef#32 := by
  bv_solve_fast

theorem tier_bv_norm_page_add_lo12 (x : BitVec 64) :
    Arm64.Obj.pageOf x + Arm64.Obj.lo12Of x = x := by
  bv_norm

theorem tier_bv_norm_lo12_page (x : BitVec 64) :
    Arm64.Obj.lo12Of (Arm64.Obj.pageOf x) = 0#64 := by
  bv_norm

theorem tier_bv_norm_and_add_or (x y : BitVec 64) :
    (x &&& y) + (x ||| y) = x + y := by
  bv_norm

theorem tier_bv_bits_bsl_128 (vd vn vm : BitVec 128) :
    (((vn ^^^ vm) &&& vd) ^^^ vm) = ((vn &&& vd) ||| (vm &&& ~~~vd)) := by
  bv_bits

theorem tier_bv_bits_le32_pack (b0 b1 b2 b3 : BitVec 8) :
    (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) |||
      (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24)) =
    b3 ++ b2 ++ b1 ++ b0 := by
  bv_bits

theorem tier_bv_arith_sp_sub_nowrap (sp : BitVec 64) (n : Nat)
    (hsp : 320 ≤ sp.toNat) (hn : n ≤ 256) :
    (sp - 320#64).toNat + n ≤ 2 ^ 64 := by
  bv_arith

theorem tier_bv_arith_sub_add_offset_lt (a addr : BitVec 64) (m n : Nat) (hmn : m + n ≤ 2 ^ 64) :
    ((a - (addr + BitVec.ofNat 64 m)).toNat < n ↔
      (m ≤ (a - addr).toNat ∧ (a - addr).toNat < m + n)) := by
  bv_arith

theorem tier_bv_solve_fast_hybrid (sp : BitVec 64) (hsp : sp.toNat % 16 = 0) :
    (sp + 0x90#64) ||| 4#64 = sp + 0x94#64 := by
  bv_solve_fast

-- AArch64 `ConditionHolds` with `subPState`, `addPState`, and `logicalPState`

theorem flags_sub64_lt (x y : BitVec 64) :
    ConditionHolds .LT (subPState x y) = BitVec.slt x y := by
  simp only [conditionHolds_LT_subPState]

theorem flags_sub64_cs (x y : BitVec 64) :
    ConditionHolds .CS (subPState x y) = decide (y ≤ x) := by
  simp only [conditionHolds_CS_subPState]

theorem flags_sub64_hi (x y : BitVec 64) :
    ConditionHolds .HI (subPState x y) = decide (y < x) := by
  simp only [conditionHolds_HI_subPState]

theorem flags_add64_eq (x y : BitVec 64) :
    ConditionHolds .EQ (addPState x y) = (x + y == 0#64) := by
  simp only [conditionHolds_EQ_addPState]

theorem flags_add64_cs (x y : BitVec 64) :
    ConditionHolds .CS (addPState x y) = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  simp only [conditionHolds_CS_addPState]

theorem flags_logical64_eq (r : BitVec 64) :
    ConditionHolds .EQ (logicalPState r) = (r == 0#64) := by
  simp only [conditionHolds_EQ_logicalPState]

theorem flags_logical64_mi (r : BitVec 64) :
    ConditionHolds .MI (logicalPState r) = r.msb := by
  simp only [conditionHolds_MI_logicalPState]

theorem flags_sub64_slt_via_bv_solve (x y : BitVec 64) :
    ConditionHolds .LT (subPState x y) = true ↔ x.toInt < y.toInt := by
  simp only [conditionHolds_LT_subPState, BitVec.slt_eq_decide]
  bv_solve

/-! ## 4. Axiom Soundness Regression Guards (Every Tier: Zero `ofReduceBool` / `sorryAx`) -/

-- Tier 0 (ground)
/-- info: 'AtomSep.Testing.BvRedesign.tier_ground_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tier_ground_eq

-- Tier 1 (`bv_norm`)
/--
info: 'AtomSep.Testing.BvRedesign.tier_bv_norm_and_add_or' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms tier_bv_norm_and_add_or

-- Tier 2 (`bv_bits`)
/--
info: 'AtomSep.Testing.BvRedesign.tier_bv_bits_bsl_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tier_bv_bits_bsl_128

-- Tier 3 (`grind` / `bv_arith`)
/--
info: 'AtomSep.Testing.BvRedesign.f1_sub_add_offset_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms f1_sub_add_offset_lt

-- Tier 4 (hybrid)
/-- info: 'AtomSep.Testing.BvRedesign.f5_orr_add_aligned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms f5_orr_add_aligned

-- Tier 5 (`bv_kernel` 64-bit, direct proof-term AIG + trimmed LRAT)
/--
info: 'AtomSep.Testing.BvRedesign.kernel_and_add_or_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kernel_and_add_or_64

/--
info: 'AtomSep.Testing.BvRedesign.kernel_mycroft_zero_byte_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kernel_mycroft_zero_byte_64

/--
info: 'AtomSep.Testing.BvRedesign.kernel_mul_const10_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kernel_mul_const10_64

/-! ## 5. Negative `#guard_msgs` Regression Tests (Hermetic, Zero Z3 Required) -/

-- `bv_solve` cleanly rejects false goal: missing pointer wraparound guard
/-- error: bv_solve: all kernel tiers (0–6) failed to close the goal -/
#guard_msgs in
example (sp : BitVec 64) (n : Nat) (hn : n ≤ 256) :
    (sp - 320#64).toNat + n ≤ 2 ^ 64 := by
  bv_solve

-- `bv_solve` cleanly rejects false goal: missing alignment guard
/-- error: bv_solve: all kernel tiers (0–6) failed to close the goal -/
#guard_msgs in
example (sp : BitVec 64) :
    (sp + 0x90#64) ||| 4#64 = sp + 0x94#64 := by
  bv_solve

-- `bv_solve` cleanly rejects false goal: `signExtend ≠ zeroExtend`
/-- error: bv_solve: all kernel tiers (0–6) failed to close the goal -/
#guard_msgs in
example (x : BitVec 32) :
    (BitVec.signExtend 64 x).toNat = x.toNat := by
  bv_solve

-- `bv_kernel` cleanly rejects SAT (false) bitvector goal
/-- error: bv_kernel: goal is not valid (SAT solver found a counterexample) -/
#guard_msgs in
example (x y : BitVec 64) :
    (x &&& y) + (x ||| y) = x ^^^ y := by
  bv_kernel

-- `bv_smt_check` fails cleanly when `atomsep.bvOracle.z3Path` points to a nonexistent binary
/-- error: [bv_smt_check] Z3 error -/
#guard_msgs (substring := true) in
set_option atomsep.bvOracle.z3Path "/nonexistent/z3-missing-binary" in
example (x : BitVec 64) : x + 0#64 = x := by
  bv_smt_check

-- `bv_oracle` fails cleanly when `atomsep.bvOracle.z3Path` points to a nonexistent binary
/-- error: [bv_oracle] Z3 error -/
#guard_msgs (substring := true) in
set_option atomsep.bvOracle.z3Path "/nonexistent/z3-missing-binary" in
example (x : BitVec 64) : x + 0#64 = x := by
  bv_oracle

-- `bv_disjoint_or` does not crash with `(kernel) unknown bound variable` on `|||` inside binders
theorem binder_bv_disjoint_or_safe :
    ∃ x : BitVec 8, (x ||| 0#8) = 1#8 := by
  bv_disjoint_or
  exact ⟨1#8, by decide⟩

-- `bv_arith` does not crash with `(kernel) unknown bound variable` on `*` / `2 ^ _` inside binders
theorem binder_bv_arith_safe (k : Nat) (_hk : ∀ i : Nat, i * 2 < k ∧ 2 ^ i ≥ 1) (x : BitVec 64) :
    x + 0#64 = x := by
  bv_arith

end AtomSep.Testing.BvRedesign

end
