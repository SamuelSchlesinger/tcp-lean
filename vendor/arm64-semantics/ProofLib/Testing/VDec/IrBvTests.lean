/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# Positive & Negative Regression Tests for `VDec.IR.BV` (`VDec.Testing.IrBvTests`)

Exercises all width-cast, mask, and AArch64 flag normal-form lemmas, `ir_bv` (in goals and
hypotheses), and `ir_branch_bv` (`CC`/`CS`/`HI`/`LS`/`logicalPState`), plus `#guard_msgs`
negative tests confirming `ir_bv` rejects unprovable width-truncation and inequality goals.
-/

namespace VDec.Testing

open Arm64 AtomSep VDec.IR VDec.Lift

set_option autoImplicit false

/-! ## Positive Width-Cast & Mask Normal-Form Tests -/

private theorem test_trunc32_zext64 (x : BitVec 32) :
    (x.zeroExtend 64).truncate 32 = x := by
  ir_bv

private theorem test_zext64_trunc32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (x.truncate 32).zeroExtend 64 = x := by
  ir_bv

private theorem test_trunc32_ofNat64 (n : Nat) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  ir_bv

private theorem test_zext64_ofNat32 {n : Nat} (h : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  ir_bv

private theorem test_zext32_ofNat8 {n : Nat} (h : n < 2 ^ 8) :
    (BitVec.ofNat 8 n).zeroExtend 32 = BitVec.ofNat 32 n := by
  ir_bv

private theorem test_trunc8_zext32 (x : BitVec 8) :
    (x.zeroExtend 32).truncate 8 = x := by
  ir_bv

private theorem test_trunc16_zext32 (x : BitVec 16) :
    (x.zeroExtend 32).truncate 16 = x := by
  ir_bv

private theorem test_and_mask_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 8) :
    x &&& BitVec.ofNat 64 (2 ^ 8 - 1) = x := by
  ir_bv

private theorem test_toNat_zext_eq (x : BitVec 32) :
    (x.zeroExtend 64).toNat = x.toNat := by
  ir_bv

private theorem test_toNat_trunc_of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (x.truncate 32).toNat = x.toNat := by
  ir_bv

private theorem test_ir_bv_at_hyp {x : BitVec 64} (h : x.toNat < 2 ^ 32)
    (heq : ((x.truncate 32).zeroExtend 64).toNat = 7) : x.toNat = 7 := by
  ir_bv at heq
  exact heq

/-! ## Positive Flag Normal-Form & `ir_branch_bv` Tests -/

private theorem test_flags_sub_cc (a b : BitVec 32) :
    ConditionHolds .CC (subPState a b) = decide (a.toNat < b.toNat) := by
  ir_bv

private theorem test_flags_sub_cs (a b : BitVec 32) :
    ConditionHolds .CS (subPState a b) = decide (b.toNat ≤ a.toNat) := by
  ir_bv

private theorem test_flags_sub_hi (a b : BitVec 64) :
    ConditionHolds .HI (subPState a b) = decide (b.toNat < a.toNat) := by
  ir_bv

private theorem test_flags_sub_ls (a b : BitVec 64) :
    ConditionHolds .LS (subPState a b) = decide (a.toNat ≤ b.toNat) := by
  ir_bv

private theorem test_flags_logical_eq (r : BitVec 64) :
    ConditionHolds .EQ (logicalPState r) = decide (r = 0#64) := by
  ir_bv

private theorem test_flags_logical_ne (r : BitVec 32) :
    ConditionHolds .NE (logicalPState r) = decide (r ≠ 0#32) := by
  ir_bv

private theorem test_subPState_c_at_hyp (a b : BitVec 32) (h : (subPState a b).c = true) :
    b.toNat ≤ a.toNat := by
  ir_bv at h
  exact of_decide_eq_true h

private theorem test_ir_branch_bv_cc (a b : BitVec 32) :
    (ConditionHolds .CC (subPState a b) = true → a.toNat < b.toNat) ∧
    (ConditionHolds .CC (subPState a b) = false → b.toNat ≤ a.toNat) := by
  ir_branch_bv h
  · exact of_decide_eq_true h
  · have hlt := of_decide_eq_false h; omega

private theorem test_ir_branch_bv_cs (a b : BitVec 32) :
    (ConditionHolds .CS (subPState a b) = true → b.toNat ≤ a.toNat) ∧
    (ConditionHolds .CS (subPState a b) = false → a.toNat < b.toNat) := by
  ir_branch_bv h
  · exact of_decide_eq_true h
  · have hle := of_decide_eq_false h; omega

private theorem test_ir_branch_bv_hi (a b : BitVec 64) :
    (ConditionHolds .HI (subPState a b) = true → b.toNat < a.toNat) ∧
    (ConditionHolds .HI (subPState a b) = false → a.toNat ≤ b.toNat) := by
  ir_branch_bv h
  · exact of_decide_eq_true h
  · have hlt := of_decide_eq_false h; omega

private theorem test_ir_branch_bv_ls (a b : BitVec 64) :
    (ConditionHolds .LS (subPState a b) = true → a.toNat ≤ b.toNat) ∧
    (ConditionHolds .LS (subPState a b) = false → b.toNat < a.toNat) := by
  ir_branch_bv h
  · exact of_decide_eq_true h
  · have hle := of_decide_eq_false h; omega

private theorem test_ir_branch_bv_logical_eq (r : BitVec 64) :
    (ConditionHolds .EQ (logicalPState r) = true → r = 0#64) ∧
    (ConditionHolds .EQ (logicalPState r) = false → r ≠ 0#64) := by
  ir_branch_bv h
  · exact of_decide_eq_true h
  · exact of_decide_eq_false h

private theorem test_ir_branch_bv_logical_ne (r : BitVec 32) :
    (ConditionHolds .NE (logicalPState r) = true → r ≠ 0#32) ∧
    (ConditionHolds .NE (logicalPState r) = false → r = 0#32) := by
  ir_branch_bv h
  · exact of_decide_eq_true h
  · have hne := of_decide_eq_false h; exact Classical.byContradiction hne

private theorem test_ir_branch_legacy_then_ir_bv (a b : BitVec 32) :
    (ConditionHolds .CS (subPState a b) = true → b.toNat ≤ a.toNat) ∧
    (ConditionHolds .CS (subPState a b) = false → a.toNat < b.toNat) := by
  ir_branch h
  · ir_bv at h; exact of_decide_eq_true h
  · ir_bv at h; have hle := of_decide_eq_false h; omega

/-! ## Negative Tests (`#guard_msgs`) -/

/--
error: `simp` made no progress
-/
#guard_msgs in
private theorem neg_unprovable_trunc_zext (x : BitVec 64) :
    (x.truncate 32).zeroExtend 64 = x := by
  ir_bv

/--
error: unsolved goals
a b : BitVec 32
⊢ decide (a.toNat < b.toNat) = true
-/
#guard_msgs in
private theorem neg_unprovable_cc (a b : BitVec 32) :
    ConditionHolds .CC (subPState a b) = true := by
  ir_bv

/-! ## Indirect-Call `ir_abi_simp` & Wildcard/Conseq Tactic Regression Tests -/

private theorem test_ir_abi_simp_addr (s : AtomSep.AbiSpec) (a0 a1 : BitVec 64) :
    (VDec.Lift.abiCallSpecAddr 2 0 s).post (envGetList [.i64 a0, .i64 a1] [0, 1]) [] =
      s.post { x0 := a0, x1 := a1 } {} := by
  ir_abi_simp

private theorem test_ir_pure_left_wildcard_and_conseq (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (P Q : AtomSep.SepProp) (k : List Val → AtomSep.SepProp → Prop) (hPQ : P ⊢ Q) (hk : k [] Q) :
    wpOps callees ab [] [] (⌜True⌝ ∗ P) k := by
  ir_pure_left _
  ir_conseq Q
  · exact hPQ
  · exact wpOps.nil hk

/-! ## `ir_bv_solve` & Extended `ir_branch_bv` Capability Tests -/

private theorem test_ir_bv_solve_align8_up (p : BitVec 64) (hp : p.toNat + 7 < 2 ^ 64) :
    ((p + 7#64) &&& ~~~7#64).toNat = ((p.toNat + 7) / 8) * 8 := by
  ir_bv_solve

private theorem test_ir_bv_solve_page_add_lo12 (p : BitVec 64) :
    (p &&& 0xfffffffffffff000#64) + (p &&& 0xfff#64) = p := by
  ir_bv_solve

private theorem test_ir_bv_solve_orr_aligned_sp (sp : BitVec 64) (hsp : sp.toNat % 16 = 0) :
    (sp + 0x90#64) ||| 4#64 = sp + 0x94#64 := by
  ir_bv_solve

private theorem test_ir_bv_solve_sub_cs_nowrap (a b : BitVec 64)
    (h : ConditionHolds .CS (subPState a b) = true) :
    (a - b).toNat = a.toNat - b.toNat := by
  ir_bv_solve

private theorem test_ir_bv_solve_add_cc_nowrap (a b : BitVec 64)
    (h : ConditionHolds .CC (addPState a b) = true) :
    (a + b).toNat = a.toNat + b.toNat := by
  ir_bv_solve

private theorem test_ir_bv_solve_logical_mask_aligned (p : BitVec 64)
    (h : ConditionHolds .EQ (logicalPState (p &&& 7#64)) = true) :
    p.toNat % 8 = 0 := by
  ir_bv_solve

private theorem test_ir_bv_solve_sub_cc_zext_mask (x : BitVec 64)
    (h : ConditionHolds .CC (subPState ((x.truncate 32 &&& 0xff#32).zeroExtend 64) 26#64) = true) :
    (x &&& 0xff#64).toNat < 26 := by
  ir_bv_solve

private theorem test_ir_bv_solve_zext_mask_cast (z : BitVec 64) :
    (z.truncate 32 &&& 0xfff#32).zeroExtend 64 = z &&& 0xfff#64 := by
  ir_bv_solve

private theorem test_ir_bv_solve_pack_hi32_lo32 (hi lo : BitVec 32) :
    ((hi.zeroExtend 64 <<< 32) ||| lo.zeroExtend 64).toNat = hi.toNat * 2 ^ 32 + lo.toNat := by
  ir_bv_solve

private theorem test_ir_bv_solve_pack_hi32_lo32_extract (hi lo : BitVec 32) :
    (((hi.zeroExtend 64 <<< 32) ||| lo.zeroExtend 64).truncate 32 = lo) ∧
    ((((hi.zeroExtend 64 <<< 32) ||| lo.zeroExtend 64) >>> 32).truncate 32 = hi) := by
  constructor <;> ir_bv_solve

private theorem test_ir_bv_solve_hackers_delight_and_or (x y : BitVec 64) :
    (x &&& y) + (x ||| y) = x + y := by
  ir_bv_solve

private theorem test_ir_bv_solve_hackers_delight_xor_carry (x y : BitVec 64) :
    (x ^^^ y) + ((x &&& y) <<< 1) = x + y := by
  ir_bv_solve

private theorem test_ir_branch_bv_signed_lt (a b : BitVec 64) :
    (ConditionHolds .LT (subPState a b) = true → a.slt b = true) ∧
    (ConditionHolds .LT (subPState a b) = false → a.slt b = false) := by
  ir_branch_bv h <;> exact h

private theorem test_ir_branch_bv_add_cc (a b : BitVec 64) :
    (ConditionHolds .CC (addPState a b) = true → (a + b).toNat = a.toNat + b.toNat) ∧
    (ConditionHolds .CC (addPState a b) = false → 2 ^ 64 ≤ a.toNat + b.toNat) := by
  ir_branch_bv h <;> ir_bv_solve

/--
error: ir_bv_solve: all pure-Lean kernel tiers (0–4) failed to close the goal
sp : BitVec 64
⊢ sp + 144#64 ||| 4#64 = sp + 148#64
-/
#guard_msgs in
private theorem neg_ir_bv_solve_missing_align_guard (sp : BitVec 64) :
    (sp + 0x90#64) ||| 4#64 = sp + 0x94#64 := by
  ir_bv_solve

/--
info: '_private.ProofLib.Testing.VDec.IrBvTests.0.VDec.Testing.test_ir_bv_solve_align8_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_ir_bv_solve_align8_up

/--
info: '_private.ProofLib.Testing.VDec.IrBvTests.0.VDec.Testing.test_ir_bv_solve_pack_hi32_lo32' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_ir_bv_solve_pack_hi32_lo32

/--
info: '_private.ProofLib.Testing.VDec.IrBvTests.0.VDec.Testing.test_ir_bv_solve_sub_cc_zext_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_ir_bv_solve_sub_cc_zext_mask

/--
info: '_private.ProofLib.Testing.VDec.IrBvTests.0.VDec.Testing.test_ir_bv_solve_logical_mask_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_ir_bv_solve_logical_mask_aligned

end VDec.Testing
