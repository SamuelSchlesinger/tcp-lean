/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Performance & Regression Tests for `stack_frame`, Context-Pruned `bv_solve`, & `sym_ret`

Covers:
1. 48-slot `stack_frame split` / `stack_frame join` on `Reaches`, `Entails` (`|==>`), and
   `SepProp` `=` goals (including mixed `CalleeSavedAt`, `ptsToU64`, and `ptsToUninit` slots,
   trailing remainders, and negative `#guard_msgs` guards).
2. `bv_solve` in a crowded 160-hypothesis local context (unrelated `BitVec 64` register
   equalities, `Nat` bounds, `MachineRegs`, and `SepProp` hypotheses) across Tier 1, Tier 3b
   (`bv_omega` / `grind`), Tier 4 (hybrid), and full-context fallback.
3. `sym_ret` on a multi-word `CodeAtom` (`≥ 8` words, exercising the word-tree `RET` lookup)
   with both plain postconditions (no `AbiSpec` projections) and unreduced `AbiSpec.post` /
   conditional postconditions.
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.StackFrameBvSolvePerf

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. 48-Slot `stack_frame split` & `stack_frame join` Scaling Tests -/

/-- 48-slot exact `stack_frame split` + `stack_frame join` on a `Reaches` goal with 16 surrounding
    frame atoms (models large spill/buffer frames). -/
theorem bench_stack_frame_48_slots_reaches
    (onExit : ProcessOutcome → Prop) (pc sp : BitVec 64)
    (cap : Nat)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : SepProp)
    (post : BitVec 64 → SepProp)
    (h : Reaches onExit pc
      (ptsToUninit (sp - 384#64) 384 ∗
        f0 ∗ f1 ∗ f2 ∗ f3 ∗ f4 ∗ f5 ∗ f6 ∗ f7 ∗
        f8 ∗ f9 ∗ f10 ∗ f11 ∗ f12 ∗ f13 ∗ f14 ∗ f15 ∗
        StackBelow (sp - 384#64) cap) post) :
    Reaches onExit pc
      (f0 ∗ f1 ∗ f2 ∗ f3 ∗ f4 ∗ f5 ∗ f6 ∗ f7 ∗
        ptsToUninit (sp - 384#64) 384 ∗
        f8 ∗ f9 ∗ f10 ∗ f11 ∗ f12 ∗ f13 ∗ f14 ∗ f15 ∗
        StackBelow (sp - 384#64) cap) post := by
  stack_frame split (sp - 384#64)
    [8, 8, 8, 8, 8, 8, 8, 8,
     8, 8, 8, 8, 8, 8, 8, 8,
     8, 8, 8, 8, 8, 8, 8, 8,
     8, 8, 8, 8, 8, 8, 8, 8,
     8, 8, 8, 8, 8, 8, 8, 8,
     8, 8, 8, 8, 8, 8, 8, 8]
  stack_frame join (sp - 384#64)
  exact h

/-- 48-slot `stack_frame split` + `stack_frame join` on a `SepProp` equality goal (`needEq = true`). -/
theorem bench_stack_frame_48_slots_eq (sp : BitVec 64) (f0 f1 : SepProp) :
    (f0 ∗ ptsToUninit (sp - 384#64) 384 ∗ f1) =
    (ptsToUninit (sp - 384#64) 384 ∗ f0 ∗ f1) := by
  stack_frame split (sp - 384#64)
    [8, 8, 8, 8, 8, 8, 8, 8,
     8, 8, 8, 8, 8, 8, 8, 8,
     8, 8, 8, 8, 8, 8, 8, 8,
     8, 8, 8, 8, 8, 8, 8, 8,
     8, 8, 8, 8, 8, 8, 8, 8,
     8, 8, 8, 8, 8, 8, 8, 8]
  stack_frame join (sp - 384#64)
  sep_perm

/-- Mixed initialized (`CalleeSavedAt`, `ptsToU64`, `ptsToU32`) and uninitialized slots joined
    in a single basic-update step (`⊢ |==>`). -/
theorem test_stack_frame_join_mixed_bupd
    (sp x29 x30 x19 x20 v0 v1 : BitVec 64) (w0 : BitVec 32) (frame : SepProp) :
    (frame ∗
      CalleeSavedAt (sp - 64#64) [x29, x30, x19, x20] ∗
      ptsToU64 ((sp - 64#64) + 32#64) .full v0 ∗
      ptsToU32 ((sp - 64#64) + 40#64) .full w0 ∗
      ptsToUninit ((sp - 64#64) + 44#64) 12 ∗
      ptsToU64 ((sp - 64#64) + 56#64) .full v1) ⊢
      |==> (ptsToUninit (sp - 64#64) 64 ∗ frame) := by
  stack_frame join (sp - 64#64)
  sep_frame

/-- Partial `stack_frame split` leaving a non-zero remainder followed by auto-detected
    `stack_frame join` via `StackBelow`. -/
theorem test_stack_frame_partial_split_and_auto_join
    (sp : BitVec 64) (cap : Nat) (f0 : SepProp) :
    (f0 ∗ StackBelow (sp - 64#64) cap ∗ ptsToUninit (sp - 64#64) 64) ⊢
      (ptsToUninit (sp - 64#64) 64 ∗ StackBelow (sp - 64#64) cap ∗ f0) := by
  stack_frame split (sp - 64#64) [16, 8, 16]
  stack_frame join
  sep_perm

-- Negative `#guard_msgs` test: initialized `stack_frame join` on plain `Entails` (no `|==>`)
/-- error: stack_frame join: converting initialized `ptsTo .full` to `ptsToUninit` requires a `Reaches` or `|==>` goal -/
#guard_msgs (substring := true) in
example (sp v : BitVec 64) : ptsToU64 (sp - 16#64) .full v ∗ ptsToUninit ((sp - 16#64) + 8#64) 8 ⊢ emp := by
  stack_frame join (sp - 16#64)

/-! ## 2. Large-Context (160-Hypothesis) `bv_solve` Scaling & Correctness Tests -/

/-- Helper macro building a realistic 160-hypothesis crowded context (unrelated `BitVec 64`
    register equalities, `Nat` bounds, `List` lengths, `MachineRegs`, and `SepProp` hypotheses)
    to exercise context-pruned `bv_solve`. -/
private theorem with_crowded_ctx_bv_le_zero
    (rb0 rb1 rb2 rb3 : MachineRegs) (P0 P1 : SepProp) (bs0 bs1 : List (BitVec 8))
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : BitVec 64)
    (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : BitVec 64)
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 : BitVec 64)
    (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 : Nat)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 : Nat)
    (subLen : Nat) (tag : BitVec 32) (f : BitVec 32 → BitVec 32)
    (_hp0 : p0 = rb0.x0 + 8#64) (_hp1 : p1 = p0 + 16#64) (_hp2 : p2 = p1 + 24#64)
    (_hp3 : p3 = p2 + 32#64) (_hp4 : p4 = p3 + 40#64) (_hp5 : p5 = p4 + 48#64)
    (_hp6 : p6 = p5 + 56#64) (_hp7 : p7 = p6 + 64#64) (_hp8 : p8 = p7 + 72#64)
    (_hp9 : p9 = p8 + 80#64)
    (_hq0 : q0 = rb1.x1 + 8#64) (_hq1 : q1 = q0 + 16#64) (_hq2 : q2 = q1 + 24#64)
    (_hq3 : q3 = q2 + 32#64) (_hq4 : q4 = q3 + 40#64) (_hq5 : q5 = q4 + 48#64)
    (_hq6 : q6 = q5 + 56#64) (_hq7 : q7 = q6 + 64#64) (_hq8 : q8 = q7 + 72#64)
    (_hq9 : q9 = q8 + 80#64)
    (_hr0 : r0 = rb2.x2 + 8#64) (_hr1 : r1 = r0 + 16#64) (_hr2 : r2 = r1 + 24#64)
    (_hr3 : r3 = r2 + 32#64) (_hr4 : r4 = r3 + 40#64) (_hr5 : r5 = r4 + 48#64)
    (_hr6 : r6 = r5 + 56#64) (_hr7 : r7 = r6 + 64#64) (_hr8 : r8 = r7 + 72#64)
    (_hr9 : r9 = r8 + 80#64)
    (_ha0 : p0.toNat + 1024 < 2 ^ 64) (_ha1 : p1.toNat + 1024 < 2 ^ 64)
    (_ha2 : p2.toNat + 1024 < 2 ^ 64) (_ha3 : p3.toNat + 1024 < 2 ^ 64)
    (_ha4 : p4.toNat + 1024 < 2 ^ 64) (_ha5 : p5.toNat + 1024 < 2 ^ 64)
    (_ha6 : p6.toNat + 1024 < 2 ^ 64) (_ha7 : p7.toNat + 1024 < 2 ^ 64)
    (_ha8 : p8.toNat + 1024 < 2 ^ 64) (_ha9 : p9.toNat + 1024 < 2 ^ 64)
    (_hb0 : q0.toNat + 1024 < 2 ^ 64) (_hb1 : q1.toNat + 1024 < 2 ^ 64)
    (_hb2 : q2.toNat + 1024 < 2 ^ 64) (_hb3 : q3.toNat + 1024 < 2 ^ 64)
    (_hb4 : q4.toNat + 1024 < 2 ^ 64) (_hb5 : q5.toNat + 1024 < 2 ^ 64)
    (_hb6 : q6.toNat + 1024 < 2 ^ 64) (_hb7 : q7.toNat + 1024 < 2 ^ 64)
    (_hb8 : q8.toNat + 1024 < 2 ^ 64) (_hb9 : q9.toNat + 1024 < 2 ^ 64)
    (_hc0 : r0.toNat + 1024 < 2 ^ 64) (_hc1 : r1.toNat + 1024 < 2 ^ 64)
    (_hc2 : r2.toNat + 1024 < 2 ^ 64) (_hc3 : r3.toNat + 1024 < 2 ^ 64)
    (_hc4 : r4.toNat + 1024 < 2 ^ 64) (_hc5 : r5.toNat + 1024 < 2 ^ 64)
    (_hc6 : r6.toNat + 1024 < 2 ^ 64) (_hc7 : r7.toNat + 1024 < 2 ^ 64)
    (_hc8 : r8.toNat + 1024 < 2 ^ 64) (_hc9 : r9.toNat + 1024 < 2 ^ 64)
    (_hn0 : n0 ≤ 100) (_hn1 : n1 ≤ n0 + 10) (_hn2 : n2 ≤ n1 + 10) (_hn3 : n3 ≤ n2 + 10)
    (_hn4 : n4 ≤ n3 + 10) (_hn5 : n5 ≤ n4 + 10) (_hn6 : n6 ≤ n5 + 10) (_hn7 : n7 ≤ n6 + 10)
    (_hn8 : n8 ≤ n7 + 10) (_hn9 : n9 ≤ n8 + 10)
    (_hm0 : m0 ≤ 200) (_hm1 : m1 ≤ m0 + 20) (_hm2 : m2 ≤ m1 + 20) (_hm3 : m3 ≤ m2 + 20)
    (_hm4 : m4 ≤ m3 + 20) (_hm5 : m5 ≤ m4 + 20) (_hm6 : m6 ≤ m5 + 20) (_hm7 : m7 ≤ m6 + 20)
    (_hm8 : m8 ≤ m7 + 20) (_hm9 : m9 ≤ m8 + 20)
    (_hl0 : bs0.length = n0 + m0) (_hl1 : bs1.length = n1 + m1)
    (_hsep : P0 ⊢ P1) (_hcs1 : CalleeSavedPreserved rb0 rb1) (_hcs2 : CalleeSavedPreserved rb1 rb2)
    (_hcs3 : CalleeSavedPreserved rb2 rb3)
    (_hsub : subLen = 0)
    (_htag1 : f tag = 5#32) (_htag2 : f 2#32 = 7#32) :
    BitVec.ofNat 32 subLen ≤ 0#32 ∧ tag ≠ 2#32 := by
  constructor
  · bv_solve
  · bv_solve

/-- Crowded-context Tier 4 (`bv_norm` + `bv_disjoint_or` + `bv_arith`) goal: pruned pass closes
    it without feeding unrelated hypotheses into `simp` or `grind`. -/
private theorem with_crowded_ctx_tier4_disjoint_or
    (rb0 rb1 : MachineRegs) (P0 P1 : SepProp)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : BitVec 64)
    (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : BitVec 64)
    (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 : Nat)
    (sp : BitVec 64)
    (_hp0 : p0 = rb0.x0 + 8#64) (_hp1 : p1 = p0 + 16#64) (_hp2 : p2 = p1 + 24#64)
    (_hp3 : p3 = p2 + 32#64) (_hp4 : p4 = p3 + 40#64) (_hp5 : p5 = p4 + 48#64)
    (_hp6 : p6 = p5 + 56#64) (_hp7 : p7 = p6 + 64#64) (_hp8 : p8 = p7 + 72#64)
    (_hp9 : p9 = p8 + 80#64)
    (_hq0 : q0 = rb1.x1 + 8#64) (_hq1 : q1 = q0 + 16#64) (_hq2 : q2 = q1 + 24#64)
    (_hq3 : q3 = q2 + 32#64) (_hq4 : q4 = q3 + 40#64) (_hq5 : q5 = q4 + 48#64)
    (_hq6 : q6 = q5 + 56#64) (_hq7 : q7 = q6 + 64#64) (_hq8 : q8 = q7 + 72#64)
    (_hq9 : q9 = q8 + 80#64)
    (_hn0 : n0 ≤ 100) (_hn1 : n1 ≤ n0 + 10) (_hn2 : n2 ≤ n1 + 10) (_hn3 : n3 ≤ n2 + 10)
    (_hn4 : n4 ≤ n3 + 10) (_hn5 : n5 ≤ n4 + 10) (_hn6 : n6 ≤ n5 + 10) (_hn7 : n7 ≤ n6 + 10)
    (_hn8 : n8 ≤ n7 + 10) (_hn9 : n9 ≤ n8 + 10)
    (_hsep : P0 ⊢ P1) (_hcs : CalleeSavedPreserved rb0 rb1)
    (_hsp : sp.toNat % 16 = 0) :
    (sp + 0x90#64) ||| 4#64 = sp + 0x94#64 := by
  bv_solve

/-- Full-context fallback preservation: a contradiction in an unrelated hypothesis (disjoint from
    goal FVars) must still close `bv_solve` via full-context fallback. -/
private theorem test_bv_solve_full_ctx_fallback
    (x y : BitVec 32) (P : SepProp) (habs : (P = P) → (1#32 = 2#32)) :
    x = y := by
  have _ : 1#32 = 2#32 := habs rfl
  bv_solve

-- Negative `#guard_msgs` test: false goal in crowded context still cleanly fails all tiers
/-- error: bv_solve: all kernel tiers (0–6) failed to close the goal -/
#guard_msgs in
example (rb0 : MachineRegs) (p0 p1 : BitVec 64) (subLen : Nat)
    (_hp0 : p0 = rb0.x0 + 8#64) (_hp1 : p1 = p0 + 16#64) (_hsub : subLen ≤ 4) :
    BitVec.ofNat 32 subLen ≤ 0#32 := by
  bv_solve

/-! ## 3. `sym_ret` Word-Tree Lookup & `buildAbiSpecSimpCtx` Skip Regression Tests -/

@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-- 10-word (`≥ 8` words) `CodeAtom` exercising `getAtomWordTreeData?` inside `symRetCore`. -/
@[expose] def widgetTenWordAtom : CodeAtom :=
  { id := { unit := "widget_ret_perf.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0x91000400#32, -- 0x00: add x0, x0, #1
      0x91000400#32, -- 0x04: add x0, x0, #1
      0x91000400#32, -- 0x08: add x0, x0, #1
      0x91000400#32, -- 0x0c: add x0, x0, #1
      0x91000400#32, -- 0x10: add x0, x0, #1
      0x91000400#32, -- 0x14: add x0, x0, #1
      0x91000400#32, -- 0x18: add x0, x0, #1
      0x91000400#32, -- 0x1c: add x0, x0, #1
      0x91000400#32, -- 0x20: add x0, x0, #1
      0xd65f03c0#32  -- 0x24: ret
    ]
    relocs := [] }

/-- Plain postcondition (no `AbiSpec` projections): `sym_ret` uses word-tree `RET` lookup and
    skips `buildAbiSpecSimpCtx`. -/
theorem test_sym_ret_word_tree_plain_post
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (v : BitVec 64) :
    Reaches onExit (pl.atomAddr widgetTenWordAtom.id)
      (CodeAtomLoaded widgetTenWordAtom pl ∗ regsOwn rb0 ∗ ptsToU64 rb0.x1 .full v)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        CodeAtomLoaded widgetTenWordAtom pl ∗
        ptsToU64 rb0.x1 .full v ∗
        ⌜rb'.x0 = ((((((((rb0.x0 + 1#64) + 1#64) + 1#64) + 1#64) + 1#64) + 1#64) + 1#64) + 1#64) + 1#64⌝) := by
  sym_block to 0x24
  sym_ret

/-- Unreduced `AbiSpec.post` with `ite` + `MachineRegs.readReg32`: `sym_ret` still invokes
    `buildAbiSpecSimpCtx` when needed. -/
@[expose] def widgetCondSpec (flag : Bool) : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' =>
    if flag then
      ⌜rb'.readReg32 .x0 = (rb.x0 + 9#64).truncate 32⌝
    else
      ⌜False⌝

theorem test_sym_ret_abi_spec_unfold_and_cond
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (flag : Bool) (hflag : flag = true) :
    AbiCallOk onExit (pl.atomAddr widgetTenWordAtom.id)
      (CodeAtomLoaded widgetTenWordAtom pl)
      (widgetCondSpec flag) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  sym_block to 0x24
  sym_ret

/-- Direct postcondition (no `AbiSpec.post` or `ite`) referencing `MachineRegs.readReg64`:
    `sym_ret` must still invoke `buildAbiSpecSimpCtx` so `readReg64` simprocs reduce `rb'.readReg64 .x0`. -/
theorem test_sym_ret_readReg64_post
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) :
    Reaches onExit (pl.atomAddr widgetTenWordAtom.id)
      (CodeAtomLoaded widgetTenWordAtom pl ∗ regsOwn rb0 ∗
        ptsToU64 rb0.x1 .full
          (((((((((rb0.x0 + 1#64) + 1#64) + 1#64) + 1#64) + 1#64) + 1#64) + 1#64) + 1#64) + 1#64))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        CodeAtomLoaded widgetTenWordAtom pl ∗
        ptsToU64 rb0.x1 .full (rb'.readReg64 .x0)) := by
  sym_block to 0x24
  sym_ret

/-! ## 4. Axiom Hygiene Checks -/

/--
info: 'AtomSep.Testing.StackFrameBvSolvePerf.bench_stack_frame_48_slots_reaches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bench_stack_frame_48_slots_reaches

/--
info: 'AtomSep.Testing.StackFrameBvSolvePerf.test_sym_ret_word_tree_plain_post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_sym_ret_word_tree_plain_post

/--
info: 'AtomSep.Testing.StackFrameBvSolvePerf.test_sym_ret_abi_spec_unfold_and_cond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_sym_ret_abi_spec_unfold_and_cond

end AtomSep.Testing.StackFrameBvSolvePerf

end
