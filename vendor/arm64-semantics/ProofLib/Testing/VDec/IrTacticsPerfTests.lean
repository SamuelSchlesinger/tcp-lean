/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.IR.Tactics
public import ProofLib.VDec.Lift.AbiBridge
import ProofLib.Sep.Tactics

/-!
# Regression & Performance Tests for `VDec.IR.Tactics`

Covers the hot paths of `ProofLib/VDec/IR/Tactics.lean`:
1. **`reduceNilWpOpsCore` scoping**: `ir_steps` across `condBr`, `jump`, `switch`, and `ret`
   terminators carrying a 25-atom spatial heap (`ptsToU64`, `ptsTo`, `⌜x = x⌝`) without collapsing
   reflexive equalities inside postconditions or walking spatial atoms.
2. **Cached `SimpTheorems` + lazy `frameIrPreGoal` + hardened `tryCloseIrPropGoal`**:
   repeated `ir_call` steps in a crowded 60-hypothesis local context exercising:
   - opaque `AbiSpec` definitions unfolding to `emp` (lazy `pre2` fallback),
   - `ite` peeling (`peelSepIte`) on both provable and unprovable conditions,
   - mixed arithmetic + opaque non-arithmetic pure preconditions (`buildIrPureAugmentedPreEnt`).
3. **`ir_sep_apply` in crowded contexts**: repeated `ir_sep_apply` calls with both provable
   arithmetic side obligations and unprovable non-arithmetic / mixed-`And` side obligations.
4. **Context-pruned `tryBvOmegaEq` (`findMatchingCell` Pass 2)**: scalar loads/stores over a
   12-slot stack frame in a crowded 60-hypothesis context requiring affine `BitVec 64` reassociation
   and hypothesis-dependent offset equalities.
5. **Negative `#guard_msgs` tests** and **strict standard-axiom pins**.
-/

set_option autoImplicit false

namespace VDec.Testing.IrTacticsPerf

open Arm64 AtomSep VDec.IR VDec.Lift

public opaque WidgetInv : BitVec 64 → List (BitVec 8) → Prop
public opaque WidgetSep : BitVec 64 → SepProp

/-- 25-atom spatial heap mimicking a realistic multi-field parser/decoder block. -/
public abbrev bigHeap (p : BitVec 64) (v0 v1 v2 v3 : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToU64 p .full v0 ∗
  ptsToU64 (p + 8#64) .full v1 ∗
  ptsToU64 (p + 16#64) .full v2 ∗
  ptsToU64 (p + 24#64) .full v3 ∗
  ptsToU64 (p + 32#64) .full v0 ∗
  ptsToU64 (p + 40#64) .full v1 ∗
  ptsToU64 (p + 48#64) .full v2 ∗
  ptsToU64 (p + 56#64) .full v3 ∗
  ptsToU64 (p + 64#64) .full v0 ∗
  ptsToU64 (p + 72#64) .full v1 ∗
  ptsToU64 (p + 80#64) .full v2 ∗
  ptsToU64 (p + 88#64) .full v3 ∗
  ptsToU64 (p + 96#64) .full v0 ∗
  ptsToU64 (p + 104#64) .full v1 ∗
  ptsToU64 (p + 112#64) .full v2 ∗
  ptsToU64 (p + 120#64) .full v3 ∗
  ptsToU64 (p + 128#64) .full v0 ∗
  ptsToU64 (p + 136#64) .full v1 ∗
  ptsToU64 (p + 144#64) .full v2 ∗
  ptsToU64 (p + 152#64) .full v3 ∗
  ptsTo (p + 160#64) .full bs ∗
  ptsTo (p + 192#64) .full bs ∗
  ptsToUninit (p + 224#64) 16 ∗
  ⌜v0 = v0⌝ ∗
  WidgetSep p

/-! ## 1. `reduceNilWpOpsCore` Scoping on 25-Atom Heaps & Terminators -/

@[expose] public def multiTermFn : IRFn := {
  name := "widget_multi_term"
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    -- blk 0: load + pure add + store + subFlags + condBr
    { params := [.i64, .i64]
      ops := [
        .load .X64 false true 1,
        .pure (.const64 1#64) [],
        .pure .add64 [1, 0],
        .store .X64 4 0,
        .pure .subFlags64 [0, 3]
      ]
      term := .condBr (.flags .EQ 0) 1 [5, 1] 2 [5, 1] },
    -- blk 1: pure add + jump to blk 2
    { params := [.i64, .i64]
      ops := [
        .pure (.const64 2#64) [],
        .pure .add64 [1, 0]
      ]
      term := .jump 2 [3, 0] },
    -- blk 2: pure add + switch to blk 3
    { params := [.i64, .i64]
      ops := [
        .pure (.const64 3#64) [],
        .pure .add64 [1, 0]
      ]
      term := .switch 0 [(10#64, 3, [3, 0])] },
    -- blk 3: pure add + ret
    { params := [.i64, .i64]
      ops := [
        .pure (.const64 4#64) [],
        .pure .add64 [1, 0]
      ]
      term := .ret [0] }
  ]
}

public theorem bench_reduceNilWpOps_25atoms (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (p v0 v1 v2 v3 a : BitVec 64) (bs : List (BitVec 8))
    (post : List Val → SepProp)
    (hret1 : ∀ x,
      (ptsToU64 p .full (v0 + 1#64) ∗
        ptsToU64 (p + 8#64) .full v1 ∗
        ptsToU64 (p + 16#64) .full v2 ∗
        ptsToU64 (p + 24#64) .full v3 ∗
        ptsToU64 (p + 32#64) .full v0 ∗
        ptsToU64 (p + 40#64) .full v1 ∗
        ptsToU64 (p + 48#64) .full v2 ∗
        ptsToU64 (p + 56#64) .full v3 ∗
        ptsToU64 (p + 64#64) .full v0 ∗
        ptsToU64 (p + 72#64) .full v1 ∗
        ptsToU64 (p + 80#64) .full v2 ∗
        ptsToU64 (p + 88#64) .full v3 ∗
        ptsToU64 (p + 96#64) .full v0 ∗
        ptsToU64 (p + 104#64) .full v1 ∗
        ptsToU64 (p + 112#64) .full v2 ∗
        ptsToU64 (p + 120#64) .full v3 ∗
        ptsToU64 (p + 128#64) .full v0 ∗
        ptsToU64 (p + 136#64) .full v1 ∗
        ptsToU64 (p + 144#64) .full v2 ∗
        ptsToU64 (p + 152#64) .full v3 ∗
        ptsTo (p + 160#64) .full bs ∗
        ptsTo (p + 192#64) .full bs ∗
        ptsToUninit (p + 224#64) 16 ∗
        ⌜v0 = v0⌝ ∗
        WidgetSep p) ⊢ post [.i64 x])
    (h10 : v0 + 6#64 = 10#64)
    (h10b : v0 + 4#64 = 10#64) :
    IRReaches multiTermFn callees ab post 0 [.i64 p, .i64 a]
      (bigHeap p v0 v1 v2 v3 bs) := by
  dsimp only [bigHeap]
  ir_enter
  ir_steps
  constructor
  · intro _
    ir_enter
    ir_steps
    ir_enter
    ir_steps
    refine wpSwitch_of_mem_eq (k := 10#64) (tgt := 3) (args := [3, 0]) (by simp [h10]) ?_
    ir_enter
    ir_steps
    exact hret1 _
  · intro _
    ir_enter
    ir_steps
    refine wpSwitch_of_mem_eq (k := 10#64) (tgt := 3) (args := [3, 0]) (by simp [h10b]) ?_
    ir_enter
    ir_steps
    exact hret1 _

/-- Verify `reduceNilWpOpsCore` preserves reflexive equalities `⌜v = v⌝` inside a `ret` postcondition
    without collapsing them to `True` while still normalizing `envGetList`. -/
private theorem ret_preserves_eq_self (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (p v0 v1 v2 v3 : BitVec 64) (bs : List (BitVec 8)) :
    wpOps callees ab [] [.i64 v0] (bigHeap p v0 v1 v2 v3 bs)
      (fun e Q => wpTerm callees (fun _ _ _ => False)
        (fun rv P => P ⊢ ⌜(rv.getD 0 (.i64 0#64)).as64 = v0⌝ ∗ bigHeap p v0 v1 v2 v3 bs)
        (.ret [0]) e Q [] ab (fun _ _ => False)) := by
  ir_pure
  -- Check that the RHS equality is still `v0 = v0` (not collapsed to `True`).
  refine Entails.trans (Entails.of_eq (emp_sepConj _).symm)
    (sepConj_mono (pure_intro (rfl : v0 = v0)) Entails.rfl)

/-! ## 2. Repeated `ir_call` & `ir_sep_apply` in a Crowded 60-Hyp Context -/

/-- `AbiSpec` whose `pre` unfolds to `emp` (tests lazy `pre2` fallback + `tryEmpFastPath`). -/
@[expose] public def empAbiSpec : AbiSpec := {
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp
}

/-- `AbiSpec` with a provable `ite` and a mixed arithmetic + opaque pure precondition. -/
@[expose] public def condPureAbiSpec (tag : Nat) (bs : List (BitVec 8)) : AbiSpec := {
  stackNeed := 0
  pre := fun rb =>
    (if tag = 1 then ptsToU64 rb.x0 .full 0#64 else emp) ∗
    ⌜tag ≤ 10 ∧ WidgetInv rb.x0 bs⌝
  post := fun rb _ => ptsToU64 rb.x0 .full 0#64
}

/-- `AbiSpec` with an `ite` condition over a local hypothesis (`peelSepIte`). -/
@[expose] public def flagIteAbiSpec (flag : BitVec 64) : AbiSpec := {
  stackNeed := 0
  pre := fun rb =>
    if flag = 42#64 then ptsToU64 rb.x0 .full 0#64 else emp
  post := fun rb _ =>
    if flag = 42#64 then ptsToU64 rb.x0 .full 0#64 else emp
}

private theorem widget_sep_step_arith {p : BitVec 64} {n m : Nat} (_h : n ≤ m) :
    WidgetSep p ⊢ WidgetSep p := Entails.rfl

private theorem widget_sep_step_mixed {p : BitVec 64} {n m : Nat} {bs : List (BitVec 8)}
    (_h : n ≤ m ∧ WidgetInv p bs) :
    WidgetSep p ⊢ WidgetSep p := Entails.rfl

set_option linter.unusedVariables false in
/-- 12 sequential `ir_call`s + 12 `ir_sep_apply`s inside a crowded 60-hypothesis local context. -/
public theorem bench_ir_call_and_sep_apply_crowded
    (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (p v0 v1 v2 v3 flag : BitVec 64) (bs : List (BitVec 8))
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 : Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 : BitVec 64)
    -- 60 diverse hypotheses (arithmetic, BitVec register eqs, byte-list eqs, opaque props)
    (hn0 : k0 ≤ 100) (hn1 : k1 ≤ 100) (hn2 : k2 ≤ 100) (hn3 : k3 ≤ 100) (hn4 : k4 ≤ 100)
    (hn5 : k5 ≤ 100) (hn6 : k6 ≤ 100) (hn7 : k7 ≤ 100) (hn8 : k8 ≤ 100) (hn9 : k9 ≤ 100)
    (hr0 : r0 = p + 0x10#64) (hr1 : r1 = p + 0x20#64) (hr2 : r2 = p + 0x30#64)
    (hr3 : r3 = p + 0x40#64) (hr4 : r4 = p + 0x50#64) (hr5 : r5 = p + 0x60#64)
    (hr6 : r6 = p + 0x70#64) (hr7 : r7 = p + 0x80#64) (hr8 : r8 = p + 0x90#64)
    (hr9 : r9 = p + 0xa0#64)
    (hb0 : bs.length = 32) (hb1 : bs ++ [] = bs) (hb2 : [] ++ bs = bs)
    (hb3 : bs.take 32 = bs) (hb4 : bs.drop 0 = bs)
    (ho0 : WidgetInv p bs) (ho1 : WidgetInv (p + 0x08#64) bs)
    (ho2 : WidgetInv (p + 0x10#64) bs) (ho3 : WidgetInv (p + 0x18#64) bs)
    (ho4 : WidgetInv (p + 0x20#64) bs) (ho5 : WidgetInv (p + 0x28#64) bs)
    (ho6 : WidgetInv (p + 0x30#64) bs) (ho7 : WidgetInv (p + 0x38#64) bs)
    (ho8 : WidgetInv (p + 0x40#64) bs) (ho9 : WidgetInv (p + 0x48#64) bs)
    (ha0 : k0 + k1 ≤ 200) (ha1 : k1 + k2 ≤ 200) (ha2 : k2 + k3 ≤ 200) (ha3 : k3 + k4 ≤ 200)
    (ha4 : k4 + k5 ≤ 200) (ha5 : k5 + k6 ≤ 200) (ha6 : k6 + k7 ≤ 200) (ha7 : k7 + k8 ≤ 200)
    (ha8 : k8 + k9 ≤ 200) (ha9 : k9 + k0 ≤ 200)
    (hq0 : r0 ≠ 0#64) (hq1 : r1 ≠ 0#64) (hq2 : r2 ≠ 0#64) (hq3 : r3 ≠ 0#64) (hq4 : r4 ≠ 0#64)
    (hq5 : r5 ≠ 0#64) (hq6 : r6 ≠ 0#64) (hq7 : r7 ≠ 0#64) (hq8 : r8 ≠ 0#64) (hq9 : r9 ≠ 0#64)
    (hcallEmp : callees.hasCall 0 (abiCallSpec 1 1 empAbiSpec))
    (hcallCond : callees.hasCall 1 (abiCallSpec 1 1 (condPureAbiSpec 1 bs)))
    (hcallIte : callees.hasCall 2 (abiCallSpec 1 0 (flagIteAbiSpec flag)))
    (hflag : flag = 42#64) :
    wpOps callees ab
      [ .call 0 [0] 1 0, .call 0 [1] 1 0, .call 0 [2] 1 0, .call 0 [3] 1 0,
        .call 1 [4] 1 0, .call 1 [5] 1 0, .call 1 [6] 1 0, .call 1 [7] 1 0,
        .call 2 [8] 0 0, .call 2 [8] 0 0, .call 2 [8] 0 0, .call 2 [8] 0 0 ]
      [.i64 p]
      (ptsToU64 p .full 0#64 ∗ bigHeap (p + 0x100#64) v0 v1 v2 v3 bs ∗ WidgetSep p)
      (fun _ _ => True) := by
  -- 4 calls with `empAbiSpec` (lazy `pre2` -> `tryEmpFastPath`)
  ir_call hcallEmp with a0
  ir_call hcallEmp with a1
  ir_call hcallEmp with a2
  ir_call hcallEmp with a3
  -- 4 calls with `condPureAbiSpec` (`peelSepIte` + `buildIrPureAugmentedPreEnt` mixed pure)
  ir_call hcallCond with b0
  rotate_left; · exact ⟨by omega, ho0⟩
  ir_call hcallCond with b1
  rotate_left; · exact ⟨by omega, ho0⟩
  ir_call hcallCond with b2
  rotate_left; · exact ⟨by omega, ho0⟩
  ir_call hcallCond with b3
  rotate_left; · exact ⟨by omega, ho0⟩
  -- 4 calls with `flagIteAbiSpec` (peeled via `hflag`)
  ir_call hcallIte
  ir_call hcallIte
  ir_call hcallIte
  ir_call hcallIte
  -- 12 `ir_sep_apply` calls (6 arithmetic auto-closed + 6 mixed-And leaving side goals)
  ir_sep_apply (widget_sep_step_arith (p := p) (n := k0) (m := 100) _)
  ir_sep_apply (widget_sep_step_arith (p := p) (n := k1) (m := 100) _)
  ir_sep_apply (widget_sep_step_arith (p := p) (n := k2) (m := 100) _)
  ir_sep_apply (widget_sep_step_arith (p := p) (n := k3) (m := 100) _)
  ir_sep_apply (widget_sep_step_arith (p := p) (n := k4) (m := 100) _)
  ir_sep_apply (widget_sep_step_arith (p := p) (n := k5) (m := 100) _)
  ir_sep_apply (widget_sep_step_mixed (p := p) (n := k0 + 1) (m := 200) (bs := bs) _)
  rotate_left; · exact ⟨by omega, ho0⟩
  ir_sep_apply (widget_sep_step_mixed (p := p) (n := k1 + 1) (m := 200) (bs := bs) _)
  rotate_left; · exact ⟨by omega, ho0⟩
  ir_sep_apply (widget_sep_step_mixed (p := p) (n := k2 + 1) (m := 200) (bs := bs) _)
  rotate_left; · exact ⟨by omega, ho0⟩
  ir_sep_apply (widget_sep_step_mixed (p := p) (n := k3 + 1) (m := 200) (bs := bs) _)
  rotate_left; · exact ⟨by omega, ho0⟩
  ir_sep_apply (widget_sep_step_mixed (p := p) (n := k4 + 1) (m := 200) (bs := bs) _)
  rotate_left; · exact ⟨by omega, ho0⟩
  ir_sep_apply (widget_sep_step_mixed (p := p) (n := k5 + 1) (m := 200) (bs := bs) _)
  rotate_left; · exact ⟨by omega, ho0⟩
  exact wpOps.nil trivial

/-! ## 3. Context-Pruned `tryBvOmegaEq` (`findMatchingCell` Pass 2) in Crowded Context -/

set_option linter.unusedVariables false in
public theorem bench_tryBvOmegaEq_crowded
    (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (sp off1 off2 aliasOff : BitVec 64)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : BitVec 64)
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 : Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 : BitVec 64)
    (hn0 : k0 ≤ 100) (hn1 : k1 ≤ 100) (hn2 : k2 ≤ 100) (hn3 : k3 ≤ 100) (hn4 : k4 ≤ 100)
    (hn5 : k5 ≤ 100) (hn6 : k6 ≤ 100) (hn7 : k7 ≤ 100) (hn8 : k8 ≤ 100) (hn9 : k9 ≤ 100)
    (hr0 : r0 = sp + 0x100#64) (hr1 : r1 = sp + 0x110#64) (hr2 : r2 = sp + 0x120#64)
    (hr3 : r3 = sp + 0x130#64) (hr4 : r4 = sp + 0x140#64) (hr5 : r5 = sp + 0x150#64)
    (hr6 : r6 = sp + 0x160#64) (hr7 : r7 = sp + 0x170#64) (hr8 : r8 = sp + 0x180#64)
    (hr9 : r9 = sp + 0x190#64)
    (halias : aliasOff = off1 + off2 + 8#64) :
    wpOps callees ab
      [ .pure .add64 [2, 1],
        .pure .add64 [0, 1],
        .load .X64 false true 0,
        .pure (.const64 8#64) [],
        .pure .add64 [2, 0],
        .load .X64 false true 0,
        .store .X64 1 0 ]
      [.i64 off2, .i64 off1, .i64 sp]
      (ptsToU64 (sp + off1 + 0#64) .full v0 ∗
       ptsToU64 (sp + off1 + 8#64) .full v1 ∗
       ptsToU64 (sp + off1 + 16#64) .full v2 ∗
       ptsToU64 (sp + off1 + 24#64) .full v3 ∗
       ptsToU64 (sp + off1 + 32#64) .full v4 ∗
       ptsToU64 (sp + off1 + 40#64) .full v5 ∗
       ptsToU64 (sp + off1 + 48#64) .full v6 ∗
       ptsToU64 (sp + off1 + 56#64) .full v7 ∗
       ptsToU64 (sp + off1 + 64#64) .full v8 ∗
       ptsToU64 (sp + off1 + 72#64) .full v9 ∗
       ptsToU64 (sp + (off1 + off2)) .full v10 ∗
       ptsToU64 (sp + aliasOff) .full v11)
      (fun _ _ => True) := by
  ir_steps

/-! ## 4. Negative `#guard_msgs` Regression Tests -/

-- `ir_call` must still fail cleanly when a required spatial precondition is missing.
/--
error: ir_call: failed to frame precondition
  P = emp
against callee precondition
  spec.pre = ptsToU64 p Dfrac.full 0#64
-/
#guard_msgs in
private theorem neg_ir_call_missing_pre (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (p : BitVec 64)
    (hcall : callees.hasCall 0 (abiCallSpec 1 0
      { stackNeed := 0, pre := fun rb => ptsToU64 rb.x0 .full 0#64, post := fun _ _ => emp })) :
    wpOps callees ab [.call 0 [0] 0 0] [.i64 p] emp (fun _ _ => True) := by
  ir_call hcall

-- `ir_sep_apply` must leave an unprovable non-arithmetic side obligation open as a subgoal.
/--
error: unsolved goals
callees : CalleeEnv
ab : AllocaId → BitVec 64
p : BitVec 64
bs : List (BitVec 8)
⊢ 0 ≤ 1 ∧ WidgetInv p bs
-/
#guard_msgs in
private theorem neg_ir_sep_apply_leaves_opaque_side_goal
    (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (p : BitVec 64) (bs : List (BitVec 8)) :
    wpOps callees ab [] [] (WidgetSep p) (fun _ _ => True) := by
  ir_sep_apply (widget_sep_step_mixed (p := p) (n := 0) (m := 1) (bs := bs) _)
  exact wpOps.nil trivial

/-! ## 5. Strict Standard-Axiom Hygiene Pins -/

/--
info: 'VDec.Testing.IrTacticsPerf.bench_reduceNilWpOps_25atoms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms bench_reduceNilWpOps_25atoms

/--
info: 'VDec.Testing.IrTacticsPerf.bench_ir_call_and_sep_apply_crowded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms bench_ir_call_and_sep_apply_crowded

/--
info: 'VDec.Testing.IrTacticsPerf.bench_tryBvOmegaEq_crowded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms bench_tryBvOmegaEq_crowded

end VDec.Testing.IrTacticsPerf
