/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Regression Tests for `ProofLib` Symbolic Execution, `BV`, & `#derive_fn_specs` Upgrades

Covers positive and negative (`#guard_msgs`) tests for:
1. Symbolic `csinv` with `XZR` (`zetaHave := true, letToHave := false` + inlined `evalCondSelectPure`).
2. `PState` flag field `@[simp]` projections and symbolic `Bool` `ite` width/comparison lemmas.
3. Per-conjunct `∧` splitting in `proveNatSideProp?` for mixed `BitVec` + `Nat` bounds.
4. Indirect `BLR Xn` calls (existential callback + zero-argument `@[fn_spec]` symbol dispatch),
   indirect `BR Xn` tail calls, and `.jump26` tail calls after caller-saved argument setup.
5. Disjunctive `∨ₛ` postcondition (`sym_or_left`, `sym_or_right`) and precondition (`sym_split_or`) tactics.
6. `#derive_fn_specs` warning when a public `AbiSpec` definition lacks `@[expose]`.
-/

public section

set_option autoImplicit false

namespace AtomSep.Testing.FrictionUpgrades

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-! ## 1. Symbolic `csinc` with `XZR` & `subPState` Flag Reduction -/

@[expose] def alphaCsincAtom : CodeAtom :=
  { id := { unit := "alpha_test.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0xf100001f#32, -- 0x00: cmp x0, #0
      0x9a9f1548#32, -- 0x04: csinc x8, x10, xzr, ne
      0x91000508#32, -- 0x08: add x8, x8, #1
      0xaa0803e0#32, -- 0x0c: mov x0, x8
      0xd65f03c0#32  -- 0x10: ret
    ] }

theorem test_csinc_xzr_symbolic (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr alphaCsincAtom.id)
      (CodeAtomLoaded alphaCsincAtom pl)
      { stackNeed := 0
        pre := fun _ => emp
        post := fun rb rb' =>
          ⌜rb'.x0 = (if (rb.x0 == 0#64) = false then rb.x10 else 1#64) + 1#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_steps
  sym_ret

/-! ## 2. `addPState` Projections & Symbolic `Bool` `ite` Width/Comparison Folding -/

@[expose] def alphaFlagsIteAtom : CodeAtom :=
  { id := { unit := "alpha_test.o", idx := 1 }
    align := 4
    bytes := wordsToBytes [
      0xb1000408#32, -- 0x00: adds x8, x0, #1
      0x9a9f07e0#32, -- 0x04: cset x0, ne  (csinc x0, xzr, xzr, eq)
      0xd65f03c0#32  -- 0x08: ret
    ] }

theorem test_addPState_and_ite_simp (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (b : Bool) :
    AbiCallOk onExit (pl.atomAddr alphaFlagsIteAtom.id)
      (CodeAtomLoaded alphaFlagsIteAtom pl)
      { stackNeed := 0
        pre := fun rb => ⌜rb.x0.toNat + 4096 ≤ 2 ^ 64 ∧
          ((if b then 1#64 else 0#64).truncate 32 != 0#32) = b⌝
        post := fun _ rb' => ⌜rb'.x0 = 1#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv as ⟨hbound, _hb⟩
  have hno : rb0.x0 ≠ ~~~0#64 := by
    intro heq
    rw [heq] at hbound
    have hval : (~~~0#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega
  have hfalse : (rb0.x0 + 1#64 == 0#64) = false := bv64_add_one_beq_zero_eq_false hno
  sym_steps
  sym_ret

/-! ## 3. Mixed `BitVec` + `Nat` Conjunction Discharge in `sym_call` & `.jump26` Tail-Call -/

@[expose] def widgetImplAtom : CodeAtom :=
  { id := { unit := "alpha_test.o", idx := 2 }
    align := 4
    bytes := wordsToBytes [
      0x8b020000#32, -- 0x00: add x0, x0, x2
      0xd65f03c0#32  -- 0x04: ret
    ] }

@[expose] def widgetImplSpec (flagVal : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64 ∧ rb.x1.toNat + 4096 ≤ 2 ^ 36 ∧ rb.x2 = flagVal⌝ ∗
    ptsToU64 rb.x0 .full 0#64
  post := fun rb rb' =>
    ptsToU64 rb.x0 .full 0#64 ∗ ⌜rb'.x0 = rb.x0 + flagVal⌝

theorem widget_impl_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (flagVal : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr widgetImplAtom.id)
      (CodeAtomLoaded widgetImplAtom pl)
      (widgetImplSpec flagVal) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [widgetImplSpec]
  sym_open_inv as ⟨_hx0, _hx1, hflag⟩
  sym_steps
  subst hflag
  sym_ret

@[expose] def widgetTailWrapperAtom : CodeAtom :=
  { id := { unit := "alpha_test.o", idx := 3 }
    align := 4
    bytes := wordsToBytes [
      0xd2800022#32, -- 0x00: mov x2, #1
      0x14000000#32  -- 0x04: b   widgetImplAtom (.jump26)
    ]
    relocs := [
      { offset := 0x04, kind := .jump26, target := .atom widgetImplAtom.id 0, addend := 0 }
    ] }

@[expose] def widgetTailWrapperSpec : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64 ∧ rb.x1.toNat + 8192 ≤ 2 ^ 36⌝ ∗
    ptsToU64 rb.x0 .full 0#64
  post := fun rb rb' =>
    ptsToU64 rb.x0 .full 0#64 ∗ ⌜rb'.x0 = rb.x0 + 1#64⌝

theorem test_tail_jump26_and_mixed_conj (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hven : pl.veneerAt widgetTailWrapperAtom.id 0x04 = none) :
    AbiCallOk onExit (pl.atomAddr widgetTailWrapperAtom.id)
      (CodeAtomLoaded widgetTailWrapperAtom pl ∗ CodeAtomLoaded widgetImplAtom pl)
      widgetTailWrapperSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [widgetTailWrapperSpec]
  sym_open_inv as ⟨hx0, hx1⟩
  sym_steps
  sym_call (widget_impl_atom_ok onExit pl 1#64)

/-! ## 4. Indirect `BLR Xn`, Vtable `@[fn_spec]` Lookup, Indirect Tail `BR Xn`, & Negative Test -/

@[expose] def widgetVtableCalleeAtom : CodeAtom :=
  { id := { unit := "alpha_test.o", idx := 4 }
    align := 4
    bytes := wordsToBytes [
      0x91001c00#32, -- 0x00: add x0, x0, #7
      0xd65f03c0#32  -- 0x04: ret
    ] }

@[expose] def widgetVtableCalleeSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 7#64⌝

theorem widget_vtable_op_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetVtableCalleeAtom.id)
      (CodeAtomLoaded widgetVtableCalleeAtom pl)
      widgetVtableCalleeSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [widgetVtableCalleeSpec]
  sym_steps
  sym_ret

#derive_fn_specs sym "widget_vtable_op" from widget_vtable_op_atom_ok

@[expose] def widgetBlrCallerAtom : CodeAtom :=
  { id := { unit := "alpha_test.o", idx := 5 }
    align := 4
    bytes := wordsToBytes [
      0xd10043ff#32, -- 0x00: sub sp, sp, #16
      0xf90003fe#32, -- 0x04: str x30, [sp]
      0xf9400028#32, -- 0x08: ldr x8, [x1]
      0xd63f0100#32, -- 0x0c: blr x8
      0xf94003fe#32, -- 0x10: ldr x30, [sp]
      0x910043ff#32, -- 0x14: add sp, sp, #16
      0xd65f03c0#32  -- 0x18: ret
    ] }

-- (a) Bare zero-argument `sym_call` on `BLR x8` after loading `pl.symAddr "widget_vtable_op"`!
theorem test_indirect_blr_vtable_fn_spec (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym : pl.symAddr "widget_vtable_op" = pl.atomAddr widgetVtableCalleeAtom.id) :
    AbiCallOk onExit (pl.atomAddr widgetBlrCallerAtom.id)
      (CodeAtomLoaded widgetBlrCallerAtom pl ∗ CodeAtomLoaded widgetVtableCalleeAtom pl)
      { stackNeed := 16
        pre := fun rb => ptsToU64 rb.x1 .discarded (pl.symAddr "widget_vtable_op")
        post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 7#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_stack_alloc 16
  sym_steps
  sym_call
  sym_steps
  sym_stack_free
  sym_ret

-- (b) Indirect `BLR x8` against an existential callback address `fnPtr : BitVec 64`!
theorem test_indirect_blr_callback (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fnPtr : BitVec 64) (cbCtx : SepProp) [SepPersistent cbCtx]
    (hcb : AbiCallOk onExit fnPtr cbCtx widgetVtableCalleeSpec) :
    AbiCallOk onExit (pl.atomAddr widgetBlrCallerAtom.id)
      (CodeAtomLoaded widgetBlrCallerAtom pl ∗ cbCtx)
      { stackNeed := 16
        pre := fun rb => ptsToU64 rb.x1 .discarded fnPtr
        post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 7#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_stack_alloc 16
  sym_steps
  sym_call hcb
  sym_steps
  sym_stack_free
  sym_ret

-- (c) Indirect tail-call `BR x8` after caller-saved argument setup
@[expose] def widgetTailBrAtom : CodeAtom :=
  { id := { unit := "alpha_test.o", idx := 6 }
    align := 4
    bytes := wordsToBytes [
      0x91000800#32, -- 0x00: add x0, x0, #2
      0xd61f0100#32  -- 0x04: br  x8
    ] }

theorem test_indirect_tail_br (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fnPtr : BitVec 64) (cbCtx : SepProp) [SepPersistent cbCtx]
    (hcb : AbiCallOk onExit fnPtr cbCtx widgetVtableCalleeSpec) :
    AbiCallOk onExit (pl.atomAddr widgetTailBrAtom.id)
      (CodeAtomLoaded widgetTailBrAtom pl ∗ cbCtx)
      { stackNeed := 0
        pre := fun rb => ⌜rb.x8 = fnPtr⌝
        post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 9#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv as ⟨hx8⟩
  subst fnPtr
  sym_steps
  sym_call hcb

-- (d) Negative `#guard_msgs` test: `sym_call` on a non-call instruction fails with a clear message
/--
error: sym_call: expected `.call26`/`.jump26` relocation or indirect `blr`/`br` at offset 0, got `Instr.addSubImm RegWidth.W64
  AddSubOp.ADD (Reg.gpr 0#5) (Reg.gpr 0#5) (2#12) false`
-/
#guard_msgs in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (fnPtr : BitVec 64) (cbCtx : SepProp) [SepPersistent cbCtx]
    (hcb : AbiCallOk onExit fnPtr cbCtx widgetVtableCalleeSpec) :
    AbiCallOk onExit (pl.atomAddr widgetTailBrAtom.id)
      (CodeAtomLoaded widgetTailBrAtom pl ∗ cbCtx)
      { stackNeed := 0
        pre := fun rb => ⌜rb.x8 = fnPtr⌝
        post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 9#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_call hcb

/-! ## 5. Disjunctive `∨ₛ` Postcondition (`sym_or_left`/`sym_or_right`) & Precondition (`sym_split_or`) -/

@[expose] def widgetOrAtom : CodeAtom :=
  { id := { unit := "alpha_test.o", idx := 7 }
    align := 4
    bytes := wordsToBytes [
      0xb4000060#32, -- 0x00: cbz x0, 0x0c
      0xd2800020#32, -- 0x04: mov x0, #1
      0xd65f03c0#32, -- 0x08: ret
      0xd2800000#32, -- 0x0c: mov x0, #0
      0xd65f03c0#32  -- 0x10: ret
    ] }

@[expose] def widgetOrSpec : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU64 rb.x1 .full 5#64
  post := fun rb rb' =>
    ptsToU64 rb.x1 .full 5#64 ∗
      ((⌜rb.x0 = 0#64 ∧ rb'.x0 = 0#64⌝) ∨ₛ (⌜rb.x0 ≠ 0#64 ∧ rb'.x0 = 1#64⌝))

theorem widget_or_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetOrAtom.id)
      (CodeAtomLoaded widgetOrAtom pl)
      widgetOrSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [widgetOrSpec]
  sym_branch hzero
  · sym_steps
    sym_or_left
    sym_ret
    exact beq_iff_eq.mp hzero
  · sym_steps
    sym_or_right
    sym_ret
    intro h0
    rw [h0] at hzero
    cases hzero

#derive_fn_specs sym "widget_or" from widget_or_atom_ok

@[expose] def widgetOrCallerAtom : CodeAtom :=
  { id := { unit := "alpha_test.o", idx := 8 }
    align := 4
    bytes := wordsToBytes [
      0xd10043ff#32, -- 0x00: sub sp, sp, #16
      0xf90003fe#32, -- 0x04: str x30, [sp]
      0x94000000#32, -- 0x08: bl  widget_or
      0xf94003fe#32, -- 0x0c: ldr x30, [sp]
      0x910043ff#32, -- 0x10: add sp, sp, #16
      0xd65f03c0#32  -- 0x14: ret
    ]
    relocs := [
      { offset := 0x08, kind := .call26, target := .sym "widget_or" false, addend := 0 }
    ] }

theorem test_sym_split_or_after_call (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym : pl.symAddr "widget_or" = pl.atomAddr widgetOrAtom.id)
    (hven : pl.veneerAt widgetOrCallerAtom.id 0x08 = none) :
    AbiCallOk onExit (pl.atomAddr widgetOrCallerAtom.id)
      (CodeAtomLoaded widgetOrCallerAtom pl ∗ CodeAtomLoaded widgetOrAtom pl)
      { stackNeed := 16
        pre := fun rb => ptsToU64 rb.x1 .full 5#64
        post := fun rb rb' => ptsToU64 rb.x1 .full 5#64 ∗ ⌜rb'.x0.toNat ≤ 1⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_stack_alloc 16
  sym_steps
  sym_call
  sym_split_or
  · sym_open_inv as ⟨_hc0, hr0⟩
    sym_steps
    sym_stack_free
    sym_ret
    rw [hr0]
    decide
  · sym_open_inv as ⟨_hc1, hr1⟩
    sym_steps
    sym_stack_free
    sym_ret
    rw [hr1]
    decide

-- Negative `#guard_msgs` test: `sym_or_left` on a postcondition without `∨ₛ`
/--
error: sym_or_left: no `∨ₛ` (`sepOr`) found in `Reaches` postcondition `fun pc' =>
  ⌜pc' = rb0.x30⌝ ∗
    sepExists fun rb' =>
      ⌜CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 0 ∗ ⌜rb'.x0 = rb0.x0 + 7#64⌝`
-/
#guard_msgs in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetVtableCalleeAtom.id)
      (CodeAtomLoaded widgetVtableCalleeAtom pl)
      widgetVtableCalleeSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [widgetVtableCalleeSpec]
  sym_or_left

/-! ## 6. `#derive_fn_specs` Missing-`@[expose]` Warning Test -/

-- Intentionally omit `@[expose]` inside `public section`!
def unexposedWidgetSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 7#64⌝

theorem unexposed_widget_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetVtableCalleeAtom.id)
      (CodeAtomLoaded widgetVtableCalleeAtom pl)
      unexposedWidgetSpec :=
  widget_vtable_op_atom_ok onExit pl

set_option warningAsError false in
/--
warning: `#derive_fn_specs`: target `AbiSpec` `AtomSep.Testing.FrictionUpgrades.unexposedWidgetSpec` lacks `@[expose]`; mark it `@[expose]` so downstream modules can reduce `.pre`/`.post`/`.stackNeed` in `sym_call`
-/
#guard_msgs in
#derive_fn_specs sym "unexposed_widget" from unexposed_widget_atom_ok

/-! ## 7. `O(1)` Large-Offset Spatial Address Matching & `sep_perm` Trailing-`?R` Split -/

set_option maxHeartbeats 40000 in
theorem test_large_offset_sep_perm_trailing_mvar (s : BitVec 64) (v0 v1 v2 v3 : BitVec 64) :
    ∃ R : SepProp,
      (ptsToU64 (s + 0x20000#64) .full v0 ∗
       ptsToU64 (s + 0x10000#64) .full v1 ∗
       ptsToU64 (s + 0x1730#64) .full v2 ∗
       ptsToU64 (s + 0x10#64) .full v3) =
      (ptsToU64 (s + 0x10#64) .full v3 ∗ ptsToU64 (s + 0x1730#64) .full v2 ∗ R) :=
  ⟨_, by sep_perm⟩

/--
error: sep_perm: spatial expressions are not equal permutations:
  LHS: ptsToU64 (s + 65536#64) Dfrac.full v0
  RHS: ptsToU64 (s + 16#64) Dfrac.full v0 ∗ R
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
example (s : BitVec 64) (v0 : BitVec 64) (R : SepProp) :
    ptsToU64 (s + 0x10000#64) .full v0 = (ptsToU64 (s + 0x10#64) .full v0 ∗ R) := by
  sep_perm

/-! ## 8. `O(1)` Multi-Megabyte `@[fn_spec]` Offset Scan & `LinkPlacement` Projection Matching -/

@[expose] def alphaOffsetPlacement (base : BitVec 64) : LinkPlacement :=
  { atomAddr := fun id =>
      if id == widgetBlrCallerAtom.id then base
      else base + 0x02000000#64 }

@[fn_spec "__alpha_megabyte_decoy"]
theorem alpha_megabyte_decoy_ok (onExit : ProcessOutcome → Prop) (base : BitVec 64) :
    AbiCallOk onExit (base + 0x01000000#64)
      (CodeAtomLoaded widgetVtableCalleeAtom { atomAddr := fun _ => base + 0x01000000#64 })
      widgetVtableCalleeSpec :=
  widget_vtable_op_atom_ok onExit { atomAddr := fun _ => base + 0x01000000#64 }

@[fn_spec "__alpha_megabyte_target"]
theorem alpha_megabyte_target_ok (onExit : ProcessOutcome → Prop) (base : BitVec 64) :
    AbiCallOk onExit (base + 0x02000000#64)
      (CodeAtomLoaded widgetVtableCalleeAtom (alphaOffsetPlacement base))
      widgetVtableCalleeSpec := by
  have hat : (alphaOffsetPlacement base).atomAddr widgetVtableCalleeAtom.id = base + 0x02000000#64 := rfl
  rw [← hat]
  exact widget_vtable_op_atom_ok onExit (alphaOffsetPlacement base)

set_option maxHeartbeats 40000 in
theorem test_blr_megabyte_offset_fn_spec_scan (onExit : ProcessOutcome → Prop) (base : BitVec 64) :
    let pl := alphaOffsetPlacement base
    AbiCallOk onExit (pl.atomAddr widgetBlrCallerAtom.id)
      (CodeAtomLoaded widgetBlrCallerAtom pl ∗ CodeAtomLoaded widgetVtableCalleeAtom pl)
      { stackNeed := 16
        pre := fun rb => ptsToU64 rb.x1 .discarded (base + 0x02000000#64)
        post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 7#64⌝ } := by
  intro pl
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_stack_alloc 16
  sym_steps
  sym_call
  sym_steps
  sym_stack_free
  sym_ret

set_option maxHeartbeats 25000 in
theorem test_link_placement_proj_sep_perm (pl : LinkPlacement) (v0 v1 v2 : BitVec 64) :
    ∃ R : SepProp,
      (ptsToU64 (pl.symAddr "alpha_sym_a") .full v0 ∗
       ptsToU64 (pl.atomAddr widgetOrAtom.id) .full v1 ∗
       ptsToU64 (pl.symAddr "alpha_sym_b") .full v2) =
      (ptsToU64 (pl.symAddr "alpha_sym_b") .full v2 ∗ R) :=
  ⟨_, by sep_perm⟩

/-! ## 9. Compound `sepConj` Persistent Context Guard, Large `ROData` Skip, & `veneerAt` Hint -/

@[expose] def bigNopCallerAtom : CodeAtom :=
  { id := { unit := "alpha_test.o", idx := 30 }
    align := 4
    bytes := wordsToBytes ([
      0xa9bf7bfd#32, -- 0x00: stp x29, x30, [sp, #-16]!
      0x94000000#32, -- 0x04: bl big_callee
      0xa8c17bfd#32, -- 0x08: ldp x29, x30, [sp], #16
      0xd65f03c0#32  -- 0x0c: ret
    ] ++ List.replicate 80 0xd503201f#32)
    relocs := [{ offset := 4, kind := .call26, target := .sym "big_callee" false, addend := 0 }] }

@[expose] def bigNopCalleeAtom : CodeAtom :=
  { id := { unit := "alpha_test.o", idx := 31 }
    align := 4
    bytes := wordsToBytes ([
      0x91000400#32, -- 0x00: add x0, x0, #1
      0xd65f03c0#32  -- 0x04: ret
    ] ++ List.replicate 80 0xd503201f#32) }

@[expose] def bigDistractorRoAtom : ObjDataAtom :=
  { id := { unit := "alpha_test.o", idx := 32 }
    kind := .rodata
    size := 1024
    align := 8
    bytes := List.replicate 1024 0x5a#8
    relocs := [] }

@[expose] def bigRoSliceAtom : ObjDataAtom :=
  { id := { unit := "alpha_test.o", idx := 33 }
    kind := .rodata
    size := 8
    align := 8
    bytes := Arm64.leBytes64 0x42#64
    relocs := [] }

@[expose] def bigCalleeSpec (roVal : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU64 rb.x1 .discarded roVal
  post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 1#64⌝

theorem big_callee_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (extraCtx : SepProp) [SepPersistent extraCtx] (roVal : BitVec 64)
    (hsym : pl.symAddr "big_callee" = pl.atomAddr bigNopCalleeAtom.id) :
    AbiCallOk onExit (pl.symAddr "big_callee")
      (CodeAtomLoaded bigNopCalleeAtom pl ∗ extraCtx)
      (bigCalleeSpec roVal) := by
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [bigCalleeSpec]
  sym_steps
  sym_ret

set_option maxHeartbeats 40000 in
theorem test_compound_ctx_and_big_rodata_sym_call (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (extraCtx : SepProp) [SepPersistent extraCtx]
    (hsym : pl.symAddr "big_callee" = pl.atomAddr bigNopCalleeAtom.id)
    (hv4 : pl.veneerAt bigNopCallerAtom.id 4 = none) :
    AbiCallOk onExit (pl.atomAddr bigNopCallerAtom.id)
      (CodeAtomLoaded bigNopCallerAtom pl ∗ RODataAtomLoaded bigDistractorRoAtom pl ∗
       RODataAtomLoaded bigRoSliceAtom pl ∗ CodeAtomLoaded bigNopCalleeAtom pl ∗ extraCtx)
      { stackNeed := 16
        pre := fun rb => ⌜rb.x1 = pl.atomAddr bigRoSliceAtom.id⌝
        post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 1#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv as ⟨hx1⟩
  sym_stack_alloc 16
  sym_steps
  rw [hx1]
  sym_call (big_callee_sym_ok onExit pl extraCtx 0x42#64 hsym)
  sym_steps
  sym_stack_free
  sym_ret

/-- check `pl.veneerAt ... 4 = none` in scope -/
#guard_msgs (substring := true) in
theorem test_missing_veneer_hint (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (extraCtx : SepProp) [SepPersistent extraCtx]
    (hsym : pl.symAddr "big_callee" = pl.atomAddr bigNopCalleeAtom.id) :
    AbiCallOk onExit (pl.atomAddr bigNopCallerAtom.id)
      (CodeAtomLoaded bigNopCallerAtom pl ∗ RODataAtomLoaded bigRoSliceAtom pl ∗
       CodeAtomLoaded bigNopCalleeAtom pl ∗ extraCtx)
      { stackNeed := 16
        pre := fun rb => ⌜rb.x1 = pl.atomAddr bigRoSliceAtom.id⌝
        post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 1#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv as ⟨hx1⟩
  sym_stack_alloc 16
  sym_steps
  rw [hx1]
  sym_call (big_callee_sym_ok onExit pl extraCtx 0x42#64 hsym)
  sym_ret

/-! ## 9. Scaled-Index (`<<<`, `*`) & `BitVec.ofNat` (`+`, `*`) Alignment Prover -/

@[expose] def scaledLoadAtom : CodeAtom :=
  { id := { unit := "alpha_test.o", idx := 12 }
    align := 4
    bytes := wordsToBytes [
      0xc8dffc00#32, -- 0x00: ldar x0, [x0]
      0x8b020c21#32, -- 0x04: add  x1, x1, x2, lsl #3
      0xc8dffc23#32, -- 0x08: ldar x3, [x1]
      0x8b030000#32, -- 0x0c: add  x0, x0, x3
      0xd65f03c0#32  -- 0x10: ret
    ] }

theorem test_scaled_and_ofNat_mul_alignment (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (base arr : BitVec 64) (idx : Nat) (v0 v1 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr scaledLoadAtom.id)
      (CodeAtomLoaded scaledLoadAtom pl)
      { stackNeed := 0
        pre := fun rb =>
          ⌜base.toNat % 8 = 0 ∧ arr.toNat % 8 = 0 ∧
            rb.x0 = base + BitVec.ofNat 64 (16 + 8 * idx + 8) ∧ rb.x1 = arr⌝ ∗
          ptsToU64 (base + BitVec.ofNat 64 (16 + 8 * idx + 8)) .full v0 ∗
          ptsToU64 (arr + rb.x2 <<< 3) .full v1
        post := fun rb rb' =>
          ptsToU64 (base + BitVec.ofNat 64 (16 + 8 * idx + 8)) .full v0 ∗
          ptsToU64 (arr + rb.x2 <<< 3) .full v1 ∗
          ⌜rb'.x0 = v0 + v1⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv as ⟨hbase, harr, hx0, hx1⟩
  cases rb0
  dsimp only at hsp hx0 hx1 ⊢
  rw [hx0, hx1]
  sym_steps
  sym_ret

/-- could not prove alignment condition -/
#guard_msgs (substring := true) in
example (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (base : BitVec 64) (idx : Nat) (v0 : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr scaledLoadAtom.id)
      (CodeAtomLoaded scaledLoadAtom pl)
      { stackNeed := 0
        pre := fun rb =>
          ⌜base.toNat % 8 = 0 ∧ rb.x0 = base + BitVec.ofNat 64 (4 * idx)⌝ ∗
          ptsToU64 (base + BitVec.ofNat 64 (4 * idx)) .full v0
        post := fun _ _ => emp } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv as ⟨hbase, hx0⟩
  cases rb0
  dsimp only at hsp hx0 ⊢
  rw [hx0]
  sym_step

end AtomSep.Testing.FrictionUpgrades

end
