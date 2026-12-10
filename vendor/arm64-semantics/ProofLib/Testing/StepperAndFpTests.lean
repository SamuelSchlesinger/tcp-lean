/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Regression Tests for Symbolic Stepper, Scalar FP, Stack-Free, & Call Dispatch

Covers positive theorems and negative (`#guard_msgs`) regression tests for:
1. Symbolic `CCMP` / `CCMN` (64-bit and 32-bit, immediate and register forms) tuple unpacking
   in `sym_steps` / `sym_block` followed by `sym_branch` / `CSET`.
2. Scalar IEEE-754 floating-point and integer↔FP `evalPureInstr?` stepping across
   `.fpDataProc1`, `.fpDataProc2`, `.fpDataProc3`, `.fpCondCompare`, `.fpCondSelect`,
   `.fpFixedConv`, and `.fmovGprVec` (GPR↔FP integer conversions).
3. Symbolic-offset sub-slice read/write fallback in `sym_step` / `sym_block` (including
   multi-buffer disambiguation, `RODataAtomLoaded`, opt-in `atomsep.stepper.symWriteSlice`),
   plus direct unit tests for `Reaches.step_evalMemRead_bvSlice_in_ctx`,
   `Reaches.step_evalMemWrite_bvSlice_in_ctx`, and `Reaches.step_evalMemRead_exact_in_ctx`.
4. Auto-join, recursive `@[expose]` bundle unfolding, local-`let` slot addresses, and
   symbolic-length handling in `sym_stack_free`, plus gap-span error reporting.
5. Intra-atom `BL` (forward, self-recursive, `atomsep.stepper.stopOnIntraBl`, and
   `CodeAtomRangeLoaded`) and non-zero-addend `.call26` / `.jump26` dispatch in `sym_call`.
-/

public section

set_option autoImplicit false

namespace AtomSep.Testing.StepperAndFp

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-! ## 1. Symbolic `CCMP` / `CCMN` Tuple Unpacking -/

example :
    Arm64.decode 0xfa450804#32 =
      some (.condCompareImm .W64 true .x0 5#5 4#4 .EQ) := rfl

example :
    Arm64.decode 0xba411000#32 =
      some (.condCompareReg .W64 false .x0 .x1 0#4 .NE) := rfl

example :
    Arm64.decode 0x7a418004#32 =
      some (.condCompareReg .W32 true .x0 .x1 4#4 .HI) := rfl

example :
    Arm64.decode 0x3a431800#32 =
      some (.condCompareImm .W32 false .x0 3#5 0#4 .NE) := rfl

example :
    Arm64.decode 0x9a9f17e2#32 =
      some (.condSelect .W64 .CSINC .x2 .xzr .xzr .NE) := rfl

@[expose] def widgetCcmp64ImmAtom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0xfa450804#32, -- 0x00: ccmp x0, #5, #4, eq
      0x54000060#32, -- 0x04: b.eq +12 (-> 0x10)
      0xd2800020#32, -- 0x08: mov  x0, #1
      0xd65f03c0#32, -- 0x0c: ret
      0xd2800040#32, -- 0x10: mov  x0, #2
      0xd65f03c0#32  -- 0x14: ret
    ]
    relocs := [] }

/-- Positive test: 64-bit immediate `CCMP` under completely symbolic `rb0.pstate` steps cleanly
    through `sym_block` into a flat `MachineRegs.mk`, stopping at `B.EQ` for `sym_branch`. -/
theorem test_ccmp64_imm_sym_block_branch
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetCcmp64ImmAtom.id)
      (CodeAtomLoaded widgetCcmp64ImmAtom pl)
      { stackNeed := 0
        pre := fun _ => emp
        post := fun rb0 rb' =>
          ⌜rb'.x0 =
            (if (if rb0.pstate.z then rb0.x0 == 5#64 else true) then 2#64 else 1#64)⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv
  sym_block!
  sym_branch hbr
  · sym_steps
    sym_ret
    intro hz
    simp_all [ConditionHolds, subPState, AddWithCarry]
    bv_omega
  · sym_steps
    sym_ret
    cases hz : rb0.pstate.z <;> simp_all [ConditionHolds, PState.ofBits4, subPState, AddWithCarry]
    bv_omega

@[expose] def widgetCcmn64RegCsetAtom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 1 }
    align := 4
    bytes := wordsToBytes [
      0xba411000#32, -- 0x00: ccmn x0, x1, #0, ne
      0x9a9f17e2#32, -- 0x04: cset x2, eq
      0xd65f03c0#32  -- 0x08: ret
    ]
    relocs := [] }

/-- Positive test: 64-bit register `CCMN` followed by `CSET` steps end-to-end via `sym_steps`
    under symbolic `rb0.pstate` with zero manual `step_ccmp*` lemmas. -/
theorem test_ccmn64_reg_cset_sym_steps
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetCcmn64RegCsetAtom.id)
      (CodeAtomLoaded widgetCcmn64RegCsetAtom pl)
      { stackNeed := 0
        pre := fun _ => emp
        post := fun rb0 rb' =>
          ⌜rb'.x2 = (if (!rb0.pstate.z) && (rb0.x0 + rb0.x1 == 0#64) then 1#64 else 0#64)⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv
  sym_step
  sym_steps
  sym_ret
  cases hz : rb0.pstate.z <;>
    simp [ConditionHolds, PState.ofBits4, hz]

@[expose] def widgetCcmpCcmn32Atom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 2 }
    align := 4
    bytes := wordsToBytes [
      0x7a418004#32, -- 0x00: ccmp w0, w1, #4, hi
      0x3a431800#32, -- 0x04: ccmn w0, #3, #0, ne
      0x54000060#32, -- 0x08: b.eq +12 (-> 0x14)
      0xd2800000#32, -- 0x0c: mov  x0, #0
      0xd65f03c0#32, -- 0x10: ret
      0xd2800020#32, -- 0x14: mov  x0, #1
      0xd65f03c0#32  -- 0x18: ret
    ]
    relocs := [] }

/-- Positive test: chained 32-bit register `CCMP` + 32-bit immediate `CCMN` followed by `B.EQ`
    step cleanly through `sym_block` under symbolic `rb0.pstate`, then split via `sym_branch`. -/
theorem test_ccmp32_reg_and_ccmn32_imm_chain
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetCcmpCcmn32Atom.id)
      (CodeAtomLoaded widgetCcmpCcmn32Atom pl)
      { stackNeed := 0
        pre := fun rb0 =>
          ⌜rb0.pstate.c = true ∧ rb0.pstate.z = false ∧
            rb0.x0.truncate 32 ≠ rb0.x1.truncate 32⌝
        post := fun rb0 rb' =>
          ⌜rb'.x0 = (if rb0.x0.truncate 32 + 3#32 == 0#32 then 1#64 else 0#64)⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv as ⟨hc, hz, hne⟩
  sym_block!
  sym_branch hbr
  · sym_steps
    sym_ret
    simp [ConditionHolds, addPState, AddWithCarry, hc, hz, hne] at hbr
    bv_omega
  · sym_steps
    sym_ret
    simp [ConditionHolds, addPState, AddWithCarry, hc, hz, hne] at hbr
    bv_omega

/-- Compatibility test: plain `sym_steps` stops before a symbolic-flag `CCMP` (leaving `pc` at
    offset 0), while explicit `sym_step` steps it. -/
theorem test_ccmp64_plain_sym_steps_stops_before_sym_ccmp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetCcmp64ImmAtom.id)
      (CodeAtomLoaded widgetCcmp64ImmAtom pl)
      { stackNeed := 0
        pre := fun _ => emp
        post := fun rb0 rb' =>
          ⌜rb'.x0 =
            (if (if rb0.pstate.z then rb0.x0 == 5#64 else true) then 2#64 else 1#64)⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv
  fail_if_success sym_steps
  -- `sym_steps` stopped at offset 0 (before symbolic `CCMP`), so explicit `sym_step` now executes it.
  sym_step
  sym_branch hbr
  · sym_steps
    sym_ret
    intro hz
    simp_all [ConditionHolds, subPState, AddWithCarry]
    bv_omega
  · sym_steps
    sym_ret
    cases hz : rb0.pstate.z <;> simp_all [ConditionHolds, PState.ofBits4, subPState, AddWithCarry]
    bv_omega

/-! ## 2. Scalar FP & Int↔FP `evalPureInstr?` in `sym_steps` / `sym_block` -/

-- Decode checks for `.fpDataProc1`
example :
    Arm64.decode 0x1e204001#32 = some (.fpDataProc1 0b00#2 0b000000#6 0#5 1#5) := rfl
example :
    Arm64.decode 0x1e20c021#32 = some (.fpDataProc1 0b00#2 0b000001#6 1#5 1#5) := rfl
example :
    Arm64.decode 0x1e214022#32 = some (.fpDataProc1 0b00#2 0b000010#6 1#5 2#5) := rfl
example :
    Arm64.decode 0x1e21c023#32 = some (.fpDataProc1 0b00#2 0b000011#6 1#5 3#5) := rfl
example :
    Arm64.decode 0x1e25c0a4#32 = some (.fpDataProc1 0b00#2 0b001011#6 5#5 4#5) := rfl
example :
    Arm64.decode 0x1e22c066#32 = some (.fpDataProc1 0b00#2 0b000101#6 3#5 6#5) := rfl
example :
    Arm64.decode 0x1e6240c7#32 = some (.fpDataProc1 0b01#2 0b000100#6 6#5 7#5) := rfl

-- Decode checks for `.fpDataProc2` and `.fpDataProc3`
example :
    Arm64.decode 0x1e612802#32 = some (.fpDataProc2 0b01#2 1#5 0b0010#4 0#5 2#5) := rfl
example :
    Arm64.decode 0x1e613843#32 = some (.fpDataProc2 0b01#2 1#5 0b0011#4 2#5 3#5) := rfl
example :
    Arm64.decode 0x1e610804#32 = some (.fpDataProc2 0b01#2 1#5 0b0000#4 0#5 4#5) := rfl
example :
    Arm64.decode 0x1e611885#32 = some (.fpDataProc2 0b01#2 1#5 0b0001#4 4#5 5#5) := rfl
example :
    Arm64.decode 0x1e644846#32 = some (.fpDataProc2 0b01#2 4#5 0b0100#4 2#5 6#5) := rfl
example :
    Arm64.decode 0x1f410807#32 = some (.fpDataProc3 0b01#2 false 1#5 false 2#5 0#5 7#5) := rfl

-- Decode checks for `.fpCondCompare` and `.fpCondSelect`
example :
    Arm64.decode 0x1e610404#32 = some (.fpCondCompare 0b01#2 1#5 0b0000#4 0#5 false 4#4) := rfl
example :
    Arm64.decode 0x1e610c02#32 = some (.fpCondSelect 0b01#2 1#5 0b0000#4 0#5 2#5) := rfl

-- Decode checks for `.fpFixedConv`
example :
    Arm64.decode 0x9e42f800#32 =
      some (.fpFixedConv true 0b01#2 0b00#2 0b010#3 62#6 0#5 0#5) := rfl
example :
    Arm64.decode 0x9e58f801#32 =
      some (.fpFixedConv true 0b01#2 0b11#2 0b000#3 62#6 0#5 1#5) := rfl

-- Decode checks for `.fmovGprVec` integer↔FP conversions
example :
    Arm64.decode 0x9e620000#32 =
      some (.fmovGprVec true 0b01#2 0b00#2 0b010#3 0#5 0#5) := rfl
example :
    Arm64.decode 0x1e230021#32 =
      some (.fmovGprVec false 0b00#2 0b00#2 0b011#3 1#5 1#5) := rfl
example :
    Arm64.decode 0x9e780002#32 =
      some (.fmovGprVec true 0b01#2 0b11#2 0b000#3 0#5 2#5) := rfl
example :
    Arm64.decode 0x1e390023#32 =
      some (.fmovGprVec false 0b00#2 0b11#2 0b001#3 1#5 3#5) := rfl

@[expose] def widgetFp1Atom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 10 }
    align := 4
    bytes := wordsToBytes [
      0x1e204001#32, -- 0x00: fmov   s1, s0
      0x1e20c021#32, -- 0x04: fabs   s1, s1
      0x1e214022#32, -- 0x08: fneg   s2, s1
      0x1e21c023#32, -- 0x0c: fsqrt  s3, s1
      0x1e25c0a4#32, -- 0x10: frintz s4, s5
      0x1e22c066#32, -- 0x14: fcvt   d6, s3
      0x1e6240c7#32, -- 0x18: fcvt   s7, d6
      0xd65f03c0#32  -- 0x1c: ret
    ]
    relocs := [] }

/-- Positive test: `.fpDataProc1` (`FMOV`, `FABS`, `FNEG`, `FSQRT`, `FRINTZ`, `FCVT S→D`,
    `FCVT D→S`) step via `sym_steps` updating `simd` and `fpsr`. -/
theorem test_fp_data_proc1_sym_steps
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetFp1Atom.id)
      (CodeAtomLoaded widgetFp1Atom pl)
      { stackNeed := 0
        pre := fun rb0 =>
          -- s0 = -4.0f (0xc0800000), s5 = 3.75f (0x40700000), fpsr = 0
          ⌜rb0.simd.v0 = 0xdeadbeef_00000000_00000000_c0800000#128 ∧
            rb0.simd.v5 = 0x00000000_00000000_00000000_40700000#128 ∧
            rb0.fpsr = 0#32⌝
        post := fun _ rb' =>
          -- s1 = 4.0f, s2 = -4.0f, s3 = 2.0f, s4 = 3.0f, d6 = 2.0, s7 = 2.0f, fpsr = 0x10 (IXC)
          ⌜rb'.simd.v1 = 0x00000000_00000000_00000000_40800000#128 ∧
            rb'.simd.v2 = 0x00000000_00000000_00000000_c0800000#128 ∧
            rb'.simd.v3 = 0x00000000_00000000_00000000_40000000#128 ∧
            rb'.simd.v4 = 0x00000000_00000000_00000000_40400000#128 ∧
            rb'.simd.v6 = 0x00000000_00000000_40000000_00000000#128 ∧
            rb'.simd.v7 = 0x00000000_00000000_00000000_40000000#128 ∧
            rb'.fpsr = 0#32⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv as ⟨hv0, hv5, hfpsr⟩
  sym_steps
  sym_ret
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv0]; decide +kernel
  · rw [hv0]; decide +kernel
  · rw [hv0]; decide +kernel
  · rw [hv5]; decide +kernel
  · rw [hv0]; decide +kernel
  · rw [hv0]; decide +kernel
  · rw [hv0, hv5, hfpsr]; decide +kernel

@[expose] def widgetFp2And3Atom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 11 }
    align := 4
    bytes := wordsToBytes [
      0x1e612802#32, -- 0x00: fadd  d2, d0, d1  (3.0 + 2.0 = 5.0)
      0x1e613843#32, -- 0x04: fsub  d3, d2, d1  (5.0 - 2.0 = 3.0)
      0x1e610804#32, -- 0x08: fmul  d4, d0, d1  (3.0 * 2.0 = 6.0)
      0x1e611885#32, -- 0x0c: fdiv  d5, d4, d1  (6.0 / 2.0 = 3.0)
      0x1e644846#32, -- 0x10: fmax  d6, d2, d4  (max(5.0, 6.0) = 6.0)
      0x1f410807#32, -- 0x14: fmadd d7, d0, d1, d2 (5.0 + 3.0 * 2.0 = 11.0)
      0xd65f03c0#32  -- 0x18: ret
    ]
    relocs := [] }

/-- Positive test: `.fpDataProc2` (`FADD`, `FSUB`, `FMUL`, `FDIV`, `FMAX`) and `.fpDataProc3`
    (`FMADD`) step cleanly through `sym_block` updating `simd` and `fpsr`. -/
theorem test_fp_data_proc2_and_3_sym_block
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetFp2And3Atom.id)
      (CodeAtomLoaded widgetFp2And3Atom pl)
      { stackNeed := 0
        pre := fun rb0 =>
          -- d0 = 3.0 (0x4008000000000000), d1 = 2.0 (0x4000000000000000)
          ⌜rb0.simd.v0 = 0x00000000_00000000_40080000_00000000#128 ∧
            rb0.simd.v1 = 0x00000000_00000000_40000000_00000000#128 ∧
            rb0.fpsr = 0#32⌝
        post := fun _ rb' =>
          ⌜rb'.simd.v2 = 0x00000000_00000000_40140000_00000000#128 ∧
            rb'.simd.v3 = 0x00000000_00000000_40080000_00000000#128 ∧
            rb'.simd.v4 = 0x00000000_00000000_40180000_00000000#128 ∧
            rb'.simd.v5 = 0x00000000_00000000_40080000_00000000#128 ∧
            rb'.simd.v6 = 0x00000000_00000000_40180000_00000000#128 ∧
            rb'.simd.v7 = 0x00000000_00000000_40260000_00000000#128 ∧
            rb'.fpsr = 0#32⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv as ⟨hv0, hv1, hfpsr⟩
  sym_block
  sym_ret
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv0, hv1]; decide +kernel
  · rw [hv0, hv1]; decide +kernel
  · rw [hv0, hv1]; decide +kernel
  · rw [hv0, hv1]; decide +kernel
  · rw [hv0, hv1]; decide +kernel
  · rw [hv0, hv1]; decide +kernel
  · rw [hv0, hv1, hfpsr]; decide +kernel

@[expose] def widgetFpCondAtom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 12 }
    align := 4
    bytes := wordsToBytes [
      0x1e610404#32, -- 0x00: fccmp d0, d1, #4, eq
      0x1e610c02#32, -- 0x04: fcsel d2, d0, d1, eq
      0x54000060#32, -- 0x08: b.eq  +12 (-> 0x14)
      0xd2800000#32, -- 0x0c: mov   x0, #0
      0xd65f03c0#32, -- 0x10: ret
      0xd2800020#32, -- 0x14: mov   x0, #1
      0xd65f03c0#32  -- 0x18: ret
    ]
    relocs := [] }

/-- Positive test: `.fpCondCompare` (`FCCMP`) and `.fpCondSelect` (`FCSEL`) under completely
    symbolic `rb0.pstate` unpack cleanly into a flat `MachineRegs.mk` in `sym_block`, followed
    by `sym_branch` on `B.EQ`. -/
theorem test_fp_cond_compare_and_select_symbolic
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetFpCondAtom.id)
      (CodeAtomLoaded widgetFpCondAtom pl)
      { stackNeed := 0
        pre := fun rb0 =>
          -- d0 = 3.0, d1 = 2.0 (unequal, ordered): if rb0.pstate.z = true then FCCMP sets z = false;
          -- otherwise FCCMP loads nzcv = #4 (z = true).
          ⌜rb0.simd.v0 = 0x00000000_00000000_40080000_00000000#128 ∧
            rb0.simd.v1 = 0x00000000_00000000_40000000_00000000#128 ∧
            rb0.fpsr = 0#32⌝
        post := fun rb0 rb' =>
          ⌜rb'.x0 = (if rb0.pstate.z then 0#64 else 1#64) ∧
            rb'.simd.v2 =
              (if rb0.pstate.z then 0x00000000_00000000_40000000_00000000#128
               else 0x00000000_00000000_40080000_00000000#128) ∧
            rb'.fpsr = 0#32⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv as ⟨hv0, hv1, hfpsr⟩
  sym_block
  sym_branch hbr
  · sym_steps
    simp only [hbr, ↓reduceIte]
    sym_ret
    have hzF : rb0.pstate.z = false := by
      cases hz : rb0.pstate.z
      · rfl
      · exfalso
        have hcmp : (Arm64.evalFpCmp64 false
            (0x40080000_00000000#64) (0x40000000_00000000#64)).z = false := by decide +kernel
        simp [ConditionHolds, hv0, hv1, hz, hcmp] at hbr
    refine ⟨hzF, ?_, hfpsr, ?_⟩
    · simp only [hzF, hv0]; decide +kernel
    · intro hEq; simp [ConditionHolds, hzF] at hEq
  · sym_steps
    simp only [hbr, Bool.false_eq_true, ↓reduceIte]
    sym_ret
    have hzT : rb0.pstate.z = true := by
      cases hz : rb0.pstate.z
      · exfalso
        simp [ConditionHolds, PState.ofBits4, hz] at hbr
      · rfl
    refine ⟨hzT, ?_, hfpsr, ?_⟩
    · simp only [hzT, hv1]; decide +kernel
    · intro _; rw [hv0, hv1]; decide +kernel

@[expose] def widgetFpConvAtom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 13 }
    align := 4
    bytes := wordsToBytes [
      0x9e42f800#32, -- 0x00: scvtf  d0, x0, #2   (x0 = 14 -> 14 / 4 = 3.5)
      0x9e58f801#32, -- 0x04: fcvtzs x1, d0, #2   (3.5 * 4 = 14)
      0x9e620000#32, -- 0x08: scvtf  d0, x0       (x0 = 14 -> 14.0)
      0x1e230021#32, -- 0x0c: ucvtf  s1, w1       (w1 = 14 -> 14.0f)
      0x9e780002#32, -- 0x10: fcvtzs x2, d0       (14.0 -> 14)
      0x1e390023#32, -- 0x14: fcvtzu w3, s1       (14.0f -> 14)
      0xd65f03c0#32  -- 0x18: ret
    ]
    relocs := [] }

/-- Positive test: `.fpFixedConv` (`SCVTF`/`FCVTZS` fixed-point) and `.fmovGprVec` GPR↔FP
    conversions (`SCVTF`, `UCVTF`, `FCVTZS`, `FCVTZU`) step cleanly via `sym_steps`. -/
theorem test_fp_fixed_and_int_conv_sym_steps
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetFpConvAtom.id)
      (CodeAtomLoaded widgetFpConvAtom pl)
      { stackNeed := 0
        pre := fun rb0 => ⌜rb0.x0 = 14#64 ∧ rb0.fpsr = 0#32⌝
        post := fun _ rb' =>
          ⌜rb'.x1 = 14#64 ∧ rb'.x2 = 14#64 ∧ rb'.x3 = 14#64 ∧
            rb'.simd.v0 = 0x00000000_00000000_402c0000_00000000#128 ∧
            rb'.simd.v1 = 0x00000000_00000000_00000000_41600000#128 ∧
            rb'.fpsr = 0#32⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv as ⟨hx0, hfpsr⟩
  sym_steps
  sym_ret
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx0]; decide +kernel
  · rw [hx0]; decide +kernel
  · rw [hx0]; decide +kernel
  · rw [hx0]; decide +kernel
  · rw [hx0]; decide +kernel
  · rw [hx0, hfpsr]; decide +kernel

@[expose] def badFp16AddAtom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 14 }
    align := 4
    bytes := wordsToBytes [
      0x1ee12802#32, -- 0x00: fadd h2, h0, h1 (ftype = 0b11, unmodeled FP16)
      0xd65f03c0#32
    ]
    relocs := [] }

-- Negative test: unmodeled FP16 `.fpDataProc2` (`ftype = 0b11`) returns `none` from
-- `evalPureInstr?` and fails closed in `sym_step`.
/--
error: sym_step: unsupported memory/system instruction `Instr.fpDataProc2 3#2 1#5 2#4 0#5 2#5` at offset 0
-/
#guard_msgs in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) :
    Reaches onExit (pl.atomAddr badFp16AddAtom.id)
      (CodeAtomLoaded badFp16AddAtom pl ∗ regsOwn rb0)
      (fun _ => ⌜True⌝) := by
  sym_step

/-! ## 3. Symbolic-Offset Sub-Slice Read/Write Fallback & `MemEval` Wrappers -/

example :
    Arm64.decode 0xb8627820#32 =
      some (.ldr .W32 .W32 false .x0 (.RegOffset .x1 .x2 .UXTX 2)) := rfl

example :
    Arm64.decode 0xb8626820#32 =
      some (.ldr .W32 .W32 false .x0 (.RegOffset .x1 .x2 .UXTX 0)) := rfl

example :
    Arm64.decode 0xb8227820#32 =
      some (.str .W32 .x0 (.RegOffset .x1 .x2 .UXTX 2)) := rfl

example :
    Arm64.decode 0xf940ffe0#32 =
      some (.ldr .W64 .X64 false .x0 (.Offset .sp 504#64)) := rfl

@[expose] def widgetSymReadLslAtom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 20 }
    align := 4
    bytes := wordsToBytes [
      0xb8627820#32, -- 0x00: ldr w0, [x1, x2, lsl #2]
      0xd65f03c0#32  -- 0x04: ret
    ]
    relocs := [] }

/-- Positive test: symbolic-offset `ptsTo` read at `base + (idx <<< 2)` via `sym_block`. -/
theorem test_sym_read_lsl2
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (base idx : BitVec 64) (bs : List (BitVec 8))
    (hbnd : (idx <<< 2).toNat + 4 ≤ bs.length) :
    AbiCallOk onExit (pl.atomAddr widgetSymReadLslAtom.id)
      (CodeAtomLoaded widgetSymReadLslAtom pl)
      { stackNeed := 0
        pre := fun rb0 =>
          ⌜rb0.x1 = base ∧ rb0.x2 = idx⌝ ∗ ptsTo base .full bs
        post := fun _ rb' =>
          ⌜rb'.x0 = (word32OfBytesLE (AtomSep.Pure.readSlice bs (idx <<< 2).toNat 4) 0).zeroExtend 64⌝ ∗
            ptsTo base .full bs } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv as ⟨hx1, hx2⟩
  cases rb0
  dsimp only at hx1 hx2 ⊢
  rw [hx1, hx2]
  sym_block!
  sym_ret

@[expose] def widgetSymReadUnscaledAtom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 21 }
    align := 4
    bytes := wordsToBytes [
      0xb8626820#32, -- 0x00: ldr w0, [x1, x2]
      0xd65f03c0#32  -- 0x04: ret
    ]
    relocs := [] }

/-- Positive test: symbolic-offset `ptsTo` read at `base + BitVec.ofNat 64 off` via `sym_step`. -/
theorem test_sym_read_ofNat
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hbnd : off + 4 ≤ bs.length) :
    AbiCallOk onExit (pl.atomAddr widgetSymReadUnscaledAtom.id)
      (CodeAtomLoaded widgetSymReadUnscaledAtom pl)
      { stackNeed := 0
        pre := fun rb0 =>
          ⌜rb0.x1 = base ∧ rb0.x2 = BitVec.ofNat 64 off⌝ ∗ ptsTo base .full bs
        post := fun _ rb' =>
          ⌜rb'.x0 = (word32OfBytesLE (AtomSep.Pure.readSlice bs off 4) 0).zeroExtend 64⌝ ∗
            ptsTo base .full bs } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv as ⟨hx1, hx2⟩
  cases rb0
  dsimp only at hx1 hx2 ⊢
  rw [hx1, hx2]
  sym_step
  sym_ret

/-- Positive test: common-root affine symbolic-offset `ptsTo` read `(base + 8#64) + (idx <<< 2)`
    against `ptsTo base .full bs`. -/
theorem test_sym_read_common_root_affine
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (base idx : BitVec 64) (bs : List (BitVec 8))
    (hbnd : (idx <<< 2).toNat + 8 + 4 ≤ bs.length) :
    AbiCallOk onExit (pl.atomAddr widgetSymReadLslAtom.id)
      (CodeAtomLoaded widgetSymReadLslAtom pl)
      { stackNeed := 0
        pre := fun rb0 =>
          ⌜rb0.x1 = base + 8#64 ∧ rb0.x2 = idx⌝ ∗ ptsTo base .full bs
        post := fun _ rb' =>
          ⌜rb'.x0 =
            (word32OfBytesLE (AtomSep.Pure.readSlice bs ((idx <<< 2).toNat + 8) 4) 0).zeroExtend 64⌝ ∗
            ptsTo base .full bs } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv as ⟨hx1, hx2⟩
  cases rb0
  dsimp only at hx1 hx2 ⊢
  rw [hx1, hx2]
  sym_steps!
  sym_ret
  rw [Nat.add_comm]

@[expose] def widgetLocalLetLoadAtom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 22 }
    align := 4
    bytes := wordsToBytes [
      0xf940ffe0#32, -- 0x00: ldr x0, [sp, #504]
      0xd65f03c0#32  -- 0x04: ret
    ]
    relocs := [] }

/-- Positive test: local-`let` offset expansion (`let frameBase := sp - 832#64`, reading at
    `frameBase + 504#64`) in `sym_step`. -/
theorem test_sym_read_local_let_offset
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (hsp : (rb0.sp - 832#64).toNat % 16 = 0)
    (bs : List (BitVec 8)) (hbs : bs.length = 832) :
    let frameBase := rb0.sp - 832#64
    Reaches onExit (pl.atomAddr widgetLocalLetLoadAtom.id)
      (CodeAtomLoaded widgetLocalLetLoadAtom pl ∗
       regsOwn { rb0 with sp := frameBase } ∗
       ptsTo frameBase .full bs)
      (fun pc =>
        ⌜pc = rb0.x30⌝ ∗
        regsOwn { rb0 with
          sp := frameBase
          x0 := word64OfBytesLE (AtomSep.Pure.readSlice bs 504 8) 0 } ∗
        ptsTo frameBase .full bs) := by
  intro frameBase
  sym_step
  sym_step
  apply Reaches.conseq Entails.rfl (fun pc => ?_) (Reaches.refl _ _ _)
  by_cases hpc : pc = rb0.x30
  · subst hpc; sep_frame
  · exact pure_sepConj_elim_left (fun h => False.elim (hpc h))

/-- Positive test: multi-buffer disambiguation with two `ptsTo` buffers sharing the same root
    `base`, where only the second buffer (`base + 4#64`) satisfies `off + 4 ≤ bs.length`. -/
theorem test_sym_read_multi_buffer_disambiguation
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (base idx : BitVec 64) (bsSmall bsBig : List (BitVec 8))
    (_hSmall : bsSmall.length = 4)
    (hBig : (idx <<< 2).toNat + 4 ≤ bsBig.length) :
    AbiCallOk onExit (pl.atomAddr widgetSymReadLslAtom.id)
      (CodeAtomLoaded widgetSymReadLslAtom pl)
      { stackNeed := 0
        pre := fun rb0 =>
          ⌜rb0.x1 = base + 4#64 ∧ rb0.x2 = idx⌝ ∗
            ptsTo base .full bsSmall ∗ ptsTo (base + 4#64) .full bsBig
        post := fun _ rb' =>
          ⌜rb'.x0 = (word32OfBytesLE (AtomSep.Pure.readSlice bsBig (idx <<< 2).toNat 4) 0).zeroExtend 64⌝ ∗
            ptsTo base .full bsSmall ∗ ptsTo (base + 4#64) .full bsBig } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv as ⟨hx1, hx2⟩
  cases rb0
  dsimp only at hx1 hx2 ⊢
  rw [hx1, hx2]
  sym_block!
  sym_ret

@[expose] def widgetRoTableAtom : ObjDataAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 23 }
    kind := .rodata
    align := 4
    size := 16
    bytes := wordsToBytes [0x11111111#32, 0x22222222#32, 0x33333333#32, 0x44444444#32]
    relocs := [] }

/-- Positive test: symbolic-offset `RODataAtomLoaded` read (`ldr w0, [x1, x2, lsl #2]`). -/
theorem test_sym_read_rodata_atom_loaded
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (idx : BitVec 64)
    (hidx : (idx <<< 2).toNat + 4 ≤ 16) :
    AbiCallOk onExit (pl.atomAddr widgetSymReadLslAtom.id)
      (CodeAtomLoaded widgetSymReadLslAtom pl ∗ RODataAtomLoaded widgetRoTableAtom pl)
      { stackNeed := 0
        pre := fun rb0 =>
          ⌜rb0.x1 = pl.atomAddr widgetRoTableAtom.id ∧ rb0.x2 = idx⌝
        post := fun _ rb' =>
          ⌜rb'.x0 =
            (word32OfBytesLE (AtomSep.Pure.readSlice widgetRoTableAtom.bytes (idx <<< 2).toNat 4) 0).zeroExtend 64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv as ⟨hx1, hx2⟩
  cases rb0
  dsimp only at hx1 hx2 ⊢
  rw [hx1, hx2]
  sym_steps!
  sym_ret

/-- Compatibility test: plain `sym_steps` stops before a symbolic-offset `RODataAtomLoaded` read
    (leaving `pc` at offset 0), while explicit `sym_step` steps it. -/
theorem test_sym_read_rodata_plain_sym_steps_stops
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (idx : BitVec 64)
    (hidx : (idx <<< 2).toNat + 4 ≤ 16) :
    AbiCallOk onExit (pl.atomAddr widgetSymReadLslAtom.id)
      (CodeAtomLoaded widgetSymReadLslAtom pl ∗ RODataAtomLoaded widgetRoTableAtom pl)
      { stackNeed := 0
        pre := fun rb0 =>
          ⌜rb0.x1 = pl.atomAddr widgetRoTableAtom.id ∧ rb0.x2 = idx⌝
        post := fun _ rb' =>
          ⌜rb'.x0 =
            (word32OfBytesLE (AtomSep.Pure.readSlice widgetRoTableAtom.bytes (idx <<< 2).toNat 4) 0).zeroExtend 64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv as ⟨hx1, hx2⟩
  cases rb0
  dsimp only at hx1 hx2 ⊢
  rw [hx1, hx2]
  fail_if_success sym_steps
  -- `sym_steps` stopped at offset 0 (before symbolic `.rodata` load), so explicit `sym_step` steps it.
  sym_step
  sym_ret

@[expose] def widgetSymWriteLslAtom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 24 }
    align := 4
    bytes := wordsToBytes [
      0xb8227820#32, -- 0x00: str w0, [x1, x2, lsl #2]
      0xd65f03c0#32  -- 0x04: ret
    ]
    relocs := [] }

-- Negative test: with default `atomsep.stepper.symWriteSlice = false`, symbolic-offset store
-- refuses to apply `writeSlice` and reports the opt-in option hint.
/--
error: sym_step: no writable `ptsTo .full` or `ptsToUninit` found covering address `base +
  idx <<<
    2` (4 bytes) (symbolic-offset `ptsTo .full` matched; enable `set_option atomsep.stepper.symWriteSlice true` to apply `writeSlice`)
-/
#guard_msgs in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (base idx : BitVec 64) (bs : List (BitVec 8))
    (hbnd : (idx <<< 2).toNat + 4 ≤ bs.length) :
    Reaches onExit (pl.atomAddr widgetSymWriteLslAtom.id)
      (CodeAtomLoaded widgetSymWriteLslAtom pl ∗
       regsOwn { rb0 with x1 := base, x2 := idx } ∗
       ptsTo base .full bs)
      (fun _ => ⌜True⌝) := by
  sym_step

set_option atomsep.stepper.symWriteSlice true in
/-- Positive opt-in test: `set_option atomsep.stepper.symWriteSlice true` enables in-place
    `AtomSep.Pure.writeSlice` update on symbolic-offset `ptsTo .full` stores. -/
theorem test_sym_write_opt_in_writeSlice
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (base idx : BitVec 64) (bs : List (BitVec 8))
    (hbnd : (idx <<< 2).toNat + 4 ≤ bs.length) :
    AbiCallOk onExit (pl.atomAddr widgetSymWriteLslAtom.id)
      (CodeAtomLoaded widgetSymWriteLslAtom pl)
      { stackNeed := 0
        pre := fun rb0 =>
          ⌜rb0.x1 = base ∧ rb0.x2 = idx⌝ ∗ ptsTo base .full bs
        post := fun rb0 _ =>
          ptsTo base .full
            (AtomSep.Pure.writeSlice bs (idx <<< 2).toNat (leBytes32 (rb0.x0.truncate 32))) } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv as ⟨hx1, hx2⟩
  cases rb0
  dsimp only at hx1 hx2 ⊢
  rw [hx1, hx2]
  sym_block
  sym_ret

/-- Direct unit test for `Reaches.step_evalMemRead_bvSlice_in_ctx`. -/
theorem test_memEval_step_read_bvSlice_in_ctx
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (ctx R : SepProp) [SepPersistent ctx]
    (rb : MachineRegs) (base offBv : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ codeAt pc (leBytes32 0xb8626820#32))
    (halign : pc.toNat % 4 = 0)
    (hx1 : rb.x1 = base) (hx2 : rb.x2 = offBv)
    (hbnd : offBv.toNat + 4 ≤ bs.length) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo base dq bs ∗ R)
      (fun pc' =>
        ⌜pc' = pc + 4#64⌝ ∗ ctx ∗
        regsOwn (rb.writeReg32 .x0 (word32OfBytesLE (AtomSep.Pure.readSlice bs offBv.toNat 4) 0)) ∗
        ptsTo base dq bs ∗ R) := by
  refine Reaches.step_evalMemRead_bvSlice_in_ctx
    (nextPc := pc + 4#64)
    (inst := .ldr .W32 .W32 false .x0 (.RegOffset .x1 .x2 .UXTX 0))
    (rb' := rb.writeReg32 .x0 (word32OfBytesLE (AtomSep.Pure.readSlice bs offBv.toNat 4) 0))
    (base := base) (addr := rb.x1 + rb.x2) (offBv := offBv) (width := 4)
    hcode halign rfl rfl ?_ ?_ hbnd ?_ ?_
  · simp only [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64, extendVal,
      BitVec.shiftLeft_zero]
    rfl
  · simp [hx1, hx2]
  · dsimp only [evalMemReadFinish?, evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure,
      MachineRegs.writeReg, MachineRegs.writeReg32, BitVec.truncate, BitVec.zeroExtend]
    generalize word32OfBytesLE (AtomSep.Pure.readSlice bs offBv.toNat 4) 0 = w
    simp only [Bool.false_eq_true, ↓reduceIte,
      BitVec.setWidth_setWidth_of_le w (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  · apply Reaches.conseq Entails.rfl (fun pc' => ?_) (Reaches.refl _ _ _)
    by_cases hpc : pc' = pc + 4#64
    · subst hpc; sep_frame
    · exact pure_sepConj_elim_left (fun h => False.elim (hpc h))

/-- Direct unit test for `Reaches.step_evalMemWrite_bvSlice_in_ctx`. -/
theorem test_memEval_step_write_bvSlice_in_ctx
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (ctx R : SepProp) [SepPersistent ctx]
    (rb : MachineRegs) (base idx : BitVec 64) (bs : List (BitVec 8))
    (hcode : ctx ⊢ codeAt pc (leBytes32 0xb8227820#32))
    (halign : pc.toNat % 4 = 0)
    (hx1 : rb.x1 = base) (hx2 : rb.x2 = idx)
    (hbnd : (idx <<< 2).toNat + 4 ≤ bs.length) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo base .full bs ∗ R)
      (fun pc' =>
        ⌜pc' = pc + 4#64⌝ ∗ ctx ∗ regsOwn rb ∗
        ptsTo base .full
          (AtomSep.Pure.writeSlice bs (idx <<< 2).toNat (leBytes32 (rb.x0.truncate 32))) ∗ R) := by
  refine Reaches.step_evalMemWrite_bvSlice_in_ctx
    (nextPc := pc + 4#64)
    (inst := .str .W32 .x0 (.RegOffset .x1 .x2 .UXTX 2))
    (rb' := rb)
    (base := base) (addr := rb.x1 + (rb.x2 <<< 2)) (offBv := idx <<< 2)
    (newBs := leBytes32 (rb.x0.truncate 32))
    hcode halign rfl rfl ?_ ?_ ?_ ?_
  · simp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
      MachineRegs.readReg64, extendVal]
    rfl
  · simp [hx1, hx2]
  · simpa [leBytes32] using hbnd
  · apply Reaches.conseq Entails.rfl (fun pc' => ?_) (Reaches.refl _ _ _)
    by_cases hpc : pc' = pc + 4#64
    · subst hpc; sep_frame
    · exact pure_sepConj_elim_left (fun h => False.elim (hpc h))

/-- Direct unit test for `Reaches.step_evalMemRead_exact_in_ctx`. -/
theorem test_memEval_step_read_exact_in_ctx
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (ctx R : SepProp) [SepPersistent ctx]
    (rb : MachineRegs) (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ codeAt pc (leBytes32 0xb8626820#32))
    (halign : pc.toNat % 4 = 0)
    (hx1 : rb.x1 = base) (hx2 : rb.x2 = 0#64) (hlen : bs.length = 4) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo base dq bs ∗ R)
      (fun pc' =>
        ⌜pc' = pc + 4#64⌝ ∗ ctx ∗
        regsOwn (rb.writeReg32 .x0 (word32OfBytesLE bs 0)) ∗
        ptsTo base dq bs ∗ R) := by
  refine Reaches.step_evalMemRead_exact_in_ctx
    (nextPc := pc + 4#64)
    (inst := .ldr .W32 .W32 false .x0 (.RegOffset .x1 .x2 .UXTX 0))
    (rb' := rb.writeReg32 .x0 (word32OfBytesLE bs 0))
    (base := base) (addr := rb.x1 + rb.x2) (width := 4)
    hcode halign rfl rfl ?_ ?_ hlen ?_ ?_
  · simp only [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64, extendVal,
      BitVec.shiftLeft_zero]
    rfl
  · simp [hx1, hx2]
  · dsimp only [evalMemReadFinish?, evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure,
      MachineRegs.writeReg, MachineRegs.writeReg32, BitVec.truncate, BitVec.zeroExtend]
    generalize word32OfBytesLE bs 0 = w
    simp only [Bool.false_eq_true, ↓reduceIte,
      BitVec.setWidth_setWidth_of_le w (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  · apply Reaches.conseq Entails.rfl (fun pc' => ?_) (Reaches.refl _ _ _)
    by_cases hpc : pc' = pc + 4#64
    · subst hpc; sep_frame
    · exact pure_sepConj_elim_left (fun h => False.elim (hpc h))

/-! ## 4. Auto-Join & Bundle-Aware `sym_stack_free` -/

@[expose] def WidgetInnerFrameSlot (p : BitVec 64) (v : BitVec 64) : SepProp :=
  ptsToU64 p .full v ∗ ptsToUninit (p + 8#64) 8

@[expose] def WidgetOuterFrameBundle (p : BitVec 64) (a b : BitVec 64) : SepProp :=
  WidgetInnerFrameSlot p a ∗ WidgetInnerFrameSlot (p + 16#64) b

@[expose] def widgetStackFreeRetAtom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 30 }
    align := 4
    bytes := wordsToBytes [0xd65f03c0#32] -- 0x00: ret
    relocs := [] }

/-- Positive test: a single `sym_stack_free` (with zero manual `stack_frame join`) frees a
    96-byte frame mixing `CalleeSavedAt`, `ptsTo .full`, a 2-level recursive `@[expose]` stack
    bundle (`WidgetOuterFrameBundle`), a local-`let` slot address with a symbolic length, plain
    `ptsToUninit`, and a zero-byte `ptsToUninit` fragment. -/
theorem test_sym_stack_free_mixed_recursive_bundle_let_symlen
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (hsp : 96 ≤ rb0.sp.toNat)
    (bs16 : List (BitVec 8)) (hbs16 : bs16.length = 16)
    (a b : BitVec 64) (symLen : Nat) (hSymLen : symLen = 16) :
    let base := rb0.sp - 96#64
    let tailSlot := base + 64#64
    Reaches onExit (pl.atomAddr widgetStackFreeRetAtom.id)
      (CodeAtomLoaded widgetStackFreeRetAtom pl ∗
       regsOwn rb0 ∗
       CalleeSavedAt base [rb0.x29, rb0.x30] ∗
       ptsTo (base + 16#64) .full bs16 ∗
       WidgetOuterFrameBundle (base + 32#64) a b ∗
       ptsToUninit tailSlot symLen ∗
       ptsToUninit (base + 80#64) 16 ∗
       ptsToUninit (base + 96#64) 0 ∗
       StackBelow base 0)
      (fun pc => ⌜pc = rb0.x30⌝ ∗ regsOwn rb0 ∗ StackBelow rb0.sp 96) := by
  intro base tailSlot
  sym_stack_free
  sym_step
  apply Reaches.conseq Entails.rfl (fun pc => ?_) (Reaches.refl _ _ _)
  by_cases hpc : pc = rb0.x30
  · subst hpc; sep_frame
  · exact pure_sepConj_elim_left (fun h => False.elim (hpc h))

-- Negative test: an incomplete 48-byte stack frame with a real gap at `[16, 32)` fails with a
-- diagnostic listing the collected `(off, len)` spans.
/--
error: sym_stack_free: gap or overlap at offset 16 in 48-byte stack frame (next piece at 32; collected spans: [(0, 16), (32, 16)])
-/
#guard_msgs in
theorem reject_sym_stack_free_gap_reports_spans
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (hsp : 48 ≤ rb0.sp.toNat) :
    Reaches onExit (pl.atomAddr widgetStackFreeRetAtom.id)
      (CodeAtomLoaded widgetStackFreeRetAtom pl ∗
       regsOwn rb0 ∗
       CalleeSavedAt (rb0.sp - 48#64) [rb0.x29, rb0.x30] ∗
       ptsToUninit ((rb0.sp - 48#64) + 32#64) 16 ∗
       StackBelow (rb0.sp - 48#64) 0)
      (fun pc => ⌜pc = rb0.x30⌝ ∗ regsOwn rb0 ∗ StackBelow rb0.sp 48) := by
  sym_stack_free

/-! ## 5. Intra-Atom `BL` & Non-Zero-Addend `.call26` / `.jump26` in `sym_call` -/

example :
    Arm64.decode 0x94000005#32 = some (.bl 0x14#64) := rfl

example :
    Arm64.decode 0x97fffffc#32 = some (.bl (0#64 - 0x10#64)) := rfl

@[expose] def widgetIntraFwdAtom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 40 }
    align := 4
    bytes := wordsToBytes [
      0xd10043ff#32, -- 0x00: sub sp, sp, #16
      0xf90003fe#32, -- 0x04: str x30, [sp]
      0x94000005#32, -- 0x08: bl  +0x14 (-> 0x1c)
      0xf94003fe#32, -- 0x0c: ldr x30, [sp]
      0x910043ff#32, -- 0x10: add sp, sp, #16
      0xd65f03c0#32, -- 0x14: ret
      0xd503201f#32, -- 0x18: nop
      0x91001c00#32, -- 0x1c: add x0, x0, #7
      0xd65f03c0#32  -- 0x20: ret
    ]
    relocs := [] }

@[expose] def widgetAdd7Spec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0 + 7#64⌝

@[fn_spec "__widget_stepper_fp_intra_add7"]
theorem widgetIntraHelper_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetIntraFwdAtom.id + 0x1c#64)
      (CodeAtomLoaded widgetIntraFwdAtom pl) widgetAdd7Spec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [widgetAdd7Spec]
  sym_open_inv
  sym_steps
  sym_ret

/-- Positive test: intra-atom forward `BL` dispatched via `sym_steps to 0x08; sym_call (...)`
    with an explicit callee proof. -/
theorem test_intra_atom_bl_forward_explicit
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetIntraFwdAtom.id)
      (CodeAtomLoaded widgetIntraFwdAtom pl)
      { stackNeed := 16
        pre := fun _ => emp
        post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0 + 7#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv
  sym_stack_alloc 16
  sym_steps to 0x08
  sym_call (widgetIntraHelper_ok onExit pl)
  sym_steps
  sym_stack_free
  sym_ret

/-- Positive test: intra-atom forward `BL` dispatched via `sym_steps to 0x08; sym_call`
    resolving the registered `@[fn_spec]` contract automatically. -/
theorem test_intra_atom_bl_forward_fn_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetIntraFwdAtom.id)
      (CodeAtomLoaded widgetIntraFwdAtom pl)
      { stackNeed := 16
        pre := fun _ => emp
        post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0 + 7#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv
  sym_stack_alloc 16
  sym_steps to 0x08
  sym_call
  sym_steps
  sym_stack_free
  sym_ret

set_option atomsep.stepper.stopOnIntraBl true in
/-- Positive test: `set_option atomsep.stepper.stopOnIntraBl true` makes bare `sym_steps` stop
    cleanly right before an intra-atom `BL` so `sym_call` can discharge it directly. -/
theorem test_stop_on_intra_bl_option_true
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetIntraFwdAtom.id)
      (CodeAtomLoaded widgetIntraFwdAtom pl)
      { stackNeed := 16
        pre := fun _ => emp
        post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0 + 7#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv
  sym_stack_alloc 16
  sym_steps
  sym_call (widgetIntraHelper_ok onExit pl)
  sym_steps
  sym_stack_free
  sym_ret

/-- Backward-compatibility test: with default `atomsep.stepper.stopOnIntraBl = false`, bare
    `sym_steps` steps straight through the intra-atom `BL` and callee `RET` all the way to the
    outer `RET`. -/
theorem test_stop_on_intra_bl_default_inline
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetIntraFwdAtom.id)
      (CodeAtomLoaded widgetIntraFwdAtom pl)
      { stackNeed := 16
        pre := fun _ => emp
        post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0 + 7#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv
  sym_stack_alloc 16
  sym_steps
  sym_stack_free
  sym_ret

@[expose] def widgetSelfRecAtom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 41 }
    align := 4
    bytes := wordsToBytes [
      0xb4000100#32, -- 0x00: cbz x0, +0x20 (-> 0x20)
      0xd10043ff#32, -- 0x04: sub sp, sp, #16
      0xf90003fe#32, -- 0x08: str x30, [sp]
      0xd1000400#32, -- 0x0c: sub x0, x0, #1
      0x97fffffc#32, -- 0x10: bl  -0x10 (-> 0x00)
      0xf94003fe#32, -- 0x14: ldr x30, [sp]
      0x910043ff#32, -- 0x18: add sp, sp, #16
      0x91000800#32, -- 0x1c: add x0, x0, #2
      0xd65f03c0#32  -- 0x20: ret
    ]
    relocs := [] }

@[expose] def widgetSelfRecSpec (n : Nat) : AbiSpec where
  stackNeed := 16 * n
  pre := fun rb0 => ⌜rb0.x0 = BitVec.ofNat 64 n⌝
  post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 (2 * n)⌝

/-- Positive test: self-recursive intra-atom `BL` (negative immediate back to `+0x0`) verified
    by induction using `sym_steps to 0x10; sym_call (ih ...)`. -/
theorem test_intra_atom_bl_self_recursive
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (n : Nat) (hn : n < 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr widgetSelfRecAtom.id)
      (CodeAtomLoaded widgetSelfRecAtom pl) (widgetSelfRecSpec n) := by
  induction n with
  | zero =>
    apply AbiCallOk.of_exact_stack
    intro rb0 _
    dsimp only [widgetSelfRecSpec]
    sym_open_inv as ⟨hx0⟩
    cases rb0
    dsimp only at hx0 ⊢
    rw [hx0]
    sym_steps
    sym_ret
  | succ k ih =>
    apply AbiCallOk.of_exact_stack
    intro rb0 hsp
    dsimp only [widgetSelfRecSpec]
    sym_open_inv as ⟨hx0⟩
    cases rb0
    dsimp only at hsp hx0 ⊢
    rw [hx0]
    have _hnz : (BitVec.ofNat 64 (k + 1) == 0#64) = false := by
      simp [beq_eq_false_iff_ne]
      intro hEq
      have hNat := congrArg BitVec.toNat hEq
      simp [Nat.mod_eq_of_lt hn] at hNat
    sym_branch
    sym_stack_alloc 16
    sym_steps to 0x10
    have hsub : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by bv_omega
    rw [hsub]
    sym_call (ih (by omega))
    sym_steps
    sym_stack_free
    sym_ret
    bv_omega

@[expose] def widgetIntraRangeAtom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 42 }
    align := 4
    bytes := wordsToBytes [
      0x00000000#32, -- 0x00: udf #0 (outside [0x08, 0x2c))
      0x00000000#32, -- 0x04: udf #0 (outside [0x08, 0x2c))
      0xd10043ff#32, -- 0x08: sub sp, sp, #16
      0xf90003fe#32, -- 0x0c: str x30, [sp]
      0x94000005#32, -- 0x10: bl  +0x14 (-> 0x24)
      0xf94003fe#32, -- 0x14: ldr x30, [sp]
      0x910043ff#32, -- 0x18: add sp, sp, #16
      0xd65f03c0#32, -- 0x1c: ret
      0xd503201f#32, -- 0x20: nop
      0x91001c00#32, -- 0x24: add x0, x0, #7
      0xd65f03c0#32, -- 0x28: ret
      0x00000000#32  -- 0x2c: udf #0 (outside [0x08, 0x2c))
    ]
    relocs := [] }

theorem widgetIntraRangeHelper_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetIntraRangeAtom.id + 0x24#64)
      (CodeAtomRangeLoaded widgetIntraRangeAtom pl 0x08 0x2c) widgetAdd7Spec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [widgetAdd7Spec]
  sym_open_inv
  sym_steps
  sym_ret

/-- Positive test: intra-atom `BL` dispatched inside `CodeAtomRangeLoaded` (without full
    `CodeAtomLoaded`). -/
theorem test_intra_atom_bl_inside_code_atom_range
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetIntraRangeAtom.id + 0x08#64)
      (CodeAtomRangeLoaded widgetIntraRangeAtom pl 0x08 0x2c)
      { stackNeed := 16
        pre := fun _ => emp
        post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0 + 7#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv
  sym_stack_alloc 16
  sym_steps to 0x10
  sym_call (widgetIntraRangeHelper_ok onExit pl)
  sym_steps
  sym_stack_free
  sym_ret

@[expose] def widgetAddendCalleeAtom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 43 }
    align := 4
    bytes := wordsToBytes [
      0xd503201f#32, -- 0x00: nop
      0xd503201f#32, -- 0x04: nop
      0xd503201f#32, -- 0x08: nop
      0xd503201f#32, -- 0x0c: nop
      0x91002c00#32, -- 0x10: add x0, x0, #11
      0xd65f03c0#32  -- 0x14: ret
    ]
    relocs := [] }

@[expose] def widgetAdd11Spec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0 + 11#64⌝

@[fn_spec "__widget_stepper_fp_addend_entry"]
theorem widgetAddendCallee_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetAddendCalleeAtom.id + 0x10#64)
      (CodeAtomLoaded widgetAddendCalleeAtom pl) widgetAdd11Spec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [widgetAdd11Spec]
  sym_open_inv
  sym_steps
  sym_ret

@[expose] def widgetNonZeroAddendCallAtom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 44 }
    align := 4
    bytes := wordsToBytes [
      0xd10043ff#32, -- 0x00: sub sp, sp, #16
      0xf90003fe#32, -- 0x04: str x30, [sp]
      0x94000000#32, -- 0x08: bl  widgetAddendCalleeAtom + 16 (.call26, addend = 16)
      0xf94003fe#32, -- 0x0c: ldr x30, [sp]
      0x910043ff#32, -- 0x10: add sp, sp, #16
      0xd65f03c0#32  -- 0x14: ret
    ]
    relocs := [
      { offset := 0x08, kind := .call26,
        target := .atom widgetAddendCalleeAtom.id 0, addend := 16 }
    ] }

/-- Positive test: non-zero-addend `.call26` dispatched with an explicit `sym_call (...)`. -/
theorem test_nonzero_addend_call26_explicit
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hven : pl.veneerAt widgetNonZeroAddendCallAtom.id 0x08 = none) :
    AbiCallOk onExit (pl.atomAddr widgetNonZeroAddendCallAtom.id)
      (CodeAtomLoaded widgetNonZeroAddendCallAtom pl ∗ CodeAtomLoaded widgetAddendCalleeAtom pl)
      { stackNeed := 16
        pre := fun _ => emp
        post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0 + 11#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv
  sym_stack_alloc 16
  sym_steps
  sym_call (widgetAddendCallee_ok onExit pl)
  sym_steps
  sym_stack_free
  sym_ret

/-- Positive test: non-zero-addend `.call26` dispatched via bare `sym_call` resolving the
    registered `@[fn_spec]` theorem automatically. -/
theorem test_nonzero_addend_call26_fn_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hven : pl.veneerAt widgetNonZeroAddendCallAtom.id 0x08 = none) :
    AbiCallOk onExit (pl.atomAddr widgetNonZeroAddendCallAtom.id)
      (CodeAtomLoaded widgetNonZeroAddendCallAtom pl ∗ CodeAtomLoaded widgetAddendCalleeAtom pl)
      { stackNeed := 16
        pre := fun _ => emp
        post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0 + 11#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv
  sym_stack_alloc 16
  sym_steps
  sym_call
  sym_steps
  sym_stack_free
  sym_ret

@[expose] def widgetNonZeroAddendTailAtom : CodeAtom :=
  { id := { unit := "widget_stepper_fp_test.o", idx := 45 }
    align := 4
    bytes := wordsToBytes [
      0x91000400#32, -- 0x00: add x0, x0, #1
      0x14000000#32  -- 0x04: b   widgetAddendCalleeAtom + 16 (.jump26, addend = 16)
    ]
    relocs := [
      { offset := 0x04, kind := .jump26,
        target := .atom widgetAddendCalleeAtom.id 0, addend := 16 }
    ] }

/-- Positive test: non-zero-addend tail `.jump26` dispatched via `sym_call`. -/
theorem test_nonzero_addend_tail_jump26
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hven : pl.veneerAt widgetNonZeroAddendTailAtom.id 0x04 = none) :
    AbiCallOk onExit (pl.atomAddr widgetNonZeroAddendTailAtom.id)
      (CodeAtomLoaded widgetNonZeroAddendTailAtom pl ∗ CodeAtomLoaded widgetAddendCalleeAtom pl)
      { stackNeed := 0
        pre := fun _ => emp
        post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0 + 12#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv
  sym_steps
  sym_call (widgetAddendCallee_ok onExit pl)

end AtomSep.Testing.StepperAndFp
