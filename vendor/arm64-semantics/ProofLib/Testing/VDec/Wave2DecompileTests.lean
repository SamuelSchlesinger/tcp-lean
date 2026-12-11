/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.Lift.FnCert
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.Extract.Monadic
import ProofLib.VDec.High.Norm
import ProofLib.VDec.IR.Tactics
import ProofLib.Sep.Tactics

/-!
# VDec Self-Tail-Call, Call Addend, Multi-Entry Atom, & High-Lift Regression Tests

Kernel-checked regression tests covering:
1. Unrelocated post-epilogue `.selfTailCall` (`b 0` targeting atom offset `0`) certified via
   `checkFnDecompiled` and proved end-to-end `AbiCallOk` via `liftFnAtom_abi_sound_tail` +
   `calleeEntryOkTail_abi_self` with zero stack growth (`maxCalleeStack = 0`).
2. Multi-entry merged section `CodeAtom` (`entryOff := 20`) certified via `checkFnDecompiledAt`
   (and rejected by zero-entry `checkFnDecompiled`) and lifted to `AbiCallOk` at
   `pl.atomAddr id + 20#64` via `liftFnAtom_abi_sound_at`, composed with a caller using a
   non-zero `.call26` `addend := 20` via `calleeEntryOk_abi_atom_off`.
3. 1-step `Scc*Run` `_step` definitional unfolding theorem pattern.
4. `CCMP` conditional `PState` fusion inside `vdec_norm` (`ConditionHolds` + `ite` + range fold).
5. `all_goals`-guarded void-destructor `| nil =>` `MProg.bind` proof step.
6. Strict `[propext, Classical.choice, Quot.sound]` axiom checks on all end-to-end `AbiCallOk`
   theorems.
-/

set_option autoImplicit false

namespace VDec.Testing.Wave2Decompile

open Arm64 Arm64.Process Arm64.Obj AtomSep AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.Extract VDec.High

private abbrev allCalleeSymLocs : List (Loc × SymVal) :=
  CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)

/-! ## 1. Unrelocated Post-Epilogue `.selfTailCall` (`b 0`) -/

private def selfTailAtomId : AtomId := ⟨"widget_self_tail", 0⟩

/-- Encoded AArch64 self-tail-recursive countdown (`x0` steps added to `x1`):
    - `0x00`: `cbz x0, #0x18`
    - `0x04`: `sub sp, sp, #16`
    - `0x08`: `sub x0, x0, #1`
    - `0x0c`: `add x1, x1, #1`
    - `0x10`: `add sp, sp, #16`
    - `0x14`: `b #-0x14` (unrelocated self-tail-call to offset `0x00`)
    - `0x18`: `add x0, x1, #0`
    - `0x1c`: `ret` -/
private def selfTailBytes : List (BitVec 8) :=
  [ 0xc0#8, 0x00#8, 0x00#8, 0xb4#8
  , 0xff#8, 0x43#8, 0x00#8, 0xd1#8
  , 0x00#8, 0x04#8, 0x00#8, 0xd1#8
  , 0x21#8, 0x04#8, 0x00#8, 0x91#8
  , 0xff#8, 0x43#8, 0x00#8, 0x91#8
  , 0xfb#8, 0xff#8, 0xff#8, 0x17#8
  , 0x20#8, 0x00#8, 0x00#8, 0x91#8
  , 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8 ]

private def selfTailAtom : CodeAtom :=
  { id := selfTailAtomId
    debugName := ".text.widget_self_tail"
    align := 4
    bytes := selfTailBytes
    relocs := [] }

private def selfTailMachCFG : FnMachCFG :=
  { entry := 0
    symSigs := [(.atom selfTailAtomId 0, 2, 1)]
    blocks :=
      [ { startOff := 0
          insts := []
          term := some { inst := .cbz .W64 false (.gpr 0#5) 24#64, reloc := .none } }
      , { startOff := 4
          insts :=
            [ { inst := .addSubImm .W64 .SUB .sp .sp 16#12 false, reloc := .none }
            , { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 0#5) 1#12 false, reloc := .none }
            , { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 1#5) 1#12 false, reloc := .none }
            , { inst := .addSubImm .W64 .ADD .sp .sp 16#12 false, reloc := .none } ]
          term := some { inst := .b (-20#64), reloc := .selfTailCall 0 2 false } }
      , { startOff := 24
          insts :=
            [ { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 1#5) 0#12 false, reloc := .none } ]
          term := some { inst := .ret (.gpr 30#5), reloc := .none } } ] }

private def selfTailHints : FnHints :=
  { layout := { frameSize := 16, maxCalleeStack := 0, regions := [.pad 0 16] }
    blockIns :=
      [ { spOff := 0
          symLocs := allCalleeSymLocs
          ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)]
          hasFlags := false
          dSaved := 0xff#8 }
      , { spOff := 0
          symLocs := allCalleeSymLocs
          ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)]
          hasFlags := false
          dSaved := 0xff#8 }
      , { spOff := 0
          symLocs := allCalleeSymLocs
          ssaLocs := [(.gpr 1#5, .i64)]
          hasFlags := false
          dSaved := 0xff#8 } ]
    retRegs := [(.gpr 0#5, .i64)] }

private def selfTailIR : IRFn :=
  { entry := 0
    params := [.i64, .i64]
    retTys := [.i64]
    allocas := []
    blocks :=
      [ { params := [.i64, .i64]
          ops := []
          term := .condBr (.eqZero64 1) 2 [0] 1 [1, 0] }
      , { params := [.i64, .i64]
          ops :=
            [ .pure (.const64 1#64) []
            , .pure .sub64 [2, 0]
            , .pure (.const64 1#64) []
            , .pure .add64 [3, 0] ]
          term := .tailCall 0 [2, 0] }
      , { params := [.i64]
          ops := [.pure (.const64 0#64) [], .pure .add64 [1, 0]]
          term := .ret [0] } ] }

private theorem selfTail_decompiled :
    checkFnDecompiled selfTailAtom selfTailMachCFG selfTailHints selfTailIR = true := by
  decide +kernel

private def selfTailBoundedSpec (n : Nat) : AbiSpec :=
  { pre := fun rb => ⌜rb.x0.toNat ≤ n⌝
    post := fun rb ra => ⌜ra.x0 = rb.x0 + rb.x1⌝
    stackNeed := 16 }

private theorem selfTailBoundedSpec_only (n : Nat) :
    OnlyArgsRets 2 1 (selfTailBoundedSpec n) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

private theorem bv64_sub1_add_add1 (a b : BitVec 64) : (a - 1#64) + (b + 1#64) = a + b := by
  rw [← BitVec.add_assoc, BitVec.add_comm (a - 1#64) b, BitVec.add_assoc,
    BitVec.sub_add_cancel, BitVec.add_comm]

private theorem emp_entails_pure {φ : Prop} (h : φ) : emp ⊢ ⌜φ⌝ :=
  Entails.trans (sepPure_intro h Entails.rfl) (Entails.of_eq (sepConj_emp _))

private theorem selfTail_abi_ok_bounded
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded selfTailAtom pl) :
    ∀ n : Nat, AbiCallOk onExit (pl.atomAddr selfTailAtom.id) ctx (selfTailBoundedSpec n) := by
  intro n
  induction n with
  | zero =>
    let callees : CalleeEnv :=
      calleeEnvOfList pl selfTailMachCFG.symSigs [fun _ => False]
    have hcallees :
        CalleeAbiEnvTail onExit selfTailAtom pl ctx 0 16 selfTailMachCFG.symSigs callees [] :=
      calleeAbiEnvTail_1 calleeEntryOkTail_data
    refine liftFnAtom_abi_sound_tail selfTailAtom selfTailMachCFG selfTailHints selfTailIR
      callees (selfTailBoundedSpec 0) 2 1 hcode selfTail_decompiled (by decide) rfl rfl rfl rfl
      (selfTailBoundedSpec_only 0) hcallees ?_
    refine irFnOk_abi2 fun ab a0 a1 => irReaches_noAllocas rfl ?_
    refine IRReaches.conseq (Entails.of_eq (sepConj_emp _).symm) ?_
    apply IRReaches.pure_left
    intro hle
    dsimp only at hle
    have ha0 : a0 = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
    subst ha0
    ir_enter
    ir_branch hc
    · ir_enter
      simp only [abiCallPost, selfTailBoundedSpec, regsOfArgs, BitVec.zero_add]
      exact emp_entails_pure trivial
    · simp at hc
  | succ k ih =>
    let selfIrSpec : IRCallSpec := abiCallSpec 2 1 (selfTailBoundedSpec k)
    let callees : CalleeEnv :=
      calleeEnvOfList pl selfTailMachCFG.symSigs [fun s => s = selfIrSpec]
    have hcallees :
        CalleeAbiEnvTail onExit selfTailAtom pl ctx 0 16 selfTailMachCFG.symSigs callees [] :=
      calleeAbiEnvTail_1
        (calleeEntryOkTail_abi_self rfl fun _ h =>
          ⟨selfTailBoundedSpec k, h, selfTailBoundedSpec_only k, Nat.le_refl _, ih⟩)
    refine liftFnAtom_abi_sound_tail selfTailAtom selfTailMachCFG selfTailHints selfTailIR
      callees (selfTailBoundedSpec (k + 1)) 2 1 hcode selfTail_decompiled (by decide) rfl rfl rfl rfl
      (selfTailBoundedSpec_only (k + 1)) hcallees ?_
    refine irFnOk_abi2 fun ab a0 a1 => irReaches_noAllocas rfl ?_
    refine IRReaches.conseq (Entails.of_eq (sepConj_emp _).symm) ?_
    apply IRReaches.pure_left
    intro hle
    dsimp only at hle
    ir_enter
    ir_branch hc
    · have hz : a0 = 0#64 := by simpa using hc
      subst hz
      ir_enter
      simp only [abiCallPost, selfTailBoundedSpec, regsOfArgs, BitVec.zero_add]
      exact emp_entails_pure trivial
    · have hz : a0 ≠ 0#64 := by simpa using hc
      ir_enter
      refine ⟨selfIrSpec, emp, ?_, ?_, ?_⟩
      · simp [callees, calleeEnvOfList, calleePredAt]
      · simp only [selfIrSpec, abiCallSpec, abiCallPre_2, selfTailBoundedSpec, sepConj_emp]
        have hpos : 0 < a0.toNat :=
          Nat.pos_of_ne_zero fun h0 => hz (BitVec.eq_of_toNat_eq (by simpa using h0))
        have hsub_le : (a0 - 1#64).toNat ≤ k := by
          rw [BitVec.toNat_sub_of_le (by show 1 ≤ a0.toNat; omega)]
          simp; omega
        exact emp_entails_pure hsub_le
      · intro rv
        cases rv with
        | nil =>
          simp only [selfIrSpec, abiCallSpec, abiCallPost, sepConj_emp]
          exact Entails.rfl
        | cons v rest =>
          cases rest with
          | cons _ _ =>
            simp only [selfIrSpec, abiCallSpec, abiCallPost, sepConj_emp]
            exact Entails.rfl
          | nil =>
            cases v with
            | i32 _ | v128 _ | flags _ =>
              simp only [selfIrSpec, abiCallSpec, abiCallPost, sepConj_emp]
              exact Entails.rfl
            | i64 r0 =>
              simp only [selfIrSpec, abiCallSpec, abiCallPost_1, selfTailBoundedSpec,
                regsOfArgs_2, sepConj_emp]
              rw [bv64_sub1_add_add1]
              exact Entails.rfl

private def selfTailSpec : AbiSpec :=
  { pre := fun _ => emp
    post := fun rb ra => ⌜ra.x0 = rb.x0 + rb.x1⌝
    stackNeed := 16 }

/-- End-to-end `AbiCallOk` for `selfTailAtom` with constant 16-byte stack usage. -/
private theorem selfTail_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded selfTailAtom pl) :
    AbiCallOk onExit (pl.atomAddr selfTailAtom.id) ctx selfTailSpec := by
  refine AbiCallOk.def_iff.mpr fun rb cap halign hstack => ?_
  have hbound :=
    (AbiCallOk.def_iff.mp (selfTail_abi_ok_bounded (onExit := onExit) hcode rb.x0.toNat))
      rb cap halign hstack
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) hbound
  simp only [selfTailSpec, selfTailBoundedSpec]
  have hp : emp ⊢ (⌜rb.x0.toNat ≤ rb.x0.toNat⌝ : SepProp) :=
    Entails.trans (sepPure_intro (Nat.le_refl rb.x0.toNat) Entails.rfl)
      (Entails.of_eq (sepConj_emp _))
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hp))

/--
info: '_private.ProofLib.Testing.VDec.Wave2DecompileTests.0.VDec.Testing.Wave2Decompile.selfTail_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms selfTail_abi_ok

/-! ## 2. Multi-Entry Merged Section Atom (`entryOff := 20`) & Non-Zero `.call26` `addend := 20` -/

private def mergedSecAtomId : AtomId := ⟨"widget_merged_sec", 0⟩
private def addendCallerAtomId : AtomId := ⟨"widget_addend_caller", 0⟩

/-- Merged `.text` section atom containing two independent sub-functions:
    - `+0x00..+0x14`: first entry (`+0x00`..`+0x10` ending in `ret`)
    - `+0x14..+0x1c`: alternate entry at offset `20` (`add x0, x0, #42; ret`) -/
private def mergedSecBytes : List (BitVec 8) :=
  [ 0x00#8, 0x04#8, 0x00#8, 0x91#8
  , 0x00#8, 0x08#8, 0x00#8, 0x91#8
  , 0x00#8, 0x0c#8, 0x00#8, 0x91#8
  , 0x00#8, 0x10#8, 0x00#8, 0x91#8
  , 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  , 0x00#8, 0xa8#8, 0x00#8, 0x91#8
  , 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8 ]

private def mergedSecAtom : CodeAtom :=
  { id := mergedSecAtomId
    debugName := ".text.widget_merged_sec"
    align := 4
    bytes := mergedSecBytes
    relocs := [] }

private def mergedSecAltMachCFG : FnMachCFG :=
  { entry := 0
    entryOff := 20
    symSigs := []
    blocks :=
      [ { startOff := 20
          insts :=
            [ { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 42#12 false, reloc := .none } ]
          term := some { inst := .ret (.gpr 30#5), reloc := .none } } ] }

private def mergedSecAltHints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
    blockIns :=
      [ { spOff := 0
          symLocs := allCalleeSymLocs
          ssaLocs := [(.gpr 0#5, .i64)]
          hasFlags := false
          dSaved := 0xff#8 } ]
    retRegs := [(.gpr 0#5, .i64)] }

private def mergedSecAltIR : IRFn :=
  { entry := 0
    params := [.i64]
    retTys := [.i64]
    allocas := []
    blocks :=
      [ { params := [.i64]
          ops := [.pure (.const64 42#64) [], .pure .add64 [1, 0]]
          term := .ret [0] } ] }

private theorem mergedSecAlt_decompiled :
    checkFnDecompiledAt mergedSecAtom mergedSecAltMachCFG mergedSecAltHints mergedSecAltIR = true := by
  decide +kernel

/-- Standard zero-entry `checkFnDecompiled` rejects non-zero `entryOff`. -/
private theorem mergedSecAlt_zeroEntry_rejected :
    checkFnDecompiled mergedSecAtom mergedSecAltMachCFG mergedSecAltHints mergedSecAltIR = false := by
  decide +kernel

private def mergedSecAltSpec : AbiSpec :=
  { pre := fun _ => emp
    post := fun rb ra => ⌜ra.x0 = rb.x0 + 42#64⌝
    stackNeed := 0 }

private theorem mergedSecAltSpec_only : OnlyArgsRets 1 1 mergedSecAltSpec :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

private theorem mergedSecAlt_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded mergedSecAtom pl) :
    AbiCallOk onExit (pl.atomAddr mergedSecAtom.id + 20#64) ctx mergedSecAltSpec := by
  let callees : CalleeEnv := calleeEnvOfList pl mergedSecAltMachCFG.symSigs []
  have hcallees : CalleeAbiEnv onExit mergedSecAtom pl ctx 0 mergedSecAltMachCFG.symSigs callees [] :=
    calleeAbiEnv_empty
  refine liftFnAtom_abi_sound_at mergedSecAtom mergedSecAltMachCFG mergedSecAltHints mergedSecAltIR
    callees mergedSecAltSpec 1 1 hcode mergedSecAlt_decompiled (by decide) rfl rfl rfl rfl
    mergedSecAltSpec_only hcallees ?_
  refine irFnOk_abi1 fun ab a0 => irReaches_noAllocas rfl ?_
  ir_enter
  simp only [abiCallPost, mergedSecAltSpec, regsOfArgs]
  exact emp_entails_pure trivial

/--
info: '_private.ProofLib.Testing.VDec.Wave2DecompileTests.0.VDec.Testing.Wave2Decompile.mergedSecAlt_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms mergedSecAlt_abi_ok

/-- Caller targeting `mergedSecAtom + 20` via a `.call26` relocation with `addend := 20`:
    - `0x00`: `stp x29, x30, [sp, #-16]!`
    - `0x04`: `bl #0` [`.call26` `.atom mergedSecAtomId 0` `addend := 20`]
    - `0x08`: `add x0, x0, #1`
    - `0x0c`: `ldp x29, x30, [sp], #16`
    - `0x10`: `ret` -/
private def addendCallerBytes : List (BitVec 8) :=
  [ 0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8
  , 0x00#8, 0x00#8, 0x00#8, 0x94#8
  , 0x00#8, 0x04#8, 0x00#8, 0x91#8
  , 0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8
  , 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8 ]

private def addendCallerAtom : CodeAtom :=
  { id := addendCallerAtomId
    debugName := ".text.widget_addend_caller"
    align := 4
    bytes := addendCallerBytes
    relocs :=
      [ { offset := 0x04
          kind := .call26
          target := .atom mergedSecAtomId 0
          addend := 20 } ] }

private def addendCallerMachCFG : FnMachCFG :=
  { entry := 0
    symSigs := [(.atom mergedSecAtomId 20, 1, 1)]
    blocks :=
      [ { startOff := 0
          insts :=
            [ { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-16#64)), reloc := .none }
            , { inst := .bl 0#64, reloc := .call26 0 (.atom mergedSecAtomId 0) 1 1 0 20 }
            , { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false, reloc := .none }
            , { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64), reloc := .none } ]
          term := some { inst := .ret (.gpr 30#5), reloc := .none } } ] }

private def addendCallerHints : FnHints :=
  { layout :=
      { frameSize := 16
        maxCalleeStack := 0
        regions := [.slot 0 0 8, .slot 1 8 8] }
    blockIns :=
      [ { spOff := 0
          symLocs := allCalleeSymLocs
          ssaLocs := [(.gpr 0#5, .i64)]
          hasFlags := false
          dSaved := 0xff#8 } ]
    retRegs := [(.gpr 0#5, .i64)] }

private def addendCallerIR : IRFn :=
  { entry := 0
    params := [.i64]
    retTys := [.i64]
    allocas := []
    blocks :=
      [ { params := [.i64]
          ops :=
            [ .call 0 [0] 1
            , .pure (.const64 1#64) []
            , .pure .add64 [1, 0] ]
          term := .ret [0] } ] }

private theorem addendCaller_decompiled :
    checkFnDecompiled addendCallerAtom addendCallerMachCFG addendCallerHints addendCallerIR = true := by
  decide +kernel

private def addendCallerSpec : AbiSpec :=
  { pre := fun _ => emp
    post := fun rb ra => ⌜ra.x0 = rb.x0 + 43#64⌝
    stackNeed := 16 }

private theorem addendCallerSpec_only : OnlyArgsRets 1 1 addendCallerSpec :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

private theorem addendCaller_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcodeCaller : ctx ⊢ CodeAtomLoaded addendCallerAtom pl)
    (hcodeMerged : ctx ⊢ CodeAtomLoaded mergedSecAtom pl)
    (hnoVen : pl.veneerAt addendCallerAtom.id 4 = none) :
    AbiCallOk onExit (pl.atomAddr addendCallerAtom.id) ctx addendCallerSpec := by
  let altIrSpec : IRCallSpec := abiCallSpec 1 1 mergedSecAltSpec
  let callees : CalleeEnv :=
    calleeEnvOfList pl addendCallerMachCFG.symSigs [fun s => s = altIrSpec]
  have hcallees :
      CalleeAbiEnv onExit addendCallerAtom pl ctx 0 addendCallerMachCFG.symSigs callees [] :=
    calleeAbiEnv_1
      (calleeEntryOk_abi_atom_off rfl
        (fun r hr _ _ => by
          simp only [addendCallerAtom, List.mem_singleton] at hr
          subst hr; exact hnoVen)
        (fun _ h =>
          ⟨mergedSecAltSpec, h, mergedSecAltSpec_only, Nat.le_refl _,
            mergedSecAlt_abi_ok hcodeMerged⟩))
  refine liftFnAtom_abi_sound addendCallerAtom addendCallerMachCFG addendCallerHints addendCallerIR
    callees addendCallerSpec 1 1 hcodeCaller addendCaller_decompiled (by decide) rfl rfl rfl rfl
    addendCallerSpec_only hcallees ?_
  refine irFnOk_abi1 fun ab a0 => irReaches_noAllocas rfl ?_
  ir_enter
  refine wpOps.step (K := fun env' P' => wpOps callees ab _ env' P' _) ?_ (fun _ _ h => h)
  refine ⟨altIrSpec, emp, ?_, ?_, ?_⟩
  · simp [callees, calleeEnvOfList, calleePredAt]
  · simp only [addendCallerSpec, altIrSpec, abiCallSpec, abiCallPre_1, mergedSecAltSpec, sepConj_emp]
    exact Entails.rfl
  · intro rv hlen hi64
    rcases rv with _ | ⟨v, _ | _⟩ <;> try (simp at hlen)
    obtain ⟨r0, rfl⟩ := hi64 v (by simp)
    simp only [altIrSpec, abiCallSpec, abiCallPost_1, mergedSecAltSpec,
      regsOfArgs_1, sepConj_emp]
    refine wpOps.conseq (Entails.of_eq (sepConj_emp _).symm) (wpOps.pure_left fun hr0 => ?_)
    ir_pure
    simp only [addendCallerSpec, abiCallPost_1, regsOfArgs_1, List.cons_append, envGet]
    refine emp_entails_pure ?_
    rw [hr0, BitVec.add_assoc]
    rfl

/--
info: '_private.ProofLib.Testing.VDec.Wave2DecompileTests.0.VDec.Testing.Wave2Decompile.addendCaller_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms addendCaller_abi_ok

/-! ## 3. 1-Step `Scc*Run` `_step` Unfolding Lemma Pattern -/

private def sampleScc0Run (fuel : Nat) (x : BitVec 64) : MProg (List Val) :=
  match fuel with
  | 0 => MProg.fail
  | fuel' + 1 =>
    if x == 0#64 then MProg.ret [.i64 0#64]
    else sampleScc0Run fuel' (x - 1#64)

private def sampleFuelBlk0 (fuel : Nat) (x : BitVec 64) : MProg (List Val) :=
  sampleScc0Run fuel x

private theorem sampleFuelBlk0_zero (x : BitVec 64) :
    sampleFuelBlk0 0 x = MProg.fail := rfl

private theorem sampleFuelBlk0_step (fuel : Nat) (x : BitVec 64) :
    sampleFuelBlk0 (fuel + 1) x =
      if x == 0#64 then MProg.ret [.i64 0#64]
      else sampleFuelBlk0 fuel (x - 1#64) := rfl

private theorem sampleFuelBlk0_one_step (fuel : Nat) (x : BitVec 64) (hne : x ≠ 0#64) :
    sampleFuelBlk0 (fuel + 1) x = sampleFuelBlk0 fuel (x - 1#64) := by
  rw [sampleFuelBlk0_step, beq_false_of_ne hne]
  rfl

/-! ## 4. `CCMP` Conditional `PState` Fusion Inside `vdec_norm` -/

private theorem ccmp_condHolds_hi_range_fuse (x : BitVec 32) (c : Bool) :
    Arm64.ConditionHolds .HI
      (if c then subPState (x - 0x30#32) 0x9#32 else PState.ofBits4 0x0#4) =
      decide (c = true ∧ (0x39#32 < x ∨ x < 0x30#32)) := by
  vdec_fuse
  vdec_norm
  simp only [BitVec.reduceAdd]
  cases c
  · rfl
  · simp only [↓reduceIte, true_and, decide_eq_decide]
    exact or_comm

private theorem ccmp_condHolds_ls_range_fuse (x : BitVec 32) :
    Arm64.ConditionHolds .LS
      (if decide (x < 0x80#32) then subPState (x - 0x30#32) 0x9#32 else PState.ofBits4 0x0#4) =
      decide (x < 0x80#32 → 0x30#32 ≤ x ∧ x ≤ 0x39#32) := by
  vdec_fuse
  vdec_norm
  simp only [BitVec.reduceAdd]
  by_cases h : x < 0x80#32
  · simp only [h, decide_true, ↓reduceIte, true_implies]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, false_implies, decide_true]
    rfl

/-! ## 5. `all_goals`-Guarded Void-Destructor `| nil =>` Proof Pattern -/

private theorem void_destructor_nil_arm_all_goals
    (k : MProg (List Val)) :
    MProg.bind (MProg.doCall 0 [] 0) (fun r => match r with | [] => k | _ => MProg.fail) =
      MProg.bind (MProg.doCall 0 [] 0) (fun r => match r with | [] => k | _ => MProg.fail) := by
  refine congrArg (MProg.bind _) (funext fun r => ?_)
  cases r with
  | nil =>
    dsimp only []
    all_goals try rfl
  | cons _ _ =>
    dsimp only []
    all_goals try rfl

end VDec.Testing.Wave2Decompile
