/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib
import ProofLib.VDec.Lift.FnCert
import ProofLib.VDec.Extract.Bridge

/-!
# Platform `x18` Reservation (`AbiFlavor`) Regression Tests (`ProofLib.Testing.AbiFlavorTests`)

Covers positive and negative behavior of `AtomSep.AbiFlavor` (`.sysv` vs. `.fixedX18`, corresponding
to `-Zfixed-x18` / `-ffixed-x18`) across:
1. Core `CalleeSavedPreservedFor`, `AbiLoopPreservedFor`, and `AbiCallOk.toSysv`.
2. Symbolic execution (`sym_open_inv`, `sym_steps`, `sym_call`, `sym_ret`, `sym_pack_post`,
   `#derive_fn_specs`) for `.fixedX18` leaf, non-leaf, mixed `.fixedX18`-callee-in-`.sysv`-caller,
   and tail-call functions, plus `#guard_msgs` negative tests when `x18` is clobbered.
3. `VDec` lifting, per-block certification (`FnCert`), and `liftFnAtom_abi_sound` /
   `liftFnAtom_extractPure_reg_sound` under `.fixedX18` vs. `.sysv`.
-/

set_option autoImplicit false

namespace AtomSep.Testing.AbiFlavorTests

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

private def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-! ## 1. Core `AbiFlavor` Predicates & Weakening -/

theorem sysv_defeq (pre post : MachineRegs) :
    CalleeSavedPreservedFor .sysv pre post = CalleeSavedPreserved pre post := rfl

theorem fixedX18_preserves_x18 {pre post : MachineRegs}
    (h : CalleeSavedPreservedFor .fixedX18 pre post) : post.x18 = pre.x18 :=
  h.x18_eq

theorem fixedX18_to_sysv {pre post : MachineRegs}
    (h : CalleeSavedPreservedFor .fixedX18 pre post) : CalleeSavedPreserved pre post :=
  h.toSysv

theorem fixedX18_loop_preserves_x18 {pre post : MachineRegs}
    (h : AbiLoopPreservedFor .fixedX18 pre post) : post.x18 = pre.x18 :=
  h.x18_eq

/-! ## 2. Positive & Negative Symbolic Execution Tests -/

def addOneAtom : CodeAtom :=
  { id := { unit := "abi_flavor_test.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0x91000400#32, -- 0x00: add x0, x0, #1
      0xd65f03c0#32  -- 0x04: ret
    ] }

def addOneSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 1#64⌝

/-- Leaf function under `.fixedX18`: `rb'.x18 = rb.x18` discharges by `rfl` in `sym_ret`. -/
theorem addOne_fixedX18_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr addOneAtom.id)
      (CodeAtomLoaded addOneAtom pl) addOneSpec .fixedX18 := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [addOneSpec]
  sym_steps
  sym_ret

/-- Same leaf function opened with `sym_open_inv` and closed with `sym_pack_post`. -/
theorem addOne_fixedX18_pack_post_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr addOneAtom.id)
      (CodeAtomLoaded addOneAtom pl) addOneSpec .fixedX18 := by
  sym_open_inv
  sym_steps
  sym_pack_post

/-- Weakening `.fixedX18` to `.sysv` via `AbiCallOk.toSysv`. -/
theorem addOne_sysv_from_fixedX18 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr addOneAtom.id)
      (CodeAtomLoaded addOneAtom pl) addOneSpec :=
  (addOne_fixedX18_ok onExit pl).toSysv

-- `#derive_fn_specs` preserves `.fixedX18` flavor on derived `@[fn_spec]` theorems.
private #derive_fn_specs sym "add_one_fx18" from addOne_fixedX18_ok as add_one_fx18_sym_ok

def callerAtom : CodeAtom :=
  { id := { unit := "abi_flavor_test.o", idx := 1 }
    align := 4
    bytes := wordsToBytes [
      0xa9bf7bfd#32, -- 0x00: stp x29, x30, [sp, #-16]!
      0x94000000#32, -- 0x04: bl add_one_fx18
      0x91000400#32, -- 0x08: add x0, x0, #1
      0xa8c17bfd#32, -- 0x0c: ldp x29, x30, [sp], #16
      0xd65f03c0#32  -- 0x10: ret
    ]
    relocs := [{ offset := 4, kind := .call26, target := .sym "add_one_fx18" false, addend := 0 }] }

def addTwoSpec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 1#64 + 1#64⌝

/-- Non-leaf `.fixedX18` caller calling a `.fixedX18` callee via `sym_call` and returning
    with `x18` preserved automatically. -/
theorem caller_fixedX18_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hcallee : AbiCallOk onExit (pl.symAddr "add_one_fx18")
      (CodeAtomLoaded callerAtom pl) addOneSpec .fixedX18)
    (hven : pl.veneerAt callerAtom.id 4 = none) :
    AbiCallOk onExit (pl.atomAddr callerAtom.id)
      (CodeAtomLoaded callerAtom pl) addTwoSpec .fixedX18 := by
  sym_open_inv
  sym_stack_alloc 16
  sym_steps
  sym_call hcallee
  sym_open_inv as ⟨hx0⟩
  sym_steps
  sym_stack_free
  sym_ret
  rw [hx0]; bv_omega

/-- `.sysv` caller calling a `.fixedX18` callee automatically adapts via `AbiCallOk.toSysv`. -/
theorem caller_sysv_calls_fixedX18_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hcallee : AbiCallOk onExit (pl.symAddr "add_one_fx18")
      (CodeAtomLoaded callerAtom pl) addOneSpec .fixedX18)
    (hven : pl.veneerAt callerAtom.id 4 = none) :
    AbiCallOk onExit (pl.atomAddr callerAtom.id)
      (CodeAtomLoaded callerAtom pl) addTwoSpec .sysv := by
  sym_open_inv
  sym_stack_alloc 16
  sym_steps
  sym_call hcallee
  sym_open_inv as ⟨hx0⟩
  sym_steps
  sym_stack_free
  sym_ret
  rw [hx0]; bv_omega

def tailCallerAtom : CodeAtom :=
  { id := { unit := "abi_flavor_test.o", idx := 2 }
    align := 4
    bytes := wordsToBytes [
      0x14000000#32 -- 0x00: b add_one_fx18
    ]
    relocs := [{ offset := 0, kind := .jump26, target := .sym "add_one_fx18" false, addend := 0 }] }

/-- Tail-calling a `.fixedX18` callee from a `.fixedX18` caller via `sym_call`. -/
theorem tailCaller_fixedX18_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hcallee : AbiCallOk onExit (pl.symAddr "add_one_fx18")
      (CodeAtomLoaded tailCallerAtom pl) addOneSpec .fixedX18)
    (hven : pl.veneerAt tailCallerAtom.id 0 = none) :
    AbiCallOk onExit (pl.atomAddr tailCallerAtom.id)
      (CodeAtomLoaded tailCallerAtom pl) addOneSpec .fixedX18 := by
  sym_open_inv
  sym_call hcallee

/-- Tail-calling a `.sysv` callee from a raw `Reaches` goal spelling `CalleeSavedPreserved`
    directly (no `CalleeSavedPreservedFor` wrapper) succeeds via `sym_call`. -/
theorem tailCaller_raw_sysv_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hcallee : AbiCallOk onExit (pl.symAddr "add_one_fx18")
      (CodeAtomLoaded tailCallerAtom pl) addOneSpec .sysv)
    (hven : pl.veneerAt tailCallerAtom.id 0 = none) :
    Reaches onExit (pl.atomAddr tailCallerAtom.id)
      (CodeAtomLoaded tailCallerAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 0 ∗ ⌜rb'.x0 = rb.x0 + 1#64⌝) := by
  sym_call hcallee

/-- Function that clobbers `x18` (`mov x18, x0; ret`). Legal under `.sysv`, illegal under `.fixedX18`. -/
def clobberX18Atom : CodeAtom :=
  { id := { unit := "abi_flavor_test.o", idx := 3 }
    align := 4
    bytes := wordsToBytes [
      0xaa0003f2#32, -- 0x00: mov x18, x0
      0xd65f03c0#32  -- 0x04: ret
    ] }

/-- Clobbering `x18` is allowed under standard AAPCS64 `.sysv`. -/
theorem clobberX18_sysv_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr clobberX18Atom.id)
      (CodeAtomLoaded clobberX18Atom pl)
      { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝ }
      .sysv := by
  sym_open_inv
  sym_steps
  sym_ret

-- Negative test: clobbering `x18` MUST fail under `.fixedX18`.
/-- failed to discharge side obligation `x18_eq -/
#guard_msgs (substring := true) in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr clobberX18Atom.id)
      (CodeAtomLoaded clobberX18Atom pl)
      { stackNeed := 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝ }
      .fixedX18 := by
  sym_open_inv
  sym_steps
  sym_ret

-- Negative test: a `.fixedX18` caller calling a `.sysv` callee CANNOT prove `.fixedX18` return
-- because the `.sysv` callee may clobber `x18`.
/-- failed to discharge side obligation `x18_eq -/
#guard_msgs (substring := true) in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hcallee : AbiCallOk onExit (pl.symAddr "add_one_fx18")
      (CodeAtomLoaded callerAtom pl) addOneSpec .sysv)
    (hven : pl.veneerAt callerAtom.id 4 = none) :
    AbiCallOk onExit (pl.atomAddr callerAtom.id)
      (CodeAtomLoaded callerAtom pl) addTwoSpec .fixedX18 := by
  sym_open_inv
  sym_stack_alloc 16
  sym_steps
  sym_call hcallee
  sym_open_inv as ⟨hx0⟩
  sym_steps
  sym_stack_free
  sym_ret

/-! ## 3. Positive & Negative `VDec` (`FnLift`, `FnCert`, `AbiBridge`) Tests -/

private def allCalleeSymLocsFor (flavor : AbiFlavor) : List (Loc × SymVal) :=
  (CalleeReg.allFor flavor).map (fun c => (.gpr c.toIdx, .savedCallee c))

private def addOneMachCFG : FnMachCFG := {
  entry := 0
  blocks := [
    { startOff := 0
      insts := [
        { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def addOneHintsFixedX18 : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocsFor .fixedX18, ssaLocs := [(.gpr 0#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def addOneIR : IRFn :=
  (liftFn addOneMachCFG addOneHintsFixedX18 .fixedX18).get (by decide +kernel)

private theorem addOne_vdec_fixedX18_dec :
    checkFnDecompiled addOneAtom addOneMachCFG addOneHintsFixedX18 addOneIR .fixedX18 = true := by
  decide +kernel

private theorem addOne_vdec_fixedX18_cert :
    checkFnDecompiled addOneAtom addOneMachCFG addOneHintsFixedX18 addOneIR .fixedX18 = true :=
  checkFnDecompiledFor_of_perBlock .fixedX18
    [([], addOneAtom.bytes)] [] [0]
    (by decide +kernel)
    (.cons (by decide +kernel) .nil)
    (.cons (by decide +kernel) .nil)

/-- End-to-end `VDec` extraction + `liftFnAtom_extractPure_reg_sound` under `.fixedX18`. -/
private def addOnePureProg : PureProg :=
  (extractPure addOneIR).get (by decide +kernel)

theorem addOne_vdec_fixedX18_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr addOneAtom.id)
      (CodeAtomLoaded addOneAtom pl)
      (pureRegAbiSpec 0 (fun _ => True) (fun rb => rb.x0 + 1#64))
      .fixedX18 := by
  refine liftFnAtom_extractPure_reg_sound addOneAtom addOneMachCFG addOneHintsFixedX18 addOneIR
    addOnePureProg 1 (fun _ => True) (fun rb => rb.x0 + 1#64)
    Entails.rfl addOne_vdec_fixedX18_cert (by decide) rfl rfl rfl (by decide +kernel)
    ⟨fun _ => rfl, fun _ _ => rfl⟩ ?_
  intro rb _
  rfl

/-- Clobbering `x18` in `VDec`: accepted under `.sysv`, rejected under `.fixedX18`. -/
private def clobberX18MachCFG : FnMachCFG := {
  entry := 0
  blocks := [
    { startOff := 0
      insts := [
        { inst := .logicalShift .W64 .ORR (.gpr 18#5) .xzr (.gpr 0#5) .LSL 0 }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def clobberX18HintsSysv : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocsFor .sysv, ssaLocs := [(.gpr 0#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def clobberX18HintsFixedX18 : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocsFor .fixedX18, ssaLocs := [(.gpr 0#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def idIR : IRFn :=
  (liftFn clobberX18MachCFG clobberX18HintsSysv).get (by decide +kernel)

theorem clobberX18_vdec_sysv_accepted :
    checkFnDecompiled clobberX18Atom clobberX18MachCFG clobberX18HintsSysv idIR = true := by
  decide +kernel

theorem clobberX18_vdec_fixedX18_rejected :
    checkFnDecompiled clobberX18Atom clobberX18MachCFG clobberX18HintsFixedX18 idIR .fixedX18 = false := by
  decide +kernel

/-- Non-leaf `VDec` test: a function calling a `.fixedX18` callee preserves `x18` across `bl`
    under `.fixedX18`, whereas `.sysv` clobbers `x18` at the call site. -/
private def callKeepX18Cfg : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "callee" false, 1, 1)]
  blocks := [
    { startOff := 0
      insts := [
        { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
        { inst := .bl 0#64, reloc := .call26 0 (.sym "callee" false) 1 1 },
        { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def callKeepX18HintsFixedX18 : FnHints := {
  layout := { frameSize := 16, maxCalleeStack := 64, regions := [.slot 0 0 8, .slot 1 8 8] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocsFor .fixedX18, ssaLocs := [(.gpr 0#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

theorem callKeepX18_vdec_fixedX18_lifts :
    (liftFn callKeepX18Cfg callKeepX18HintsFixedX18 .fixedX18).isSome = true := by
  decide +kernel

/-- Non-leaf `VDec` test: saving `x18` to the stack, carrying a value in `x18` across `bl`,
    reading `x18` into `x0` after `bl`, and restoring `x18` before `ret` is rejected under
    `.sysv` (where `bl` clobbers `x18`) and accepted under `.fixedX18` (where `x18` survives). -/
private def carryX18AcrossCallCfg : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "callee" false, 1, 0)]
  blocks := [
    { startOff := 0
      insts := [
        { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-32))) },
        { inst := .str .X64 (.gpr 18#5) (.Offset .sp 16#64) },
        { inst := .logicalShift .W64 .ORR (.gpr 18#5) .xzr (.gpr 0#5) .LSL 0 },
        { inst := .bl 0#64, reloc := .call26 0 (.sym "callee" false) 1 0 },
        { inst := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 18#5) .LSL 0 },
        { inst := .ldr .W64 .X64 false (.gpr 18#5) (.Offset .sp 16#64) },
        { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64) }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def carryX18HintsSysv : FnHints := {
  layout := { frameSize := 32, maxCalleeStack := 64,
              regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .slot 3 24 8] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocsFor .sysv, ssaLocs := [(.gpr 0#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def carryX18HintsFixedX18 : FnHints := {
  layout := { frameSize := 32, maxCalleeStack := 64,
              regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .slot 3 24 8] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocsFor .fixedX18, ssaLocs := [(.gpr 0#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

theorem carryX18AcrossCall_sysv_rejected :
    (liftFn carryX18AcrossCallCfg carryX18HintsSysv).isNone = true := by
  decide +kernel

theorem carryX18AcrossCall_fixedX18_accepted :
    (liftFn carryX18AcrossCallCfg carryX18HintsFixedX18 .fixedX18).isSome = true := by
  decide +kernel

end AtomSep.Testing.AbiFlavorTests
