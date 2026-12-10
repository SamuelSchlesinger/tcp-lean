/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.FnCert
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.IR.Tactics
import ProofLib.Sep.Tactics

/-!
# Callee-Saved `d8..d15` Call Preservation & Selective `undef64` Fallback VDec Tests

Kernel-checked `checkFnDecompiled`, fast-cert `checkFnDecompiled_of_perBlock`, `liftFnAtom_abi_sound`,
negative-case, and strict-axiom tests covering:
1. Mask-gated callee-saved `d8..d15` low-64-bit preservation across `call26` (`preserveDMask := 0x01#8`):
   a 64-bit scalar held in `d8` across a direct call survives with exact value (`rb'.x0 = rb0.x0`),
   while the upper 64 bits are reconstructed from `.undef64` and `preserveDMask := 0#8` rejects post-call
   uses of `d8`.
2. Materialization of `.codeTarget` (from `.adrAnchor` + scaled index `add`) to `.undef64`.
3. Selective `.undef64` fallback for sparse call argument holes (`liftCallArgsAux`) and uninitialized
   store values (`str`), while general ALU reads (`add`) on undefined registers remain strictly rejected.
4. Strict standard-axiom hygiene (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

namespace VDec.Testing.CallPreserveDAndUndef

open Arm64 Arm64.Process Arm64.Obj AtomSep AtomSep.ObjLink
open VDec.IR VDec.Lift

private abbrev leBytes32 (w : BitVec 32) : List (BitVec 8) :=
  [w.truncate 8, (w >>> 8).truncate 8, (w >>> 16).truncate 8, (w >>> 24).truncate 8]

private def encodeWords (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap leBytes32

private def entryCalleeSymLocs : List (Loc × SymVal) :=
  CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)

private def emptyIRFn : IRFn :=
  { name := "", entry := 0, params := [], retTys := [], allocas := [], blocks := [] }

/-! ## 1. Callee-Saved `d8` Preserved Across `call26` (`preserveDMask := 0x01#8`) -/

private def noopCalleeSpec : AbiSpec := {
  stackNeed := 16
  pre := fun _ => emp
  post := fun _ _ => emp
}

private def preserveD8Atom : CodeAtom := {
  id := { unit := "preserve_d_test", idx := 1 }
  debugName := ".text.preserve_d8_across_call"
  bytes := encodeWords [
    0xa9be7bfd#32, -- stp x29, x30, [sp, #-32]!
    0xfd000be8#32, -- str d8, [sp, #16]
    0x9e670008#32, -- fmov d8, x0
    0x94000000#32, -- bl noop_callee
    0x9e660100#32, -- fmov x0, d8
    0xfd400be8#32, -- ldr d8, [sp, #16]
    0xa8c27bfd#32, -- ldp x29, x30, [sp], #32
    0xd65f03c0#32  -- ret
  ]
  relocs := [{ offset := 12, kind := .call26, target := .sym "noop_callee" false, addend := 0 }]
}

private def preserveD8CFG (mask : BitVec 8) : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "noop_callee" false, 0, 0)]
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-32))) },
      { inst := .strSimd .D64 8#5 (.Offset .sp 16#64) },
      { inst := .fmovGprVec true 0b01#2 0b00#2 0b111#3 0#5 8#5 },
      { inst := .bl 0#64, reloc := .call26 0 (.sym "noop_callee" false) 0 0 mask },
      { inst := .fmovGprVec true 0b01#2 0b00#2 0b110#3 8#5 0#5 },
      { inst := .ldrSimd .D64 8#5 (.Offset .sp 16#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def preserveD8Hints : FnHints := {
  layout := {
    frameSize := 32
    maxCalleeStack := 32
    regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 8]
  }
  blockIns := [{
    spOff := 0
    symLocs := entryCalleeSymLocs
    ssaLocs := [(.gpr 0#5, .i64)]
    hasFlags := false
    dSaved := 0xff#8
  }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def preserveD8IR : IRFn :=
  match liftFn (preserveD8CFG 0x01#8) preserveD8Hints with
  | some fn => fn
  | none => emptyIRFn

/-- Without `preserveDMask` bit 0 set, `d8` is clobbered by the call and `liftFn` rejects the read. -/
private theorem preserveD8_rejected_without_mask :
    liftFn (preserveD8CFG 0x00#8) preserveD8Hints = none := by
  decide +kernel

/-- With `preserveDMask = 0x01#8`, `liftFn` inserts `.undef64` for the upper 64 bits of `v8`. -/
private theorem preserveD8_contains_undef64 :
    (preserveD8IR.blocks.head?.map (fun b => b.ops.contains .undef64)) = some true := by
  decide +kernel

private theorem preserveD8_decompiled :
    checkFnDecompiled preserveD8Atom (preserveD8CFG 0x01#8) preserveD8Hints preserveD8IR = true := by
  decide +kernel

private theorem preserveD8_decompiled_fast :
    checkFnDecompiled preserveD8Atom (preserveD8CFG 0x01#8) preserveD8Hints preserveD8IR = true := by
  refine checkFnDecompiled_of_perBlock [([], preserveD8Atom.bytes)] [] [0]
    (by decide +kernel)
    (.cons (by decide +kernel) .nil)
    (.cons (by decide +kernel) .nil)

private def preserveD8Spec : AbiSpec := {
  stackNeed := 64
  pre := fun _ => emp
  post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0⌝
}

private theorem preserveD8_abi_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded preserveD8Atom pl)
    (hnoVen : ∀ r ∈ preserveD8Atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .sym "noop_callee" false → pl.veneerAt preserveD8Atom.id r.offset = none)
    (hcallee : AbiCallOk onExit (pl.symAddr "noop_callee") ctx noopCalleeSpec) :
    AbiCallOk onExit (pl.atomAddr preserveD8Atom.id) ctx preserveD8Spec := by
  let callees : CalleeEnv :=
    calleeEnvOfList pl (preserveD8CFG 0x01#8).symSigs [fun s => s = abiCallSpec 0 0 noopCalleeSpec]
  have hcallees : CalleeAbiEnv onExit preserveD8Atom pl ctx 32 (preserveD8CFG 0x01#8).symSigs
      callees (preserveD8CFG 0x01#8).sretSyms :=
    calleeAbiEnv_1 (calleeEntryOk_abi rfl hnoVen (fun _ hs =>
      ⟨noopCalleeSpec, hs, {}, by decide, hcallee⟩))
  refine liftFnAtom_abi_sound preserveD8Atom (preserveD8CFG 0x01#8) preserveD8Hints preserveD8IR
    callees preserveD8Spec 1 1 hctx preserveD8_decompiled_fast (by decide) rfl rfl rfl rfl
    {} hcallees ?_
  refine irFnOk_abi1 fun _ a0 => ?_
  apply IRReaches.step_block rfl
  · refine wpOps_pure_intro ?_
    refine wpOps_call0 (spec := abiCallSpec 0 0 noopCalleeSpec) (R := emp) rfl ?_ ?_
    · simp only [abiCallSpec, abiCallPre, envGetList, preserveD8Spec, noopCalleeSpec, preserveD8IR]
      exact Entails.refl _
    · refine wpOps_pure_intro ?_
      refine wpOps_undef64_intro fun hi64 => ?_
      refine wpOps_pure_intro (wpOps_pure_intro (wpOps_pure_intro ?_))
      refine wpOps.nil ?_
      change emp ∗ emp ⊢
        ⌜((((a0.setWidth 128).setWidth 64).setWidth 128 &&& 0xffffffffffffffff#128 |||
            hi64.setWidth 128 <<< 64).setWidth 64) = a0⌝ ∗ emp
      have hlo : (((a0.setWidth 128).setWidth 64).setWidth 128 &&& 0xffffffffffffffff#128 |||
          hi64.setWidth 128 <<< 64).setWidth 64 = a0 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [hi]
      rw [hlo]
      exact sepPure_intro rfl (Entails.of_eq (emp_sepConj _))
  · intro _ _ _ h; exact False.elim h

/-! ## 2. Materializing `.codeTarget` to `.undef64` -/

private def codeTargetAtom : CodeAtom := {
  id := { unit := "preserve_d_test", idx := 2 }
  debugName := ".text.materialize_code_target"
  bytes := encodeWords [
    0x10000001#32, -- adr x1, #0
    0x8b000820#32, -- add x0, x1, x0, lsl #2
    0xd65f03c0#32  -- ret
  ]
  relocs := []
}

private def codeTargetCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .adr false (.gpr 1#5) 0#64, reloc := .adrAnchor 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 1#5) (.gpr 0#5) .LSL 2 }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def codeTargetHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{
    spOff := 0
    symLocs := entryCalleeSymLocs
    ssaLocs := [(.gpr 0#5, .i64)]
    hasFlags := false
    dSaved := 0xff#8
  }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def codeTargetIR : IRFn :=
  match liftFn codeTargetCFG codeTargetHints with
  | some fn => fn
  | none => emptyIRFn

private theorem codeTarget_decompiled :
    checkFnDecompiled codeTargetAtom codeTargetCFG codeTargetHints codeTargetIR = true := by
  decide +kernel

private def codeTargetSpec : AbiSpec := {
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp
}

private theorem codeTarget_abi_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded codeTargetAtom pl) :
    AbiCallOk onExit (pl.atomAddr codeTargetAtom.id) ctx codeTargetSpec := by
  refine liftFnAtom_abi_sound codeTargetAtom codeTargetCFG codeTargetHints codeTargetIR
    (calleeEnvEmpty pl) codeTargetSpec 1 1 hctx codeTarget_decompiled (by decide) rfl rfl rfl rfl
    {} calleeAbiEnv_empty ?_
  refine irFnOk_abi1 fun _ _ => ?_
  apply IRReaches.step_block rfl
  · refine wpOps_undef64_intro fun _ => ?_
    refine wpOps.nil ?_
    simp only [wpTerm, abiCallPost, regsOfArgs, codeTargetSpec,
      envGetList, toDeBruijn, List.length, List.reverse, List.reverseAux, List.map]
    exact Entails.refl _
  · intro _ _ _ h; exact False.elim h

/-! ## 3. Selective `.undef64` Fallback for Sparse Call Args & Uninitialized Store Values -/

private def twoArgCalleeSpec : AbiSpec := {
  stackNeed := 16
  pre := fun _ => emp
  post := fun _ _ => emp
}

private def sparseCallAndStoreAtom : CodeAtom := {
  id := { unit := "preserve_d_test", idx := 3 }
  debugName := ".text.sparse_call_and_uninit_store"
  bytes := encodeWords [
    0xa9bf7bfd#32, -- stp x29, x30, [sp, #-16]!
    0xf9000002#32, -- str x2, [x0]      (x2 is undefined -> undef64 store value)
    0x94000000#32, -- bl two_arg_callee (x1 is undefined -> undef64 sparse arg)
    0xa8c17bfd#32, -- ldp x29, x30, [sp], #16
    0xd65f03c0#32  -- ret
  ]
  relocs := [{ offset := 8, kind := .call26, target := .sym "two_arg_callee" false, addend := 0 }]
}

private def sparseCallAndStoreCFG : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "two_arg_callee" false, 2, 0)]
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
      { inst := .str .W64 (.gpr 2#5) (.Offset (.gpr 0#5) 0#64) },
      { inst := .bl 0#64, reloc := .call26 0 (.sym "two_arg_callee" false) 2 0 },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def sparseCallAndStoreHints : FnHints := {
  layout := {
    frameSize := 16
    maxCalleeStack := 32
    regions := [.slot 0 0 8, .slot 1 8 8]
  }
  blockIns := [{
    spOff := 0
    symLocs := entryCalleeSymLocs
    ssaLocs := [(.gpr 0#5, .i64)]
    hasFlags := false
    dSaved := 0xff#8
  }]
  retRegs := []
}

private def sparseCallAndStoreIR : IRFn :=
  match liftFn sparseCallAndStoreCFG sparseCallAndStoreHints with
  | some fn => fn
  | none => emptyIRFn

private theorem sparseCallAndStore_decompiled :
    checkFnDecompiled sparseCallAndStoreAtom sparseCallAndStoreCFG
      sparseCallAndStoreHints sparseCallAndStoreIR = true := by
  decide +kernel

private def sparseCallAndStoreSpec : AbiSpec := {
  stackNeed := 48
  pre := fun rb0 => ptsToUninit rb0.x0 8
  post := fun rb0 _ => sepExists fun v => ptsToU64 rb0.x0 .full v
}

private theorem sparseCallAndStore_abi_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded sparseCallAndStoreAtom pl)
    (hnoVen : ∀ r ∈ sparseCallAndStoreAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .sym "two_arg_callee" false → pl.veneerAt sparseCallAndStoreAtom.id r.offset = none)
    (hcallee : AbiCallOk onExit (pl.symAddr "two_arg_callee") ctx twoArgCalleeSpec) :
    AbiCallOk onExit (pl.atomAddr sparseCallAndStoreAtom.id) ctx sparseCallAndStoreSpec := by
  let callees : CalleeEnv :=
    calleeEnvOfList pl sparseCallAndStoreCFG.symSigs [fun s => s = abiCallSpec 2 0 twoArgCalleeSpec]
  have hcallees : CalleeAbiEnv onExit sparseCallAndStoreAtom pl ctx 32 sparseCallAndStoreCFG.symSigs
      callees sparseCallAndStoreCFG.sretSyms :=
    calleeAbiEnv_1 (calleeEntryOk_abi rfl hnoVen (fun _ hs =>
      ⟨twoArgCalleeSpec, hs, {}, by decide, hcallee⟩))
  refine liftFnAtom_abi_sound sparseCallAndStoreAtom sparseCallAndStoreCFG sparseCallAndStoreHints
    sparseCallAndStoreIR callees sparseCallAndStoreSpec 1 0 hctx sparseCallAndStore_decompiled
    (by decide) rfl rfl rfl rfl {} hcallees ?_
  refine irFnOk_abi1 fun _ a0 => ?_
  apply IRReaches.step_block rfl
  · refine wpOps_undef64_intro fun v2 => ?_
    refine wpOps_store64_uninit (R := emp) ?_ ?_
    · simp only [sparseCallAndStoreSpec, Val.as64, sparseCallAndStoreIR]
      exact Entails.refl _
    · refine wpOps_undef64_intro fun v1 => ?_
      refine wpOps_call0 (spec := abiCallSpec 2 0 twoArgCalleeSpec)
        (R := ptsToU64 a0 .full v2) rfl ?_ ?_
      · simp only [abiCallSpec, abiCallPre, twoArgCalleeSpec]
        exact (Entails.of_eq (sepConj_emp _)).trans (Entails.of_eq (emp_sepConj _).symm)
      · refine wpOps.nil ?_
        change emp ∗ ptsToU64 a0 .full v2 ⊢ (sepExists fun v => ptsToU64 a0 .full v) ∗ emp
        exact (Entails.of_eq (emp_sepConj _)).trans
          ((sepExists_intro _ v2).trans (Entails.of_eq (sepConj_emp _).symm))
  · intro _ _ _ h; exact False.elim h

/-- Negative regression: general ALU reads on undefined registers remain strictly rejected. -/
private def undefAluCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [{ inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 }]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private theorem undefAlu_still_rejected :
    liftFn undefAluCFG codeTargetHints = none := by
  decide +kernel

/-! ## 4. Strict Standard-Axiom Audit -/

/--
info: '_private.ProofLib.Testing.VDec.CallPreserveDAndUndefTests.0.VDec.Testing.CallPreserveDAndUndef.preserveD8_abi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms preserveD8_abi_sound

/--
info: '_private.ProofLib.Testing.VDec.CallPreserveDAndUndefTests.0.VDec.Testing.CallPreserveDAndUndef.codeTarget_abi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms codeTarget_abi_sound

/--
info: '_private.ProofLib.Testing.VDec.CallPreserveDAndUndefTests.0.VDec.Testing.CallPreserveDAndUndef.sparseCallAndStore_abi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms sparseCallAndStore_abi_sound

end VDec.Testing.CallPreserveDAndUndef
