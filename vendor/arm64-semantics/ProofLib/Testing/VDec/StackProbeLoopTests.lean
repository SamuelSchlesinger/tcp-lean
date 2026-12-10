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
# Inline Stack-Probe Loop VDec Tests (`ProofLib.Testing.VDec.StackProbeLoopTests`)

Kernel-checked `checkFnDecompiled`, fast-cert `checkFnDecompiled_of_perBlock`, `liftFnAtom_abi_sound`,
negative-case, and strict-axiom tests covering:
1. Multi-page (`k = 6`, `24 KiB`) inline stack-probe loop (`cmp` then `str`) landing in `.pad`
   regions (zero emitted IR ops).
2. Reversed-order (`strBeforeCmp = true`, `k = 2`) inline stack-probe loop landing in private
   8-byte `.slot` regions (zero emitted IR ops, clearing slot abstract state).
3. Inline stack-probe loop (`k = 2`) landing inside an escaped `.alloca` region (emitting
   `allocaAddr + const64 0 + store .X64`), verified end-to-end by reading back `0#64` from `[sp]`.
4. Negative rejection tests (relocation inside probe sequence; `stepPages = 0`).
5. Strict standard-axiom hygiene (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

namespace VDec.Testing.StackProbeLoop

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

/-! ## 1. Multi-Page Pad Probe Loop (`k = 6`, `cmp` then `str`) -/

private def padProbeLayout : FrameLayout := {
  frameSize := 24576
  maxCalleeStack := 0
  regions := [.pad 0 24576]
}

private def padProbeAtom : CodeAtom := {
  id := { unit := "stack_probe_test", idx := 1 }
  debugName := ".text.pad_probe_6pages"
  bytes := encodeWords [
    0xd1401be9#32, -- sub x9, sp, #6, lsl #12 (24576)
    0xd14007ff#32, -- sub sp, sp, #1, lsl #12 (4096)
    0xeb2963ff#32, -- cmp sp, x9
    0xf90003ff#32, -- str xzr, [sp]
    0x54ffffa1#32, -- b.ne #-12
    0x91401bff#32, -- add sp, sp, #6, lsl #12 (24576)
    0xd65f03c0#32  -- ret
  ]
  relocs := []
}

private def padProbeCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 9#5) .sp 6#12 true },
      { inst := .addSubImm .W64 .SUB .sp .sp 1#12 true,
        reloc := .stackProbeLoop 9#5 1#12 false },
      { inst := .addSubImm .W64 .ADD .sp .sp 6#12 true }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def padProbeHints : FnHints := {
  layout := padProbeLayout
  blockIns := [{
    spOff := 0
    symLocs := entryCalleeSymLocs
    ssaLocs := [(.gpr 0#5, .i64)]
    hasFlags := false
    dSaved := 0xff#8
  }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def padProbeIR : IRFn :=
  match liftFn padProbeCFG padProbeHints with
  | some fn => fn
  | none => emptyIRFn

private theorem padProbe_zero_ops :
    (padProbeIR.blocks.head?.map (·.ops.length)) = some 0 := by
  decide +kernel

private theorem padProbe_decompiled :
    checkFnDecompiled padProbeAtom padProbeCFG padProbeHints padProbeIR = true := by
  decide +kernel

private theorem padProbe_decompiled_fast :
    checkFnDecompiled padProbeAtom padProbeCFG padProbeHints padProbeIR = true := by
  refine checkFnDecompiled_of_perBlock [([], padProbeAtom.bytes)] [] [0]
    (by decide +kernel)
    (.cons (by decide +kernel) .nil)
    (.cons (by decide +kernel) .nil)

private def padProbeSpec : AbiSpec := {
  stackNeed := 24576
  pre := fun _ => emp
  post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0⌝
}

private theorem padProbe_abi_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded padProbeAtom pl) :
    AbiCallOk onExit (pl.atomAddr padProbeAtom.id) ctx padProbeSpec := by
  refine liftFnAtom_abi_sound padProbeAtom padProbeCFG padProbeHints padProbeIR
    (calleeEnvEmpty pl) padProbeSpec 1 1
    hctx padProbe_decompiled_fast (by decide) rfl rfl rfl rfl {} calleeAbiEnv_empty ?_
  refine irFnOk_abi1 fun _ _ => ?_
  apply IRReaches.step_block rfl
  · refine wpOps.nil ?_
    simp only [wpTerm, abiCallPost, regsOfArgs, padProbeSpec, padProbeIR]
    exact sepPure_intro rfl (Entails.of_eq (emp_sepConj _))
  · intro _ _ _ h; exact False.elim h

/-! ## 2. Private Slot Probe Loop (`k = 2`, `strBeforeCmp = true`) -/

private def slotProbeLayout : FrameLayout := {
  frameSize := 8192
  maxCalleeStack := 0
  regions := [.slot 0 0 8, .pad 8 4088, .slot 1 4096 8, .pad 4104 4088]
}

private def slotProbeAtom : CodeAtom := {
  id := { unit := "stack_probe_test", idx := 2 }
  debugName := ".text.slot_probe_str_before_cmp"
  bytes := encodeWords [
    0xd1400bea#32, -- sub x10, sp, #2, lsl #12 (8192)
    0xd14007ff#32, -- sub sp, sp, #1, lsl #12 (4096)
    0xf90003ff#32, -- str xzr, [sp]
    0xeb2a63ff#32, -- cmp sp, x10
    0x54ffffa1#32, -- b.ne #-12
    0xf90003e0#32, -- str x0, [sp]
    0xf94003e0#32, -- ldr x0, [sp]
    0x91400bff#32, -- add sp, sp, #2, lsl #12 (8192)
    0xd65f03c0#32  -- ret
  ]
  relocs := []
}

private def slotProbeCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 10#5) .sp 2#12 true },
      { inst := .addSubImm .W64 .SUB .sp .sp 1#12 true,
        reloc := .stackProbeLoop 10#5 1#12 true },
      { inst := .str .X64 (.gpr 0#5) (.Offset .sp 0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 0#64) },
      { inst := .addSubImm .W64 .ADD .sp .sp 2#12 true }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def slotProbeHints : FnHints := {
  layout := slotProbeLayout
  blockIns := [{
    spOff := 0
    symLocs := entryCalleeSymLocs
    ssaLocs := [(.gpr 0#5, .i64)]
    hasFlags := false
    dSaved := 0xff#8
  }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def slotProbeIR : IRFn :=
  match liftFn slotProbeCFG slotProbeHints with
  | some fn => fn
  | none => emptyIRFn

private theorem slotProbe_zero_ops :
    (slotProbeIR.blocks.head?.map (·.ops.length)) = some 0 := by
  decide +kernel

private theorem slotProbe_decompiled_fast :
    checkFnDecompiled slotProbeAtom slotProbeCFG slotProbeHints slotProbeIR = true := by
  refine checkFnDecompiled_of_perBlock [([], slotProbeAtom.bytes)] [] [0]
    (by decide +kernel)
    (.cons (by decide +kernel) .nil)
    (.cons (by decide +kernel) .nil)

private def slotProbeSpec : AbiSpec := {
  stackNeed := 8192
  pre := fun _ => emp
  post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0⌝
}

private theorem slotProbe_abi_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded slotProbeAtom pl) :
    AbiCallOk onExit (pl.atomAddr slotProbeAtom.id) ctx slotProbeSpec := by
  refine liftFnAtom_abi_sound slotProbeAtom slotProbeCFG slotProbeHints slotProbeIR
    (calleeEnvEmpty pl) slotProbeSpec 1 1
    hctx slotProbe_decompiled_fast (by decide) rfl rfl rfl rfl {} calleeAbiEnv_empty ?_
  refine irFnOk_abi1 fun _ _ => ?_
  apply IRReaches.step_block rfl
  · refine wpOps.nil ?_
    simp only [wpTerm, abiCallPost, regsOfArgs, slotProbeSpec, slotProbeIR]
    exact sepPure_intro rfl (Entails.of_eq (emp_sepConj _))
  · intro _ _ _ h; exact False.elim h

/-! ## 3. Escaped Alloca Probe Loop (`k = 2`, Probe Stores Zero to Alloca) -/

private def allocaProbeLayout : FrameLayout := {
  frameSize := 8192
  maxCalleeStack := 0
  regions := [.alloca 0 0 8192]
}

private def allocaProbeAtom : CodeAtom := {
  id := { unit := "stack_probe_test", idx := 3 }
  debugName := ".text.alloca_probe_2pages"
  bytes := encodeWords [
    0xd1400be9#32, -- sub x9, sp, #2, lsl #12 (8192)
    0xd14007ff#32, -- sub sp, sp, #1, lsl #12 (4096)
    0xeb2963ff#32, -- cmp sp, x9
    0xf90003ff#32, -- str xzr, [sp]
    0x54ffffa1#32, -- b.ne #-12
    0xf94003e0#32, -- ldr x0, [sp]
    0x91400bff#32, -- add sp, sp, #2, lsl #12 (8192)
    0xd65f03c0#32  -- ret
  ]
  relocs := []
}

private def allocaProbeCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 9#5) .sp 2#12 true },
      { inst := .addSubImm .W64 .SUB .sp .sp 1#12 true,
        reloc := .stackProbeLoop 9#5 1#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 0#64) },
      { inst := .addSubImm .W64 .ADD .sp .sp 2#12 true }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def allocaProbeHints : FnHints := {
  layout := allocaProbeLayout
  blockIns := [{
    spOff := 0
    symLocs := entryCalleeSymLocs
    ssaLocs := []
    hasFlags := false
    dSaved := 0xff#8
  }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def allocaProbeIR : IRFn :=
  match liftFn allocaProbeCFG allocaProbeHints with
  | some fn => fn
  | none => emptyIRFn

private theorem allocaProbe_decompiled_fast :
    checkFnDecompiled allocaProbeAtom allocaProbeCFG allocaProbeHints allocaProbeIR = true := by
  refine checkFnDecompiled_of_perBlock [([], allocaProbeAtom.bytes)] [] [0]
    (by decide +kernel)
    (.cons (by decide +kernel) .nil)
    (.cons (by decide +kernel) .nil)

private def allocaProbeSpec : AbiSpec := {
  stackNeed := 8192
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝
}

private def allocaProbeExpectedIR : IRFn := {
  name := ""
  entry := 0
  params := []
  retTys := [.i64]
  allocas := [8192]
  blocks := [{
    params := []
    ops := [
      .pure (.allocaAddr 0 4096) [],
      .pure (.const64 0#64) [],
      .store .X64 1 0,
      .pure (.allocaAddr 0 0) [],
      .pure (.const64 0#64) [],
      .store .X64 1 0,
      .pure (.allocaAddr 0 0) [],
      .load .X64 false true 0
    ]
    term := .ret [0]
  }]
}

private theorem allocaProbe_ir_eq : allocaProbeIR = allocaProbeExpectedIR := by
  decide +kernel

private theorem allocaProbe_abi_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded allocaProbeAtom pl) :
    AbiCallOk onExit (pl.atomAddr allocaProbeAtom.id) ctx allocaProbeSpec := by
  have hdec : checkFnDecompiled allocaProbeAtom allocaProbeCFG allocaProbeHints allocaProbeExpectedIR = true := by
    rw [← allocaProbe_ir_eq]; exact allocaProbe_decompiled_fast
  refine liftFnAtom_abi_sound allocaProbeAtom allocaProbeCFG allocaProbeHints allocaProbeExpectedIR
    (calleeEnvEmpty pl) allocaProbeSpec 0 1
    hctx hdec (by decide) rfl rfl rfl rfl {} calleeAbiEnv_empty ?_
  refine irFnOk_abi0 fun ab => ?_
  apply IRReaches.step_block rfl
  · dsimp only [allocaProbeExpectedIR, allocasUninit]
    have hsplit1 : ptsToUninit (ab 0) 8192 =
        (ptsToUninit (ab 0) 0 ∗
         ptsToUninit (ab 0 + BitVec.ofNat 64 0) 8 ∗
         ptsToUninit (ab 0 + BitVec.ofNat 64 8) 8184) :=
      ptsToUninit_split_three (by omega) (by omega)
    have hsplit2 : ptsToUninit (ab 0 + BitVec.ofNat 64 8) 8184 =
        (ptsToUninit (ab 0 + BitVec.ofNat 64 8) 4088 ∗
         ptsToUninit ((ab 0 + BitVec.ofNat 64 8) + BitVec.ofNat 64 4088) 8 ∗
         ptsToUninit ((ab 0 + BitVec.ofNat 64 8) + BitVec.ofNat 64 4096) 4088) :=
      ptsToUninit_split_three (by omega) (by omega)
    have h4096 : (ab 0 + BitVec.ofNat 64 8) + BitVec.ofNat 64 4088 = ab 0 + BitVec.ofInt 64 4096 := by
      bv_omega
    have h0 : ab 0 + BitVec.ofNat 64 0 = ab 0 + BitVec.ofInt 64 0 := by bv_omega
    refine wpOps_step (wpOps_step ?_)
    · refine wpOps_store64_uninit
        (R := ptsToUninit (ab 0 + BitVec.ofInt 64 0) 8 ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 8) 4088 ∗
          ptsToUninit ((ab 0 + BitVec.ofNat 64 8) + BitVec.ofNat 64 4096) 4088 ∗ emp) ?_ ?_
      · dsimp only [envGet, evalPureOp, Val.as64, allocaProbeSpec]
        rw [hsplit1, hsplit2, h4096, h0]
        exact Entails.of_eq (by simp only [ptsToUninit_zero, emp_sepConj]; sep_perm)
      · refine wpOps_step (wpOps_step ?_)
        · refine wpOps_store64_uninit
            (R := ptsToU64 (ab 0 + BitVec.ofInt 64 4096) .full 0#64 ∗
              ptsToUninit (ab 0 + BitVec.ofNat 64 8) 4088 ∗
              ptsToUninit ((ab 0 + BitVec.ofNat 64 8) + BitVec.ofNat 64 4096) 4088 ∗ emp) ?_ ?_
          · dsimp only [envGet, evalPureOp, Val.as64]
            exact Entails.of_eq (by sep_perm)
          · refine wpOps_step ?_
            · refine wpOps_load64 (dq := .full) (v := 0#64)
                (R := ptsToU64 (ab 0 + BitVec.ofInt 64 4096) .full 0#64 ∗
                  ptsToUninit (ab 0 + BitVec.ofNat 64 8) 4088 ∗
                  ptsToUninit ((ab 0 + BitVec.ofNat 64 8) + BitVec.ofNat 64 4096) 4088 ∗ emp) ?_ ?_
              · dsimp only [envGet, evalPureOp, Val.as64]
                exact Entails.rfl
              · have hbupd :
                    (ptsToU64 (ab 0 + BitVec.ofInt 64 0) .full 0#64 ∗
                      ptsToU64 (ab 0 + BitVec.ofInt 64 4096) .full 0#64 ∗
                      ptsToUninit (ab 0 + BitVec.ofNat 64 8) 4088 ∗
                      ptsToUninit ((ab 0 + BitVec.ofNat 64 8) + BitVec.ofNat 64 4096) 4088 ∗ emp) ⊢
                    |==> (ptsToUninit (ab 0) 8192 ∗ emp) := by
                  have hf1 : ptsToU64 (ab 0 + BitVec.ofInt 64 0) .full 0#64 ⊢
                      |==> ptsToUninit (ab 0 + BitVec.ofNat 64 0) 8 := by
                    rw [← h0]
                    simpa [ptsToU64, length_leBytes64] using
                      ptsTo_uninit_of_full (ab 0 + BitVec.ofNat 64 0) (leBytes64 0#64)
                  have hf2 : ptsToU64 (ab 0 + BitVec.ofInt 64 4096) .full 0#64 ⊢
                      |==> ptsToUninit ((ab 0 + BitVec.ofNat 64 8) + BitVec.ofNat 64 4088) 8 := by
                    rw [← h4096]
                    simpa [ptsToU64, length_leBytes64] using
                      ptsTo_uninit_of_full ((ab 0 + BitVec.ofNat 64 8) + BitVec.ofNat 64 4088) (leBytes64 0#64)
                  refine Entails.trans (sepConj_mono hf1 (sepConj_mono_left _ hf2)) ?_
                  refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
                  refine Entails.trans (bupd_sepConj _ _) ?_
                  refine bupd_mono ?_
                  rw [hsplit1, hsplit2]
                  exact Entails.of_eq (by simp only [ptsToUninit_zero]; sep_perm)
                refine wpOps.conseq hbupd (wpOps.bupd (wpOps.nil ?_))
                simp only [wpTerm, abiCallPost, regsOfArgs, allocaProbeSpec]
                exact sepPure_intro trivial (Entails.of_eq (by sep_perm))
  · intro _ _ _ h; exact False.elim h

/-! ## 4. Negative Rejection Tests -/

private def badRelocAtom : CodeAtom := {
  padProbeAtom with
  relocs := [{ offset := 8, kind := .call26, target := .atom padProbeAtom.id 0, addend := 0 }]
}

private theorem badReloc_rejected :
    checkFnDecompiled badRelocAtom padProbeCFG padProbeHints padProbeIR = false := by
  decide +kernel

private def zeroStepCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 9#5) .sp 6#12 true },
      { inst := .addSubImm .W64 .SUB .sp .sp 0#12 true,
        reloc := .stackProbeLoop 9#5 0#12 false },
      { inst := .addSubImm .W64 .ADD .sp .sp 6#12 true }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private theorem zeroStep_rejected :
    checkFnMachAtom padProbeAtom zeroStepCFG = false := by
  decide +kernel

/-! ## 5. Strict Axiom Hygiene -/

/--
info: '_private.ProofLib.Testing.VDec.StackProbeLoopTests.0.VDec.Testing.StackProbeLoop.padProbe_abi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms padProbe_abi_sound

/--
info: '_private.ProofLib.Testing.VDec.StackProbeLoopTests.0.VDec.Testing.StackProbeLoop.slotProbe_abi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms slotProbe_abi_sound

/--
info: '_private.ProofLib.Testing.VDec.StackProbeLoopTests.0.VDec.Testing.StackProbeLoop.allocaProbe_abi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms allocaProbe_abi_sound

end VDec.Testing.StackProbeLoop
