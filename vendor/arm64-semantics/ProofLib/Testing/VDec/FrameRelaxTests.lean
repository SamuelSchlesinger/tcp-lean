/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.IR.Tactics
import ProofLib.Sep.Tactics

/-!
# Static Stack-Frame Relaxation VDec Tests (`ProofLib.Testing.VDec.FrameRelaxTests`)

Kernel-checked `checkFnDecompiled` (`by decide +kernel`), `liftFnAtom_abi_sound`,
negative-case, and strict-axiom tests covering:
1. Large static stack frames above 64 KiB up to 1 MiB (`FrameLayout.checkValid` accepts `131072`
   bytes and rejects `1048592` bytes).
2. Untouched callee-saved register materialization (`materialize64` / `materialize32` on
   `.savedCallee`, emitting `.undef64` / `.trunc64to32` while preserving callee-saved restoration).
3. Conditionally-undefined live-in 128-bit `Vreg` across CFG joins (`liftReadLocList` emitting
   two `.undef64` ops + `.fmovDFrom64` + `.fmovHiDFrom64`).
4. 64-bit `STR` with `SP` post-index / pre-index writeback (`str xzr, [sp], #-32` and
   `str xzr, [sp, #-32]!`) targeting both private stack slots and escaped stack allocas.
5. Strict standard-axiom hygiene (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

namespace VDec.Testing.FrameRelax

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

/-! ## 1. Large Stack Frame (> 64 KiB, up to 1 MiB) -/

private def largeFrameLayout : FrameLayout := {
  frameSize := 131072
  maxCalleeStack := 0
  regions := [.slot 0 0 8, .pad 8 131064]
}

private def oversizeFrameLayout : FrameLayout := {
  frameSize := 1048592
  maxCalleeStack := 0
  regions := [.pad 0 1048592]
}

private theorem largeFrame_valid : largeFrameLayout.checkValid = true := by
  decide +kernel

private theorem oversizeFrame_rejected : oversizeFrameLayout.checkValid = false := by
  decide +kernel

private def largeFrameAtom : CodeAtom := {
  id := { unit := "frame_relax_test", idx := 1 }
  debugName := ".text.large_frame_id"
  bytes := encodeWords [
    0xd14083ff#32, -- sub sp, sp, #32, lsl #12 (131072)
    0xf90003e0#32, -- str x0, [sp]
    0xf94003e0#32, -- ldr x0, [sp]
    0x914083ff#32, -- add sp, sp, #32, lsl #12 (131072)
    0xd65f03c0#32  -- ret
  ]
  relocs := []
}

private def largeFrameCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .addSubImm .W64 .SUB .sp .sp 32#12 true },
      { inst := .str .X64 (.gpr 0#5) (.Offset .sp 0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 0#64) },
      { inst := .addSubImm .W64 .ADD .sp .sp 32#12 true }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def largeFrameHints : FnHints := {
  layout := largeFrameLayout
  blockIns := [{
    spOff := 0
    symLocs := entryCalleeSymLocs
    ssaLocs := [(.gpr 0#5, .i64)]
    hasFlags := false
    dSaved := 0xff#8
  }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def largeFrameIR : IRFn :=
  match liftFn largeFrameCFG largeFrameHints with
  | some fn => fn
  | none => emptyIRFn

private theorem largeFrame_decompiled :
    checkFnDecompiled largeFrameAtom largeFrameCFG largeFrameHints largeFrameIR = true := by
  decide +kernel

private def largeFrameSpec : AbiSpec := {
  stackNeed := 131072
  pre := fun _ => emp
  post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0⌝
}

private theorem largeFrame_abi_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded largeFrameAtom pl) :
    AbiCallOk onExit (pl.atomAddr largeFrameAtom.id) ctx largeFrameSpec := by
  refine liftFnAtom_abi_sound largeFrameAtom largeFrameCFG largeFrameHints largeFrameIR
    (calleeEnvEmpty pl) largeFrameSpec 1 1
    hctx largeFrame_decompiled (by decide) rfl rfl rfl rfl {} calleeAbiEnv_empty ?_
  refine irFnOk_abi1 fun _ a0 => ?_
  apply IRReaches.step_block rfl
  · refine wpOps.nil ?_
    simp only [wpTerm, abiCallPost, regsOfArgs, largeFrameSpec, largeFrameIR]
    exact sepPure_intro rfl (Entails.of_eq (emp_sepConj _))
  · intro _ _ _ h; exact False.elim h

/-! ## 2. SavedCallee 64-bit & 32-bit Materialization -/

private def savedCalleeAtom : CodeAtom := {
  id := { unit := "frame_relax_test", idx := 2 }
  debugName := ".text.saved_callee_mat"
  bytes := encodeWords [
    0xaa1303e0#32, -- mov x0, x19        (materialize64 .savedCallee .x19 -> .undef64)
    0x0b000280#32, -- add w0, w20, w0    (materialize32 .savedCallee .x20 -> .undef64 + .trunc64to32)
    0xd65f03c0#32  -- ret
  ]
  relocs := []
}

private def savedCalleeCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 20#5) (.gpr 0#5) .LSL 0 }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def emptyFrameLayout : FrameLayout := {
  frameSize := 0
  maxCalleeStack := 0
  regions := []
}

private def savedCalleeHints : FnHints := {
  layout := emptyFrameLayout
  blockIns := [{
    spOff := 0
    symLocs := entryCalleeSymLocs
    ssaLocs := []
    hasFlags := false
    dSaved := 0xff#8
  }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def savedCalleeIR : IRFn :=
  match liftFn savedCalleeCFG savedCalleeHints with
  | some fn => fn
  | none => emptyIRFn

private theorem savedCallee_decompiled :
    checkFnDecompiled savedCalleeAtom savedCalleeCFG savedCalleeHints savedCalleeIR = true ∧
    (savedCalleeIR.blocks.head?.map (fun b => b.ops)) = some [
      .undef64,
      .pure .trunc64to32 [0],
      .undef64,
      .pure .trunc64to32 [0],
      .pure .add32 [2, 0],
      .pure .zext32to64 [0]
    ] := by
  decide +kernel

private def savedCalleeSpec : AbiSpec := {
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp
}

private theorem savedCallee_abi_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded savedCalleeAtom pl) :
    AbiCallOk onExit (pl.atomAddr savedCalleeAtom.id) ctx savedCalleeSpec := by
  refine liftFnAtom_abi_sound savedCalleeAtom savedCalleeCFG savedCalleeHints savedCalleeIR
    (calleeEnvEmpty pl) savedCalleeSpec 0 1
    hctx savedCallee_decompiled.1 (by decide) rfl rfl rfl rfl {} calleeAbiEnv_empty ?_
  refine irFnOk_abi0 fun _ => ?_
  apply IRReaches.step_block rfl
  · refine wpOps_step (fun _ => wpOps_step (wpOps_step (fun _ =>
      wpOps_step (wpOps_step (wpOps_step (wpOps.nil ?_))))))
    simp only [wpTerm, evalPureOp, Val.as64, Val.as32, abiCallPost, regsOfArgs,
      savedCalleeSpec, savedCalleeIR]
    exact Entails.rfl
  · intro _ _ _ h; exact False.elim h

/-! ## 3. Conditionally-Undefined Live-In Vreg Across CFG Join -/

private def undefVregAtom : CodeAtom := {
  id := { unit := "frame_relax_test", idx := 3 }
  debugName := ".text.undef_vreg_join"
  bytes := encodeWords [
    0xb4000040#32, -- cbz x0, +8  (block 2: v0 undefined along taken edge)
    0x9e670020#32, -- fmov d0, x1 (block 1: defines v0)
    0x9e660000#32, -- fmov x0, d0 (block 2: uses v0)
    0xd65f03c0#32  -- ret
  ]
  relocs := []
}

private def undefVregCFG : FnMachCFG := {
  entry := 0
  blocks := [
    { startOff := 0
      insts := []
      term := some { inst := .cbz .W64 false (.gpr 0#5) 8#64 } },
    { startOff := 4
      insts := [{ inst := .fmovGprVec true 0b01#2 0b00#2 0b111#3 1#5 0#5 }]
      term := none },
    { startOff := 8
      insts := [{ inst := .fmovGprVec true 0b01#2 0b00#2 0b110#3 0#5 0#5 }]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def undefVregHints : FnHints := {
  layout := emptyFrameLayout
  blockIns := [
    { spOff := 0, symLocs := entryCalleeSymLocs,
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false, dSaved := 0xff#8 },
    { spOff := 0, symLocs := entryCalleeSymLocs,
      ssaLocs := [(.gpr 1#5, .i64)], hasFlags := false, dSaved := 0xff#8 },
    { spOff := 0, symLocs := entryCalleeSymLocs,
      ssaLocs := [(.vreg 0#5, .v128)], hasFlags := false, dSaved := 0xff#8 }
  ]
  retRegs := [(.gpr 0#5, .i64)]
}

private def undefVregIR : IRFn :=
  match liftFn undefVregCFG undefVregHints with
  | some fn => fn
  | none => emptyIRFn

private theorem undefVreg_decompiled :
    checkFnDecompiled undefVregAtom undefVregCFG undefVregHints undefVregIR = true ∧
    (undefVregIR.blocks.head?.map (fun b => b.ops)) = some [
      .undef64,
      .undef64,
      .pure .fmovDFrom64 [1],
      .pure .fmovHiDFrom64 [0, 1]
    ] := by
  decide +kernel

private def undefVregSpec : AbiSpec := {
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb0 rb' => ⌜rb0.x0 ≠ 0#64 → rb'.x0 = rb0.x1⌝
}

private theorem undefVreg_abi_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded undefVregAtom pl) :
    AbiCallOk onExit (pl.atomAddr undefVregAtom.id) ctx undefVregSpec := by
  refine liftFnAtom_abi_sound undefVregAtom undefVregCFG undefVregHints undefVregIR
    (calleeEnvEmpty pl) undefVregSpec 2 1
    hctx undefVreg_decompiled.1 (by decide) rfl rfl rfl rfl {} calleeAbiEnv_empty ?_
  refine irFnOk_abi2 fun _ a0 a1 => ?_
  apply IRReaches.step rfl
  refine wpOps_step (fun _ => wpOps_step (fun _ => wpOps_step (wpOps_step (wpOps.nil ?_))))
  simp only [wpTerm]
  refine ⟨fun htrue => ?_, fun _ => ?_⟩
  · have hzero : a0 = 0#64 := by
      simpa [evalCond, envGet, toDeBruijn, Val.as64] using htrue
    apply IRReaches.step rfl
    refine wpOps_step (wpOps.nil ?_)
    simp only [wpTerm, abiCallPost, regsOfArgs, undefVregSpec, undefVregIR]
    exact sepPure_intro (fun hne => (hne hzero).elim) (Entails.of_eq (emp_sepConj _))
  · apply IRReaches.step rfl
    refine wpOps_step (wpOps.nil ?_)
    simp only [wpTerm]
    apply IRReaches.step rfl
    refine wpOps_step (wpOps.nil ?_)
    simp only [wpTerm, evalPureOp, toDeBruijn, Val.as64, Val.as128,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      abiCallPost, regsOfArgs, undefVregSpec, undefVregIR]
    refine sepPure_intro (fun _ => ?_) (Entails.of_eq (emp_sepConj _))
    apply BitVec.eq_of_toNat_eq
    simp [envGet, toDeBruijn]

/-! ## 4. PostIndex & PreIndex SP 64-bit Stores (Private Slot & Escaped Alloca) -/

private def postSpPrivLayout : FrameLayout := {
  frameSize := 64
  maxCalleeStack := 0
  regions := [.pad 0 32, .slot 0 32 8, .pad 40 24]
}

private def postSpPrivAtom : CodeAtom := {
  id := { unit := "frame_relax_test", idx := 4 }
  debugName := ".text.post_sp_priv"
  bytes := encodeWords [
    0xd10083ff#32, -- sub sp, sp, #32
    0xf81e07ff#32, -- str xzr, [sp], #-32  (writes slot 0 at rel 32, updates spOff -32 -> -64)
    0xf94013e0#32, -- ldr x0, [sp, #32]    (reads slot 0 -> 0)
    0x910103ff#32, -- add sp, sp, #64
    0xd65f03c0#32  -- ret
  ]
  relocs := []
}

private def postSpCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .addSubImm .W64 .SUB .sp .sp 32#12 false },
      { inst := .str .X64 .xzr (.PostIndex .sp (-32#64)) },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 32#64) },
      { inst := .addSubImm .W64 .ADD .sp .sp 64#12 false }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def postSpPrivHints : FnHints := {
  layout := postSpPrivLayout
  blockIns := [{
    spOff := 0
    symLocs := entryCalleeSymLocs
    ssaLocs := []
    hasFlags := false
    dSaved := 0xff#8
  }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def postSpPrivIR : IRFn :=
  match liftFn postSpCFG postSpPrivHints with
  | some fn => fn
  | none => emptyIRFn

private theorem postSpPriv_decompiled :
    checkFnDecompiled postSpPrivAtom postSpCFG postSpPrivHints postSpPrivIR = true := by
  decide +kernel

private def postSpAllocaLayout : FrameLayout := {
  frameSize := 64
  maxCalleeStack := 0
  regions := [.alloca 0 0 64]
}

private def postSpAllocaAtom : CodeAtom := {
  id := { unit := "frame_relax_test", idx := 5 }
  debugName := ".text.post_sp_alloca"
  bytes := encodeWords [
    0xd10083ff#32, -- sub sp, sp, #32
    0xf81e07ff#32, -- str xzr, [sp], #-32  (alloca store at off 32, updates spOff -32 -> -64)
    0xf94013e0#32, -- ldr x0, [sp, #32]    (alloca load at off 32)
    0x910103ff#32, -- add sp, sp, #64
    0xd65f03c0#32  -- ret
  ]
  relocs := []
}

private def postSpAllocaHints : FnHints := {
  layout := postSpAllocaLayout
  blockIns := [{
    spOff := 0
    symLocs := entryCalleeSymLocs
    ssaLocs := []
    hasFlags := false
    dSaved := 0xff#8
  }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def postSpAllocaIR : IRFn :=
  match liftFn postSpCFG postSpAllocaHints with
  | some fn => fn
  | none => emptyIRFn

private theorem postSpAlloca_decompiled :
    checkFnDecompiled postSpAllocaAtom postSpCFG postSpAllocaHints postSpAllocaIR = true ∧
    (postSpAllocaIR.blocks.head?.map fun b =>
      b.ops.any fun | .store .X64 _ _ => true | _ => false) = some true := by
  decide +kernel

private def preSpAllocaAtom : CodeAtom := {
  id := { unit := "frame_relax_test", idx := 6 }
  debugName := ".text.pre_sp_alloca"
  bytes := encodeWords [
    0xf81e0fff#32, -- str xzr, [sp, #-32]! (PreIndex SP into alloca at off 32, spOff 0 -> -32)
    0xd10083ff#32, -- sub sp, sp, #32
    0xf94013e0#32, -- ldr x0, [sp, #32]
    0x910103ff#32, -- add sp, sp, #64
    0xd65f03c0#32  -- ret
  ]
  relocs := []
}

private def preSpAllocaCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .str .X64 .xzr (.PreIndex .sp (-32#64)) },
      { inst := .addSubImm .W64 .SUB .sp .sp 32#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 32#64) },
      { inst := .addSubImm .W64 .ADD .sp .sp 64#12 false }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def preSpAllocaIR : IRFn :=
  match liftFn preSpAllocaCFG postSpAllocaHints with
  | some fn => fn
  | none => emptyIRFn

private theorem preSpAlloca_decompiled :
    checkFnDecompiled preSpAllocaAtom preSpAllocaCFG postSpAllocaHints preSpAllocaIR = true := by
  decide +kernel

private def postSpPrivSpec : AbiSpec := {
  stackNeed := 64
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝
}

private theorem postSpPriv_abi_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded postSpPrivAtom pl) :
    AbiCallOk onExit (pl.atomAddr postSpPrivAtom.id) ctx postSpPrivSpec := by
  refine liftFnAtom_abi_sound postSpPrivAtom postSpCFG postSpPrivHints postSpPrivIR
    (calleeEnvEmpty pl) postSpPrivSpec 0 1
    hctx postSpPriv_decompiled (by decide) rfl rfl rfl rfl {} calleeAbiEnv_empty ?_
  refine irFnOk_abi0 fun _ => ?_
  apply IRReaches.step_block rfl
  · refine wpOps_step (wpOps.nil ?_)
    simp only [wpTerm, evalPureOp, abiCallPost, regsOfArgs, postSpPrivSpec, postSpPrivIR]
    exact sepPure_intro rfl (Entails.of_eq (emp_sepConj _))
  · intro _ _ _ h; exact False.elim h

/-! ## 5. Strict Axiom Hygiene -/

/--
info: '_private.ProofLib.Testing.VDec.FrameRelaxTests.0.VDec.Testing.FrameRelax.largeFrame_abi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms largeFrame_abi_sound

/--
info: '_private.ProofLib.Testing.VDec.FrameRelaxTests.0.VDec.Testing.FrameRelax.savedCallee_abi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms savedCallee_abi_sound

/--
info: '_private.ProofLib.Testing.VDec.FrameRelaxTests.0.VDec.Testing.FrameRelax.undefVreg_abi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms undefVreg_abi_sound

/--
info: '_private.ProofLib.Testing.VDec.FrameRelaxTests.0.VDec.Testing.FrameRelax.postSpPriv_abi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms postSpPriv_abi_sound

end VDec.Testing.FrameRelax
