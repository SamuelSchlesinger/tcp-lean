/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.High.Norm
import ProofLib.VDec.High.StoreCoalesce
import ProofLib.VDec.Extract.Monadic
import ProofLib.VDec.Extract.MonadicRefines
import ProofLib.VDec.Extract.MonadicBridge
import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.IR.Tactics
import ProofLib.Sep.Tactics

/-!
# VDec Codegen & Tail-Call Stack Regression Tests (`ProofLib.Testing.VDec.CodegenFixesTests`)

Kernel-checked regression tests covering:
1. 16-byte `StorePair64` writes in `StateRW` (`writeRWRegions` with `leBytes64 v1 ++ leBytes64 v2`)
   and `vdec_coalesce` coalescing adjacent stores past a non-adjacent prefix write.
2. Targeted outer-`ite` refinement in loop steps containing an inner `csel` `if` expression.
3. `vdec_norm` zero-cast folding (`zeroExtend_zero`, `signExtend_zero`, `truncate_zero`) and
   `match rv` fallback-arm isolation without reducing `ops.drop`.
4. Pre-normalized `MProg` smart-constructor binds (`MProg.load16`, `MProg.load`, `MProg.store`)
   with `generalize Arm64.word128OfBytesLE` on a `LoadQ`/`StoreQ` (`BitVec 128`) block.
5. `.jump26` tail-call stack bound relaxation (`CalleeAbiEnvTail`, `calleeEntryOkTail_abi`,
   `liftFnAtom_abi_sound_tail`, `liftFnAtom_monadic_sound_tail`,
   `liftFnAtom_monadic_sound_withMaxCalleeStack_tail`), proving a caller with `frameSize = 32`
   and `maxCalleeStack = 0` tail-calling a `stackNeed = 32` callee achieves `stackNeed = 32`.
-/

set_option autoImplicit false

namespace VDec.Testing.CodegenFixes

open Arm64 Arm64.Process Arm64.Obj AtomSep AtomSep.ObjLink
open VDec.IR VDec.Lift VDec.Extract VDec.High

/-! ## 1. `StorePair64` Single 16-Byte Write & `vdec_coalesce` Past Non-Adjacent Prefix -/

private theorem storePair64_coalesce_past_prefix
    (rw : List RWRegion) (base v0 v1 v2 v3 : BitVec 64)
    (hcoal : SingleRegionRw rw) :
    (do
      let rw ← writeRWRegions rw base (Arm64.leBytes64 v0)
      let rw ← writeRWRegions rw (base + 16#64) (Arm64.leBytes64 v1)
      writeRWRegions rw (base + 24#64) (Arm64.leBytes64 v2 ++ Arm64.leBytes64 v3)) =
    (do
      let rw ← writeRWRegions rw base (Arm64.leBytes64 v0)
      writeRWRegions rw (base + 16#64)
        (Arm64.leBytes64 v1 ++ (Arm64.leBytes64 v2 ++ Arm64.leBytes64 v3))) := by
  vdec_coalesce

/-! ## 2. Targeted Outer-`ite` Proof Over Inner `csel` `if` -/

private theorem outer_ite_over_inner_csel_refines
    (a b : BitVec 64)
    (k : BitVec 64 → MProg (List Val))
    (tR fR : BitVec 64 → MProg (List Val))
    (ht : ∀ v, MProgTypedRefines (k (a - v)) (tR v))
    (hf : ∀ v, MProgTypedRefines (k v) (fR v)) :
    let v : BitVec 64 := if a < b then a else b
    MProgTypedRefines
      ((if (v != 0#64) = true then MProg.ret (a - v) else MProg.ret v).bind k)
      (if (v != 0#64) = true then tR v else fR v) := by
  dsimp only []
  refine (show ∀ {p : Prop} [Decidable p] {α β : Type} {tL fL : MProg α} {k : α → MProg β}
      {tR fR : MProg β},
      MProgTypedRefines (tL.bind k) tR → MProgTypedRefines (fL.bind k) fR →
      MProgTypedRefines ((if p then tL else fL).bind k) (if p then tR else fR) from by
    intro p _ _ _ _ _ _ _ _ ht' hf'; by_cases h : p <;> simp only [h, ↓reduceIte] <;> assumption) ?_ ?_
  · rw [MProg.ret_bind]; exact ht _
  · rw [MProg.ret_bind]; exact hf _

/-! ## 3. `vdec_norm` Zero-Cast Folding & Call-Block `match rv` Fallback Isolation -/

private theorem vdec_norm_zero_casts (x : BitVec 64) :
    Arm64.leBytes64 ((0#32).zeroExtend 64 ||| x) = Arm64.leBytes64 x ∧
    (0#32).signExtend 64 = 0#64 ∧
    (0#64).truncate 32 = 0#32 := by
  refine ⟨?_, ?_, ?_⟩ <;> vdec_norm

private def sampleCallBlock : BasicBlock := {
  params := [.i64]
  ops := [
    .call 0 [0] 0,
    .pure (.const32 0#32) [],
    .pure .zext32to64 [0],
    .pure .or64 [0, 2]
  ]
  term := .ret [0]
}

private theorem call_block_match_rv_peel_before_norm
    (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (p0 : BitVec 64) :
    (MProg.doCall 0 [.i64 p0] 0).bind (fun rv =>
      match rv with
      | [] => pure [.i64 p0]
      | _ => (evalMonadicOps symAddr allocaBase (sampleCallBlock.ops.drop 1)
                (rv.reverse ++ [.i64 p0])).bind (fun env => pure [envGet env 0])) =
    (MProg.doCall 0 [.i64 p0] 0).bind (fun rv =>
      match rv with
      | [] => pure [.i64 ((0#32).zeroExtend 64 ||| p0)]
      | _ => (evalMonadicOps symAddr allocaBase (sampleCallBlock.ops.drop 1)
                (rv.reverse ++ [.i64 p0])).bind (fun env => pure [envGet env 0])) := by
  refine congrArg (MProg.bind _) (funext fun _rv => ?_)
  cases _rv with
  | nil =>
    try vdec_norm
  | cons _ _ =>
    try (refine congrArg (fun _e => (evalMonadicOps _ _ _ _e).bind _) ?_)
    rfl

/-! ## 4. `LoadQ`/`StoreQ` (`BitVec 128`) Pre-Normalized `MProg` + `generalize` Step Proof -/

private def loadStoreQBlock : BasicBlock := {
  params := [.i64, .i64]
  ops := [
    .pure (.allocaAddr 0 144) [],
    .pure (.const64 0xffffffffffffffd0#64) [],
    .pure .add64 [1, 0],
    .loadQ 0,
    .pure (.allocaAddr 0 0) [],
    .pure (.const64 0x40#64) [],
    .pure .add64 [1, 0],
    .storeQ 0 3
  ]
  term := .ret [8]
}

private def loadStoreQStep (allocaBase : AllocaId → BitVec 64) (p0 _p1 : BitVec 64) :
    MProg (List Val) := do
  let v2 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 144
  let v3 : BitVec 64 := 0xffffffffffffffd0#64
  let v4 : BitVec 64 := v2 + v3
  let bs5 ← MProg.load16 v4
  let v5 : BitVec 128 := Arm64.word128OfBytesLE bs5 0
  let v6 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  let v7 : BitVec 64 := 0x40#64
  let v8 : BitVec 64 := v6 + v7
  MProg.store v8 (Arm64.leBytes128 v5)
  pure [.i64 p0]

private theorem loadStoreQStep_eq
    (irFn : IRFn) (hblk : irFn.blocks[0]? = some loadStoreQBlock)
    (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64)
    (fuel : Nat) (p0 p1 : BitVec 64) :
    evalMonadicFuel irFn symAddr allocaBase (fuel + 1) 0 [.i64 p0, .i64 p1] =
      loadStoreQStep allocaBase p0 p1 := by
  rw [evalMonadicFuel_succ_blk hblk]
  delta loadStoreQBlock loadStoreQStep
  try dsimp (config := { zeta := false }) only [MProg.load, MProg.load16, MProg.load32, MProg.loadN,
    MProg.store, MProg.loadAtomic, MProg.storeAtomic, MProg.atomicRmw, MProg.cas, MProg.stxr,
    MProg.doCall, MProg.doCallIndirect, MProg.undef64M, Bind.bind, SeqRight.seqRight, MProg.bind]
  rw [evalMonadicOps_pure_step]
  let v2 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 144
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v2)) ?_
  rw [evalMonadicOps_pure_step]
  let v3 : BitVec 64 := 0xffffffffffffffd0#64
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v3)) ?_
  rw [evalMonadicOps_pure_step]
  let v4 : BitVec 64 := v2 + v3
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v4)) ?_
  rw [evalMonadicOps_loadQ_step, MProg.readMem16_bind]
  refine congrArg (MProg.readMem16 _) (funext fun bs5 => ?_)
  generalize Arm64.word128OfBytesLE bs5 0 = v5
  rw [evalMonadicOps_pure_step]
  let v6 : BitVec 64 := allocaBase 0 + BitVec.ofInt 64 0
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v6)) ?_
  rw [evalMonadicOps_pure_step]
  let v7 : BitVec 64 := 0x40#64
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v7)) ?_
  rw [evalMonadicOps_pure_step]
  let v8 : BitVec 64 := v6 + v7
  refine Eq.trans (congrArg (fun x : Val => (evalMonadicOps _ _ _ (x :: _)).bind _) (rfl : _ = Val.i64 v8)) ?_
  rw [evalMonadicOps_storeQ_step, MProg.writeMem_bind]
  refine congrArg (MProg.writeMem _ _) ?_
  rw [evalMonadicOps_nil, MProg.ret_bind]
  rfl

/-! ## 5. `.jump26` Tail-Call Stack Bound Relaxation (`CalleeAbiEnvTail`) -/

private abbrev leBytes32 (w : BitVec 32) : List (BitVec 8) :=
  [w.truncate 8, (w >>> 8).truncate 8, (w >>> 16).truncate 8, (w >>> 24).truncate 8]

private def encodeWords (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap leBytes32

private def entryCalleeSymLocs : List (Loc × SymVal) :=
  CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)

private def emptyIRFn : IRFn :=
  { name := "", entry := 0, params := [], retTys := [], allocas := [], blocks := [] }

/-- Caller with `frameSize = 32` that increments `x0`, frees its 32-byte frame, and
    tail-calls `tail_helper` via `.jump26`. -/
private def tailCallerAtom : CodeAtom := {
  id := { unit := "codegen_fixes_test", idx := 1 }
  debugName := ".text.tail_caller"
  bytes := encodeWords [
    0xa9be7bfd#32, -- 0x00: stp x29, x30, [sp, #-32]!
    0x91000400#32, -- 0x04: add x0, x0, #1
    0xa8c27bfd#32, -- 0x08: ldp x29, x30, [sp], #32
    0x14000000#32  -- 0x0c: b tail_helper (.jump26)
  ]
  relocs := [
    { offset := 0x0c, kind := .jump26, target := .sym "tail_helper" false, addend := 0 }
  ]
}

private def tailCallerCFG : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "tail_helper" false, 1, 1)]
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-32#64)) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64) }
    ]
    term := some {
      inst := .b 0#64
      reloc := .jump26 0 (.sym "tail_helper" false) 1
    }
  }]
}

private def tailCallerLayout : FrameLayout := {
  frameSize := 32
  maxCalleeStack := 0
  regions := [.slot 0 0 8, .slot 1 8 8, .pad 16 16]
}

private def tailCallerHints : FnHints := {
  layout := tailCallerLayout
  blockIns := [{
    spOff := 0
    symLocs := entryCalleeSymLocs
    ssaLocs := [(.gpr 0#5, .i64)]
    hasFlags := false
    dSaved := 0xff#8
  }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def tailCallerIR : IRFn :=
  match liftFn tailCallerCFG tailCallerHints with
  | some fn => fn
  | none => emptyIRFn

private theorem tailCaller_decompiled :
    checkFnDecompiled tailCallerAtom tailCallerCFG tailCallerHints tailCallerIR = true := by
  decide +kernel

/-- Tail callee contract requiring `stackNeed = 32` (equal to caller's freed `frameSize = 32`). -/
private def tailHelperSpec : AbiSpec := {
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb ra => ⌜ra.x0 = rb.x0 + 10#64⌝
}

/-- Caller contract achieving `stackNeed = 32` (not `64`) despite tail-calling a `stackNeed = 32`
    callee after freeing its own `frameSize = 32` frame. -/
private def tailCallerSpec : AbiSpec := {
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb ra => ⌜ra.x0 = rb.x0 + 11#64⌝
}

private theorem tailHelperSpec_only : OnlyArgsRets 1 1 tailHelperSpec :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

private theorem tailCallerSpec_only : OnlyArgsRets 1 1 tailCallerSpec :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

private theorem tailCaller_abi_sound_no_overcharge
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded tailCallerAtom pl)
    (hnoVen : ∀ r ∈ tailCallerAtom.relocs, r.kind = .jump26 → r.target = .sym "tail_helper" false →
      pl.veneerAt tailCallerAtom.id r.offset = none)
    (hhelper : AbiCallOk onExit (pl.symAddr "tail_helper") ctx tailHelperSpec) :
    AbiCallOk onExit (pl.atomAddr tailCallerAtom.id) ctx tailCallerSpec := by
  let P0 : IRCallSpec → Prop := fun s => s = abiCallSpec 1 1 tailHelperSpec
  let callees : CalleeEnv := calleeEnvOfList pl tailCallerCFG.symSigs [P0]
  have hcallees :
      CalleeAbiEnvTail onExit tailCallerAtom pl ctx
        tailCallerHints.layout.maxCalleeStack
        (tailCallerHints.layout.frameSize + tailCallerHints.layout.maxCalleeStack)
        tailCallerCFG.symSigs callees tailCallerCFG.sretSyms := by
    refine calleeAbiEnvTail_1 (calleeEntryOkTail_abi (symId := 0) (symName := "tail_helper")
      (argCount := 1) (retCount := 1) rfl hnoVen ?_)
    intro irSpec hP
    exact ⟨tailHelperSpec, hP, tailHelperSpec_only, by decide, hhelper⟩
  refine liftFnAtom_monadic_sound_withMaxCalleeStack_tail
    tailCallerAtom tailCallerCFG tailCallerHints tailCallerIR callees tailCallerSpec
    1 1 0 (fun _ => []) (fun _ => []) (fun _ => emp) (fun _ => 2)
    hctx tailCaller_decompiled (by decide) rfl rfl rfl (by decide) tailCallerSpec_only
    hcallees ?_ ?_
  · intro _
    exact Entails.trans (by change emp ⊢ emp ∗ emp ∗ emp; sep_perm) (bupd_intro _)
  · intro rb _
    change MProgOk callees [] (allocaTailPost _ [] (abiCallPost tailCallerSpec [.i64 rb.x0] 1))
      (.tailCall 0 [.i64 (rb.x0 + 1#64)]) [] emp _ (allocaTailReclaim _ [])
    refine MProgOk.tailCall (spec := abiCallSpec 1 1 tailHelperSpec) (R := emp) rfl ?_ ?_
    · exact Entails.trans (by change emp ∗ emp ∗ emp ⊢ emp ∗ emp; sep_perm) (bupd_intro _)
    · intro rv
      cases rv with
      | nil =>
        change ⌜False⌝ ∗ emp ⊢ _
        exact sepPure_elim (fun h => False.elim h)
      | cons v rest =>
        cases v with
        | i32 _ =>
          change ⌜False⌝ ∗ emp ⊢ _
          exact sepPure_elim (fun h => False.elim h)
        | v128 _ =>
          change ⌜False⌝ ∗ emp ⊢ _
          exact sepPure_elim (fun h => False.elim h)
        | flags _ =>
          change ⌜False⌝ ∗ emp ⊢ _
          exact sepPure_elim (fun h => False.elim h)
        | i64 r0 =>
          cases rest with
          | cons _ _ =>
            change ⌜False⌝ ∗ emp ⊢ _
            exact sepPure_elim (fun h => False.elim h)
          | nil =>
            simp only [abiCallSpec, abiCallPost, allocaTailPost, allocasUninit,
              tailHelperSpec, tailCallerSpec, regsOfArgs]
            exact sepPure_elim fun h =>
              Entails.trans (sepPure_intro (by bv_omega) (by sep_perm)) (bupd_intro _)

/--
info: '_private.ProofLib.Testing.VDec.CodegenFixesTests.0.VDec.Testing.CodegenFixes.tailCaller_abi_sound_no_overcharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms tailCaller_abi_sound_no_overcharge

end VDec.Testing.CodegenFixes
