/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.StateBridge
public import ProofLib.VDec.Lift.FnSound

/-!
# Shifted-Register ROR & Scaling Translation-Validation Tests (`ProofLib.Testing.VDec.Wave5Tests`)

Positive and negative (`#guard_msgs`) regression tests for:
1. Shifted-register `ROR` on logical instructions (`W64` and `W32`, including flag-setting `ANDS`)
   lifted via `liftFnShiftImm` using existing `PureOp.ror64` / `PureOp.ror32`, plus negative
   rejection of `.ROR` on `ADD`/`SUB` shifted-register instructions (including shift amount `0`).
-/

public section

set_option autoImplicit false

namespace VDec.Testing.Wave5

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

@[expose] def emptyLay : FrameLayout := {
  frameSize := 0
  maxCalleeStack := 0
  regions := []
}

@[expose] def initSt2 : FnLiftState :=
  { spOff := 0
    gpr := RegTree.set (some (.ssa 1 .i64)) (RegTree.set (some (.ssa 0 .i64)) (RegTree.mk32 none) 0) 1
    vreg := RegTree.mk32 none
    slots := []
    flags := none
    nextId := 2
    revOps := [] }

/-! ## 1. Positive Shifted-Register `ROR` (Logical Ops, `W64` & `W32`) -/

@[expose] def logicalRor64Inst : FnMachInst :=
  { inst := .logicalShift .W64 .EOR (.gpr 0) (.gpr 0) (.gpr 1) .ROR 28, reloc := .none }

@[expose] def logicalRor32Inst : FnMachInst :=
  { inst := .logicalShift .W32 .ANDS (.gpr 0) (.gpr 0) (.gpr 1) .ROR 7, reloc := .none }

@[expose] def logicalRor64ZeroInst : FnMachInst :=
  { inst := .logicalShift .W64 .BIC (.gpr 0) (.gpr 0) (.gpr 1) .ROR 0, reloc := .none }

theorem logical_ror64_lifts :
    (liftFnInst emptyLay initSt2 logicalRor64Inst).isSome = true := by
  decide +kernel

theorem logical_ror32_ands_lifts :
    (liftFnInst emptyLay initSt2 logicalRor32Inst).isSome = true := by
  decide +kernel

theorem logical_ror64_zero_lifts :
    (liftFnInst emptyLay initSt2 logicalRor64ZeroInst).isSome = true := by
  decide +kernel

/-- End-to-end semantic check on `EOR x0, x0, x1, ROR #28`: lifted ops evaluate identically to
    `x0 ^^^ BitVec.rotateRight x1 28`. -/
theorem logical_ror64_eval_eq (a b : BitVec 64) :
    match liftFnInst emptyLay initSt2 logicalRor64Inst with
    | some st' =>
        match evalPureOps (fun _ => 0#64) [] st'.revOps.reverse [.i64 b, .i64 a] with
        | some env' =>
            match st'.gpr.get 0 with
            | some (.ssa id .i64) => envGet env' (toDeBruijn st'.nextId id) = .i64 (a ^^^ b.rotateRight 28)
            | _ => False
        | none => False
    | none => False := by
  dsimp only [logicalRor64Inst, emptyLay, initSt2, liftFnInst, liftFnLogicalShiftGen,
    liftFnShiftImm, FnLiftState.readReg64, FnLiftState.emit0,
    FnLiftState.emit2, FnLiftState.pushOp, FnLiftState.writeGpr, FnLiftState.readRegSym,
    RegTree.mk32, RegTree.set, RegTree.get, List.reverse, List.reverseAux,
    evalPureOps, evalPureOp, envGet, envGetList, Val.as64, toDeBruijn]
  rfl

/-- End-to-end semantic check on `ANDS w0, w0, w1, ROR #7` (`W32` logical `ROR`). -/
theorem logical_ror32_eval_eq (a b : BitVec 64) :
    match liftFnInst emptyLay initSt2 logicalRor32Inst with
    | some st' =>
        match evalPureOps (fun _ => 0#64) [] st'.revOps.reverse [.i64 b, .i64 a] with
        | some env' =>
            match st'.gpr.get 0 with
            | some (.ssa id .i32) =>
                envGet env' (toDeBruijn st'.nextId id) =
                  .i32 (a.truncate 32 &&& (b.truncate 32).rotateRight 7)
            | _ => False
        | none => False
    | none => False := by
  dsimp only [logicalRor32Inst, emptyLay, initSt2, liftFnInst, liftFnLogicalShiftGen,
    liftFnShiftImm, FnLiftState.readReg32, FnLiftState.emit0,
    FnLiftState.emit1, FnLiftState.emit2, FnLiftState.pushOp, FnLiftState.writeGpr,
    FnLiftState.readRegSym, RegTree.mk32, RegTree.set, RegTree.get,
    List.reverse, List.reverseAux, evalPureOps, evalPureOp, envGet, envGetList,
    Val.as32, Val.as64, toDeBruijn]
  rfl

/-! ## 2. Negative Tests: `ADD`/`SUB` Shifted-Register Must Reject `.ROR` -/

@[expose] def addRor64Inst : FnMachInst :=
  { inst := .addSubShift .W64 .ADD (.gpr 0) (.gpr 0) (.gpr 1) .ROR 3, reloc := .none }

@[expose] def subRor32ZeroInst : FnMachInst :=
  { inst := .addSubShift .W32 .SUB (.gpr 0) (.gpr 0) (.gpr 1) .ROR 0, reloc := .none }

theorem add_ror64_rejected :
    liftFnInst emptyLay initSt2 addRor64Inst = none := by
  decide +kernel

theorem sub_ror32_zero_rejected :
    liftFnInst emptyLay initSt2 subRor32ZeroInst = none := by
  decide +kernel

/--
error: Tactic `decide` proved that the proposition
  (liftFnInst emptyLay initSt2 addRor64Inst).isSome = true
is false
-/
#guard_msgs in
example : (liftFnInst emptyLay initSt2 addRor64Inst).isSome = true := by
  decide

/--
error: Tactic `decide` proved that the proposition
  (liftFnShiftImm initSt2 RegWidth.W64 ShiftType.ROR 5 1).isSome = true
is false
-/
#guard_msgs in
example : (liftFnShiftImm initSt2 .W64 .ROR 5 1).isSome = true := by
  decide

/-! ## 3. DAG-Preserving Lockstep TV & Non-Mutual `SccFns`/`SccRun` Cyclic Dispatcher -/

/-- High-fanout diamond DAG block (`loadPair64`, 16 shared `xor`/`add`/`ror64` ops, `store`,
    `jump` to block 1). Zeta-inlining this diamond would blow up exponentially (`2^16` nodes);
    lockstep `let`-stepping checks it in `O(n)` well inside default `200,000` heartbeats. -/
@[expose] def dagBlock0 : BasicBlock :=
  { params := [.i64, .i64, .i64]
    ops := [
      .loadPair64 2,
      .pure (.const64 14#64) [],
      .pure .ror64 [2, 0],
      .pure .xor64 [2, 0],
      .pure .add64 [0, 3],
      .pure .xor64 [0, 1],
      .pure .add64 [0, 1],
      .pure .xor64 [0, 1],
      .pure .add64 [0, 1],
      .pure .xor64 [0, 1],
      .pure .add64 [0, 1],
      .pure .xor64 [0, 1],
      .pure .add64 [0, 1],
      .pure .xor64 [0, 1],
      .pure .add64 [0, 1],
      .pure .xor64 [0, 1],
      .pure .add64 [0, 1],
      .pure .xor64 [0, 1],
      .store .X64 21 0
    ]
    term := .jump 1 [0, 1, 21, 20] }

@[expose] def dagBlock1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64]
    ops := [
      .pure (.const64 1#64) [],
      .pure .sub64 [1, 0]
    ]
    term := .condBr (.neZero64 0) 0 [3, 0, 5] 2 [] }

@[expose] def dagBlock2 : BasicBlock :=
  { params := []
    ops := []
    term := .ret [] }

@[expose] def dagIR : IRFn :=
  { name := ""
    entry := 0
    params := [.i64, .i64, .i64]
    retTys := []
    allocas := []
    blocks := [dagBlock0, dagBlock1, dagBlock2] }

@[expose] def dagBlk0Step (ro : List ReadRegion)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion))
    (p0 p1 _p2 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) := do
  let bs0 ← readStateMem16 ro rw p0
  let v3 : BitVec 64 := Arm64.word64OfBytesLE (bs0.take 8) 0
  let v4 : BitVec 64 := Arm64.word64OfBytesLE (bs0.drop 8) 0
  let v5 : BitVec 64 := 14#64
  let v6 : BitVec 64 := BitVec.rotateRight v3 (v5.toNat % 64)
  let v7 : BitVec 64 := v4 ^^^ v6
  let v8 : BitVec 64 := v7 + v4
  let v9 : BitVec 64 := v8 ^^^ v7
  let v10 : BitVec 64 := v9 + v8
  let v11 : BitVec 64 := v10 ^^^ v9
  let v12 : BitVec 64 := v11 + v10
  let v13 : BitVec 64 := v12 ^^^ v11
  let v14 : BitVec 64 := v13 + v12
  let v15 : BitVec 64 := v14 ^^^ v13
  let v16 : BitVec 64 := v15 + v14
  let v17 : BitVec 64 := v16 ^^^ v15
  let v18 : BitVec 64 := v17 + v16
  let v19 : BitVec 64 := v18 ^^^ v17
  let v20 : BitVec 64 := v19 + v18
  let v21 : BitVec 64 := v20 ^^^ v19
  let rw ← writeRWRegions rw p0 (Arm64.leBytes64 v21)
  k v21 v20 p0 p1 rw

theorem dagBlk0Step_eq (irFn : IRFn) (hblk : irFn.blocks[0]? = some dagBlock0)
    (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion))
    (hk : ∀ q0 q1 q2 q3 rw,
      evalStateFuel irFn symAddr ro fuel 1 [.i64 q0, .i64 q1, .i64 q2, .i64 q3] rw =
        (k q0 q1 q2 q3 rw).map (fun rw' => ([], rw')))
    (p0 p1 p2 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel irFn symAddr ro (fuel + 1) 0 [.i64 p0, .i64 p1, .i64 p2] rw =
      (dagBlk0Step ro k p0 p1 p2 rw).map (fun rw' => ([], rw')) := by
  rw [evalStateFuel_succ_blk hblk]
  delta dagBlock0 dagBlk0Step
  ir_state_blk_ops
  ir_state_blk_loadPair64
  ir_state_blk_store
  ir_state_blk_term
  exact hk _ _ _ _ _

@[expose] def dagBlk1Step
    (kt : BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion))
    (kf : List RWRegion → Option (List RWRegion))
    (p0 _p1 p2 p3 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) :=
  let v4 : BitVec 64 := 1#64
  let v5 : BitVec 64 := p3 - v4
  if v5 != 0#64 then
    kt p2 v5 p0 rw
  else
    kf rw

theorem dagBlk1Step_eq (irFn : IRFn) (hblk : irFn.blocks[1]? = some dagBlock1)
    (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat)
    (kt : BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion))
    (hkt : ∀ q0 q1 q2 rw,
      evalStateFuel irFn symAddr ro fuel 0 [.i64 q0, .i64 q1, .i64 q2] rw =
        (kt q0 q1 q2 rw).map (fun rw' => ([], rw')))
    (kf : List RWRegion → Option (List RWRegion))
    (hkf : ∀ rw,
      evalStateFuel irFn symAddr ro fuel 2 [] rw =
        (kf rw).map (fun rw' => ([], rw')))
    (p0 p1 p2 p3 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel irFn symAddr ro (fuel + 1) 1 [.i64 p0, .i64 p1, .i64 p2, .i64 p3] rw =
      (dagBlk1Step kt kf p0 p1 p2 p3 rw).map (fun rw' => ([], rw')) := by
  rw [evalStateFuel_succ_blk hblk]
  delta dagBlock1 dagBlk1Step
  ir_state_blk_ops
  ir_state_blk_term
  refine ite_bool_congr_map _ _ _ _ ?_ ?_
  · exact hkt _ _ _ _
  · exact hkf _

@[expose] def dagPureFuelBlk2 (_ro : List ReadRegion) : Nat → List RWRegion → Option (List RWRegion)
  | 0, _ => none
  | _ + 1, rw => some rw

theorem dagPureFuelBlk2_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat)
    (rw : List RWRegion) :
    evalStateFuel dagIR symAddr ro fuel 2 [] rw =
      (dagPureFuelBlk2 ro fuel rw).map (fun rw' => ([], rw')) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalStateFuel_succ_blk (blk := dagBlock2) rfl]
    delta dagBlock2 dagPureFuelBlk2
    ir_state_blk_ops
    ir_state_blk_ret

structure dagScc0Fns where
  f0 : BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  f1 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)

@[expose] def dagScc0Run (ro : List ReadRegion) : Nat → dagScc0Fns
  | 0 => { f0 := fun _ _ _ _ => none, f1 := fun _ _ _ _ _ => none }
  | fuel + 1 =>
    let prev := dagScc0Run ro fuel
    { f0 := dagBlk0Step ro prev.f1
      f1 := dagBlk1Step prev.f0 (dagPureFuelBlk2 ro fuel) }

@[expose] def dagPureFuelBlk0 (ro : List ReadRegion) (fuel : Nat) := (dagScc0Run ro fuel).f0
@[expose] def dagPureFuelBlk1 (ro : List ReadRegion) (fuel : Nat) := (dagScc0Run ro fuel).f1

private structure dagScc0Inv (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) : Prop where
  h0 : ∀ p0 p1 p2 rw, evalStateFuel dagIR symAddr ro fuel 0 [.i64 p0, .i64 p1, .i64 p2] rw =
        (dagPureFuelBlk0 ro fuel p0 p1 p2 rw).map (fun rw' => ([], rw'))
  h1 : ∀ p0 p1 p2 p3 rw, evalStateFuel dagIR symAddr ro fuel 1 [.i64 p0, .i64 p1, .i64 p2, .i64 p3] rw =
        (dagPureFuelBlk1 ro fuel p0 p1 p2 p3 rw).map (fun rw' => ([], rw'))

private theorem dagPureFuelScc0_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) :
    dagScc0Inv symAddr ro fuel := by
  induction fuel with
  | zero => exact { h0 := fun _ _ _ _ => rfl, h1 := fun _ _ _ _ _ => rfl }
  | succ fuel ih => exact {
      h0 := dagBlk0Step_eq dagIR rfl symAddr ro fuel (dagPureFuelBlk1 ro fuel) ih.h1
      h1 := dagBlk1Step_eq dagIR rfl symAddr ro fuel (dagPureFuelBlk0 ro fuel) ih.h0
              (dagPureFuelBlk2 ro fuel) (dagPureFuelBlk2_eq symAddr ro fuel)
    }

theorem dagPureFuelBlk0_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat)
    (p0 p1 p2 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel dagIR symAddr ro fuel 0 [.i64 p0, .i64 p1, .i64 p2] rw =
      (dagPureFuelBlk0 ro fuel p0 p1 p2 rw).map (fun rw' => ([], rw')) :=
  (dagPureFuelScc0_eq symAddr ro fuel).h0 p0 p1 p2 rw

/-! ## 4. Carry-Chain `ADC`/`ADCS`/`SBC`/`SBCS`/`NGC`/`NGCS` (`W64` & `W32`) -/

@[expose] def initSt2Flags : FnLiftState :=
  { spOff := 0
    gpr := RegTree.set (some (.ssa 1 .i64)) (RegTree.set (some (.ssa 0 .i64)) (RegTree.mk32 none) 0) 1
    vreg := RegTree.mk32 none
    slots := []
    flags := some 2
    nextId := 3
    revOps := [] }

@[expose] def adc64Inst : FnMachInst :=
  { inst := .addSubCarry .W64 .ADD (.gpr 0) (.gpr 0) (.gpr 1), reloc := .none }

@[expose] def adcs64Inst : FnMachInst :=
  { inst := .addSubCarry .W64 .ADDS (.gpr 0) (.gpr 0) (.gpr 1), reloc := .none }

@[expose] def sbc64Inst : FnMachInst :=
  { inst := .addSubCarry .W64 .SUB (.gpr 0) (.gpr 0) (.gpr 1), reloc := .none }

@[expose] def sbcs64Inst : FnMachInst :=
  { inst := .addSubCarry .W64 .SUBS (.gpr 0) (.gpr 0) (.gpr 1), reloc := .none }

@[expose] def ngc64Inst : FnMachInst :=
  { inst := .addSubCarry .W64 .SUB (.gpr 0) .xzr (.gpr 1), reloc := .none }

@[expose] def ngcs64Inst : FnMachInst :=
  { inst := .addSubCarry .W64 .SUBS (.gpr 0) .xzr (.gpr 1), reloc := .none }

@[expose] def adc32Inst : FnMachInst :=
  { inst := .addSubCarry .W32 .ADD (.gpr 0) (.gpr 0) (.gpr 1), reloc := .none }

@[expose] def adcs32Inst : FnMachInst :=
  { inst := .addSubCarry .W32 .ADDS (.gpr 0) (.gpr 0) (.gpr 1), reloc := .none }

@[expose] def sbc32Inst : FnMachInst :=
  { inst := .addSubCarry .W32 .SUB (.gpr 0) (.gpr 0) (.gpr 1), reloc := .none }

@[expose] def sbcs32Inst : FnMachInst :=
  { inst := .addSubCarry .W32 .SUBS (.gpr 0) (.gpr 0) (.gpr 1), reloc := .none }

@[expose] def ngc32Inst : FnMachInst :=
  { inst := .addSubCarry .W32 .SUB (.gpr 0) .xzr (.gpr 1), reloc := .none }

@[expose] def ngcs32Inst : FnMachInst :=
  { inst := .addSubCarry .W32 .SUBS (.gpr 0) .xzr (.gpr 1), reloc := .none }

theorem adc64_lifts : (liftFnInst emptyLay initSt2Flags adc64Inst).isSome = true := by decide +kernel
theorem adcs64_lifts : (liftFnInst emptyLay initSt2Flags adcs64Inst).isSome = true := by decide +kernel
theorem sbc64_lifts : (liftFnInst emptyLay initSt2Flags sbc64Inst).isSome = true := by decide +kernel
theorem sbcs64_lifts : (liftFnInst emptyLay initSt2Flags sbcs64Inst).isSome = true := by decide +kernel
theorem ngc64_lifts : (liftFnInst emptyLay initSt2Flags ngc64Inst).isSome = true := by decide +kernel
theorem ngcs64_lifts : (liftFnInst emptyLay initSt2Flags ngcs64Inst).isSome = true := by decide +kernel
theorem adc32_lifts : (liftFnInst emptyLay initSt2Flags adc32Inst).isSome = true := by decide +kernel
theorem adcs32_lifts : (liftFnInst emptyLay initSt2Flags adcs32Inst).isSome = true := by decide +kernel
theorem sbc32_lifts : (liftFnInst emptyLay initSt2Flags sbc32Inst).isSome = true := by decide +kernel
theorem sbcs32_lifts : (liftFnInst emptyLay initSt2Flags sbcs32Inst).isSome = true := by decide +kernel
theorem ngc32_lifts : (liftFnInst emptyLay initSt2Flags ngc32Inst).isSome = true := by decide +kernel
theorem ngcs32_lifts : (liftFnInst emptyLay initSt2Flags ngcs32Inst).isSome = true := by decide +kernel

/-- Semantic `evalPureOps` check for `ADCS x0, x0, x1`: verifies both result (`adcVal`) and flags (`adcPState`). -/
theorem adcs64_eval_eq (a b : BitVec 64) (ps : PState) :
    match liftFnInst emptyLay initSt2Flags adcs64Inst with
    | some st' =>
        match evalPureOps (fun _ => 0#64) [] st'.revOps.reverse [.flags ps, .i64 b, .i64 a] with
        | some env' =>
            match st'.gpr.get 0, st'.flags with
            | some (.ssa id .i64), some fid =>
                envGet env' (toDeBruijn st'.nextId id) = .i64 (adcVal a b ps.c) ∧
                envGet env' (toDeBruijn st'.nextId fid) = .flags (adcPState a b ps.c)
            | _, _ => False
        | none => False
    | none => False := by
  dsimp only [adcs64Inst, emptyLay, initSt2Flags, liftFnInst,
    FnLiftState.readRegW, FnLiftState.readReg64, materialize64,
    FnLiftState.emit3, FnLiftState.pushOp, FnLiftState.writeGpr, AddSubOp.setsFlags, tyOfWidth,
    RegTree.mk32, RegTree.set, RegTree.get, List.reverse, List.reverseAux,
    evalPureOps, evalPureOp, envGet, envGetList, Val.as64, Val.asFlags, toDeBruijn]
  exact ⟨rfl, rfl⟩

/-- Semantic `evalPureOps` check for `NGCS x0, x1` (`SBCS x0, xzr, x1`): verifies `sbcVal 0 b` and `sbcPState 0 b`. -/
theorem ngcs64_eval_eq (a b : BitVec 64) (ps : PState) :
    match liftFnInst emptyLay initSt2Flags ngcs64Inst with
    | some st' =>
        match evalPureOps (fun _ => 0#64) [] st'.revOps.reverse [.flags ps, .i64 b, .i64 a] with
        | some env' =>
            match st'.gpr.get 0, st'.flags with
            | some (.ssa id .i64), some fid =>
                envGet env' (toDeBruijn st'.nextId id) = .i64 (sbcVal 0#64 b ps.c) ∧
                envGet env' (toDeBruijn st'.nextId fid) = .flags (sbcPState 0#64 b ps.c)
            | _, _ => False
        | none => False
    | none => False := by
  dsimp only [ngcs64Inst, emptyLay, initSt2Flags, liftFnInst,
    FnLiftState.readRegW, FnLiftState.readReg64, materialize64,
    FnLiftState.emit0, FnLiftState.emit3, FnLiftState.pushOp, FnLiftState.writeGpr,
    AddSubOp.setsFlags, tyOfWidth,
    RegTree.mk32, RegTree.set, RegTree.get, List.reverse, List.reverseAux,
    evalPureOps, evalPureOp, envGet, envGetList, Val.as64, Val.asFlags, toDeBruijn]
  exact ⟨rfl, rfl⟩

/-- Semantic `evalPureOps` check for `SBCS w0, w0, w1` (`W32`). -/
theorem sbcs32_eval_eq (a b : BitVec 64) (ps : PState) :
    match liftFnInst emptyLay initSt2Flags sbcs32Inst with
    | some st' =>
        match evalPureOps (fun _ => 0#64) [] st'.revOps.reverse [.flags ps, .i64 b, .i64 a] with
        | some env' =>
            match st'.gpr.get 0, st'.flags with
            | some (.ssa id .i32), some fid =>
                envGet env' (toDeBruijn st'.nextId id) = .i32 (sbcVal (a.truncate 32) (b.truncate 32) ps.c) ∧
                envGet env' (toDeBruijn st'.nextId fid) = .flags (sbcPState (a.truncate 32) (b.truncate 32) ps.c)
            | _, _ => False
        | none => False
    | none => False := by
  dsimp only [sbcs32Inst, emptyLay, initSt2Flags, liftFnInst,
    FnLiftState.readRegW, FnLiftState.readReg32, materialize32,
    FnLiftState.emit1, FnLiftState.emit3, FnLiftState.pushOp, FnLiftState.writeGpr,
    AddSubOp.setsFlags, tyOfWidth,
    RegTree.mk32, RegTree.set, RegTree.get, List.reverse, List.reverseAux,
    evalPureOps, evalPureOp, envGet, envGetList, Val.as32, Val.as64, Val.asFlags, toDeBruijn]
  exact ⟨rfl, rfl⟩

/-- Negative test: `ADC`/`SBC` must reject lifting when `flags = none`. -/
theorem adc64_no_flags_rejected :
    liftFnInst emptyLay initSt2 adc64Inst = none := by
  decide +kernel

theorem sbc32_no_flags_rejected :
    liftFnInst emptyLay initSt2 sbc32Inst = none := by
  decide +kernel

/--
error: Tactic `decide` proved that the proposition
  (liftFnInst emptyLay initSt2 adc64Inst).isSome = true
is false
-/
#guard_msgs in
example : (liftFnInst emptyLay initSt2 adc64Inst).isSome = true := by
  decide

/-! ## 5. 32-Bit Private Stack Slots & `.xzr` Private Stack Stores -/

@[expose] def twoSlotLay : FrameLayout := {
  frameSize := 16
  maxCalleeStack := 0
  regions := [.slot 0 0 8, .slot 1 8 8]
}

@[expose] def initStTwoSlots : FnLiftState :=
  { spOff := -16
    gpr := RegTree.set (some (.ssa 1 .i32)) (RegTree.set (some (.ssa 0 .i64)) (RegTree.mk32 none) 0) 1
    vreg := RegTree.mk32 none
    slots := [none, none]
    flags := none
    nextId := 2
    revOps := [] }

@[expose] def strW1Slot0 : FnMachInst :=
  { inst := .str .W32 (.gpr 1) (.Offset .sp 0#64), reloc := .none }

@[expose] def strW0Slot0 : FnMachInst :=
  { inst := .str .W32 (.gpr 0) (.Offset .sp 0#64), reloc := .none }

@[expose] def ldrW2Slot0 : FnMachInst :=
  { inst := .ldr .W32 .W32 false (.gpr 2) (.Offset .sp 0#64), reloc := .none }

@[expose] def ldrX2Slot0 : FnMachInst :=
  { inst := .ldr .W64 .X64 false (.gpr 2) (.Offset .sp 0#64), reloc := .none }

@[expose] def stpXzrPair : FnMachInst :=
  { inst := .stp .W64 .xzr .xzr (.Offset .sp 0#64), reloc := .none }

@[expose] def ldpX2X3Pair : FnMachInst :=
  { inst := .ldp .W64 false (.gpr 2) (.gpr 3) (.Offset .sp 0#64), reloc := .none }

@[expose] def strX1Slot0 : FnMachInst :=
  { inst := .str .X64 (.gpr 1) (.Offset .sp 0#64), reloc := .none }

/-- Positive test: `str w1, [sp, #0]` + `ldr w2, [sp, #0]` on a 32-bit SSA reg uses zero IR ops. -/
theorem private_slot32_roundtrip_zero_ops :
    (do let st1 ← liftFnInst twoSlotLay initStTwoSlots strW1Slot0
        let st2 ← liftFnInst twoSlotLay st1 ldrW2Slot0
        some (st2.revOps, st2.gpr.get 2)) = some ([], some (.ssa 1 .i32)) := by
  decide +kernel

/-- Positive test: `str w0, [sp, #0]` on a 64-bit SSA reg emits `trunc64to32` and restores via `ldr w2`. -/
theorem private_slot32_from_i64_lifts :
    (do let st1 ← liftFnInst twoSlotLay initStTwoSlots strW0Slot0
        liftFnInst twoSlotLay st1 ldrW2Slot0).isSome = true := by
  decide +kernel

/-- Negative test: `ldr x2, [sp, #0]` MUST reject a private slot holding `.ssa _ .i32`. -/
theorem private_slot32_ldr64_rejected :
    (do let st1 ← liftFnInst twoSlotLay initStTwoSlots strW1Slot0
        liftFnInst twoSlotLay st1 ldrX2Slot0) = none := by
  decide +kernel

/--
error: Tactic `decide` proved that the proposition
  (do
        let st1 ← liftFnInst twoSlotLay initStTwoSlots strW1Slot0
        liftFnInst twoSlotLay st1 ldrX2Slot0).isSome =
    true
is false
-/
#guard_msgs in
example :
    (do let st1 ← liftFnInst twoSlotLay initStTwoSlots strW1Slot0
        liftFnInst twoSlotLay st1 ldrX2Slot0).isSome = true := by
  decide

/-- Negative test: `ldp x2, x3, [sp, #0]` MUST reject when slot 0 holds `.ssa _ .i32`. -/
theorem private_slot32_ldp64_rejected :
    (do let st1 ← liftFnInst twoSlotLay initStTwoSlots stpXzrPair
        let st2 ← liftFnInst twoSlotLay st1 strW1Slot0
        liftFnInst twoSlotLay st2 ldpX2X3Pair) = none := by
  decide +kernel

/-- Positive test: `stp xzr, xzr, [sp, #0]` + `ldp x2, x3, [sp, #0]` lifts and evaluates both regs to `0#64`. -/
theorem stp_xzr_private_eval_eq (a : BitVec 64) (b : BitVec 32) :
    match (do let st1 ← liftFnInst twoSlotLay initStTwoSlots stpXzrPair
              liftFnInst twoSlotLay st1 ldpX2X3Pair) with
    | some st' =>
        match evalPureOps (fun _ => 0#64) [] st'.revOps.reverse [.i32 b, .i64 a] with
        | some env' =>
            match st'.gpr.get 2, st'.gpr.get 3 with
            | some (.ssa id2 .i64), some (.ssa id3 .i64) =>
                envGet env' (toDeBruijn st'.nextId id2) = .i64 0#64 ∧
                envGet env' (toDeBruijn st'.nextId id3) = .i64 0#64
            | _, _ => False
        | none => False
    | none => False := by
  dsimp only [stpXzrPair, ldpX2X3Pair, twoSlotLay, initStTwoSlots, liftFnInst,
    resolveDirectPrivateSlotPair, FrameLayout.findSlotExact, FrameLayout.findSlotExactAux,
    readRegSymForSlot64, readPrivateSlot64, FnLiftState.readRegSym, FnLiftState.emit0, FnLiftState.pushOp,
    FnLiftState.setLoc, FnLiftState.writeGpr,
    RegTree.mk32, RegTree.set, RegTree.get, List.reverse, List.reverseAux,
    evalPureOps, evalPureOp, envGet, envGetList, toDeBruijn]
  exact ⟨rfl, rfl⟩

/-- Positive test: `str x1, [sp, #0]` on a 32-bit SSA reg zero-extends via `zext32to64` so `ldr x2, [sp, #0]` succeeds. -/
theorem str64_from_i32_private_roundtrip :
    (do let st1 ← liftFnInst twoSlotLay initStTwoSlots strX1Slot0
        liftFnInst twoSlotLay st1 ldrX2Slot0).isSome = true := by
  decide +kernel

/-- Positive & negative edge-read checks for `(.slot 0, .i32)` vs `(.slot 0, .i64)` on a 32-bit slot. -/
theorem liftReadLocList_slot32_accepts_i32 :
    (do let st1 ← liftFnInst twoSlotLay initStTwoSlots strW1Slot0
        liftReadLocList twoSlotLay st1 [(.slot 0, .i32)]).isSome = true := by
  decide +kernel

theorem liftReadLocList_slot32_rejects_i64 :
    (do let st1 ← liftFnInst twoSlotLay initStTwoSlots strW1Slot0
        liftReadLocList twoSlotLay st1 [(.slot 0, .i64)]) = none := by
  decide +kernel

/-! ## 6. Indirect Result (`x8` `sret`) Entry Bridge -/

@[expose] def sretEntryBinOk : FnBlockInHint :=
  { spOff := 0
    symLocs := CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)
    ssaLocs := abiEntryLocsSret 1
    hasFlags := false }

@[expose] def sretEntryBinBadX9 : FnBlockInHint :=
  { spOff := 0
    symLocs := CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)
    ssaLocs := [(.gpr 9#5, .i64), (.gpr 0#5, .i64)]
    hasFlags := false }

theorem checkEntryBin_accepts_x8 : checkEntryBin sretEntryBinOk = true := by decide +kernel
theorem checkEntryBin_rejects_x9 : checkEntryBin sretEntryBinBadX9 = false := by decide +kernel

/--
error: Tactic `decide` proved that the proposition
  checkEntryBin sretEntryBinBadX9 = true
is false
-/
#guard_msgs in
example : checkEntryBin sretEntryBinBadX9 = true := by decide

@[expose] def sretStoreAtom : CodeAtom :=
  { id := ⟨"sret_test", 1⟩
    debugName := ".text.sret_store"
    align := 4
    bytes := [0x00#8, 0x01#8, 0x00#8, 0xf9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := [] }

@[expose] def sretStoreMach : FnMachCFG :=
  { entry := 0
    symSigs := []
    blocks := [{
      startOff := 0
      insts := [{ inst := .str .X64 (.gpr 0#5) (.Offset (.gpr 8#5) 0#64), reloc := .none }]
      term := some { inst := .ret (.gpr 30#5), reloc := .none } }] }

@[expose] def sretStoreHints : FnHints :=
  { layout := emptyLay, blockIns := [sretEntryBinOk], retRegs := [] }

@[expose] def sretStoreIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64], retTys := [], allocas := [],
    blocks := [{ params := [.i64, .i64], ops := [.store .X64 1 0], term := .ret [] }] }

theorem sretStore_decompiled :
    checkFnDecompiled sretStoreAtom sretStoreMach sretStoreHints sretStoreIR = true := by
  decide +kernel

@[expose] def sretStoreProg : StateProg := { fn := sretStoreIR, maxFuel := 1 }

theorem sretStore_extractState : extractState sretStoreIR = some sretStoreProg := by
  decide +kernel

theorem sretStore_onlyArgsRetsSret :
    OnlyArgsRetsSret 1 0
      (stateVoidAbiSpec 0 (fun _ => True) (fun _ => [])
        (fun rb => [RWRegion.uninit rb.x8 8])
        (fun rb => [RWRegion.init rb.x8 (Arm64.leBytes64 rb.x0)])) := {}

theorem sretStore_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded sretStoreAtom pl) :
    AbiCallOk onExit (pl.atomAddr sretStoreAtom.id) ctx
      (stateVoidAbiSpec 0 (fun _ => True) (fun _ => [])
        (fun rb => [RWRegion.uninit rb.x8 8])
        (fun rb => [RWRegion.init rb.x8 (Arm64.leBytes64 rb.x0)])) :=
  liftFnAtom_extractState_sret_void_sound sretStoreAtom sretStoreMach sretStoreHints
    sretStoreIR sretStoreProg 1
    (fun _ => True) (fun _ => [])
    (fun rb => [RWRegion.uninit rb.x8 8])
    (fun rb => [RWRegion.init rb.x8 (Arm64.leBytes64 rb.x0)])
    hctx sretStore_decompiled (by decide +kernel) rfl rfl rfl sretStore_extractState
    sretStore_onlyArgsRetsSret
    (fun rb _ => by
      have hw :
          writeRWRegions [RWRegion.uninit rb.x8 8] rb.x8 (Arm64.leBytes64 rb.x0) =
          some [RWRegion.init rb.x8 (Arm64.leBytes64 rb.x0)] := by
        simp [writeRWRegions, RWRegion.uninit, RWRegion.init, writeOptSlice, Arm64.leBytes64]
      rw [show readCallArgValsSret rb 1 = [.i64 rb.x8, .i64 rb.x0] from rfl]
      dsimp only [sretStoreProg, sretStoreIR]
      ir_state_extract_eq
      rw [hw])

end VDec.Testing.Wave5
