/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import ProofLib.VDec.Extract.StateBridge
public import ProofLib.VDec.High.Lens
import ProofLib.VDec.High.Fuse
import ProofLib.VDec.High.Control
import ProofLib.Sep.Tactics

/-!
# Real-Binary DWARF Struct Lens & Typed Slice Framing Regression Tests

End-to-end real-binary regression & soundness suite for `VDec.High.Lens` and
`tools/arm64-decompile --mode fn --emit-pure --emit-high --emit-lenses --dwarf`:

1. **Real compiled mixed-width struct (`WidgetCursor`, 16 bytes: `u64`, `u32`, `u16`, `u8`, `u8`)
   and mutator (`widget_cursor_step`)**: compiled with `clang --target=aarch64-linux-gnu -g -O2 -c`,
   auto-extracting the DWARF struct layout, `FieldLens`es, pairwise disjointness lemmas,
   `StructCodec WidgetCursor`, lens-rewritten `widget_cursor_stepHigh`, and
   `widget_cursor_stepHigh_eq_pure`.
2. **End-to-end `AtomSep.AbiCallOk` over `VDec.High.structOwn`**: proved with zero manual
   byte-offset arithmetic using `WidgetCursor.codec`, the auto-generated pairwise disjointness
   lemmas, and the proved-once `VDec.High` field framing laws.
3. **Unit tests for `FieldLens` & `ByteSlice` / `U32Slice` / `U64Slice` framing**: covers
   same-field, disjoint-field, cross-region, and indexed 8/32/64-bit slice read-after-write laws.
4. **Strict 3-axiom pinning** via `#guard_msgs in #print axioms` on `widget_cursor_step_abi_ok`.
-/

public section

set_option autoImplicit false

namespace VDec.Testing.Lens

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract VDec.High

/-! ## 1. Real Compiled CodeAtom (`clang --target=aarch64-linux-gnu -g -O2 -c`) -/

@[expose] def widget_cursor_stepAtom : AtomSep.ObjLink.CodeAtom := {
  id := ⟨"widget_cursor_step", 1⟩
  debugName := "widget_cursor_step"
  align := 4
  bytes := [0x08#8, 0x00#8, 0x40#8, 0xf9#8, 0x09#8, 0x08#8, 0x40#8, 0xb9#8, 0x08#8, 0x41#8, 0x21#8, 0x8b#8, 0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0xc9#8, 0x00#8, 0x00#8, 0x54#8, 0x09#8, 0x18#8, 0x40#8, 0x79#8, 0x29#8, 0x01#8, 0x1f#8, 0x32#8, 0x09#8, 0x18#8, 0x00#8, 0x79#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x09#8, 0x18#8, 0x40#8, 0x79#8, 0x0a#8, 0x38#8, 0x40#8, 0x39#8, 0x08#8, 0x00#8, 0x00#8, 0xf9#8, 0x28#8, 0x01#8, 0x00#8, 0x32#8, 0x49#8, 0x05#8, 0x00#8, 0x11#8, 0x08#8, 0x18#8, 0x00#8, 0x79#8, 0x09#8, 0x38#8, 0x00#8, 0x39#8, 0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}

/-! ## 2. Decompiled `widget_cursor_step` + DWARF Struct Lenses (`--emit-high --emit-lenses --dwarf`) -/

private def widget_cursor_step_blkBytes_0 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x40#8, 0xf9#8, 0x09#8, 0x08#8, 0x40#8, 0xb9#8, 0x08#8, 0x41#8, 0x21#8, 0x8b#8, 0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0xc9#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def widget_cursor_step_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .addSubExt .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 1#5) .UXTW 0 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LS 0x18#64 } }

private def widget_cursor_step_blkBytes_1 : List (BitVec 8) :=
  [0x09#8, 0x18#8, 0x40#8, 0x79#8, 0x29#8, 0x01#8, 0x1f#8, 0x32#8, 0x09#8, 0x18#8, 0x00#8, 0x79#8, 0xe0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def widget_cursor_step_blk_1 : FnMachBlock :=
  { startOff := 20,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 9#5) (.Offset (.gpr 0#5) 0xc#64) },
      { inst := .logicalImm .W32 .ORR (.gpr 9#5) (.gpr 9#5) 0x200000002#64 },
      { inst := .str .H16 (.gpr 9#5) (.Offset (.gpr 0#5) 0xc#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def widget_cursor_step_blkBytes_2 : List (BitVec 8) :=
  [0x09#8, 0x18#8, 0x40#8, 0x79#8, 0x0a#8, 0x38#8, 0x40#8, 0x39#8, 0x08#8, 0x00#8, 0x00#8, 0xf9#8, 0x28#8, 0x01#8, 0x00#8, 0x32#8, 0x49#8, 0x05#8, 0x00#8, 0x11#8, 0x08#8, 0x18#8, 0x00#8, 0x79#8, 0x09#8, 0x38#8, 0x00#8, 0x39#8, 0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def widget_cursor_step_blk_2 : FnMachBlock :=
  { startOff := 40,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 9#5) (.Offset (.gpr 0#5) 0xc#64) },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.Offset (.gpr 0#5) 0xe#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalImm .W32 .ORR (.gpr 8#5) (.gpr 9#5) 0x100000001#64 },
      { inst := .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 10#5) 1#12 false },
      { inst := .str .H16 (.gpr 8#5) (.Offset (.gpr 0#5) 0xc#64) },
      { inst := .str .B8 (.gpr 9#5) (.Offset (.gpr 0#5) 0xe#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x1#16 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def widget_cursor_stepMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [widget_cursor_step_blk_0, widget_cursor_step_blk_1, widget_cursor_step_blk_2] }

@[expose] def widget_cursor_stepHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def widget_cursor_step_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .load .X64 false true 1,  -- %2
      .pure (.const64 0x8#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure .trunc64to32 [4],  -- %6
      .pure .zext32to64 [0],  -- %7
      .pure .add64 [5, 0],  -- %8
      .pure .zext32to64 [3],  -- %9
      .pure .sub64 [1, 0],  -- %10
      .pure .subFlags64 [2, 1]  -- %11
    ],
    term := .condBr (.flags .LS 0) 2 [11, 3] 1 [11] }

-- Block 1 (%0=x0)
@[expose] def widget_cursor_step_ir_1 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0xc#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .H16 false false 0,  -- %3
      .pure (.const32 0x2#32) [],  -- %4
      .pure .or32 [1, 0],  -- %5
      .pure (.const64 0xc#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .store .H16 0 2,  -- effect
      .pure (.const32 0x0#32) [],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure .zext32to64 [0]  -- %11
    ],
    term := .ret [0] }

-- Block 2 (%0=x0, %1=x8)
@[expose] def widget_cursor_step_ir_2 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0xc#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .H16 false false 0,  -- %4
      .pure (.const64 0xe#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .B8 false false 0,  -- %7
      .store .X64 7 6,  -- effect
      .pure (.const32 0x1#32) [],  -- %8
      .pure .or32 [4, 0],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .add32 [3, 0],  -- %11
      .pure (.const64 0xc#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .store .H16 0 4,  -- effect
      .pure (.const64 0xe#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .store .B8 0 4,  -- effect
      .pure (.const32 0x1#32) [],  -- %16
      .pure .zext32to64 [0]  -- %17
    ],
    term := .ret [0] }

@[expose] def widget_cursor_stepIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [widget_cursor_step_ir_0, widget_cursor_step_ir_1, widget_cursor_step_ir_2] }

private def widget_cursor_stepBlockOffs : List Nat := [0, 20, 40]

private def widget_cursor_stepChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], widget_cursor_step_blkBytes_0), ([], widget_cursor_step_blkBytes_1), ([], widget_cursor_step_blkBytes_2)]

private def widget_cursor_stepTail : List (BitVec 8) := []

private theorem widget_cursor_step_meta_ok :
    checkFnCertMeta widget_cursor_stepAtom widget_cursor_stepMachCFG widget_cursor_stepHints widget_cursor_stepIR widget_cursor_stepChunks widget_cursor_stepTail widget_cursor_stepBlockOffs = true := by
  decide +kernel

private theorem widget_cursor_step_blk0_mach :
    checkFnMachBlockBytes widget_cursor_stepAtom.relocs widget_cursor_step_blkBytes_0 widget_cursor_step_blk_0 = true := by
  decide +kernel
private theorem widget_cursor_step_blk0_lift :
    (liftFnBlockFast widget_cursor_stepBlockOffs widget_cursor_stepHints 0 widget_cursor_step_blk_0 == some widget_cursor_step_ir_0) = true := by
  decide +kernel
private theorem widget_cursor_step_blk1_mach :
    checkFnMachBlockBytes widget_cursor_stepAtom.relocs widget_cursor_step_blkBytes_1 widget_cursor_step_blk_1 = true := by
  decide +kernel
private theorem widget_cursor_step_blk1_lift :
    (liftFnBlockFast widget_cursor_stepBlockOffs widget_cursor_stepHints 1 widget_cursor_step_blk_1 == some widget_cursor_step_ir_1) = true := by
  decide +kernel
private theorem widget_cursor_step_blk2_mach :
    checkFnMachBlockBytes widget_cursor_stepAtom.relocs widget_cursor_step_blkBytes_2 widget_cursor_step_blk_2 = true := by
  decide +kernel
private theorem widget_cursor_step_blk2_lift :
    (liftFnBlockFast widget_cursor_stepBlockOffs widget_cursor_stepHints 2 widget_cursor_step_blk_2 == some widget_cursor_step_ir_2) = true := by
  decide +kernel

theorem widget_cursor_step_decompiled :
    checkFnDecompiled widget_cursor_stepAtom widget_cursor_stepMachCFG widget_cursor_stepHints widget_cursor_stepIR = true :=
  checkFnDecompiled_of_perBlock widget_cursor_stepChunks widget_cursor_stepTail widget_cursor_stepBlockOffs widget_cursor_step_meta_ok
    (.cons widget_cursor_step_blk0_mach (.cons widget_cursor_step_blk1_mach (.cons widget_cursor_step_blk2_mach .nil)))
    (.cons widget_cursor_step_blk0_lift (.cons widget_cursor_step_blk1_lift (.cons widget_cursor_step_blk2_lift .nil)))

theorem widget_cursor_step_all64 : widget_cursor_stepHints.allBlockIn64 = true := by
  decide +kernel

/-! ## Extracted Readable Shallow View (`--emit-pure`) -/

@[expose] def widget_cursor_stepPureBlk1 (ro : List ReadRegion) (p0 : BitVec 64) (rw : List RWRegion) : Option (BitVec 64 × List RWRegion) := do
  let v1 : BitVec 64 := 0xc#64
  let v2 : BitVec 64 := p0 + v1
  let bs3 ← readStateMem ro rw v2 .H16
  let v3 : BitVec 32 := (Arm64.word16OfBytesLE bs3 0).zeroExtend 32
  let v4 : BitVec 32 := 0x2#32
  let v5 : BitVec 32 := v3 ||| v4
  let v6 : BitVec 64 := 0xc#64
  let v7 : BitVec 64 := p0 + v6
  let rw ← writeRWRegions rw v7 (Arm64.leBytes16 (v5.truncate 16))
  let v8 : BitVec 32 := 0x0#32
  let v9 : BitVec 32 := 0x0#32
  let v10 : BitVec 32 := v8 ||| v9
  let v11 : BitVec 64 := v10.zeroExtend 64
  some (v11, rw)

@[expose] def widget_cursor_stepPureBlk2 (ro : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) : Option (BitVec 64 × List RWRegion) := do
  let v2 : BitVec 64 := 0xc#64
  let v3 : BitVec 64 := p0 + v2
  let bs4 ← readStateMem ro rw v3 .H16
  let v4 : BitVec 32 := (Arm64.word16OfBytesLE bs4 0).zeroExtend 32
  let v5 : BitVec 64 := 0xe#64
  let v6 : BitVec 64 := p0 + v5
  let bs7 ← readStateMem ro rw v6 .B8
  let v7 : BitVec 32 := (bs7.headD 0#8).zeroExtend 32
  let rw ← writeRWRegions rw p0 (Arm64.leBytes64 p1)
  let v8 : BitVec 32 := 0x1#32
  let v9 : BitVec 32 := v4 ||| v8
  let v10 : BitVec 32 := 0x1#32
  let v11 : BitVec 32 := v7 + v10
  let v12 : BitVec 64 := 0xc#64
  let v13 : BitVec 64 := p0 + v12
  let rw ← writeRWRegions rw v13 (Arm64.leBytes16 (v9.truncate 16))
  let v14 : BitVec 64 := 0xe#64
  let v15 : BitVec 64 := p0 + v14
  let rw ← writeRWRegions rw v15 [v11.truncate 8]
  let v16 : BitVec 32 := 0x1#32
  let v17 : BitVec 64 := v16.zeroExtend 64
  some (v17, rw)

@[expose] def widget_cursor_stepPureBlk0 (ro : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) : Option (BitVec 64 × List RWRegion) := do
  let bs2 ← readStateMem ro rw p0 .X64
  let v2 : BitVec 64 := Arm64.word64OfBytesLE bs2 0
  let v3 : BitVec 64 := 0x8#64
  let v4 : BitVec 64 := p0 + v3
  let bs5 ← readStateMem ro rw v4 .W32
  let v5 : BitVec 32 := Arm64.word32OfBytesLE bs5 0
  let v6 : BitVec 32 := p1.truncate 32
  let v7 : BitVec 64 := v6.zeroExtend 64
  let v8 : BitVec 64 := v2 + v7
  let v9 : BitVec 64 := v5.zeroExtend 64
  let v11 : PState := subPState v8 v9
  if Arm64.ConditionHolds .LS v11 then
    widget_cursor_stepPureBlk2 ro p0 v8 rw
  else
    widget_cursor_stepPureBlk1 ro p0 rw

@[expose] def widget_cursor_stepPure (ro : List ReadRegion) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) : Option (BitVec 64 × List RWRegion) :=
  widget_cursor_stepPureBlk0 ro a0 a1 rw

@[expose] def widget_cursor_stepStateProg : StateProg :=
  { fn := widget_cursor_stepIR, maxFuel := 3 }

theorem widget_cursor_step_extractState :
    extractState widget_cursor_stepIR = some widget_cursor_stepStateProg := by
  decide +kernel

private theorem widget_cursor_stepPureBlk1_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel widget_cursor_stepIR symAddr ro (fuel + 1) 1 [.i64 p0] rw =
      (widget_cursor_stepPureBlk1 ro p0 rw).map (fun p => ([.i64 p.1], p.2)) := by
  rw [evalStateFuel_succ_blk (blk := widget_cursor_step_ir_1) rfl]
  dsimp (config := { zeta := false }) only [widget_cursor_step_ir_1, widget_cursor_stepPureBlk1]
  ir_state_blk_ops
  ir_state_blk_load
  ir_state_blk_store
  ir_state_blk_ret

private theorem widget_cursor_stepPureBlk2_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel widget_cursor_stepIR symAddr ro (fuel + 1) 2 [.i64 p0, .i64 p1] rw =
      (widget_cursor_stepPureBlk2 ro p0 p1 rw).map (fun p => ([.i64 p.1], p.2)) := by
  rw [evalStateFuel_succ_blk (blk := widget_cursor_step_ir_2) rfl]
  dsimp (config := { zeta := false }) only [widget_cursor_step_ir_2, widget_cursor_stepPureBlk2]
  ir_state_blk_ops
  ir_state_blk_load
  ir_state_blk_load
  ir_state_blk_store
  ir_state_blk_store
  ir_state_blk_store
  ir_state_blk_ret

private theorem widget_cursor_stepPureBlk0_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel widget_cursor_stepIR symAddr ro (fuel + 2) 0 [.i64 p0, .i64 p1] rw =
      (widget_cursor_stepPureBlk0 ro p0 p1 rw).map (fun p => ([.i64 p.1], p.2)) := by
  rw [evalStateFuel_succ_blk (blk := widget_cursor_step_ir_0) rfl]
  dsimp (config := { zeta := false }) only [widget_cursor_step_ir_0, widget_cursor_stepPureBlk0]
  ir_state_blk_ops
  ir_state_blk_load
  ir_state_blk_load
  ir_state_blk_term
  refine ite_bool_congr_map _ _ _ _ ?_ ?_
  · exact widget_cursor_stepPureBlk2_eq symAddr ro fuel _ _ _
  · exact widget_cursor_stepPureBlk1_eq symAddr ro fuel _ _

theorem widget_cursor_stepPure_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) :
    evalState widget_cursor_stepStateProg symAddr ro [.i64 a0, .i64 a1] rw =
      (widget_cursor_stepPure ro a0 a1 rw).map (fun p => ([.i64 p.1], p.2)) :=
  widget_cursor_stepPureBlk0_eq symAddr ro 1 a0 a1 rw

theorem widget_cursor_stepPure_eq_some (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) {r : BitVec 64} {rw' : List RWRegion}
    (h : widget_cursor_stepPure ro a0 a1 rw = some (r, rw')) :
    evalState widget_cursor_stepStateProg symAddr ro [.i64 a0, .i64 a1] rw = some ([.i64 r], rw') := by
  rw [widget_cursor_stepPure_eq, h]; rfl

/-! ## Verified Struct Layouts & Field Lenses (`--emit-lenses`) -/

/-- Typed high-level layout for `WidgetCursor` (16 bytes). -/
structure WidgetCursor where
  count : BitVec 64
  limit : BitVec 32
  flags : BitVec 16
  tag : BitVec 8
  pad : BitVec 8
  deriving DecidableEq, Repr, Inhabited

@[expose] def WidgetCursor.countLens : VDec.High.FieldLens (BitVec 64) :=
  VDec.High.FieldLens.u64 0
@[expose] def WidgetCursor.limitLens : VDec.High.FieldLens (BitVec 32) :=
  VDec.High.FieldLens.u32 8
@[expose] def WidgetCursor.flagsLens : VDec.High.FieldLens (BitVec 16) :=
  VDec.High.FieldLens.u16 12
@[expose] def WidgetCursor.tagLens : VDec.High.FieldLens (BitVec 8) :=
  VDec.High.FieldLens.u8 14
@[expose] def WidgetCursor.padLens : VDec.High.FieldLens (BitVec 8) :=
  VDec.High.FieldLens.u8 15

theorem WidgetCursor.count_limit_disjoint :
    WidgetCursor.countLens.span.disjoint WidgetCursor.limitLens.span = true := by
  decide
theorem WidgetCursor.count_flags_disjoint :
    WidgetCursor.countLens.span.disjoint WidgetCursor.flagsLens.span = true := by
  decide
theorem WidgetCursor.count_tag_disjoint :
    WidgetCursor.countLens.span.disjoint WidgetCursor.tagLens.span = true := by
  decide
theorem WidgetCursor.count_pad_disjoint :
    WidgetCursor.countLens.span.disjoint WidgetCursor.padLens.span = true := by
  decide
theorem WidgetCursor.limit_flags_disjoint :
    WidgetCursor.limitLens.span.disjoint WidgetCursor.flagsLens.span = true := by
  decide
theorem WidgetCursor.limit_tag_disjoint :
    WidgetCursor.limitLens.span.disjoint WidgetCursor.tagLens.span = true := by
  decide
theorem WidgetCursor.limit_pad_disjoint :
    WidgetCursor.limitLens.span.disjoint WidgetCursor.padLens.span = true := by
  decide
theorem WidgetCursor.flags_tag_disjoint :
    WidgetCursor.flagsLens.span.disjoint WidgetCursor.tagLens.span = true := by
  decide
theorem WidgetCursor.flags_pad_disjoint :
    WidgetCursor.flagsLens.span.disjoint WidgetCursor.padLens.span = true := by
  decide
theorem WidgetCursor.tag_pad_disjoint :
    WidgetCursor.tagLens.span.disjoint WidgetCursor.padLens.span = true := by
  decide

@[expose] def WidgetCursor.codec : VDec.High.StructCodec WidgetCursor where
  size := 16
  decode := fun obs => do
    let count ← VDec.High.readOptField WidgetCursor.countLens obs
    let limit ← VDec.High.readOptField WidgetCursor.limitLens obs
    let flags ← VDec.High.readOptField WidgetCursor.flagsLens obs
    let tag ← VDec.High.readOptField WidgetCursor.tagLens obs
    let pad ← VDec.High.readOptField WidgetCursor.padLens obs
    some { count := count, limit := limit, flags := flags, tag := tag, pad := pad }
  encode := fun s =>
    let obs0 : List (Option (BitVec 8)) := List.replicate 16 none
    let obs1 := VDec.High.writeOptField WidgetCursor.countLens obs0 s.count
    let obs2 := VDec.High.writeOptField WidgetCursor.limitLens obs1 s.limit
    let obs3 := VDec.High.writeOptField WidgetCursor.flagsLens obs2 s.flags
    let obs4 := VDec.High.writeOptField WidgetCursor.tagLens obs3 s.tag
    let obs5 := VDec.High.writeOptField WidgetCursor.padLens obs4 s.pad
    obs5
  encode_len := fun s => by
    dsimp only
    have h0 : (List.replicate 16 (none : Option (BitVec 8))).length = 16 := List.length_replicate
    have h1 : (VDec.High.writeOptField WidgetCursor.countLens (List.replicate 16 (none : Option (BitVec 8))) s.count).length = 16 :=
      (VDec.High.writeOptField_length WidgetCursor.countLens _ s.count (by rw [h0]; decide)).trans h0
    have h2 : (VDec.High.writeOptField WidgetCursor.limitLens (VDec.High.writeOptField WidgetCursor.countLens (List.replicate 16 (none : Option (BitVec 8))) s.count) s.limit).length = 16 :=
      (VDec.High.writeOptField_length WidgetCursor.limitLens _ s.limit (by rw [h1]; decide)).trans h1
    have h3 : (VDec.High.writeOptField WidgetCursor.flagsLens (VDec.High.writeOptField WidgetCursor.limitLens (VDec.High.writeOptField WidgetCursor.countLens (List.replicate 16 (none : Option (BitVec 8))) s.count) s.limit) s.flags).length = 16 :=
      (VDec.High.writeOptField_length WidgetCursor.flagsLens _ s.flags (by rw [h2]; decide)).trans h2
    have h4 : (VDec.High.writeOptField WidgetCursor.tagLens (VDec.High.writeOptField WidgetCursor.flagsLens (VDec.High.writeOptField WidgetCursor.limitLens (VDec.High.writeOptField WidgetCursor.countLens (List.replicate 16 (none : Option (BitVec 8))) s.count) s.limit) s.flags) s.tag).length = 16 :=
      (VDec.High.writeOptField_length WidgetCursor.tagLens _ s.tag (by rw [h3]; decide)).trans h3
    have h5 : (VDec.High.writeOptField WidgetCursor.padLens (VDec.High.writeOptField WidgetCursor.tagLens (VDec.High.writeOptField WidgetCursor.flagsLens (VDec.High.writeOptField WidgetCursor.limitLens (VDec.High.writeOptField WidgetCursor.countLens (List.replicate 16 (none : Option (BitVec 8))) s.count) s.limit) s.flags) s.tag) s.pad).length = 16 :=
      (VDec.High.writeOptField_length WidgetCursor.padLens _ s.pad (by rw [h4]; decide)).trans h4
    exact h5
  decode_encode := fun s => by
    dsimp only
    let obs0 : List (Option (BitVec 8)) := List.replicate 16 none
    have h0 : obs0.length = 16 := List.length_replicate
    let obs1 := VDec.High.writeOptField WidgetCursor.countLens obs0 s.count
    have h1 : obs1.length = 16 :=
      (VDec.High.writeOptField_length WidgetCursor.countLens obs0 s.count (by rw [h0]; decide)).trans h0
    let obs2 := VDec.High.writeOptField WidgetCursor.limitLens obs1 s.limit
    have h2 : obs2.length = 16 :=
      (VDec.High.writeOptField_length WidgetCursor.limitLens obs1 s.limit (by rw [h1]; decide)).trans h1
    let obs3 := VDec.High.writeOptField WidgetCursor.flagsLens obs2 s.flags
    have h3 : obs3.length = 16 :=
      (VDec.High.writeOptField_length WidgetCursor.flagsLens obs2 s.flags (by rw [h2]; decide)).trans h2
    let obs4 := VDec.High.writeOptField WidgetCursor.tagLens obs3 s.tag
    have h4 : obs4.length = 16 :=
      (VDec.High.writeOptField_length WidgetCursor.tagLens obs3 s.tag (by rw [h3]; decide)).trans h3
    let obs5 := VDec.High.writeOptField WidgetCursor.padLens obs4 s.pad
    have h5 : obs5.length = 16 :=
      (VDec.High.writeOptField_length WidgetCursor.padLens obs4 s.pad (by rw [h4]; decide)).trans h4
    have hr0 : VDec.High.readOptField WidgetCursor.countLens obs5 = some s.count := by
      rw [show obs5 = VDec.High.writeOptField WidgetCursor.padLens obs4 s.pad from rfl]
      rw [VDec.High.readOptField_writeOptField_disjoint WidgetCursor.padLens WidgetCursor.countLens obs4 s.pad (by rw [h4]; decide) ((VDec.High.ByteSpan.disjoint_symm _ _).trans WidgetCursor.count_pad_disjoint)]
      rw [show obs4 = VDec.High.writeOptField WidgetCursor.tagLens obs3 s.tag from rfl]
      rw [VDec.High.readOptField_writeOptField_disjoint WidgetCursor.tagLens WidgetCursor.countLens obs3 s.tag (by rw [h3]; decide) ((VDec.High.ByteSpan.disjoint_symm _ _).trans WidgetCursor.count_tag_disjoint)]
      rw [show obs3 = VDec.High.writeOptField WidgetCursor.flagsLens obs2 s.flags from rfl]
      rw [VDec.High.readOptField_writeOptField_disjoint WidgetCursor.flagsLens WidgetCursor.countLens obs2 s.flags (by rw [h2]; decide) ((VDec.High.ByteSpan.disjoint_symm _ _).trans WidgetCursor.count_flags_disjoint)]
      rw [show obs2 = VDec.High.writeOptField WidgetCursor.limitLens obs1 s.limit from rfl]
      rw [VDec.High.readOptField_writeOptField_disjoint WidgetCursor.limitLens WidgetCursor.countLens obs1 s.limit (by rw [h1]; decide) ((VDec.High.ByteSpan.disjoint_symm _ _).trans WidgetCursor.count_limit_disjoint)]
      exact VDec.High.readOptField_writeOptField_same WidgetCursor.countLens obs0 s.count (by rw [h0]; decide)
    have hr1 : VDec.High.readOptField WidgetCursor.limitLens obs5 = some s.limit := by
      rw [show obs5 = VDec.High.writeOptField WidgetCursor.padLens obs4 s.pad from rfl]
      rw [VDec.High.readOptField_writeOptField_disjoint WidgetCursor.padLens WidgetCursor.limitLens obs4 s.pad (by rw [h4]; decide) ((VDec.High.ByteSpan.disjoint_symm _ _).trans WidgetCursor.limit_pad_disjoint)]
      rw [show obs4 = VDec.High.writeOptField WidgetCursor.tagLens obs3 s.tag from rfl]
      rw [VDec.High.readOptField_writeOptField_disjoint WidgetCursor.tagLens WidgetCursor.limitLens obs3 s.tag (by rw [h3]; decide) ((VDec.High.ByteSpan.disjoint_symm _ _).trans WidgetCursor.limit_tag_disjoint)]
      rw [show obs3 = VDec.High.writeOptField WidgetCursor.flagsLens obs2 s.flags from rfl]
      rw [VDec.High.readOptField_writeOptField_disjoint WidgetCursor.flagsLens WidgetCursor.limitLens obs2 s.flags (by rw [h2]; decide) ((VDec.High.ByteSpan.disjoint_symm _ _).trans WidgetCursor.limit_flags_disjoint)]
      exact VDec.High.readOptField_writeOptField_same WidgetCursor.limitLens obs1 s.limit (by rw [h1]; decide)
    have hr2 : VDec.High.readOptField WidgetCursor.flagsLens obs5 = some s.flags := by
      rw [show obs5 = VDec.High.writeOptField WidgetCursor.padLens obs4 s.pad from rfl]
      rw [VDec.High.readOptField_writeOptField_disjoint WidgetCursor.padLens WidgetCursor.flagsLens obs4 s.pad (by rw [h4]; decide) ((VDec.High.ByteSpan.disjoint_symm _ _).trans WidgetCursor.flags_pad_disjoint)]
      rw [show obs4 = VDec.High.writeOptField WidgetCursor.tagLens obs3 s.tag from rfl]
      rw [VDec.High.readOptField_writeOptField_disjoint WidgetCursor.tagLens WidgetCursor.flagsLens obs3 s.tag (by rw [h3]; decide) ((VDec.High.ByteSpan.disjoint_symm _ _).trans WidgetCursor.flags_tag_disjoint)]
      exact VDec.High.readOptField_writeOptField_same WidgetCursor.flagsLens obs2 s.flags (by rw [h2]; decide)
    have hr3 : VDec.High.readOptField WidgetCursor.tagLens obs5 = some s.tag := by
      rw [show obs5 = VDec.High.writeOptField WidgetCursor.padLens obs4 s.pad from rfl]
      rw [VDec.High.readOptField_writeOptField_disjoint WidgetCursor.padLens WidgetCursor.tagLens obs4 s.pad (by rw [h4]; decide) ((VDec.High.ByteSpan.disjoint_symm _ _).trans WidgetCursor.tag_pad_disjoint)]
      exact VDec.High.readOptField_writeOptField_same WidgetCursor.tagLens obs3 s.tag (by rw [h3]; decide)
    have hr4 : VDec.High.readOptField WidgetCursor.padLens obs5 = some s.pad := by
      exact VDec.High.readOptField_writeOptField_same WidgetCursor.padLens obs4 s.pad (by rw [h4]; decide)
    change (do
      let count ← VDec.High.readOptField WidgetCursor.countLens obs5
      let limit ← VDec.High.readOptField WidgetCursor.limitLens obs5
      let flags ← VDec.High.readOptField WidgetCursor.flagsLens obs5
      let tag ← VDec.High.readOptField WidgetCursor.tagLens obs5
      let pad ← VDec.High.readOptField WidgetCursor.padLens obs5
      some { count := count, limit := limit, flags := flags, tag := tag, pad := pad }) = some s
    rw [hr0, hr1, hr2, hr3, hr4]
    rfl

/-! ## High-Level Fused View (`--emit-high`) -/

@[expose] def widget_cursor_stepHighBlk1 (ro : List ReadRegion) (p0 : BitVec 64) (rw : List RWRegion) : Option (BitVec 64 × List RWRegion) := do
  let f3 ← VDec.High.readFieldRW WidgetCursor.flagsLens ro rw p0
  let v3 : BitVec 32 := f3.zeroExtend 32
  let v5 : BitVec 32 := v3 ||| 0x2#32
  let rw ← VDec.High.writeFieldRW WidgetCursor.flagsLens rw p0 (v5.truncate 16)
  let v11 : BitVec 64 := (0x0#32).zeroExtend 64
  some (v11, rw)

@[expose] def widget_cursor_stepHighBlk2 (ro : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) : Option (BitVec 64 × List RWRegion) := do
  let f4 ← VDec.High.readFieldRW WidgetCursor.flagsLens ro rw p0
  let v4 : BitVec 32 := f4.zeroExtend 32
  let f7 ← VDec.High.readFieldRW WidgetCursor.tagLens ro rw p0
  let v7 : BitVec 32 := f7.zeroExtend 32
  let rw ← VDec.High.writeFieldRW WidgetCursor.countLens rw p0 p1
  let v9 : BitVec 32 := v4 ||| 0x1#32
  let v11 : BitVec 32 := v7 + 0x1#32
  let rw ← VDec.High.writeFieldRW WidgetCursor.flagsLens rw p0 (v9.truncate 16)
  let rw ← VDec.High.writeFieldRW WidgetCursor.tagLens rw p0 (v11.truncate 8)
  let v17 : BitVec 64 := (0x1#32).zeroExtend 64
  some (v17, rw)

@[expose] def widget_cursor_stepHighBlk0 (ro : List ReadRegion) (cur : BitVec 64) (delta : BitVec 64) (rw : List RWRegion) : Option (BitVec 64 × List RWRegion) := do
  let f2 ← VDec.High.readFieldRW WidgetCursor.countLens ro rw cur
  let f5 ← VDec.High.readFieldRW WidgetCursor.limitLens ro rw cur
  let v6 : BitVec 32 := delta.truncate 32
  let v7 : BitVec 64 := v6.zeroExtend 64
  let v8 : BitVec 64 := f2 + v7
  let v9 : BitVec 64 := f5.zeroExtend 64
  if v8 ≤ v9 then
    widget_cursor_stepHighBlk2 ro cur v8 rw
  else
    widget_cursor_stepHighBlk1 ro cur rw

@[expose] def widget_cursor_stepHigh (ro : List ReadRegion) (cur : BitVec 64) (delta : BitVec 64) (rw : List RWRegion) : Option (BitVec 64 × List RWRegion) :=
  widget_cursor_stepHighBlk0 ro cur delta rw

private theorem widget_cursor_stepHighBlk1_eq_pure (ro : List ReadRegion) (p0 : BitVec 64) (rw : List RWRegion) :
    widget_cursor_stepHighBlk1 ro p0 rw = widget_cursor_stepPureBlk1 ro p0 rw := by
  dsimp only [widget_cursor_stepHighBlk1, widget_cursor_stepPureBlk1]
  have hbindMap : ∀ {α β γ : Type} (m : Option α) (f : α → β) (k : β → Option γ), (do let x ← m.map f; k x) = (do let a ← m; k (f a)) := fun m _ _ => by cases m <;> rfl
  simp only [VDec.High.readFieldRW, VDec.High.writeFieldRW, WidgetCursor.flagsLens, VDec.High.FieldLens.u16, hbindMap]
  try vdec_fuse
  try rfl

private theorem widget_cursor_stepHighBlk2_eq_pure (ro : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) :
    widget_cursor_stepHighBlk2 ro p0 p1 rw = widget_cursor_stepPureBlk2 ro p0 p1 rw := by
  dsimp only [widget_cursor_stepHighBlk2, widget_cursor_stepPureBlk2]
  have hbindMap : ∀ {α β γ : Type} (m : Option α) (f : α → β) (k : β → Option γ), (do let x ← m.map f; k x) = (do let a ← m; k (f a)) := fun m _ _ => by cases m <;> rfl
  have hgetD0 : ∀ bs : List (BitVec 8), bs.getD 0 0#8 = bs.headD 0#8 := fun bs => by cases bs <;> rfl
  simp only [VDec.High.readFieldRW, VDec.High.writeFieldRW, WidgetCursor.countLens, WidgetCursor.flagsLens, WidgetCursor.tagLens, VDec.High.FieldLens.u16, VDec.High.FieldLens.u64, VDec.High.FieldLens.u8, hbindMap, hgetD0]
  try vdec_fuse
  try rfl

private theorem widget_cursor_stepHighBlk0_eq_pure (ro : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) :
    widget_cursor_stepHighBlk0 ro p0 p1 rw = widget_cursor_stepPureBlk0 ro p0 p1 rw := by
  dsimp only [widget_cursor_stepHighBlk0, widget_cursor_stepPureBlk0]
  have hbindMap : ∀ {α β γ : Type} (m : Option α) (f : α → β) (k : β → Option γ), (do let x ← m.map f; k x) = (do let a ← m; k (f a)) := fun m _ _ => by cases m <;> rfl
  simp only [VDec.High.readFieldRW, WidgetCursor.countLens, WidgetCursor.limitLens, VDec.High.FieldLens.u32, VDec.High.FieldLens.u64, hbindMap]
  try vdec_fuse
  try simp only [decide_eq_true_eq]
  simp only [widget_cursor_stepHighBlk2_eq_pure, widget_cursor_stepHighBlk1_eq_pure]
  try rfl

theorem widget_cursor_stepHigh_eq_pure (ro : List ReadRegion) (cur : BitVec 64) (delta : BitVec 64) (rw : List RWRegion) :
    widget_cursor_stepHigh ro cur delta rw = widget_cursor_stepPure ro cur delta rw :=
  widget_cursor_stepHighBlk0_eq_pure ro cur delta rw

/-! ## 3. Generic Lens Commutativity & `WidgetCursor` Field Framing (Zero Offset Arithmetic) -/

private theorem writeOptSlice_comm_disjoint (obs p1 p2 : List (Option (BitVec 8)))
    (off1 off2 : Nat)
    (h1 : off1 + p1.length ≤ obs.length)
    (h2 : off2 + p2.length ≤ obs.length)
    (hdisj : off1 + p1.length ≤ off2 ∨ off2 + p2.length ≤ off1) :
    writeOptSlice (writeOptSlice obs off2 p2) off1 p1 =
      writeOptSlice (writeOptSlice obs off1 p1) off2 p2 := by
  have hl1 : (writeOptSlice obs off1 p1).length = obs.length := writeOptSlice_length h1
  have hl2 : (writeOptSlice obs off2 p2).length = obs.length := writeOptSlice_length h2
  have hl12 : (writeOptSlice (writeOptSlice obs off2 p2) off1 p1).length = obs.length :=
    (writeOptSlice_length (by rw [hl2]; exact h1)).trans hl2
  have hl21 : (writeOptSlice (writeOptSlice obs off1 p1) off2 p2).length = obs.length :=
    (writeOptSlice_length (by rw [hl1]; exact h2)).trans hl1
  have hget : ∀ (xs patch : List (Option (BitVec 8))) (off k : Nat)
      (hp : off + patch.length ≤ xs.length) (hk : k < (writeOptSlice xs off patch).length),
      (writeOptSlice xs off patch)[k]'hk =
        if hk1 : k < off then xs[k]'(by have := writeOptSlice_length hp; omega)
        else if hk2 : k < off + patch.length then patch[k - off]'(by omega)
        else xs[k]'(by have := writeOptSlice_length hp; omega) := by
    intro xs patch off k hp hk
    have hlen : (writeOptSlice xs off patch).length = xs.length := writeOptSlice_length hp
    simp only [writeOptSlice]
    by_cases hk1 : k < off
    · simp only [hk1, ↓reduceDIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take]
    · simp only [hk1, ↓reduceDIte]
      by_cases hk2 : k < off + patch.length
      · simp only [hk2, ↓reduceDIte]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp [Nat.min_eq_left (by omega : off ≤ xs.length)]
      · simp only [hk2, ↓reduceDIte]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_take, Nat.min_eq_left (by omega : off ≤ xs.length),
          List.getElem_drop]
        congr 1; omega
  apply List.ext_getElem (by rw [hl12, hl21])
  intro k hk1 hk2
  rw [hget _ _ _ _ (by rw [hl2]; exact h1) hk1, hget _ _ _ _ (by rw [hl1]; exact h2) hk2]
  by_cases ha1 : k < off1
  · by_cases hb1 : k < off2
    · simp only [ha1, hb1, ↓reduceDIte]
      rw [hget _ _ _ _ h2 _, hget _ _ _ _ h1 _]
      simp [ha1, hb1]
    · by_cases hb2 : k < off2 + p2.length
      · simp only [ha1, hb1, hb2, ↓reduceDIte]
        rw [hget _ _ _ _ h2 _]
        simp [hb1, hb2]
      · simp only [ha1, hb1, hb2, ↓reduceDIte]
        rw [hget _ _ _ _ h2 _, hget _ _ _ _ h1 _]
        simp [ha1, hb1, hb2]
  · by_cases ha2 : k < off1 + p1.length
    · have hnb : ¬ (off2 ≤ k ∧ k < off2 + p2.length) := by omega
      by_cases hb1 : k < off2
      · simp only [ha1, ha2, hb1, ↓reduceDIte]
        rw [hget _ _ _ _ h1 _]
        simp [ha1, ha2]
      · have hnb2 : ¬ (k < off2 + p2.length) := by omega
        simp only [ha1, ha2, hb1, hnb2, ↓reduceDIte]
        rw [hget _ _ _ _ h1 _]
        simp [ha1, ha2]
    · by_cases hb1 : k < off2
      · simp only [ha1, ha2, hb1, ↓reduceDIte]
        rw [hget _ _ _ _ h2 _, hget _ _ _ _ h1 _]
        simp [ha1, ha2, hb1]
      · by_cases hb2 : k < off2 + p2.length
        · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
          rw [hget _ _ _ _ h2 _]
          simp [hb1, hb2]
        · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
          rw [hget _ _ _ _ h2 _, hget _ _ _ _ h1 _]
          simp [ha1, ha2, hb1, hb2]

private theorem writeOptField_comm_disjoint {α β : Type}
    (l1 : FieldLens α) (l2 : FieldLens β)
    (obs : List (Option (BitVec 8))) (v1 : α) (v2 : β)
    (h1 : l1.off + l1.width.bytes ≤ obs.length)
    (h2 : l2.off + l2.width.bytes ≤ obs.length)
    (hdisj : l1.span.disjoint l2.span = true) :
    writeOptField l1 (writeOptField l2 obs v2) v1 =
      writeOptField l2 (writeOptField l1 obs v1) v2 := by
  simp only [writeOptField]
  have hp1 : ((l1.encode v1).map some).length = l1.width.bytes := by
    rw [List.length_map, l1.encode_len]
  have hp2 : ((l2.encode v2).map some).length = l2.width.bytes := by
    rw [List.length_map, l2.encode_len]
  have hd := (ByteSpan.disjoint_iff l1.span l2.span).mp hdisj
  simp only [FieldLens.span] at hd
  exact writeOptSlice_comm_disjoint obs _ _ l1.off l2.off
    (by rw [hp1]; exact h1) (by rw [hp2]; exact h2) (by rw [hp1, hp2]; exact hd)

private theorem WidgetCursor.readFields_encode (s : WidgetCursor) :
    readOptField WidgetCursor.countLens (WidgetCursor.codec.encode s) = some s.count ∧
    readOptField WidgetCursor.limitLens (WidgetCursor.codec.encode s) = some s.limit ∧
    readOptField WidgetCursor.flagsLens (WidgetCursor.codec.encode s) = some s.flags ∧
    readOptField WidgetCursor.tagLens (WidgetCursor.codec.encode s) = some s.tag ∧
    readOptField WidgetCursor.padLens (WidgetCursor.codec.encode s) = some s.pad := by
  have hdec :
      (do
        let count ← readOptField WidgetCursor.countLens (WidgetCursor.codec.encode s)
        let limit ← readOptField WidgetCursor.limitLens (WidgetCursor.codec.encode s)
        let flags ← readOptField WidgetCursor.flagsLens (WidgetCursor.codec.encode s)
        let tag ← readOptField WidgetCursor.tagLens (WidgetCursor.codec.encode s)
        let pad ← readOptField WidgetCursor.padLens (WidgetCursor.codec.encode s)
        some { count := count, limit := limit, flags := flags, tag := tag, pad := pad }) =
        some s :=
    WidgetCursor.codec.decode_encode s
  cases hc : readOptField WidgetCursor.countLens (WidgetCursor.codec.encode s) with
  | none => rw [hc] at hdec; simp at hdec
  | some c =>
    cases hl : readOptField WidgetCursor.limitLens (WidgetCursor.codec.encode s) with
    | none => rw [hc, hl] at hdec; simp at hdec
    | some l =>
      cases hf : readOptField WidgetCursor.flagsLens (WidgetCursor.codec.encode s) with
      | none => rw [hc, hl, hf] at hdec; simp at hdec
      | some f =>
        cases ht : readOptField WidgetCursor.tagLens (WidgetCursor.codec.encode s) with
        | none => rw [hc, hl, hf, ht] at hdec; simp at hdec
        | some t =>
          cases hp : readOptField WidgetCursor.padLens (WidgetCursor.codec.encode s) with
          | none => rw [hc, hl, hf, ht, hp] at hdec; simp at hdec
          | some p =>
            rw [hc, hl, hf, ht, hp] at hdec
            simp only [bind, Option.bind, Option.some.injEq] at hdec
            cases hdec
            exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem WidgetCursor.writeOptField_count (s : WidgetCursor) (v : BitVec 64) :
    writeOptField WidgetCursor.countLens (WidgetCursor.codec.encode s) v =
      WidgetCursor.codec.encode { s with count := v } := by
  dsimp only [WidgetCursor.codec]
  have h0 : (List.replicate 16 (none : Option (BitVec 8))).length = 16 := List.length_replicate
  have h1 : (writeOptField WidgetCursor.countLens _ s.count).length = 16 :=
    (writeOptField_length _ _ _ (by rw [h0]; decide)).trans h0
  have h2 : (writeOptField WidgetCursor.limitLens _ s.limit).length = 16 :=
    (writeOptField_length _ _ _ (by rw [h1]; decide)).trans h1
  have h3 : (writeOptField WidgetCursor.flagsLens _ s.flags).length = 16 :=
    (writeOptField_length _ _ _ (by rw [h2]; decide)).trans h2
  have h4 : (writeOptField WidgetCursor.tagLens _ s.tag).length = 16 :=
    (writeOptField_length _ _ _ (by rw [h3]; decide)).trans h3
  rw [writeOptField_comm_disjoint WidgetCursor.countLens WidgetCursor.padLens _ v s.pad
        (by rw [h4]; decide) (by rw [h4]; decide) WidgetCursor.count_pad_disjoint,
      writeOptField_comm_disjoint WidgetCursor.countLens WidgetCursor.tagLens _ v s.tag
        (by rw [h3]; decide) (by rw [h3]; decide) WidgetCursor.count_tag_disjoint,
      writeOptField_comm_disjoint WidgetCursor.countLens WidgetCursor.flagsLens _ v s.flags
        (by rw [h2]; decide) (by rw [h2]; decide) WidgetCursor.count_flags_disjoint,
      writeOptField_comm_disjoint WidgetCursor.countLens WidgetCursor.limitLens _ v s.limit
        (by rw [h1]; decide) (by rw [h1]; decide) WidgetCursor.count_limit_disjoint,
      writeOptField_writeOptField_same WidgetCursor.countLens _ s.count v (by rw [h0]; decide)]

private theorem WidgetCursor.writeOptField_flags (s : WidgetCursor) (v : BitVec 16) :
    writeOptField WidgetCursor.flagsLens (WidgetCursor.codec.encode s) v =
      WidgetCursor.codec.encode { s with flags := v } := by
  dsimp only [WidgetCursor.codec]
  have h0 : (List.replicate 16 (none : Option (BitVec 8))).length = 16 := List.length_replicate
  have h1 : (writeOptField WidgetCursor.countLens _ s.count).length = 16 :=
    (writeOptField_length _ _ _ (by rw [h0]; decide)).trans h0
  have h2 : (writeOptField WidgetCursor.limitLens _ s.limit).length = 16 :=
    (writeOptField_length _ _ _ (by rw [h1]; decide)).trans h1
  have h3 : (writeOptField WidgetCursor.flagsLens _ s.flags).length = 16 :=
    (writeOptField_length _ _ _ (by rw [h2]; decide)).trans h2
  have h4 : (writeOptField WidgetCursor.tagLens _ s.tag).length = 16 :=
    (writeOptField_length _ _ _ (by rw [h3]; decide)).trans h3
  rw [writeOptField_comm_disjoint WidgetCursor.flagsLens WidgetCursor.padLens _ v s.pad
        (by rw [h4]; decide) (by rw [h4]; decide) WidgetCursor.flags_pad_disjoint,
      writeOptField_comm_disjoint WidgetCursor.flagsLens WidgetCursor.tagLens _ v s.tag
        (by rw [h3]; decide) (by rw [h3]; decide) WidgetCursor.flags_tag_disjoint,
      writeOptField_writeOptField_same WidgetCursor.flagsLens _ s.flags v (by rw [h2]; decide)]

private theorem WidgetCursor.writeOptField_tag (s : WidgetCursor) (v : BitVec 8) :
    writeOptField WidgetCursor.tagLens (WidgetCursor.codec.encode s) v =
      WidgetCursor.codec.encode { s with tag := v } := by
  dsimp only [WidgetCursor.codec]
  have h0 : (List.replicate 16 (none : Option (BitVec 8))).length = 16 := List.length_replicate
  have h1 : (writeOptField WidgetCursor.countLens _ s.count).length = 16 :=
    (writeOptField_length _ _ _ (by rw [h0]; decide)).trans h0
  have h2 : (writeOptField WidgetCursor.limitLens _ s.limit).length = 16 :=
    (writeOptField_length _ _ _ (by rw [h1]; decide)).trans h1
  have h3 : (writeOptField WidgetCursor.flagsLens _ s.flags).length = 16 :=
    (writeOptField_length _ _ _ (by rw [h2]; decide)).trans h2
  have h4 : (writeOptField WidgetCursor.tagLens _ s.tag).length = 16 :=
    (writeOptField_length _ _ _ (by rw [h3]; decide)).trans h3
  rw [writeOptField_comm_disjoint WidgetCursor.tagLens WidgetCursor.padLens _ v s.pad
        (by rw [h4]; decide) (by rw [h4]; decide) WidgetCursor.tag_pad_disjoint,
      writeOptField_writeOptField_same WidgetCursor.tagLens _ s.tag v (by rw [h3]; decide)]

/-! ## 4. End-to-End Functional Correctness & `AtomSep.AbiCallOk` over `VDec.High.structOwn` -/

/-- Pure high-level functional model for `widget_cursor_step(cur, delta)`. -/
@[expose] def widgetCursorStepModel (s : WidgetCursor) (delta : BitVec 32) :
    BitVec 64 × WidgetCursor :=
  let next := s.count + delta.zeroExtend 64
  if next ≤ s.limit.zeroExtend 64 then
    (1#64, { s with count := next, flags := s.flags ||| 1#16, tag := s.tag + 1#8 })
  else
    (0#64, { s with flags := s.flags ||| 2#16 })

private theorem flags_or_trunc16 (f : BitVec 16) (k : BitVec 16) :
    (f.zeroExtend 32 ||| k.zeroExtend 32).truncate 16 = f ||| k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_or]
  have hf : f.toNat < 2 ^ 16 := f.isLt
  have hk : k.toNat < 2 ^ 16 := k.isLt
  have hlt : (f.toNat ||| k.toNat) < 2 ^ 16 := Nat.or_lt_two_pow hf hk
  rw [Nat.mod_eq_of_lt (by omega : f.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt hlt]

private theorem tag_add1_trunc8 (t : BitVec 8) :
    (t.zeroExtend 32 + 0x1#32).truncate 8 = t + 1#8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  have ht : t.toNat < 256 := t.isLt
  omega

/-- Proves `widget_cursor_stepHigh` against `widgetCursorStepModel` using only typed lenses and
    `VDec.High` framing laws (zero manual byte-offset arithmetic). -/
private theorem widget_cursor_step_high_spec (ro : List ReadRegion) (cur delta : BitVec 64)
    (s : WidgetCursor) :
    widget_cursor_stepHigh ro cur delta [(cur, WidgetCursor.codec.encode s)] =
      let res := widgetCursorStepModel s (delta.truncate 32)
      some (res.1, [(cur, WidgetCursor.codec.encode res.2)]) := by
  have hlen : (WidgetCursor.codec.encode s).length = 16 := WidgetCursor.codec.encode_len s
  have hreads := WidgetCursor.readFields_encode s
  have hrc : readFieldRW WidgetCursor.countLens ro [(cur, WidgetCursor.codec.encode s)] cur =
      some s.count := by
    rw [readFieldRW_head WidgetCursor.countLens ro cur _ [] (by rw [hlen]; decide) (by decide)]
    exact hreads.1
  have hrl : readFieldRW WidgetCursor.limitLens ro [(cur, WidgetCursor.codec.encode s)] cur =
      some s.limit := by
    rw [readFieldRW_head WidgetCursor.limitLens ro cur _ [] (by rw [hlen]; decide) (by decide)]
    exact hreads.2.1
  have hrf : readFieldRW WidgetCursor.flagsLens ro [(cur, WidgetCursor.codec.encode s)] cur =
      some s.flags := by
    rw [readFieldRW_head WidgetCursor.flagsLens ro cur _ [] (by rw [hlen]; decide) (by decide)]
    exact hreads.2.2.1
  have hrt : readFieldRW WidgetCursor.tagLens ro [(cur, WidgetCursor.codec.encode s)] cur =
      some s.tag := by
    rw [readFieldRW_head WidgetCursor.tagLens ro cur _ [] (by rw [hlen]; decide) (by decide)]
    exact hreads.2.2.2.1
  dsimp only [widget_cursor_stepHigh, widget_cursor_stepHighBlk0, widgetCursorStepModel,
    bind, Option.bind]
  rw [hrc]; dsimp only
  rw [hrl]; dsimp only
  let next := s.count + (delta.truncate 32).zeroExtend 64
  by_cases hle : next ≤ s.limit.zeroExtend 64
  · simp only [next] at hle
    simp only [hle, ↓reduceIte, widget_cursor_stepHighBlk2, bind, Option.bind]
    rw [hrf]; dsimp only
    rw [hrt]; dsimp only
    let s1 : WidgetCursor := { s with count := next }
    let s2 : WidgetCursor := { s1 with flags := s.flags ||| 1#16 }
    let s3 : WidgetCursor := { s2 with tag := s.tag + 1#8 }
    have hw1 : writeFieldRW WidgetCursor.countLens [(cur, WidgetCursor.codec.encode s)] cur next =
        some [(cur, WidgetCursor.codec.encode s1)] := by
      rw [writeFieldRW_head WidgetCursor.countLens cur _ [] next (by rw [hlen]; decide) (by decide),
          WidgetCursor.writeOptField_count]
    have hlen1 : (WidgetCursor.codec.encode s1).length = 16 := WidgetCursor.codec.encode_len s1
    have hw2 : writeFieldRW WidgetCursor.flagsLens [(cur, WidgetCursor.codec.encode s1)] cur
          ((s.flags.zeroExtend 32 ||| 0x1#32).truncate 16) =
        some [(cur, WidgetCursor.codec.encode s2)] := by
      rw [show (0x1#32 : BitVec 32) = (1#16).zeroExtend 32 from rfl, flags_or_trunc16]
      rw [writeFieldRW_head WidgetCursor.flagsLens cur _ [] _ (by rw [hlen1]; decide) (by decide),
          WidgetCursor.writeOptField_flags]
    have hlen2 : (WidgetCursor.codec.encode s2).length = 16 := WidgetCursor.codec.encode_len s2
    have hw3 : writeFieldRW WidgetCursor.tagLens [(cur, WidgetCursor.codec.encode s2)] cur
          ((s.tag.zeroExtend 32 + 0x1#32).truncate 8) =
        some [(cur, WidgetCursor.codec.encode s3)] := by
      rw [tag_add1_trunc8]
      rw [writeFieldRW_head WidgetCursor.tagLens cur _ [] _ (by rw [hlen2]; decide) (by decide),
          WidgetCursor.writeOptField_tag]
    rw [hw1]; dsimp only
    rw [hw2]; dsimp only
    rw [hw3]
    rfl
  · simp only [next] at hle
    simp only [hle, ↓reduceIte, widget_cursor_stepHighBlk1, bind, Option.bind]
    rw [hrf]; dsimp only
    let s1 : WidgetCursor := { s with flags := s.flags ||| 2#16 }
    have hw1 : writeFieldRW WidgetCursor.flagsLens [(cur, WidgetCursor.codec.encode s)] cur
          ((s.flags.zeroExtend 32 ||| 0x2#32).truncate 16) =
        some [(cur, WidgetCursor.codec.encode s1)] := by
      rw [show (0x2#32 : BitVec 32) = (2#16).zeroExtend 32 from rfl, flags_or_trunc16]
      rw [writeFieldRW_head WidgetCursor.flagsLens cur _ [] _ (by rw [hlen]; decide) (by decide),
          WidgetCursor.writeOptField_flags]
    rw [hw1]
    rfl

/-- Separation-logic ABI specification for `widget_cursor_step(cur, delta)` expressed directly
    over `VDec.High.structOwn WidgetCursor.codec`. -/
@[expose] def widgetCursorStepSpec (s : WidgetCursor) : AbiSpec where
  stackNeed := 0
  pre := fun rb => VDec.High.structOwn WidgetCursor.codec rb.x0 s
  post := fun rb rb' =>
    let res := widgetCursorStepModel s (rb.x1.truncate 32)
    ⌜rb'.x0 = res.1⌝ ∗ VDec.High.structOwn WidgetCursor.codec rb.x0 res.2

/-- End-to-end `AtomSep.AbiCallOk` for the real compiled `widget_cursor_step` binary over
    `VDec.High.structOwn WidgetCursor.codec`. -/
theorem widget_cursor_step_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (s : WidgetCursor)
    (hctx : ctx ⊢ CodeAtomLoaded widget_cursor_stepAtom pl) :
    AbiCallOk onExit (pl.atomAddr widget_cursor_stepAtom.id) ctx (widgetCursorStepSpec s) := by
  refine abiCallOk_of_state_spec_conseq
    (preP := fun _ => True)
    (roOf := fun _ => [])
    (rwIn := fun rb => [(rb.x0, WidgetCursor.codec.encode s)])
    (retFn := fun rb => (widgetCursorStepModel s (rb.x1.truncate 32)).1)
    (rwOut := fun rb => [(rb.x0, WidgetCursor.codec.encode (widgetCursorStepModel s (rb.x1.truncate 32)).2)])
    (Nat.le_refl 0)
    (fun rb => by
      dsimp only [widgetCursorStepSpec, regionsOwn]
      sep_rw [structOwn_to_rwRegionsOwn_singleton WidgetCursor.codec rb.x0 s]
      sep_frame)
    (fun rb rb' => by
      dsimp only [widgetCursorStepSpec, regionsOwn]
      sep_rw [rwRegionsOwn_singleton_to_structOwn WidgetCursor.codec rb.x0
        (widgetCursorStepModel s (rb.x1.truncate 32)).2]
      sep_frame)
    ?_
  refine liftFnAtom_extractState_sound
    widget_cursor_stepAtom widget_cursor_stepMachCFG widget_cursor_stepHints
    widget_cursor_stepIR widget_cursor_stepStateProg 2
    (fun _ => True)
    (fun _ => [])
    (fun rb => [(rb.x0, WidgetCursor.codec.encode s)])
    (fun rb => (widgetCursorStepModel s (rb.x1.truncate 32)).1)
    (fun rb => [(rb.x0, WidgetCursor.codec.encode (widgetCursorStepModel s (rb.x1.truncate 32)).2)])
    hctx widget_cursor_step_decompiled widget_cursor_step_all64 rfl rfl rfl
    widget_cursor_step_extractState {}
    ?_
  intro rb _
  have hspec := widget_cursor_step_high_spec (sepRegionsToMem []) rb.x0 rb.x1 s
  rw [widget_cursor_stepHigh_eq_pure] at hspec
  exact widget_cursor_stepPure_eq_some _ _ _ _ _ hspec

/-! ## 5. Field Framing & `ByteSlice` / `U32Slice` / `U64Slice` Unit Tests -/

section FramingTests

theorem test_widgetCursor_write_read_same (ro : List ReadRegion) (base : BitVec 64)
    (s : WidgetCursor) (rest : List RWRegion) (newFlags : BitVec 16) :
    (writeFieldRW WidgetCursor.flagsLens ((base, WidgetCursor.codec.encode s) :: rest) base newFlags).bind
      (fun rw' => readFieldRW WidgetCursor.flagsLens ro rw' base) = some newFlags :=
  readFieldRW_writeFieldRW_head_same WidgetCursor.flagsLens ro base
    (WidgetCursor.codec.encode s) rest newFlags
    (by rw [WidgetCursor.codec.encode_len]; decide) (by decide)

theorem test_widgetCursor_write_read_disjoint (ro : List ReadRegion) (base : BitVec 64)
    (s : WidgetCursor) (rest : List RWRegion) (newCount : BitVec 64) :
    (writeFieldRW WidgetCursor.countLens ((base, WidgetCursor.codec.encode s) :: rest) base newCount).bind
      (fun rw' => readFieldRW WidgetCursor.limitLens ro rw' base) =
      readFieldRW WidgetCursor.limitLens ro ((base, WidgetCursor.codec.encode s) :: rest) base :=
  readFieldRW_writeFieldRW_head_disjoint WidgetCursor.countLens WidgetCursor.limitLens ro base
    (WidgetCursor.codec.encode s) rest newCount
    (by rw [WidgetCursor.codec.encode_len]; decide) (by decide)
    (by rw [WidgetCursor.codec.encode_len]; decide) (by decide)
    WidgetCursor.count_limit_disjoint

theorem test_widgetCursor_write_preserves_other (ro : List ReadRegion) (b1 b2 : BitVec 64)
    (s : WidgetCursor) (rest : List RWRegion) (newTag : BitVec 8)
    (hmiss : ¬ ((b2 + BitVec.ofNat 64 WidgetCursor.countLens.off - b1).toNat +
      WidgetCursor.countLens.width.bytes ≤ (WidgetCursor.codec.encode s).length)) :
    (writeFieldRW WidgetCursor.tagLens ((b1, WidgetCursor.codec.encode s) :: rest) b1 newTag).bind
      (fun rw' => readFieldRW WidgetCursor.countLens ro rw' b2) =
      readFieldRW WidgetCursor.countLens ro ((b1, WidgetCursor.codec.encode s) :: rest) b2 :=
  readFieldRW_writeFieldRW_head_preserves_other WidgetCursor.tagLens WidgetCursor.countLens ro
    b1 (WidgetCursor.codec.encode s) rest b2 newTag
    (by rw [WidgetCursor.codec.encode_len]; decide) (by decide) hmiss

theorem test_byteSlice_framing (ro : List ReadRegion) (sl : VDec.High.ByteSlice)
    (obs : List (Option (BitVec 8))) (rest : List RWRegion) (i j : Nat) (v : BitVec 8)
    (hi : i + 1 ≤ obs.length) (hioff : i < 2 ^ 64)
    (hj : j + 1 ≤ obs.length) (hjoff : j < 2 ^ 64) (hne : i ≠ j) :
    (sl.byteLen = sl.len) ∧
    ((writeElem8RW ((sl.base, obs) :: rest) sl.base i v).bind (readElem8RW ro · sl.base i) = some v) ∧
    ((writeElem8RW ((sl.base, obs) :: rest) sl.base i v).bind (readElem8RW ro · sl.base j) =
      readElem8RW ro ((sl.base, obs) :: rest) sl.base j) :=
  ⟨rfl,
   readElem8RW_writeElem8RW_head_same ro sl.base obs rest i v hi hioff,
   readElem8RW_writeElem8RW_head_ne ro sl.base obs rest i j v hi hioff hj hjoff hne⟩

theorem test_u32Slice_framing (ro : List ReadRegion) (sl : U32Slice)
    (obs : List (Option (BitVec 8))) (rest : List RWRegion) (i j : Nat) (v : BitVec 32)
    (hi : 4 * i + 4 ≤ obs.length) (hioff : 4 * i < 2 ^ 64)
    (hj : 4 * j + 4 ≤ obs.length) (hjoff : 4 * j < 2 ^ 64) (hne : i ≠ j) :
    (sl.byteLen = 4 * sl.len) ∧
    ((writeElem32RW ((sl.base, obs) :: rest) sl.base i v).bind (readElem32RW ro · sl.base i) = some v) ∧
    ((writeElem32RW ((sl.base, obs) :: rest) sl.base i v).bind (readElem32RW ro · sl.base j) =
      readElem32RW ro ((sl.base, obs) :: rest) sl.base j) :=
  ⟨rfl,
   readElem32RW_writeElem32RW_head_same ro sl.base obs rest i v hi hioff,
   readElem32RW_writeElem32RW_head_ne ro sl.base obs rest i j v hi hioff hj hjoff hne⟩

theorem test_u64Slice_framing (ro : List ReadRegion) (sl : U64Slice)
    (obs : List (Option (BitVec 8))) (rest : List RWRegion) (i j : Nat) (v : BitVec 64)
    (hi : 8 * i + 8 ≤ obs.length) (hioff : 8 * i < 2 ^ 64)
    (hj : 8 * j + 8 ≤ obs.length) (hjoff : 8 * j < 2 ^ 64) (hne : i ≠ j) :
    (sl.byteLen = 8 * sl.len) ∧
    ((writeElem64RW ((sl.base, obs) :: rest) sl.base i v).bind (readElem64RW ro · sl.base i) = some v) ∧
    ((writeElem64RW ((sl.base, obs) :: rest) sl.base i v).bind (readElem64RW ro · sl.base j) =
      readElem64RW ro ((sl.base, obs) :: rest) sl.base j) :=
  ⟨rfl,
   readElem64RW_writeElem64RW_head_same ro sl.base obs rest i v hi hioff,
   readElem64RW_writeElem64RW_head_ne ro sl.base obs rest i j v hi hioff hj hjoff hne⟩

end FramingTests

/-! ## 6. `O(F)` 50-Field `StructSchema`, Linear `StructCodec`, `ArrayLens`, & Signed Lens Tests -/

section SchemaArraySignedTests

/-- 50-field mixed-width (`u64`/`u32`/`u16`/`u8`) struct schema (`160` bytes total). -/
@[expose] def schema50 : StructSchema where
  size := 160
  spans := [
    ⟨0, 8⟩,   ⟨8, 4⟩,   ⟨12, 2⟩,  ⟨14, 1⟩,  ⟨15, 1⟩,
    ⟨16, 8⟩,  ⟨24, 4⟩,  ⟨28, 2⟩,  ⟨30, 1⟩,  ⟨31, 1⟩,
    ⟨32, 8⟩,  ⟨40, 4⟩,  ⟨44, 2⟩,  ⟨46, 1⟩,  ⟨47, 1⟩,
    ⟨48, 8⟩,  ⟨56, 4⟩,  ⟨60, 2⟩,  ⟨62, 1⟩,  ⟨63, 1⟩,
    ⟨64, 8⟩,  ⟨72, 4⟩,  ⟨76, 2⟩,  ⟨78, 1⟩,  ⟨79, 1⟩,
    ⟨80, 8⟩,  ⟨88, 4⟩,  ⟨92, 2⟩,  ⟨94, 1⟩,  ⟨95, 1⟩,
    ⟨96, 8⟩,  ⟨104, 4⟩, ⟨108, 2⟩, ⟨110, 1⟩, ⟨111, 1⟩,
    ⟨112, 8⟩, ⟨120, 4⟩, ⟨124, 2⟩, ⟨126, 1⟩, ⟨127, 1⟩,
    ⟨128, 8⟩, ⟨136, 4⟩, ⟨140, 2⟩, ⟨142, 1⟩, ⟨143, 1⟩,
    ⟨144, 8⟩, ⟨152, 4⟩, ⟨156, 2⟩, ⟨158, 1⟩, ⟨159, 1⟩
  ]

/-- Single `O(F)` kernel check validating all 50 fields at once (replaces `1,225` pairwise proofs). -/
theorem schema50_ok : schema50.isSortedNonOverlapping = true := by
  decide +kernel

/-- Non-adjacent field framing on the 50-field schema: writing field 47 (`u16` at offset `156`)
    preserves reading field 3 (`u8` at offset `14`), and writing signed field 45 (`i64` at `144`)
    preserves reading signed field 6 (`i32` at `24`). -/
theorem test_schema50_readFieldRW_writeFieldRW_ne (ro : List ReadRegion) (base : BitVec 64)
    (obs : List (Option (BitVec 8))) (rest : List RWRegion)
    (v47 : BitVec 16) (v45 : Int64) (hlen : 160 ≤ obs.length) :
    ((writeFieldRW (FieldLens.u16 156) ((base, obs) :: rest) base v47).bind
      (fun rw' => readFieldRW (FieldLens.u8 14) ro rw' base) =
      readFieldRW (FieldLens.u8 14) ro ((base, obs) :: rest) base) ∧
    ((writeFieldRW (FieldLens.i64 144) ((base, obs) :: rest) base v45).bind
      (fun rw' => readFieldRW (FieldLens.i32 24) ro rw' base) =
      readFieldRW (FieldLens.i32 24) ro ((base, obs) :: rest) base) :=
  ⟨readFieldRW_writeFieldRW_of_schema_ne schema50 schema50_ok
      (FieldLens.u8 14) (FieldLens.u16 156) (i := 3) (j := 47)
      (by decide) (by decide) rfl rfl (by decide)
      ro base obs rest v47 hlen (by decide),
   readFieldRW_writeFieldRW_of_schema_ne schema50 schema50_ok
      (FieldLens.i32 24) (FieldLens.i64 144) (i := 6) (j := 45)
      (by decide) (by decide) rfl rfl (by decide)
      ro base obs rest v45 hlen (by decide)⟩

theorem test_schema50_within_and_disjoint :
    (schema50.spans[49]'(by decide)).off + (schema50.spans[49]'(by decide)).size ≤ schema50.size ∧
    (schema50.spans[0]'(by decide)).disjoint (schema50.spans[49]'(by decide)) = true :=
  ⟨StructSchema.within_of_lt schema50 schema50_ok (i := 49) (by decide),
   StructSchema.disjoint_of_ne schema50 schema50_ok (i := 0) (j := 49)
     (by decide) (by decide) (by decide)⟩

/-- Verifies the linear `O(F)` `StructSchema` + `StructCodec` (`writeOptPatches`) pattern
    generated by `tools/arm64-decompile --emit-lenses`. -/
structure PatchCounter where
  tag : BitVec 32
  flags : BitVec 32
  total : BitVec 64
  deriving DecidableEq, Repr, Inhabited

@[expose] def PatchCounter.tagLens : VDec.High.FieldLens (BitVec 32) :=
  VDec.High.FieldLens.u32 0
@[expose] def PatchCounter.flagsLens : VDec.High.FieldLens (BitVec 32) :=
  VDec.High.FieldLens.u32 4
@[expose] def PatchCounter.totalLens : VDec.High.FieldLens (BitVec 64) :=
  VDec.High.FieldLens.u64 8

@[expose] def PatchCounter.schema : VDec.High.StructSchema where
  size := 16
  spans := [
    PatchCounter.tagLens.span,
    PatchCounter.flagsLens.span,
    PatchCounter.totalLens.span
  ]

theorem PatchCounter.schema_ok : PatchCounter.schema.isSortedNonOverlapping = true := by
  decide +kernel

theorem PatchCounter.tag_flags_disjoint :
    PatchCounter.tagLens.span.disjoint PatchCounter.flagsLens.span = true :=
  VDec.High.StructSchema.disjoint_of_ne PatchCounter.schema PatchCounter.schema_ok
    (i := 0) (j := 1) (by decide) (by decide) (by decide)

@[expose] def PatchCounter.codec : VDec.High.StructCodec PatchCounter where
  size := 16
  decode := fun obs => do
    let tag ← VDec.High.readOptField PatchCounter.tagLens obs
    let flags ← VDec.High.readOptField PatchCounter.flagsLens obs
    let total ← VDec.High.readOptField PatchCounter.totalLens obs
    some { tag := tag, flags := flags, total := total }
  encode := fun s =>
    VDec.High.writeOptPatches (List.replicate 16 (none : Option (BitVec 8))) [
      VDec.High.FieldPatch.ofLens PatchCounter.tagLens s.tag,
      VDec.High.FieldPatch.ofLens PatchCounter.flagsLens s.flags,
      VDec.High.FieldPatch.ofLens PatchCounter.totalLens s.total
    ]
  encode_len := fun _ =>
    (VDec.High.writeOptPatches_length _ _ PatchCounter.schema PatchCounter.schema_ok rfl
      (by rw [List.length_replicate]; exact Nat.le_refl _)).trans List.length_replicate
  decode_encode := fun s => by
    let obs0 : List (Option (BitVec 8)) := List.replicate 16 none
    let ps : List VDec.High.FieldPatch := [
      VDec.High.FieldPatch.ofLens PatchCounter.tagLens s.tag,
      VDec.High.FieldPatch.ofLens PatchCounter.flagsLens s.flags,
      VDec.High.FieldPatch.ofLens PatchCounter.totalLens s.total
    ]
    have hlen0 : PatchCounter.schema.size ≤ obs0.length := by
      rw [List.length_replicate]; exact Nat.le_refl _
    have hps_len : ps.length = 3 := rfl
    have hr0 : VDec.High.readOptField PatchCounter.tagLens (VDec.High.writeOptPatches obs0 ps) = some s.tag :=
      VDec.High.readOptField_writeOptPatches_at obs0 ps PatchCounter.schema PatchCounter.schema_ok rfl hlen0
        PatchCounter.tagLens s.tag 0 (by rw [hps_len]; decide) rfl
    have hr1 : VDec.High.readOptField PatchCounter.flagsLens (VDec.High.writeOptPatches obs0 ps) = some s.flags :=
      VDec.High.readOptField_writeOptPatches_at obs0 ps PatchCounter.schema PatchCounter.schema_ok rfl hlen0
        PatchCounter.flagsLens s.flags 1 (by rw [hps_len]; decide) rfl
    have hr2 : VDec.High.readOptField PatchCounter.totalLens (VDec.High.writeOptPatches obs0 ps) = some s.total :=
      VDec.High.readOptField_writeOptPatches_at obs0 ps PatchCounter.schema PatchCounter.schema_ok rfl hlen0
        PatchCounter.totalLens s.total 2 (by rw [hps_len]; decide) rfl
    change (do
      let tag ← VDec.High.readOptField PatchCounter.tagLens (VDec.High.writeOptPatches obs0 ps)
      let flags ← VDec.High.readOptField PatchCounter.flagsLens (VDec.High.writeOptPatches obs0 ps)
      let total ← VDec.High.readOptField PatchCounter.totalLens (VDec.High.writeOptPatches obs0 ps)
      some { tag := tag, flags := flags, total := total }) = some s
    rw [hr0, hr1, hr2]
    rfl

/-- `ArrayLens` framing: same-index read-after-write, different-index preservation,
    bidirectional disjoint-field framing, and out-of-bounds `none`. -/
theorem test_arrayLens_framing (ro : List ReadRegion) (base : BitVec 64)
    (obs : List (Option (BitVec 8))) (rest : List RWRegion)
    (i j : Nat) (hi : i < 8) (hj : j < 8) (hne : i ≠ j)
    (v : BitVec 32) (hdr : BitVec 64) (hlen : 64 ≤ obs.length) :
    let arr := ArrayLens.u32 16 8
    let hdrLens := FieldLens.u64 0
    ((writeElemRW arr ((base, obs) :: rest) base i v).bind (readElemRW arr ro · base i) = some v) ∧
    ((writeElemRW arr ((base, obs) :: rest) base i v).bind (readElemRW arr ro · base j) =
      readElemRW arr ro ((base, obs) :: rest) base j) ∧
    ((writeFieldRW hdrLens ((base, obs) :: rest) base hdr).bind (readElemRW arr ro · base i) =
      readElemRW arr ro ((base, obs) :: rest) base i) ∧
    ((writeElemRW arr ((base, obs) :: rest) base i v).bind (fun rw' => readFieldRW hdrLens ro rw' base) =
      readFieldRW hdrLens ro ((base, obs) :: rest) base) ∧
    (readElemRW arr ro ((base, obs) :: rest) base 8 = none) :=
  ⟨readElemRW_writeElemRW_same (ArrayLens.u32 16 8) ro base obs rest v hi (by dsimp [ArrayLens.totalSpan, ArrayLens.u32]; omega) (by decide),
   readElemRW_writeElemRW_ne (ArrayLens.u32 16 8) ro base obs rest v hi hj hne (by dsimp [ArrayLens.totalSpan, ArrayLens.u32]; omega) (by decide),
   readElemRW_writeFieldRW_disjoint (ArrayLens.u32 16 8) (FieldLens.u64 0) ro base obs rest hdr hi
     (by dsimp [FieldLens.u64]; omega) (by decide)
     (by dsimp [ArrayLens.totalSpan, ArrayLens.u32]; omega) (by decide) (by decide),
   readFieldRW_writeElemRW_disjoint (ArrayLens.u32 16 8) (FieldLens.u64 0) ro base obs rest v hi
     (by dsimp [FieldLens.u64]; omega) (by decide)
     (by dsimp [ArrayLens.totalSpan, ArrayLens.u32]; omega) (by decide) (by decide),
   readElemRW_of_ge (ArrayLens.u32 16 8) ro ((base, obs) :: rest) base (Nat.le_refl 8)⟩

/-- Signed integer field lens (`i8`, `i16`, `i32`, `i64`) symbolic & negative-value round-trip tests. -/
theorem test_signed_lenses_roundtrip (ro : List ReadRegion) (base : BitVec 64)
    (obs : List (Option (BitVec 8))) (rest : List RWRegion)
    (v8 : Int8) (v16 : Int16) (v32 : Int32) (v64 : Int64)
    (hlen : 16 ≤ obs.length) :
    ((FieldLens.i8 0).decode ((FieldLens.i8 0).encode v8) = v8) ∧
    ((FieldLens.i16 2).decode ((FieldLens.i16 2).encode v16) = v16) ∧
    ((writeFieldRW (FieldLens.i32 4) ((base, obs) :: rest) base v32).bind
      (fun rw' => readFieldRW (FieldLens.i32 4) ro rw' base) = some v32) ∧
    ((writeFieldRW (FieldLens.i64 8) ((base, obs) :: rest) base v64).bind
      (fun rw' => readFieldRW (FieldLens.i64 8) ro rw' base) = some v64) :=
  ⟨FieldLens.i8_decode_encode 0 v8,
   FieldLens.i16_decode_encode 2 v16,
   readFieldRW_writeFieldRW_head_same (FieldLens.i32 4) ro base obs rest v32
     (by dsimp [FieldLens.i32]; omega) (by decide),
   readFieldRW_writeFieldRW_head_same (FieldLens.i64 8) ro base obs rest v64
     (by dsimp [FieldLens.i64]; omega) (by decide)⟩

theorem test_signed_lenses_negative_concrete :
    let l32 := FieldLens.i32 0
    let l64 := FieldLens.i64 0
    (l32.decode (l32.encode (-42 : Int32))).toInt = -42 ∧
    (l64.decode (l64.encode (-1000000000000 : Int64))).toInt = -1000000000000 := by
  constructor <;> decide

end SchemaArraySignedTests

/-! ## 7. Strict 3-Axiom Pinning -/

/-- info: 'VDec.Testing.Lens.widget_cursor_step_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widget_cursor_step_abi_ok

/-- info: 'VDec.Testing.Lens.test_schema50_readFieldRW_writeFieldRW_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms test_schema50_readFieldRW_writeFieldRW_ne

/-- info: 'VDec.Testing.Lens.test_arrayLens_framing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms test_arrayLens_framing

/-- info: 'VDec.Testing.Lens.test_signed_lenses_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms test_signed_lenses_roundtrip

end VDec.Testing.Lens
