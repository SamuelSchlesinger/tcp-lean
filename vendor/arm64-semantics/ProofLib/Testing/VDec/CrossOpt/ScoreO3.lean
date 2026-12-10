/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.Bridge
import ProofLib.VDec.Lift.FnCert

/-!
# `widget_score` (`clang -O3`, 39 insns, 8 blocks, unrolled DAG) Decompiled Fixture
-/

public section

set_option autoImplicit false

namespace VDec.Testing.CrossOpt

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

abbrev scoreO3CalleeSymLocs : List (Loc × SymVal) :=
  [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
   (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
   (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
   (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
   (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
   (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]

@[expose] def widget_score_o3Atom : CodeAtom := {
  id := ⟨"crossopt", 4⟩
  debugName := "widget_score_o3"
  align := 4
  bytes := [0x09#8, 0x08#8, 0x40#8, 0xb9#8, 0xe8#8, 0x3f#8, 0x99#8, 0x52#8,
            0x48#8, 0x73#8, 0xa7#8, 0x72#8, 0x3f#8, 0x01#8, 0x08#8, 0x6b#8,
            0x69#8, 0x00#8, 0x00#8, 0x54#8, 0xe0#8, 0x03#8, 0x1f#8, 0xaa#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x08#8, 0x18#8, 0x80#8, 0x79#8,
            0xeb#8, 0x97#8, 0x9e#8, 0x52#8, 0x0a#8, 0x85#8, 0x16#8, 0x51#8,
            0x7f#8, 0x21#8, 0x2a#8, 0x6b#8, 0x69#8, 0x00#8, 0x00#8, 0x54#8,
            0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
            0x0a#8, 0x00#8, 0x40#8, 0xf9#8, 0x0b#8, 0x38#8, 0x40#8, 0x39#8,
            0x49#8, 0x01#8, 0x09#8, 0xca#8, 0x0a#8, 0x3c#8, 0x40#8, 0x39#8,
            0x29#8, 0x35#8, 0x49#8, 0xca#8, 0x29#8, 0x01#8, 0x0b#8, 0x8b#8,
            0x29#8, 0x35#8, 0x49#8, 0xca#8, 0x69#8, 0x01#8, 0x09#8, 0x8b#8,
            0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x29#8, 0x35#8, 0x49#8, 0xca#8,
            0x69#8, 0x01#8, 0x09#8, 0x8b#8, 0x29#8, 0x09#8, 0x00#8, 0x91#8,
            0x29#8, 0x35#8, 0x49#8, 0xca#8, 0x69#8, 0x01#8, 0x09#8, 0x8b#8,
            0x29#8, 0x0d#8, 0x00#8, 0x91#8, 0x8a#8, 0x00#8, 0x00#8, 0x37#8,
            0xca#8, 0x00#8, 0x08#8, 0x37#8, 0x20#8, 0x1d#8, 0x00#8, 0x91#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x08#8, 0x0d#8, 0x49#8, 0x8b#8,
            0x00#8, 0x81#8, 0x16#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
            0x48#8, 0x4b#8, 0x8b#8, 0x52#8, 0x00#8, 0x15#8, 0x49#8, 0xca#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}


/-! ### `widget_score` (`clang -O3`, unrolled acyclic DAG) Decompilation & Pure Extraction -/

private def widget_score_o3_blkBytes_0 : List (BitVec 8) :=
  [0x09#8, 0x08#8, 0x40#8, 0xb9#8, 0xe8#8, 0x3f#8, 0x99#8, 0x52#8,
   0x48#8, 0x73#8, 0xa7#8, 0x72#8, 0x3f#8, 0x01#8, 0x08#8, 0x6b#8,
   0x69#8, 0x00#8, 0x00#8, 0x54#8]
@[expose] def widget_score_o3_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xc9ff#16 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 8#5) 0x3b9a#16 16 },
      { inst := .addSubShift .W32 .SUBS .xzr (.gpr 9#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LS 0xc#64 } }

private def widget_score_o3_blkBytes_1 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
@[expose] def widget_score_o3_blk_1 : FnMachBlock :=
  { startOff := 20,
    insts := [{ inst := .logicalShift .W64 .ORR (.gpr 0#5) .xzr .xzr .LSL 0 }],
    term := some { inst := .ret (.gpr 30#5) } }

private def widget_score_o3_blkBytes_2 : List (BitVec 8) :=
  [0x08#8, 0x18#8, 0x80#8, 0x79#8, 0xeb#8, 0x97#8, 0x9e#8, 0x52#8,
   0x0a#8, 0x85#8, 0x16#8, 0x51#8, 0x7f#8, 0x21#8, 0x2a#8, 0x6b#8,
   0x69#8, 0x00#8, 0x00#8, 0x54#8]
@[expose] def widget_score_o3_blk_2 : FnMachBlock :=
  { startOff := 28,
    insts := [
      { inst := .ldr .W64 .H16 true (.gpr 8#5) (.Offset (.gpr 0#5) 0xc#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 11#5) 0xf4bf#16 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 8#5) 1441#12 false },
      { inst := .addSubExt .W32 .SUBS .xzr (.gpr 11#5) (.gpr 10#5) .UXTH 0 }
    ],
    term := some { inst := .bCond .LS 0xc#64 } }

private def widget_score_o3_blkBytes_3 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
@[expose] def widget_score_o3_blk_3 : FnMachBlock :=
  { startOff := 48,
    insts := [{ inst := .logicalShift .W64 .ORR (.gpr 0#5) .xzr .xzr .LSL 0 }],
    term := some { inst := .ret (.gpr 30#5) } }

private def widget_score_o3_blkBytes_4 : List (BitVec 8) :=
  [0x0a#8, 0x00#8, 0x40#8, 0xf9#8, 0x0b#8, 0x38#8, 0x40#8, 0x39#8,
   0x49#8, 0x01#8, 0x09#8, 0xca#8, 0x0a#8, 0x3c#8, 0x40#8, 0x39#8,
   0x29#8, 0x35#8, 0x49#8, 0xca#8, 0x29#8, 0x01#8, 0x0b#8, 0x8b#8,
   0x29#8, 0x35#8, 0x49#8, 0xca#8, 0x69#8, 0x01#8, 0x09#8, 0x8b#8,
   0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x29#8, 0x35#8, 0x49#8, 0xca#8,
   0x69#8, 0x01#8, 0x09#8, 0x8b#8, 0x29#8, 0x09#8, 0x00#8, 0x91#8,
   0x29#8, 0x35#8, 0x49#8, 0xca#8, 0x69#8, 0x01#8, 0x09#8, 0x8b#8,
   0x29#8, 0x0d#8, 0x00#8, 0x91#8, 0x8a#8, 0x00#8, 0x00#8, 0x37#8]
@[expose] def widget_score_o3_blk_4 : FnMachBlock :=
  { startOff := 56,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.Offset (.gpr 0#5) 0xe#64) },
      { inst := .logicalShift .W64 .EOR (.gpr 9#5) (.gpr 10#5) (.gpr 9#5) .LSL 0 },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.Offset (.gpr 0#5) 0xf#64) },
      { inst := .logicalShift .W64 .EOR (.gpr 9#5) (.gpr 9#5) (.gpr 9#5) .LSR 13 },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 11#5) .LSL 0 },
      { inst := .logicalShift .W64 .EOR (.gpr 9#5) (.gpr 9#5) (.gpr 9#5) .LSR 13 },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 11#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .logicalShift .W64 .EOR (.gpr 9#5) (.gpr 9#5) (.gpr 9#5) .LSR 13 },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 11#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 2#12 false },
      { inst := .logicalShift .W64 .EOR (.gpr 9#5) (.gpr 9#5) (.gpr 9#5) .LSR 13 },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 11#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 3#12 false }
    ],
    term := some { inst := .tbz .W32 true (.gpr 10#5) 0 0x10#64 } }

private def widget_score_o3_blkBytes_5 : List (BitVec 8) :=
  [0xca#8, 0x00#8, 0x08#8, 0x37#8]
@[expose] def widget_score_o3_blk_5 : FnMachBlock :=
  { startOff := 120, insts := [], term := some { inst := .tbz .W32 true (.gpr 10#5) 1 0x18#64 } }

private def widget_score_o3_blkBytes_6 : List (BitVec 8) :=
  [0x20#8, 0x1d#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
@[expose] def widget_score_o3_blk_6 : FnMachBlock :=
  { startOff := 124,
    insts := [{ inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 9#5) 7#12 false }],
    term := some { inst := .ret (.gpr 30#5) } }

private def widget_score_o3_blkBytes_7 : List (BitVec 8) :=
  [0x08#8, 0x0d#8, 0x49#8, 0x8b#8, 0x00#8, 0x81#8, 0x16#8, 0x91#8,
   0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
@[expose] def widget_score_o3_blk_7 : FnMachBlock :=
  { startOff := 132,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LSR 3 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 1440#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def widget_score_o3_blkBytes_8 : List (BitVec 8) :=
  [0x48#8, 0x4b#8, 0x8b#8, 0x52#8, 0x00#8, 0x15#8, 0x49#8, 0xca#8,
   0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
@[expose] def widget_score_o3_blk_8 : FnMachBlock :=
  { startOff := 144,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x5a5a#16 0 },
      { inst := .logicalShift .W64 .EOR (.gpr 0#5) (.gpr 8#5) (.gpr 9#5) .LSR 5 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def widget_score_o3MachCFG : FnMachCFG :=
  { entry := 0, symSigs := [],
    blocks := [widget_score_o3_blk_0, widget_score_o3_blk_1, widget_score_o3_blk_2,
               widget_score_o3_blk_3, widget_score_o3_blk_4, widget_score_o3_blk_5,
               widget_score_o3_blk_6, widget_score_o3_blk_7, widget_score_o3_blk_8] }

@[expose] def widget_score_o3Hints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0, symLocs := scoreO3CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := scoreO3CalleeSymLocs, ssaLocs := [], hasFlags := false },
      { spOff := 0, symLocs := scoreO3CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := scoreO3CalleeSymLocs, ssaLocs := [], hasFlags := false },
      { spOff := 0, symLocs := scoreO3CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := scoreO3CalleeSymLocs, ssaLocs := [(.gpr 10#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := scoreO3CalleeSymLocs, ssaLocs := [(.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := scoreO3CalleeSymLocs, ssaLocs := [(.gpr 8#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := scoreO3CalleeSymLocs, ssaLocs := [(.gpr 9#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

abbrev widget_score_o3_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [.pure (.const64 0x8#64) [], .pure .add64 [1, 0], .load .W32 false false 0,
            .pure (.const32 0xc9ff#32) [], .pure (.const32 0xffff#32) [], .pure .and32 [1, 0],
            .pure (.const32 0x3b9a0000#32) [], .pure .or32 [1, 0], .pure .sub32 [5, 0],
            .pure .subFlags32 [6, 1], .pure .zext32to64 [7]],
    term := .condBr (.flags .LS 1) 2 [11, 0] 1 [] }
abbrev widget_score_o3_ir_1 : BasicBlock :=
  { params := [],
    ops := [.pure (.const64 0x0#64) [], .pure (.const64 0x0#64) [], .pure .or64 [1, 0]],
    term := .ret [0] }
abbrev widget_score_o3_ir_2 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [.pure (.const64 0xc#64) [], .pure .add64 [2, 0], .load .H16 true true 0,
            .pure (.const32 0xf4bf#32) [], .pure .trunc64to32 [1], .pure (.const32 0x5a1#32) [],
            .pure .sub32 [1, 0], .pure .zext16to32 [0], .pure .sub32 [4, 0],
            .pure .subFlags32 [5, 1]],
    term := .condBr (.flags .LS 0) 4 [11, 10, 7] 3 [] }
abbrev widget_score_o3_ir_3 : BasicBlock :=
  { params := [],
    ops := [.pure (.const64 0x0#64) [], .pure (.const64 0x0#64) [], .pure .or64 [1, 0]],
    term := .ret [0] }
abbrev widget_score_o3_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.load .X64 false true 2, .pure (.const64 0xe#64) [], .pure .add64 [4, 0],
            .load .B8 false false 0, .pure .xor64 [3, 5], .pure (.const64 0xf#64) [],
            .pure .add64 [8, 0], .load .B8 false false 0,
            .pure (.lsr64Imm 13) [3], .pure .xor64 [4, 0], .pure .zext32to64 [6], .pure .add64 [1, 0],
            .pure (.lsr64Imm 13) [0], .pure .xor64 [1, 0], .pure .zext32to64 [10], .pure .add64 [0, 1],
            .pure (.const64 0x1#64) [], .pure .add64 [1, 0],
            .pure (.lsr64Imm 13) [0], .pure .xor64 [1, 0], .pure .zext32to64 [16], .pure .add64 [0, 1],
            .pure (.const64 0x2#64) [], .pure .add64 [1, 0],
            .pure (.lsr64Imm 13) [0], .pure .xor64 [1, 0], .pure .zext32to64 [22], .pure .add64 [0, 1],
            .pure (.const64 0x3#64) [], .pure .add64 [1, 0],
            .pure .zext32to64 [22], .pure .zext32to64 [23]],
    term := .condBr (.bitOne64 1 0) 7 [32, 2] 5 [0, 2] }
abbrev widget_score_o3_ir_5 : BasicBlock :=
  { params := [.i64, .i64], ops := [], term := .condBr (.bitOne64 1 1) 8 [0] 6 [0] }
abbrev widget_score_o3_ir_6 : BasicBlock :=
  { params := [.i64],
    ops := [.pure (.const64 0x7#64) [], .pure .add64 [1, 0]],
    term := .ret [0] }
abbrev widget_score_o3_ir_7 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [.pure (.lsr64Imm 3) [0], .pure .add64 [2, 0], .pure (.const64 0x5a0#64) [], .pure .add64 [1, 0]],
    term := .ret [0] }
abbrev widget_score_o3_ir_8 : BasicBlock :=
  { params := [.i64],
    ops := [.pure (.const32 0x5a5a#32) [], .pure .zext32to64 [0], .pure (.lsr64Imm 5) [2], .pure .xor64 [1, 0]],
    term := .ret [0] }

@[expose] def widget_score_o3IR : IRFn :=
  { name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := [],
    blocks := [widget_score_o3_ir_0, widget_score_o3_ir_1, widget_score_o3_ir_2,
               widget_score_o3_ir_3, widget_score_o3_ir_4, widget_score_o3_ir_5,
               widget_score_o3_ir_6, widget_score_o3_ir_7, widget_score_o3_ir_8] }

private def widget_score_o3BlockOffs : List Nat := [0, 20, 28, 48, 56, 120, 124, 132, 144]
private def widget_score_o3Chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], widget_score_o3_blkBytes_0), ([], widget_score_o3_blkBytes_1),
   ([], widget_score_o3_blkBytes_2), ([], widget_score_o3_blkBytes_3),
   ([], widget_score_o3_blkBytes_4), ([], widget_score_o3_blkBytes_5),
   ([], widget_score_o3_blkBytes_6), ([], widget_score_o3_blkBytes_7),
   ([], widget_score_o3_blkBytes_8)]
private def widget_score_o3Tail : List (BitVec 8) := []

private theorem widget_score_o3_meta_ok :
    checkFnCertMeta widget_score_o3Atom widget_score_o3MachCFG widget_score_o3Hints
      widget_score_o3IR widget_score_o3Chunks widget_score_o3Tail
      widget_score_o3BlockOffs = true := by decide +kernel
private theorem widget_score_o3_blk0_mach :
    checkFnMachBlockBytes widget_score_o3Atom.relocs widget_score_o3_blkBytes_0 widget_score_o3_blk_0 = true := by decide +kernel
private theorem widget_score_o3_blk0_lift :
    (liftFnBlockFast widget_score_o3BlockOffs widget_score_o3Hints 0 widget_score_o3_blk_0 == some widget_score_o3_ir_0) = true := by decide +kernel
private theorem widget_score_o3_blk1_mach :
    checkFnMachBlockBytes widget_score_o3Atom.relocs widget_score_o3_blkBytes_1 widget_score_o3_blk_1 = true := by decide +kernel
private theorem widget_score_o3_blk1_lift :
    (liftFnBlockFast widget_score_o3BlockOffs widget_score_o3Hints 1 widget_score_o3_blk_1 == some widget_score_o3_ir_1) = true := by decide +kernel
private theorem widget_score_o3_blk2_mach :
    checkFnMachBlockBytes widget_score_o3Atom.relocs widget_score_o3_blkBytes_2 widget_score_o3_blk_2 = true := by decide +kernel
private theorem widget_score_o3_blk2_lift :
    (liftFnBlockFast widget_score_o3BlockOffs widget_score_o3Hints 2 widget_score_o3_blk_2 == some widget_score_o3_ir_2) = true := by decide +kernel
private theorem widget_score_o3_blk3_mach :
    checkFnMachBlockBytes widget_score_o3Atom.relocs widget_score_o3_blkBytes_3 widget_score_o3_blk_3 = true := by decide +kernel
private theorem widget_score_o3_blk3_lift :
    (liftFnBlockFast widget_score_o3BlockOffs widget_score_o3Hints 3 widget_score_o3_blk_3 == some widget_score_o3_ir_3) = true := by decide +kernel
private theorem widget_score_o3_blk4_mach :
    checkFnMachBlockBytes widget_score_o3Atom.relocs widget_score_o3_blkBytes_4 widget_score_o3_blk_4 = true := by decide +kernel
private theorem widget_score_o3_blk4_lift :
    (liftFnBlockFast widget_score_o3BlockOffs widget_score_o3Hints 4 widget_score_o3_blk_4 == some widget_score_o3_ir_4) = true := by decide +kernel
private theorem widget_score_o3_blk5_mach :
    checkFnMachBlockBytes widget_score_o3Atom.relocs widget_score_o3_blkBytes_5 widget_score_o3_blk_5 = true := by decide +kernel
private theorem widget_score_o3_blk5_lift :
    (liftFnBlockFast widget_score_o3BlockOffs widget_score_o3Hints 5 widget_score_o3_blk_5 == some widget_score_o3_ir_5) = true := by decide +kernel
private theorem widget_score_o3_blk6_mach :
    checkFnMachBlockBytes widget_score_o3Atom.relocs widget_score_o3_blkBytes_6 widget_score_o3_blk_6 = true := by decide +kernel
private theorem widget_score_o3_blk6_lift :
    (liftFnBlockFast widget_score_o3BlockOffs widget_score_o3Hints 6 widget_score_o3_blk_6 == some widget_score_o3_ir_6) = true := by decide +kernel
private theorem widget_score_o3_blk7_mach :
    checkFnMachBlockBytes widget_score_o3Atom.relocs widget_score_o3_blkBytes_7 widget_score_o3_blk_7 = true := by decide +kernel
private theorem widget_score_o3_blk7_lift :
    (liftFnBlockFast widget_score_o3BlockOffs widget_score_o3Hints 7 widget_score_o3_blk_7 == some widget_score_o3_ir_7) = true := by decide +kernel
private theorem widget_score_o3_blk8_mach :
    checkFnMachBlockBytes widget_score_o3Atom.relocs widget_score_o3_blkBytes_8 widget_score_o3_blk_8 = true := by decide +kernel
private theorem widget_score_o3_blk8_lift :
    (liftFnBlockFast widget_score_o3BlockOffs widget_score_o3Hints 8 widget_score_o3_blk_8 == some widget_score_o3_ir_8) = true := by decide +kernel

theorem widget_score_o3_decompiled :
    checkFnDecompiled widget_score_o3Atom widget_score_o3MachCFG widget_score_o3Hints widget_score_o3IR = true :=
  checkFnDecompiled_of_perBlock widget_score_o3Chunks widget_score_o3Tail widget_score_o3BlockOffs widget_score_o3_meta_ok
    (.cons widget_score_o3_blk0_mach (.cons widget_score_o3_blk1_mach (.cons widget_score_o3_blk2_mach (.cons widget_score_o3_blk3_mach (.cons widget_score_o3_blk4_mach (.cons widget_score_o3_blk5_mach (.cons widget_score_o3_blk6_mach (.cons widget_score_o3_blk7_mach (.cons widget_score_o3_blk8_mach .nil)))))))))
    (.cons widget_score_o3_blk0_lift (.cons widget_score_o3_blk1_lift (.cons widget_score_o3_blk2_lift (.cons widget_score_o3_blk3_lift (.cons widget_score_o3_blk4_lift (.cons widget_score_o3_blk5_lift (.cons widget_score_o3_blk6_lift (.cons widget_score_o3_blk7_lift (.cons widget_score_o3_blk8_lift .nil)))))))))

theorem widget_score_o3_all64 : widget_score_o3Hints.allBlockIn64 = true := by decide +kernel

@[expose] def widget_score_o3PureBlk1 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) : Option (BitVec 64) :=
  some (0x0#64 ||| 0x0#64)
@[expose] def widget_score_o3PureBlk3 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) : Option (BitVec 64) :=
  some (0x0#64 ||| 0x0#64)
@[expose] def widget_score_o3PureBlk6 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) : Option (BitVec 64) :=
  some (p0 + 0x7#64)
@[expose] def widget_score_o3PureBlk7 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 p1 : BitVec 64) : Option (BitVec 64) :=
  some ((p0 + (p1 >>> 3)) + 0x5a0#64)
@[expose] def widget_score_o3PureBlk8 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) : Option (BitVec 64) :=
  some ((0x5a5a#32).zeroExtend 64 ^^^ (p0 >>> 5))
@[expose] def widget_score_o3PureBlk5 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 p1 : BitVec 64) : Option (BitVec 64) :=
  if p0.getLsbD 1 then
    widget_score_o3PureBlk8 symAddr mem p1
  else
    widget_score_o3PureBlk6 symAddr mem p1
@[expose] def widget_score_o3PureBlk4 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 p1 p2 : BitVec 64) : Option (BitVec 64) := do
  let bs3 ← readMemRegions mem p0 .X64
  let v3 : BitVec 64 := Arm64.word64OfBytesLE bs3 0
  let bs6 ← readMemRegions mem (p0 + 0xe#64) .B8
  let v6 : BitVec 32 := (bs6.headD 0#8).zeroExtend 32
  let v7 : BitVec 64 := v3 ^^^ p1
  let bs10 ← readMemRegions mem (p0 + 0xf#64) .B8
  let v10 : BitVec 32 := (bs10.headD 0#8).zeroExtend 32
  let v14 : BitVec 64 := (v7 ^^^ (v7 >>> 13)) + v6.zeroExtend 64
  let v20 : BitVec 64 := (v6.zeroExtend 64 + (v14 ^^^ (v14 >>> 13))) + 0x1#64
  let v26 : BitVec 64 := (v6.zeroExtend 64 + (v20 ^^^ (v20 >>> 13))) + 0x2#64
  let v32 : BitVec 64 := (v6.zeroExtend 64 + (v26 ^^^ (v26 >>> 13))) + 0x3#64
  let v33 : BitVec 64 := v10.zeroExtend 64
  if v33.getLsbD 0 then
    widget_score_o3PureBlk7 symAddr mem p2 v32
  else
    widget_score_o3PureBlk5 symAddr mem v33 v32
@[expose] def widget_score_o3PureBlk2 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 p1 : BitVec 64) : Option (BitVec 64) := do
  let bs4 ← readMemRegions mem (p0 + 0xc#64) .H16
  let v4 : BitVec 64 := (Arm64.word16OfBytesLE bs4 0).signExtend 64
  let v9 : BitVec 32 := ((v4.truncate 32 - 0x5a1#32).truncate 16).zeroExtend 32
  if Arm64.ConditionHolds .LS (subPState 0xf4bf#32 v9) then
    widget_score_o3PureBlk4 symAddr mem p0 p1 v4
  else
    widget_score_o3PureBlk3 symAddr mem
@[expose] def widget_score_o3PureBlk0 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) : Option (BitVec 64) := do
  let bs3 ← readMemRegions mem (p0 + 0x8#64) .W32
  let v3 : BitVec 32 := Arm64.word32OfBytesLE bs3 0
  let v8 : BitVec 32 := (0xc9ff#32 &&& 0xffff#32) ||| 0x3b9a0000#32
  if Arm64.ConditionHolds .LS (subPState v3 v8) then
    widget_score_o3PureBlk2 symAddr mem p0 (v3.zeroExtend 64)
  else
    widget_score_o3PureBlk1 symAddr mem

/-- Auto-extracted readable shallow view of Clang `-O3` `widget_score`. -/
@[expose] def widget_score_o3Pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (a0 : BitVec 64) : Option (BitVec 64) :=
  widget_score_o3PureBlk0 symAddr mem a0

theorem widget_score_o3_extractPure :
    extractPure widget_score_o3IR = some { fn := widget_score_o3IR, maxFuel := 9 } := by
  decide +kernel

private theorem widget_score_o3PureBlk1_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) :
    evalPureFuel widget_score_o3IR symAddr mem (fuel + 1) 1 [] =
      (widget_score_o3PureBlk1 symAddr mem).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := widget_score_o3_ir_1) rfl]
  dsimp only [widget_score_o3_ir_1, widget_score_o3PureBlk1]
  ir_pure_blk_ops; ir_pure_blk_ret

private theorem widget_score_o3PureBlk3_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) :
    evalPureFuel widget_score_o3IR symAddr mem (fuel + 1) 3 [] =
      (widget_score_o3PureBlk3 symAddr mem).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := widget_score_o3_ir_3) rfl]
  dsimp only [widget_score_o3_ir_3, widget_score_o3PureBlk3]
  ir_pure_blk_ops; ir_pure_blk_ret

private theorem widget_score_o3PureBlk6_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel widget_score_o3IR symAddr mem (fuel + 1) 6 [.i64 p0] =
      (widget_score_o3PureBlk6 symAddr mem p0).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := widget_score_o3_ir_6) rfl]
  dsimp only [widget_score_o3_ir_6, widget_score_o3PureBlk6]
  ir_pure_blk_ops; ir_pure_blk_ret

private theorem widget_score_o3PureBlk7_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 : BitVec 64) :
    evalPureFuel widget_score_o3IR symAddr mem (fuel + 1) 7 [.i64 p0, .i64 p1] =
      (widget_score_o3PureBlk7 symAddr mem p0 p1).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := widget_score_o3_ir_7) rfl]
  dsimp only [widget_score_o3_ir_7, widget_score_o3PureBlk7]
  ir_pure_blk_ops; ir_pure_blk_ret

private theorem widget_score_o3PureBlk8_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel widget_score_o3IR symAddr mem (fuel + 1) 8 [.i64 p0] =
      (widget_score_o3PureBlk8 symAddr mem p0).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := widget_score_o3_ir_8) rfl]
  dsimp only [widget_score_o3_ir_8, widget_score_o3PureBlk8]
  ir_pure_blk_ops; ir_pure_blk_ret

private theorem widget_score_o3PureBlk5_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 : BitVec 64) :
    evalPureFuel widget_score_o3IR symAddr mem (fuel + 2) 5 [.i64 p0, .i64 p1] =
      (widget_score_o3PureBlk5 symAddr mem p0 p1).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := widget_score_o3_ir_5) rfl]
  dsimp only [widget_score_o3_ir_5, widget_score_o3PureBlk5]
  ir_pure_blk_ops; ir_pure_blk_term
  refine ite_bool_congr_map _ _ _ _ ?_ ?_
  · exact widget_score_o3PureBlk8_eq symAddr mem fuel _
  · exact widget_score_o3PureBlk6_eq symAddr mem fuel _

private theorem widget_score_o3PureBlk4_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 p2 : BitVec 64) :
    evalPureFuel widget_score_o3IR symAddr mem (fuel + 3) 4 [.i64 p0, .i64 p1, .i64 p2] =
      (widget_score_o3PureBlk4 symAddr mem p0 p1 p2).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := widget_score_o3_ir_4) rfl]
  dsimp only [widget_score_o3_ir_4, widget_score_o3PureBlk4]
  ir_pure_blk_ops
  ir_pure_blk_load; ir_pure_blk_load; ir_pure_blk_load
  ir_pure_blk_term
  try rw [show 13 % 64 = 13 from rfl]
  refine ite_bool_congr_map _ _ _ _ ?_ ?_
  · exact widget_score_o3PureBlk7_eq symAddr mem (fuel + 1) _ _
  · exact widget_score_o3PureBlk5_eq symAddr mem fuel _ _

private theorem widget_score_o3PureBlk2_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 : BitVec 64) :
    evalPureFuel widget_score_o3IR symAddr mem (fuel + 4) 2 [.i64 p0, .i64 p1] =
      (widget_score_o3PureBlk2 symAddr mem p0 p1).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := widget_score_o3_ir_2) rfl]
  dsimp only [widget_score_o3_ir_2, widget_score_o3PureBlk2]
  ir_pure_blk_ops; ir_pure_blk_load; ir_pure_blk_term
  refine ite_bool_congr_map _ _ _ _ ?_ ?_
  · exact widget_score_o3PureBlk4_eq symAddr mem fuel _ _ _
  · exact widget_score_o3PureBlk3_eq symAddr mem (fuel + 2)

private theorem widget_score_o3PureBlk0_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel widget_score_o3IR symAddr mem (fuel + 5) 0 [.i64 p0] =
      (widget_score_o3PureBlk0 symAddr mem p0).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := widget_score_o3_ir_0) rfl]
  dsimp only [widget_score_o3_ir_0, widget_score_o3PureBlk0]
  ir_pure_blk_ops; ir_pure_blk_load; ir_pure_blk_term
  refine ite_bool_congr_map _ _ _ _ ?_ ?_
  · exact widget_score_o3PureBlk2_eq symAddr mem fuel _ _
  · exact widget_score_o3PureBlk1_eq symAddr mem (fuel + 3)

theorem widget_score_o3Pure_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (a0 : BitVec 64) :
    evalPure { fn := widget_score_o3IR, maxFuel := 9 } symAddr mem [.i64 a0] =
      (widget_score_o3Pure symAddr mem a0).map (fun r => [.i64 r]) :=
  widget_score_o3PureBlk0_eq symAddr mem 4 a0

theorem widget_score_o3Pure_eq_some (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (a0 : BitVec 64) {r : BitVec 64}
    (h : widget_score_o3Pure symAddr mem a0 = some r) :
    evalPure { fn := widget_score_o3IR, maxFuel := 9 } symAddr mem [.i64 a0] = some [.i64 r] := by
  rw [widget_score_o3Pure_eq, h]; rfl


end VDec.Testing.CrossOpt
