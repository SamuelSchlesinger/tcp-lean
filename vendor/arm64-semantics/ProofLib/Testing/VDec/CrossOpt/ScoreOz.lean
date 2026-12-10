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
# `widget_score` (`clang -Oz`, 33 insns, 9 blocks, constant-4 rolled loop) Decompiled Fixture
-/

public section

set_option autoImplicit false

namespace VDec.Testing.CrossOpt

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

abbrev scoreOzCalleeSymLocs : List (Loc × SymVal) :=
  [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
   (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
   (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
   (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
   (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
   (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]

@[expose] def widget_score_ozAtom : CodeAtom := {
  id := ⟨"crossopt", 3⟩
  debugName := "widget_score_oz"
  align := 4
  bytes := [0x09#8, 0x08#8, 0x40#8, 0xb9#8, 0xe8#8, 0x3f#8, 0x99#8, 0x52#8,
            0x48#8, 0x73#8, 0xa7#8, 0x72#8, 0x3f#8, 0x01#8, 0x08#8, 0x6b#8,
            0xc8#8, 0x00#8, 0x00#8, 0x54#8, 0x08#8, 0x18#8, 0x80#8, 0x79#8,
            0xeb#8, 0x97#8, 0x9e#8, 0x52#8, 0x0a#8, 0x85#8, 0x16#8, 0x51#8,
            0x7f#8, 0x21#8, 0x2a#8, 0x6b#8, 0x69#8, 0x00#8, 0x00#8, 0x54#8,
            0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
            0x0b#8, 0x00#8, 0x40#8, 0xf9#8, 0x0a#8, 0x38#8, 0x40#8, 0x39#8,
            0x69#8, 0x01#8, 0x09#8, 0xca#8, 0x8b#8, 0x00#8, 0x80#8, 0x52#8,
            0xcb#8, 0x00#8, 0x00#8, 0xb4#8, 0x29#8, 0x35#8, 0x49#8, 0xca#8,
            0x6b#8, 0x05#8, 0x00#8, 0xd1#8, 0x49#8, 0x01#8, 0x09#8, 0x8b#8,
            0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0x8b#8, 0xff#8, 0xff#8, 0xb5#8,
            0x0a#8, 0x3c#8, 0x40#8, 0x39#8, 0x8a#8, 0x00#8, 0x00#8, 0x37#8,
            0xca#8, 0x00#8, 0x08#8, 0x37#8, 0x20#8, 0x1d#8, 0x00#8, 0x91#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x08#8, 0x0d#8, 0x49#8, 0x8b#8,
            0x00#8, 0x81#8, 0x16#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
            0x48#8, 0x4b#8, 0x8b#8, 0x52#8, 0x00#8, 0x15#8, 0x49#8, 0xca#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}


/-! ### `widget_score` (`clang -Oz`, rolled 4-iteration loop) Decompilation -/

private def widget_score_oz_blkBytes_0 : List (BitVec 8) :=
  [0x09#8, 0x08#8, 0x40#8, 0xb9#8, 0xe8#8, 0x3f#8, 0x99#8, 0x52#8,
   0x48#8, 0x73#8, 0xa7#8, 0x72#8, 0x3f#8, 0x01#8, 0x08#8, 0x6b#8,
   0xc8#8, 0x00#8, 0x00#8, 0x54#8]
@[expose] def widget_score_oz_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xc9ff#16 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 8#5) 0x3b9a#16 16 },
      { inst := .addSubShift .W32 .SUBS .xzr (.gpr 9#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .HI 0x18#64 } }

private def widget_score_oz_blkBytes_1 : List (BitVec 8) :=
  [0x08#8, 0x18#8, 0x80#8, 0x79#8, 0xeb#8, 0x97#8, 0x9e#8, 0x52#8,
   0x0a#8, 0x85#8, 0x16#8, 0x51#8, 0x7f#8, 0x21#8, 0x2a#8, 0x6b#8,
   0x69#8, 0x00#8, 0x00#8, 0x54#8]
@[expose] def widget_score_oz_blk_1 : FnMachBlock :=
  { startOff := 20,
    insts := [
      { inst := .ldr .W64 .H16 true (.gpr 8#5) (.Offset (.gpr 0#5) 0xc#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 11#5) 0xf4bf#16 0 },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 8#5) 1441#12 false },
      { inst := .addSubExt .W32 .SUBS .xzr (.gpr 11#5) (.gpr 10#5) .UXTH 0 }
    ],
    term := some { inst := .bCond .LS 0xc#64 } }

private def widget_score_oz_blkBytes_2 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
@[expose] def widget_score_oz_blk_2 : FnMachBlock :=
  { startOff := 40,
    insts := [{ inst := .logicalShift .W64 .ORR (.gpr 0#5) .xzr .xzr .LSL 0 }],
    term := some { inst := .ret (.gpr 30#5) } }

private def widget_score_oz_blkBytes_3 : List (BitVec 8) :=
  [0x0b#8, 0x00#8, 0x40#8, 0xf9#8, 0x0a#8, 0x38#8, 0x40#8, 0x39#8,
   0x69#8, 0x01#8, 0x09#8, 0xca#8, 0x8b#8, 0x00#8, 0x80#8, 0x52#8,
   0xcb#8, 0x00#8, 0x00#8, 0xb4#8]
@[expose] def widget_score_oz_blk_3 : FnMachBlock :=
  { startOff := 48,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.Offset (.gpr 0#5) 0xe#64) },
      { inst := .logicalShift .W64 .EOR (.gpr 9#5) (.gpr 11#5) (.gpr 9#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 11#5) 0x4#16 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 11#5) 0x18#64 } }

private def widget_score_oz_blkBytes_4 : List (BitVec 8) :=
  [0x29#8, 0x35#8, 0x49#8, 0xca#8, 0x6b#8, 0x05#8, 0x00#8, 0xd1#8,
   0x49#8, 0x01#8, 0x09#8, 0x8b#8, 0x4a#8, 0x05#8, 0x00#8, 0x91#8,
   0x8b#8, 0xff#8, 0xff#8, 0xb5#8]
@[expose] def widget_score_oz_blk_4 : FnMachBlock :=
  { startOff := 68,
    insts := [
      { inst := .logicalShift .W64 .EOR (.gpr 9#5) (.gpr 9#5) (.gpr 9#5) .LSR 13 },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 11#5) 1#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 10#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .cbz .W64 true (.gpr 11#5) 0xfffffffffffffff0#64 } }

private def widget_score_oz_blkBytes_5 : List (BitVec 8) :=
  [0x0a#8, 0x3c#8, 0x40#8, 0x39#8, 0x8a#8, 0x00#8, 0x00#8, 0x37#8]
@[expose] def widget_score_oz_blk_5 : FnMachBlock :=
  { startOff := 88,
    insts := [{ inst := .ldr .W32 .B8 false (.gpr 10#5) (.Offset (.gpr 0#5) 0xf#64) }],
    term := some { inst := .tbz .W32 true (.gpr 10#5) 0 0x10#64 } }

private def widget_score_oz_blkBytes_6 : List (BitVec 8) :=
  [0xca#8, 0x00#8, 0x08#8, 0x37#8]
@[expose] def widget_score_oz_blk_6 : FnMachBlock :=
  { startOff := 96, insts := [], term := some { inst := .tbz .W32 true (.gpr 10#5) 1 0x18#64 } }

private def widget_score_oz_blkBytes_7 : List (BitVec 8) :=
  [0x20#8, 0x1d#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
@[expose] def widget_score_oz_blk_7 : FnMachBlock :=
  { startOff := 100,
    insts := [{ inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 9#5) 7#12 false }],
    term := some { inst := .ret (.gpr 30#5) } }

private def widget_score_oz_blkBytes_8 : List (BitVec 8) :=
  [0x08#8, 0x0d#8, 0x49#8, 0x8b#8, 0x00#8, 0x81#8, 0x16#8, 0x91#8,
   0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
@[expose] def widget_score_oz_blk_8 : FnMachBlock :=
  { startOff := 108,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LSR 3 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 1440#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def widget_score_oz_blkBytes_9 : List (BitVec 8) :=
  [0x48#8, 0x4b#8, 0x8b#8, 0x52#8, 0x00#8, 0x15#8, 0x49#8, 0xca#8,
   0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
@[expose] def widget_score_oz_blk_9 : FnMachBlock :=
  { startOff := 120,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x5a5a#16 0 },
      { inst := .logicalShift .W64 .EOR (.gpr 0#5) (.gpr 8#5) (.gpr 9#5) .LSR 5 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def widget_score_ozMachCFG : FnMachCFG :=
  { entry := 0, symSigs := [],
    blocks := [widget_score_oz_blk_0, widget_score_oz_blk_1, widget_score_oz_blk_2,
               widget_score_oz_blk_3, widget_score_oz_blk_4, widget_score_oz_blk_5,
               widget_score_oz_blk_6, widget_score_oz_blk_7, widget_score_oz_blk_8,
               widget_score_oz_blk_9] }

@[expose] def widget_score_ozHints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0, symLocs := scoreOzCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := scoreOzCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := scoreOzCalleeSymLocs, ssaLocs := [], hasFlags := false },
      { spOff := 0, symLocs := scoreOzCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := scoreOzCalleeSymLocs, ssaLocs := [(.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := scoreOzCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := scoreOzCalleeSymLocs, ssaLocs := [(.gpr 10#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := scoreOzCalleeSymLocs, ssaLocs := [(.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := scoreOzCalleeSymLocs, ssaLocs := [(.gpr 8#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := scoreOzCalleeSymLocs, ssaLocs := [(.gpr 9#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

abbrev widget_score_oz_ir_0 : BasicBlock :=
  { params := [.i64],
    ops := [.pure (.const64 0x8#64) [], .pure .add64 [1, 0], .load .W32 false false 0,
            .pure (.const32 0xc9ff#32) [], .pure (.const32 0xffff#32) [], .pure .and32 [1, 0],
            .pure (.const32 0x3b9a0000#32) [], .pure .or32 [1, 0], .pure .sub32 [5, 0],
            .pure .subFlags32 [6, 1], .pure .zext32to64 [7]],
    term := .condBr (.flags .HI 1) 2 [] 1 [11, 0] }
abbrev widget_score_oz_ir_1 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [.pure (.const64 0xc#64) [], .pure .add64 [2, 0], .load .H16 true true 0,
            .pure (.const32 0xf4bf#32) [], .pure .trunc64to32 [1], .pure (.const32 0x5a1#32) [],
            .pure .sub32 [1, 0], .pure .zext16to32 [0], .pure .sub32 [4, 0],
            .pure .subFlags32 [5, 1]],
    term := .condBr (.flags .LS 0) 3 [11, 10, 7] 2 [] }
abbrev widget_score_oz_ir_2 : BasicBlock :=
  { params := [],
    ops := [.pure (.const64 0x0#64) [], .pure (.const64 0x0#64) [], .pure .or64 [1, 0]],
    term := .ret [0] }
abbrev widget_score_oz_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.load .X64 false true 2, .pure (.const64 0xe#64) [], .pure .add64 [4, 0],
            .load .B8 false false 0, .pure .xor64 [3, 5], .pure (.const32 0x4#32) [],
            .pure .zext32to64 [0], .pure .zext32to64 [1], .pure .zext32to64 [4]],
    term := .condBr (.eqZero64 2) 5 [11, 9, 4] 4 [4, 1, 0, 11, 9] }
abbrev widget_score_oz_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [.pure (.lsr64Imm 13) [4], .pure .xor64 [5, 0], .pure (.const64 0x1#64) [],
            .pure .sub64 [6, 0], .pure .add64 [6, 2], .pure (.const64 0x1#64) [],
            .pure .add64 [8, 0]],
    term := .condBr (.neZero64 3) 4 [2, 3, 0, 8, 7] 5 [8, 7, 2] }
abbrev widget_score_oz_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.pure (.const64 0xf#64) [], .pure .add64 [3, 0], .load .B8 false false 0,
            .pure .zext32to64 [0], .pure .zext32to64 [1]],
    term := .condBr (.bitOne64 1 0) 8 [6, 5] 6 [0, 5] }
abbrev widget_score_oz_ir_6 : BasicBlock :=
  { params := [.i64, .i64], ops := [], term := .condBr (.bitOne64 1 1) 9 [0] 7 [0] }
abbrev widget_score_oz_ir_7 : BasicBlock :=
  { params := [.i64],
    ops := [.pure (.const64 0x7#64) [], .pure .add64 [1, 0]],
    term := .ret [0] }
abbrev widget_score_oz_ir_8 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [.pure (.lsr64Imm 3) [0], .pure .add64 [2, 0], .pure (.const64 0x5a0#64) [], .pure .add64 [1, 0]],
    term := .ret [0] }
abbrev widget_score_oz_ir_9 : BasicBlock :=
  { params := [.i64],
    ops := [.pure (.const32 0x5a5a#32) [], .pure .zext32to64 [0], .pure (.lsr64Imm 5) [2], .pure .xor64 [1, 0]],
    term := .ret [0] }

/-- Decompiled `LowIR` for Clang `-Oz` `widget_score` (rolled 4-iteration loop). -/
@[expose] def widget_score_ozIR : IRFn :=
  { name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := [],
    blocks := [widget_score_oz_ir_0, widget_score_oz_ir_1, widget_score_oz_ir_2,
               widget_score_oz_ir_3, widget_score_oz_ir_4, widget_score_oz_ir_5,
               widget_score_oz_ir_6, widget_score_oz_ir_7, widget_score_oz_ir_8,
               widget_score_oz_ir_9] }

private def widget_score_ozBlockOffs : List Nat := [0, 20, 40, 48, 68, 88, 96, 100, 108, 120]
private def widget_score_ozChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], widget_score_oz_blkBytes_0), ([], widget_score_oz_blkBytes_1),
   ([], widget_score_oz_blkBytes_2), ([], widget_score_oz_blkBytes_3),
   ([], widget_score_oz_blkBytes_4), ([], widget_score_oz_blkBytes_5),
   ([], widget_score_oz_blkBytes_6), ([], widget_score_oz_blkBytes_7),
   ([], widget_score_oz_blkBytes_8), ([], widget_score_oz_blkBytes_9)]
private def widget_score_ozTail : List (BitVec 8) := []

private theorem widget_score_oz_meta_ok :
    checkFnCertMeta widget_score_ozAtom widget_score_ozMachCFG widget_score_ozHints
      widget_score_ozIR widget_score_ozChunks widget_score_ozTail
      widget_score_ozBlockOffs = true := by decide +kernel
private theorem widget_score_oz_blk0_mach :
    checkFnMachBlockBytes widget_score_ozAtom.relocs widget_score_oz_blkBytes_0 widget_score_oz_blk_0 = true := by decide +kernel
private theorem widget_score_oz_blk0_lift :
    (liftFnBlockFast widget_score_ozBlockOffs widget_score_ozHints 0 widget_score_oz_blk_0 == some widget_score_oz_ir_0) = true := by decide +kernel
private theorem widget_score_oz_blk1_mach :
    checkFnMachBlockBytes widget_score_ozAtom.relocs widget_score_oz_blkBytes_1 widget_score_oz_blk_1 = true := by decide +kernel
private theorem widget_score_oz_blk1_lift :
    (liftFnBlockFast widget_score_ozBlockOffs widget_score_ozHints 1 widget_score_oz_blk_1 == some widget_score_oz_ir_1) = true := by decide +kernel
private theorem widget_score_oz_blk2_mach :
    checkFnMachBlockBytes widget_score_ozAtom.relocs widget_score_oz_blkBytes_2 widget_score_oz_blk_2 = true := by decide +kernel
private theorem widget_score_oz_blk2_lift :
    (liftFnBlockFast widget_score_ozBlockOffs widget_score_ozHints 2 widget_score_oz_blk_2 == some widget_score_oz_ir_2) = true := by decide +kernel
private theorem widget_score_oz_blk3_mach :
    checkFnMachBlockBytes widget_score_ozAtom.relocs widget_score_oz_blkBytes_3 widget_score_oz_blk_3 = true := by decide +kernel
private theorem widget_score_oz_blk3_lift :
    (liftFnBlockFast widget_score_ozBlockOffs widget_score_ozHints 3 widget_score_oz_blk_3 == some widget_score_oz_ir_3) = true := by decide +kernel
private theorem widget_score_oz_blk4_mach :
    checkFnMachBlockBytes widget_score_ozAtom.relocs widget_score_oz_blkBytes_4 widget_score_oz_blk_4 = true := by decide +kernel
private theorem widget_score_oz_blk4_lift :
    (liftFnBlockFast widget_score_ozBlockOffs widget_score_ozHints 4 widget_score_oz_blk_4 == some widget_score_oz_ir_4) = true := by decide +kernel
private theorem widget_score_oz_blk5_mach :
    checkFnMachBlockBytes widget_score_ozAtom.relocs widget_score_oz_blkBytes_5 widget_score_oz_blk_5 = true := by decide +kernel
private theorem widget_score_oz_blk5_lift :
    (liftFnBlockFast widget_score_ozBlockOffs widget_score_ozHints 5 widget_score_oz_blk_5 == some widget_score_oz_ir_5) = true := by decide +kernel
private theorem widget_score_oz_blk6_mach :
    checkFnMachBlockBytes widget_score_ozAtom.relocs widget_score_oz_blkBytes_6 widget_score_oz_blk_6 = true := by decide +kernel
private theorem widget_score_oz_blk6_lift :
    (liftFnBlockFast widget_score_ozBlockOffs widget_score_ozHints 6 widget_score_oz_blk_6 == some widget_score_oz_ir_6) = true := by decide +kernel
private theorem widget_score_oz_blk7_mach :
    checkFnMachBlockBytes widget_score_ozAtom.relocs widget_score_oz_blkBytes_7 widget_score_oz_blk_7 = true := by decide +kernel
private theorem widget_score_oz_blk7_lift :
    (liftFnBlockFast widget_score_ozBlockOffs widget_score_ozHints 7 widget_score_oz_blk_7 == some widget_score_oz_ir_7) = true := by decide +kernel
private theorem widget_score_oz_blk8_mach :
    checkFnMachBlockBytes widget_score_ozAtom.relocs widget_score_oz_blkBytes_8 widget_score_oz_blk_8 = true := by decide +kernel
private theorem widget_score_oz_blk8_lift :
    (liftFnBlockFast widget_score_ozBlockOffs widget_score_ozHints 8 widget_score_oz_blk_8 == some widget_score_oz_ir_8) = true := by decide +kernel
private theorem widget_score_oz_blk9_mach :
    checkFnMachBlockBytes widget_score_ozAtom.relocs widget_score_oz_blkBytes_9 widget_score_oz_blk_9 = true := by decide +kernel
private theorem widget_score_oz_blk9_lift :
    (liftFnBlockFast widget_score_ozBlockOffs widget_score_ozHints 9 widget_score_oz_blk_9 == some widget_score_oz_ir_9) = true := by decide +kernel

theorem widget_score_oz_decompiled :
    checkFnDecompiled widget_score_ozAtom widget_score_ozMachCFG widget_score_ozHints widget_score_ozIR = true :=
  checkFnDecompiled_of_perBlock widget_score_ozChunks widget_score_ozTail widget_score_ozBlockOffs widget_score_oz_meta_ok
    (.cons widget_score_oz_blk0_mach (.cons widget_score_oz_blk1_mach (.cons widget_score_oz_blk2_mach (.cons widget_score_oz_blk3_mach (.cons widget_score_oz_blk4_mach (.cons widget_score_oz_blk5_mach (.cons widget_score_oz_blk6_mach (.cons widget_score_oz_blk7_mach (.cons widget_score_oz_blk8_mach (.cons widget_score_oz_blk9_mach .nil))))))))))
    (.cons widget_score_oz_blk0_lift (.cons widget_score_oz_blk1_lift (.cons widget_score_oz_blk2_lift (.cons widget_score_oz_blk3_lift (.cons widget_score_oz_blk4_lift (.cons widget_score_oz_blk5_lift (.cons widget_score_oz_blk6_lift (.cons widget_score_oz_blk7_lift (.cons widget_score_oz_blk8_lift (.cons widget_score_oz_blk9_lift .nil))))))))))

theorem widget_score_oz_all64 : widget_score_ozHints.allBlockIn64 = true := by decide +kernel


end VDec.Testing.CrossOpt
