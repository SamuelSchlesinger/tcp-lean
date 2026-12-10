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
# `widget_classify` (`clang -O1`, 26 insns, 10 blocks) Decompiled Fixture
-/

public section

set_option autoImplicit false

namespace VDec.Testing.CrossOpt

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

abbrev classifyO1CalleeSymLocs : List (Loc × SymVal) :=
  [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
   (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
   (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
   (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
   (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
   (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]

@[expose] def widget_classify_o1Atom : CodeAtom := {
  id := ⟨"crossopt", 1⟩
  debugName := "widget_classify_o1"
  align := 4
  bytes := [0x1f#8, 0x8c#8, 0x01#8, 0xf1#8, 0xe8#8, 0x00#8, 0x00#8, 0x54#8,
            0x3f#8, 0x1c#8, 0x03#8, 0xf1#8, 0xa8#8, 0x00#8, 0x00#8, 0x54#8,
            0x08#8, 0x04#8, 0x00#8, 0x8b#8, 0x08#8, 0x01#8, 0x01#8, 0x8b#8,
            0x00#8, 0x01#8, 0x02#8, 0xca#8, 0x0a#8, 0x00#8, 0x00#8, 0x14#8,
            0x1f#8, 0xd0#8, 0x07#8, 0xf1#8, 0xa3#8, 0x00#8, 0x00#8, 0x54#8,
            0x82#8, 0x00#8, 0x00#8, 0xb4#8, 0x28#8, 0x00#8, 0x00#8, 0xca#8,
            0x00#8, 0x09#8, 0x42#8, 0x8b#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8,
            0x28#8, 0x08#8, 0x01#8, 0x8b#8, 0x08#8, 0x00#8, 0x08#8, 0x8b#8,
            0x00#8, 0x45#8, 0x00#8, 0x91#8, 0x08#8, 0x04#8, 0x40#8, 0x92#8,
            0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0xa0#8, 0x00#8, 0x00#8, 0x54#8,
            0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0x81#8, 0x00#8, 0x00#8, 0x54#8,
            0x00#8, 0x2c#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
            0x00#8, 0x74#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}


/-! ### `widget_classify` (`clang -O1`) Decompilation & Pure Extraction -/

private def widget_classify_o1_blkBytes_0 : List (BitVec 8) :=
  [0x1f#8, 0x8c#8, 0x01#8, 0xf1#8, 0xe8#8, 0x00#8, 0x00#8, 0x54#8]
@[expose] def widget_classify_o1_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [{ inst := .addSubImm .W64 .SUBS .xzr (.gpr 0#5) 99#12 false }],
    term := some { inst := .bCond .HI 0x1c#64 } }

private def widget_classify_o1_blkBytes_1 : List (BitVec 8) :=
  [0x3f#8, 0x1c#8, 0x03#8, 0xf1#8, 0xa8#8, 0x00#8, 0x00#8, 0x54#8]
@[expose] def widget_classify_o1_blk_1 : FnMachBlock :=
  { startOff := 8,
    insts := [{ inst := .addSubImm .W64 .SUBS .xzr (.gpr 1#5) 199#12 false }],
    term := some { inst := .bCond .HI 0x14#64 } }

private def widget_classify_o1_blkBytes_2 : List (BitVec 8) :=
  [0x08#8, 0x04#8, 0x00#8, 0x8b#8, 0x08#8, 0x01#8, 0x01#8, 0x8b#8,
   0x00#8, 0x01#8, 0x02#8, 0xca#8, 0x0a#8, 0x00#8, 0x00#8, 0x14#8]
@[expose] def widget_classify_o1_blk_2 : FnMachBlock :=
  { startOff := 16,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 0#5) .LSL 1 },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .EOR (.gpr 0#5) (.gpr 8#5) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .b 0x28#64 } }

private def widget_classify_o1_blkBytes_3 : List (BitVec 8) :=
  [0x1f#8, 0xd0#8, 0x07#8, 0xf1#8, 0xa3#8, 0x00#8, 0x00#8, 0x54#8]
@[expose] def widget_classify_o1_blk_3 : FnMachBlock :=
  { startOff := 32,
    insts := [{ inst := .addSubImm .W64 .SUBS .xzr (.gpr 0#5) 500#12 false }],
    term := some { inst := .bCond .CC 0x14#64 } }

private def widget_classify_o1_blkBytes_4 : List (BitVec 8) :=
  [0x82#8, 0x00#8, 0x00#8, 0xb4#8]
@[expose] def widget_classify_o1_blk_4 : FnMachBlock :=
  { startOff := 40,
    insts := [],
    term := some { inst := .cbz .W64 false (.gpr 2#5) 0x10#64 } }

private def widget_classify_o1_blkBytes_5 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x00#8, 0xca#8, 0x00#8, 0x09#8, 0x42#8, 0x8b#8,
   0x04#8, 0x00#8, 0x00#8, 0x14#8]
@[expose] def widget_classify_o1_blk_5 : FnMachBlock :=
  { startOff := 44,
    insts := [
      { inst := .logicalShift .W64 .EOR (.gpr 8#5) (.gpr 1#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 8#5) (.gpr 2#5) .LSR 2 }
    ],
    term := some { inst := .b 0x10#64 } }

private def widget_classify_o1_blkBytes_6 : List (BitVec 8) :=
  [0x28#8, 0x08#8, 0x01#8, 0x8b#8, 0x08#8, 0x00#8, 0x08#8, 0x8b#8,
   0x00#8, 0x45#8, 0x00#8, 0x91#8]
@[expose] def widget_classify_o1_blk_6 : FnMachBlock :=
  { startOff := 56,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 1#5) (.gpr 1#5) .LSL 2 },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 17#12 false }
    ],
    term := none }

private def widget_classify_o1_blkBytes_7 : List (BitVec 8) :=
  [0x08#8, 0x04#8, 0x40#8, 0x92#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8,
   0xa0#8, 0x00#8, 0x00#8, 0x54#8]
@[expose] def widget_classify_o1_blk_7 : FnMachBlock :=
  { startOff := 68,
    insts := [
      { inst := .logicalImm .W64 .AND (.gpr 8#5) (.gpr 0#5) 0x3#64 },
      { inst := .addSubImm .W64 .SUBS .xzr (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .EQ 0x14#64 } }

private def widget_classify_o1_blkBytes_8 : List (BitVec 8) :=
  [0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0x81#8, 0x00#8, 0x00#8, 0x54#8]
@[expose] def widget_classify_o1_blk_8 : FnMachBlock :=
  { startOff := 80,
    insts := [{ inst := .addSubImm .W64 .SUBS .xzr (.gpr 8#5) 1#12 false }],
    term := some { inst := .bCond .NE 0x10#64 } }

private def widget_classify_o1_blkBytes_9 : List (BitVec 8) :=
  [0x00#8, 0x2c#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
@[expose] def widget_classify_o1_blk_9 : FnMachBlock :=
  { startOff := 88,
    insts := [{ inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 11#12 false }],
    term := some { inst := .ret (.gpr 30#5) } }

private def widget_classify_o1_blkBytes_10 : List (BitVec 8) :=
  [0x00#8, 0x74#8, 0x00#8, 0x91#8]
@[expose] def widget_classify_o1_blk_10 : FnMachBlock :=
  { startOff := 96,
    insts := [{ inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 29#12 false }],
    term := none }

private def widget_classify_o1_blkBytes_11 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
@[expose] def widget_classify_o1_blk_11 : FnMachBlock :=
  { startOff := 100,
    insts := [],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def widget_classify_o1MachCFG : FnMachCFG :=
  { entry := 0, symSigs := [],
    blocks := [widget_classify_o1_blk_0, widget_classify_o1_blk_1, widget_classify_o1_blk_2,
               widget_classify_o1_blk_3, widget_classify_o1_blk_4, widget_classify_o1_blk_5,
               widget_classify_o1_blk_6, widget_classify_o1_blk_7, widget_classify_o1_blk_8,
               widget_classify_o1_blk_9, widget_classify_o1_blk_10, widget_classify_o1_blk_11] }

@[expose] def widget_classify_o1Hints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0, symLocs := classifyO1CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO1CalleeSymLocs, ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO1CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO1CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO1CalleeSymLocs, ssaLocs := [(.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO1CalleeSymLocs, ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO1CalleeSymLocs, ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO1CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO1CalleeSymLocs, ssaLocs := [(.gpr 8#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO1CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO1CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO1CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

abbrev widget_classify_o1_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.pure (.const64 0x63#64) [], .pure .sub64 [3, 0], .pure .subFlags64 [4, 1]],
    term := .condBr (.flags .HI 0) 3 [5, 4, 3] 1 [4, 5, 3] }
abbrev widget_classify_o1_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.pure (.const64 0xc7#64) [], .pure .sub64 [3, 0], .pure .subFlags64 [4, 1]],
    term := .condBr (.flags .HI 0) 3 [4, 5, 3] 2 [4, 5, 3] }
abbrev widget_classify_o1_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.pure (.shl64Imm 1) [2], .pure .add64 [3, 0], .pure .add64 [0, 3], .pure .xor64 [0, 3]],
    term := .jump 7 [0] }
abbrev widget_classify_o1_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.pure (.const64 0x1f4#64) [], .pure .sub64 [3, 0], .pure .subFlags64 [4, 1]],
    term := .condBr (.flags .CC 0) 6 [4, 5] 4 [3, 4, 5] }
abbrev widget_classify_o1_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [],
    term := .condBr (.eqZero64 2) 6 [1, 0] 5 [1, 0, 2] }
abbrev widget_classify_o1_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.pure .xor64 [2, 1], .pure (.lsr64Imm 2) [1], .pure .add64 [1, 0]],
    term := .jump 7 [0] }
abbrev widget_classify_o1_ir_6 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [.pure (.shl64Imm 2) [1], .pure .add64 [2, 0], .pure .add64 [2, 0],
            .pure (.const64 0x11#64) [], .pure .add64 [1, 0]],
    term := .jump 7 [0] }
abbrev widget_classify_o1_ir_7 : BasicBlock :=
  { params := [.i64],
    ops := [.pure (.const64 0x3#64) [], .pure .and64 [1, 0], .pure (.const64 0x2#64) [],
            .pure .sub64 [1, 0], .pure .subFlags64 [2, 1]],
    term := .condBr (.flags .EQ 0) 10 [5] 8 [3, 5] }
abbrev widget_classify_o1_ir_8 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [.pure (.const64 0x1#64) [], .pure .sub64 [2, 0], .pure .subFlags64 [3, 1]],
    term := .condBr (.flags .NE 0) 11 [3] 9 [3] }
abbrev widget_classify_o1_ir_9 : BasicBlock :=
  { params := [.i64],
    ops := [.pure (.const64 0xb#64) [], .pure .add64 [1, 0]],
    term := .ret [0] }
abbrev widget_classify_o1_ir_10 : BasicBlock :=
  { params := [.i64],
    ops := [.pure (.const64 0x1d#64) [], .pure .add64 [1, 0]],
    term := .jump 11 [0] }
abbrev widget_classify_o1_ir_11 : BasicBlock :=
  { params := [.i64], ops := [], term := .ret [0] }

@[expose] def widget_classify_o1IR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64], retTys := [.i64], allocas := [],
    blocks := [widget_classify_o1_ir_0, widget_classify_o1_ir_1, widget_classify_o1_ir_2,
               widget_classify_o1_ir_3, widget_classify_o1_ir_4, widget_classify_o1_ir_5,
               widget_classify_o1_ir_6, widget_classify_o1_ir_7, widget_classify_o1_ir_8,
               widget_classify_o1_ir_9, widget_classify_o1_ir_10, widget_classify_o1_ir_11] }

private def widget_classify_o1BlockOffs : List Nat := [0, 8, 16, 32, 40, 44, 56, 68, 80, 88, 96, 100]
private def widget_classify_o1Chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], widget_classify_o1_blkBytes_0), ([], widget_classify_o1_blkBytes_1),
   ([], widget_classify_o1_blkBytes_2), ([], widget_classify_o1_blkBytes_3),
   ([], widget_classify_o1_blkBytes_4), ([], widget_classify_o1_blkBytes_5),
   ([], widget_classify_o1_blkBytes_6), ([], widget_classify_o1_blkBytes_7),
   ([], widget_classify_o1_blkBytes_8), ([], widget_classify_o1_blkBytes_9),
   ([], widget_classify_o1_blkBytes_10), ([], widget_classify_o1_blkBytes_11)]
private def widget_classify_o1Tail : List (BitVec 8) := []

private theorem widget_classify_o1_meta_ok :
    checkFnCertMeta widget_classify_o1Atom widget_classify_o1MachCFG widget_classify_o1Hints
      widget_classify_o1IR widget_classify_o1Chunks widget_classify_o1Tail
      widget_classify_o1BlockOffs = true := by decide +kernel
private theorem widget_classify_o1_blk0_mach :
    checkFnMachBlockBytes widget_classify_o1Atom.relocs widget_classify_o1_blkBytes_0 widget_classify_o1_blk_0 = true := by decide +kernel
private theorem widget_classify_o1_blk0_lift :
    (liftFnBlockFast widget_classify_o1BlockOffs widget_classify_o1Hints 0 widget_classify_o1_blk_0 == some widget_classify_o1_ir_0) = true := by decide +kernel
private theorem widget_classify_o1_blk1_mach :
    checkFnMachBlockBytes widget_classify_o1Atom.relocs widget_classify_o1_blkBytes_1 widget_classify_o1_blk_1 = true := by decide +kernel
private theorem widget_classify_o1_blk1_lift :
    (liftFnBlockFast widget_classify_o1BlockOffs widget_classify_o1Hints 1 widget_classify_o1_blk_1 == some widget_classify_o1_ir_1) = true := by decide +kernel
private theorem widget_classify_o1_blk2_mach :
    checkFnMachBlockBytes widget_classify_o1Atom.relocs widget_classify_o1_blkBytes_2 widget_classify_o1_blk_2 = true := by decide +kernel
private theorem widget_classify_o1_blk2_lift :
    (liftFnBlockFast widget_classify_o1BlockOffs widget_classify_o1Hints 2 widget_classify_o1_blk_2 == some widget_classify_o1_ir_2) = true := by decide +kernel
private theorem widget_classify_o1_blk3_mach :
    checkFnMachBlockBytes widget_classify_o1Atom.relocs widget_classify_o1_blkBytes_3 widget_classify_o1_blk_3 = true := by decide +kernel
private theorem widget_classify_o1_blk3_lift :
    (liftFnBlockFast widget_classify_o1BlockOffs widget_classify_o1Hints 3 widget_classify_o1_blk_3 == some widget_classify_o1_ir_3) = true := by decide +kernel
private theorem widget_classify_o1_blk4_mach :
    checkFnMachBlockBytes widget_classify_o1Atom.relocs widget_classify_o1_blkBytes_4 widget_classify_o1_blk_4 = true := by decide +kernel
private theorem widget_classify_o1_blk4_lift :
    (liftFnBlockFast widget_classify_o1BlockOffs widget_classify_o1Hints 4 widget_classify_o1_blk_4 == some widget_classify_o1_ir_4) = true := by decide +kernel
private theorem widget_classify_o1_blk5_mach :
    checkFnMachBlockBytes widget_classify_o1Atom.relocs widget_classify_o1_blkBytes_5 widget_classify_o1_blk_5 = true := by decide +kernel
private theorem widget_classify_o1_blk5_lift :
    (liftFnBlockFast widget_classify_o1BlockOffs widget_classify_o1Hints 5 widget_classify_o1_blk_5 == some widget_classify_o1_ir_5) = true := by decide +kernel
private theorem widget_classify_o1_blk6_mach :
    checkFnMachBlockBytes widget_classify_o1Atom.relocs widget_classify_o1_blkBytes_6 widget_classify_o1_blk_6 = true := by decide +kernel
private theorem widget_classify_o1_blk6_lift :
    (liftFnBlockFast widget_classify_o1BlockOffs widget_classify_o1Hints 6 widget_classify_o1_blk_6 == some widget_classify_o1_ir_6) = true := by decide +kernel
private theorem widget_classify_o1_blk7_mach :
    checkFnMachBlockBytes widget_classify_o1Atom.relocs widget_classify_o1_blkBytes_7 widget_classify_o1_blk_7 = true := by decide +kernel
private theorem widget_classify_o1_blk7_lift :
    (liftFnBlockFast widget_classify_o1BlockOffs widget_classify_o1Hints 7 widget_classify_o1_blk_7 == some widget_classify_o1_ir_7) = true := by decide +kernel
private theorem widget_classify_o1_blk8_mach :
    checkFnMachBlockBytes widget_classify_o1Atom.relocs widget_classify_o1_blkBytes_8 widget_classify_o1_blk_8 = true := by decide +kernel
private theorem widget_classify_o1_blk8_lift :
    (liftFnBlockFast widget_classify_o1BlockOffs widget_classify_o1Hints 8 widget_classify_o1_blk_8 == some widget_classify_o1_ir_8) = true := by decide +kernel
private theorem widget_classify_o1_blk9_mach :
    checkFnMachBlockBytes widget_classify_o1Atom.relocs widget_classify_o1_blkBytes_9 widget_classify_o1_blk_9 = true := by decide +kernel
private theorem widget_classify_o1_blk9_lift :
    (liftFnBlockFast widget_classify_o1BlockOffs widget_classify_o1Hints 9 widget_classify_o1_blk_9 == some widget_classify_o1_ir_9) = true := by decide +kernel
private theorem widget_classify_o1_blk10_mach :
    checkFnMachBlockBytes widget_classify_o1Atom.relocs widget_classify_o1_blkBytes_10 widget_classify_o1_blk_10 = true := by decide +kernel
private theorem widget_classify_o1_blk10_lift :
    (liftFnBlockFast widget_classify_o1BlockOffs widget_classify_o1Hints 10 widget_classify_o1_blk_10 == some widget_classify_o1_ir_10) = true := by decide +kernel
private theorem widget_classify_o1_blk11_mach :
    checkFnMachBlockBytes widget_classify_o1Atom.relocs widget_classify_o1_blkBytes_11 widget_classify_o1_blk_11 = true := by decide +kernel
private theorem widget_classify_o1_blk11_lift :
    (liftFnBlockFast widget_classify_o1BlockOffs widget_classify_o1Hints 11 widget_classify_o1_blk_11 == some widget_classify_o1_ir_11) = true := by decide +kernel

theorem widget_classify_o1_decompiled :
    checkFnDecompiled widget_classify_o1Atom widget_classify_o1MachCFG widget_classify_o1Hints widget_classify_o1IR = true :=
  checkFnDecompiled_of_perBlock widget_classify_o1Chunks widget_classify_o1Tail widget_classify_o1BlockOffs widget_classify_o1_meta_ok
    (.cons widget_classify_o1_blk0_mach (.cons widget_classify_o1_blk1_mach (.cons widget_classify_o1_blk2_mach (.cons widget_classify_o1_blk3_mach (.cons widget_classify_o1_blk4_mach (.cons widget_classify_o1_blk5_mach (.cons widget_classify_o1_blk6_mach (.cons widget_classify_o1_blk7_mach (.cons widget_classify_o1_blk8_mach (.cons widget_classify_o1_blk9_mach (.cons widget_classify_o1_blk10_mach (.cons widget_classify_o1_blk11_mach .nil))))))))))))
    (.cons widget_classify_o1_blk0_lift (.cons widget_classify_o1_blk1_lift (.cons widget_classify_o1_blk2_lift (.cons widget_classify_o1_blk3_lift (.cons widget_classify_o1_blk4_lift (.cons widget_classify_o1_blk5_lift (.cons widget_classify_o1_blk6_lift (.cons widget_classify_o1_blk7_lift (.cons widget_classify_o1_blk8_lift (.cons widget_classify_o1_blk9_lift (.cons widget_classify_o1_blk10_lift (.cons widget_classify_o1_blk11_lift .nil))))))))))))

theorem widget_classify_o1_all64 : widget_classify_o1Hints.allBlockIn64 = true := by decide +kernel

@[expose] def widget_classify_o1PureBlk9 (p0 : BitVec 64) : BitVec 64 := p0 + 0xb#64
@[expose] def widget_classify_o1PureBlk11 (p0 : BitVec 64) : BitVec 64 := p0
@[expose] def widget_classify_o1PureBlk8 (p0 p1 : BitVec 64) : BitVec 64 :=
  if Arm64.ConditionHolds .NE (subPState p0 0x1#64) then
    widget_classify_o1PureBlk11 p1
  else
    widget_classify_o1PureBlk9 p1
@[expose] def widget_classify_o1PureBlk10 (p0 : BitVec 64) : BitVec 64 :=
  widget_classify_o1PureBlk11 (p0 + 0x1d#64)
@[expose] def widget_classify_o1PureBlk7 (p0 : BitVec 64) : BitVec 64 :=
  let v2 : BitVec 64 := p0 &&& 0x3#64
  if Arm64.ConditionHolds .EQ (subPState v2 0x2#64) then
    widget_classify_o1PureBlk10 p0
  else
    widget_classify_o1PureBlk8 v2 p0
@[expose] def widget_classify_o1PureBlk2 (p0 p1 p2 : BitVec 64) : BitVec 64 :=
  widget_classify_o1PureBlk7 (((p0 + (p0 <<< 1)) + p1) ^^^ p2)
@[expose] def widget_classify_o1PureBlk5 (p0 p1 p2 : BitVec 64) : BitVec 64 :=
  widget_classify_o1PureBlk7 ((p0 ^^^ p1) + (p2 >>> 2))
@[expose] def widget_classify_o1PureBlk6 (p0 p1 : BitVec 64) : BitVec 64 :=
  widget_classify_o1PureBlk7 ((p1 + (p0 + (p0 <<< 2))) + 0x11#64)
@[expose] def widget_classify_o1PureBlk4 (p0 p1 p2 : BitVec 64) : BitVec 64 :=
  if p0 == 0#64 then widget_classify_o1PureBlk6 p1 p2 else widget_classify_o1PureBlk5 p1 p2 p0
@[expose] def widget_classify_o1PureBlk3 (p0 p1 p2 : BitVec 64) : BitVec 64 :=
  if Arm64.ConditionHolds .CC (subPState p0 0x1f4#64) then
    widget_classify_o1PureBlk6 p1 p0
  else
    widget_classify_o1PureBlk4 p2 p1 p0
@[expose] def widget_classify_o1PureBlk1 (p0 p1 p2 : BitVec 64) : BitVec 64 :=
  if Arm64.ConditionHolds .HI (subPState p0 0xc7#64) then
    widget_classify_o1PureBlk3 p1 p0 p2
  else
    widget_classify_o1PureBlk2 p1 p0 p2
@[expose] def widget_classify_o1PureBlk0 (p0 p1 p2 : BitVec 64) : BitVec 64 :=
  if Arm64.ConditionHolds .HI (subPState p0 0x63#64) then
    widget_classify_o1PureBlk3 p0 p1 p2
  else
    widget_classify_o1PureBlk1 p1 p0 p2

/-- Auto-extracted readable shallow view of Clang `-O1` `widget_classify`. -/
@[expose] def widget_classify_o1Pure (a0 a1 a2 : BitVec 64) : BitVec 64 :=
  widget_classify_o1PureBlk0 a0 a1 a2

theorem widget_classify_o1_extractPure :
    extractPure widget_classify_o1IR = some { fn := widget_classify_o1IR, maxFuel := 12 } := by
  decide +kernel

private theorem widget_classify_o1PureBlk9_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel widget_classify_o1IR symAddr mem (fuel + 1) 9 [.i64 p0] =
      some [.i64 (widget_classify_o1PureBlk9 p0)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o1_ir_9) rfl]
  dsimp only [widget_classify_o1_ir_9, widget_classify_o1PureBlk9]
  ir_pure_blk_ops; ir_pure_blk_ret

private theorem widget_classify_o1PureBlk11_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel widget_classify_o1IR symAddr mem (fuel + 1) 11 [.i64 p0] =
      some [.i64 (widget_classify_o1PureBlk11 p0)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o1_ir_11) rfl]
  dsimp only [widget_classify_o1_ir_11, widget_classify_o1PureBlk11]
  ir_pure_blk_ops; ir_pure_blk_ret

private theorem widget_classify_o1PureBlk8_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 : BitVec 64) :
    evalPureFuel widget_classify_o1IR symAddr mem (fuel + 2) 8 [.i64 p0, .i64 p1] =
      some [.i64 (widget_classify_o1PureBlk8 p0 p1)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o1_ir_8) rfl]
  dsimp only [widget_classify_o1_ir_8, widget_classify_o1PureBlk8]
  ir_pure_blk_ops; ir_pure_blk_term
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_classify_o1PureBlk11_eq symAddr mem fuel _
  · exact widget_classify_o1PureBlk9_eq symAddr mem fuel _

private theorem widget_classify_o1PureBlk10_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel widget_classify_o1IR symAddr mem (fuel + 2) 10 [.i64 p0] =
      some [.i64 (widget_classify_o1PureBlk10 p0)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o1_ir_10) rfl]
  dsimp only [widget_classify_o1_ir_10, widget_classify_o1PureBlk10]
  ir_pure_blk_ops; ir_pure_blk_term
  exact widget_classify_o1PureBlk11_eq symAddr mem fuel _

private theorem widget_classify_o1PureBlk7_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel widget_classify_o1IR symAddr mem (fuel + 3) 7 [.i64 p0] =
      some [.i64 (widget_classify_o1PureBlk7 p0)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o1_ir_7) rfl]
  dsimp only [widget_classify_o1_ir_7, widget_classify_o1PureBlk7]
  ir_pure_blk_ops; ir_pure_blk_term
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_classify_o1PureBlk10_eq symAddr mem fuel _
  · exact widget_classify_o1PureBlk8_eq symAddr mem fuel _ _

private theorem widget_classify_o1PureBlk2_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 p2 : BitVec 64) :
    evalPureFuel widget_classify_o1IR symAddr mem (fuel + 4) 2 [.i64 p0, .i64 p1, .i64 p2] =
      some [.i64 (widget_classify_o1PureBlk2 p0 p1 p2)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o1_ir_2) rfl]
  dsimp only [widget_classify_o1_ir_2, widget_classify_o1PureBlk2]
  ir_pure_blk_ops; ir_pure_blk_term
  try rw [show 1 % 64 = 1 from rfl]
  exact widget_classify_o1PureBlk7_eq symAddr mem fuel _

private theorem widget_classify_o1PureBlk5_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 p2 : BitVec 64) :
    evalPureFuel widget_classify_o1IR symAddr mem (fuel + 4) 5 [.i64 p0, .i64 p1, .i64 p2] =
      some [.i64 (widget_classify_o1PureBlk5 p0 p1 p2)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o1_ir_5) rfl]
  dsimp only [widget_classify_o1_ir_5, widget_classify_o1PureBlk5]
  ir_pure_blk_ops; ir_pure_blk_term
  try rw [show 2 % 64 = 2 from rfl]
  exact widget_classify_o1PureBlk7_eq symAddr mem fuel _

private theorem widget_classify_o1PureBlk6_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 : BitVec 64) :
    evalPureFuel widget_classify_o1IR symAddr mem (fuel + 4) 6 [.i64 p0, .i64 p1] =
      some [.i64 (widget_classify_o1PureBlk6 p0 p1)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o1_ir_6) rfl]
  dsimp only [widget_classify_o1_ir_6, widget_classify_o1PureBlk6]
  ir_pure_blk_ops; ir_pure_blk_term
  try rw [show 2 % 64 = 2 from rfl]
  exact widget_classify_o1PureBlk7_eq symAddr mem fuel _

private theorem widget_classify_o1PureBlk4_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 p2 : BitVec 64) :
    evalPureFuel widget_classify_o1IR symAddr mem (fuel + 5) 4 [.i64 p0, .i64 p1, .i64 p2] =
      some [.i64 (widget_classify_o1PureBlk4 p0 p1 p2)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o1_ir_4) rfl]
  dsimp only [widget_classify_o1_ir_4, widget_classify_o1PureBlk4]
  ir_pure_blk_ops; ir_pure_blk_term
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_classify_o1PureBlk6_eq symAddr mem fuel _ _
  · exact widget_classify_o1PureBlk5_eq symAddr mem fuel _ _ _

private theorem widget_classify_o1PureBlk3_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 p2 : BitVec 64) :
    evalPureFuel widget_classify_o1IR symAddr mem (fuel + 6) 3 [.i64 p0, .i64 p1, .i64 p2] =
      some [.i64 (widget_classify_o1PureBlk3 p0 p1 p2)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o1_ir_3) rfl]
  dsimp only [widget_classify_o1_ir_3, widget_classify_o1PureBlk3]
  ir_pure_blk_ops; ir_pure_blk_term
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_classify_o1PureBlk6_eq symAddr mem (fuel + 1) _ _
  · exact widget_classify_o1PureBlk4_eq symAddr mem fuel _ _ _

private theorem widget_classify_o1PureBlk1_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 p2 : BitVec 64) :
    evalPureFuel widget_classify_o1IR symAddr mem (fuel + 7) 1 [.i64 p0, .i64 p1, .i64 p2] =
      some [.i64 (widget_classify_o1PureBlk1 p0 p1 p2)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o1_ir_1) rfl]
  dsimp only [widget_classify_o1_ir_1, widget_classify_o1PureBlk1]
  ir_pure_blk_ops; ir_pure_blk_term
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_classify_o1PureBlk3_eq symAddr mem fuel _ _ _
  · exact widget_classify_o1PureBlk2_eq symAddr mem (fuel + 2) _ _ _

private theorem widget_classify_o1PureBlk0_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 p2 : BitVec 64) :
    evalPureFuel widget_classify_o1IR symAddr mem (fuel + 8) 0 [.i64 p0, .i64 p1, .i64 p2] =
      some [.i64 (widget_classify_o1PureBlk0 p0 p1 p2)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o1_ir_0) rfl]
  dsimp only [widget_classify_o1_ir_0, widget_classify_o1PureBlk0]
  ir_pure_blk_ops; ir_pure_blk_term
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_classify_o1PureBlk3_eq symAddr mem (fuel + 1) _ _ _
  · exact widget_classify_o1PureBlk1_eq symAddr mem fuel _ _ _

theorem widget_classify_o1Pure_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (a0 a1 a2 : BitVec 64) :
    evalPure { fn := widget_classify_o1IR, maxFuel := 12 } symAddr mem [.i64 a0, .i64 a1, .i64 a2] =
      some [.i64 (widget_classify_o1Pure a0 a1 a2)] :=
  widget_classify_o1PureBlk0_eq symAddr mem 4 a0 a1 a2


end VDec.Testing.CrossOpt
