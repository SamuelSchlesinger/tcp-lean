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
# `widget_classify` (`clang -O3`, 31 insns, 11 blocks, tail-duplicated) Decompiled Fixture
-/

public section

set_option autoImplicit false

namespace VDec.Testing.CrossOpt

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

abbrev classifyO3CalleeSymLocs : List (Loc × SymVal) :=
  [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
   (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
   (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
   (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
   (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
   (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]

@[expose] def widget_classify_o3Atom : CodeAtom := {
  id := ⟨"crossopt", 2⟩
  debugName := "widget_classify_o3"
  align := 4
  bytes := [0x1f#8, 0x8c#8, 0x01#8, 0xf1#8, 0xa8#8, 0x01#8, 0x00#8, 0x54#8,
            0x3f#8, 0x1c#8, 0x03#8, 0xf1#8, 0x68#8, 0x01#8, 0x00#8, 0x54#8,
            0x08#8, 0x04#8, 0x00#8, 0x8b#8, 0x08#8, 0x01#8, 0x01#8, 0x8b#8,
            0x00#8, 0x01#8, 0x02#8, 0xca#8, 0x08#8, 0x04#8, 0x40#8, 0x92#8,
            0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0x80#8, 0x02#8, 0x00#8, 0x54#8,
            0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0x41#8, 0x00#8, 0x00#8, 0x54#8,
            0x00#8, 0x2c#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
            0x1f#8, 0xd0#8, 0x07#8, 0xf1#8, 0x03#8, 0x01#8, 0x00#8, 0x54#8,
            0xe2#8, 0x00#8, 0x00#8, 0xb4#8, 0x28#8, 0x00#8, 0x00#8, 0xca#8,
            0x00#8, 0x09#8, 0x42#8, 0x8b#8, 0x08#8, 0x04#8, 0x40#8, 0x92#8,
            0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0xa1#8, 0xfe#8, 0xff#8, 0x54#8,
            0x07#8, 0x00#8, 0x00#8, 0x14#8, 0x28#8, 0x08#8, 0x01#8, 0x8b#8,
            0x08#8, 0x00#8, 0x08#8, 0x8b#8, 0x00#8, 0x45#8, 0x00#8, 0x91#8,
            0x08#8, 0x04#8, 0x40#8, 0x92#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8,
            0xc1#8, 0xfd#8, 0xff#8, 0x54#8, 0x00#8, 0x74#8, 0x00#8, 0x91#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}


/-! ### `widget_classify` (`clang -O3`) Decompilation & Pure Extraction -/

private def widget_classify_o3_blkBytes_0 : List (BitVec 8) :=
  [0x1f#8, 0x8c#8, 0x01#8, 0xf1#8, 0xa8#8, 0x01#8, 0x00#8, 0x54#8]
@[expose] def widget_classify_o3_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [{ inst := .addSubImm .W64 .SUBS .xzr (.gpr 0#5) 99#12 false }],
    term := some { inst := .bCond .HI 0x34#64 } }

private def widget_classify_o3_blkBytes_1 : List (BitVec 8) :=
  [0x3f#8, 0x1c#8, 0x03#8, 0xf1#8, 0x68#8, 0x01#8, 0x00#8, 0x54#8]
@[expose] def widget_classify_o3_blk_1 : FnMachBlock :=
  { startOff := 8,
    insts := [{ inst := .addSubImm .W64 .SUBS .xzr (.gpr 1#5) 199#12 false }],
    term := some { inst := .bCond .HI 0x2c#64 } }

private def widget_classify_o3_blkBytes_2 : List (BitVec 8) :=
  [0x08#8, 0x04#8, 0x00#8, 0x8b#8, 0x08#8, 0x01#8, 0x01#8, 0x8b#8,
   0x00#8, 0x01#8, 0x02#8, 0xca#8, 0x08#8, 0x04#8, 0x40#8, 0x92#8,
   0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0x80#8, 0x02#8, 0x00#8, 0x54#8]
@[expose] def widget_classify_o3_blk_2 : FnMachBlock :=
  { startOff := 16,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 0#5) .LSL 1 },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .EOR (.gpr 0#5) (.gpr 8#5) (.gpr 2#5) .LSL 0 },
      { inst := .logicalImm .W64 .AND (.gpr 8#5) (.gpr 0#5) 0x3#64 },
      { inst := .addSubImm .W64 .SUBS .xzr (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .EQ 0x50#64 } }

private def widget_classify_o3_blkBytes_3 : List (BitVec 8) :=
  [0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0x41#8, 0x00#8, 0x00#8, 0x54#8]
@[expose] def widget_classify_o3_blk_3 : FnMachBlock :=
  { startOff := 40,
    insts := [{ inst := .addSubImm .W64 .SUBS .xzr (.gpr 8#5) 1#12 false }],
    term := some { inst := .bCond .NE 0x8#64 } }

private def widget_classify_o3_blkBytes_4 : List (BitVec 8) :=
  [0x00#8, 0x2c#8, 0x00#8, 0x91#8]
@[expose] def widget_classify_o3_blk_4 : FnMachBlock :=
  { startOff := 48,
    insts := [{ inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 11#12 false }],
    term := none }

private def widget_classify_o3_blkBytes_5 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
@[expose] def widget_classify_o3_blk_5 : FnMachBlock :=
  { startOff := 52, insts := [], term := some { inst := .ret (.gpr 30#5) } }

private def widget_classify_o3_blkBytes_6 : List (BitVec 8) :=
  [0x1f#8, 0xd0#8, 0x07#8, 0xf1#8, 0x03#8, 0x01#8, 0x00#8, 0x54#8]
@[expose] def widget_classify_o3_blk_6 : FnMachBlock :=
  { startOff := 56,
    insts := [{ inst := .addSubImm .W64 .SUBS .xzr (.gpr 0#5) 500#12 false }],
    term := some { inst := .bCond .CC 0x20#64 } }

private def widget_classify_o3_blkBytes_7 : List (BitVec 8) :=
  [0xe2#8, 0x00#8, 0x00#8, 0xb4#8]
@[expose] def widget_classify_o3_blk_7 : FnMachBlock :=
  { startOff := 64, insts := [], term := some { inst := .cbz .W64 false (.gpr 2#5) 0x1c#64 } }

private def widget_classify_o3_blkBytes_8 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x00#8, 0xca#8, 0x00#8, 0x09#8, 0x42#8, 0x8b#8,
   0x08#8, 0x04#8, 0x40#8, 0x92#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8,
   0xa1#8, 0xfe#8, 0xff#8, 0x54#8]
@[expose] def widget_classify_o3_blk_8 : FnMachBlock :=
  { startOff := 68,
    insts := [
      { inst := .logicalShift .W64 .EOR (.gpr 8#5) (.gpr 1#5) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 8#5) (.gpr 2#5) .LSR 2 },
      { inst := .logicalImm .W64 .AND (.gpr 8#5) (.gpr 0#5) 0x3#64 },
      { inst := .addSubImm .W64 .SUBS .xzr (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffd4#64 } }

private def widget_classify_o3_blkBytes_9 : List (BitVec 8) :=
  [0x07#8, 0x00#8, 0x00#8, 0x14#8]
@[expose] def widget_classify_o3_blk_9 : FnMachBlock :=
  { startOff := 88, insts := [], term := some { inst := .b 0x1c#64 } }

private def widget_classify_o3_blkBytes_10 : List (BitVec 8) :=
  [0x28#8, 0x08#8, 0x01#8, 0x8b#8, 0x08#8, 0x00#8, 0x08#8, 0x8b#8,
   0x00#8, 0x45#8, 0x00#8, 0x91#8, 0x08#8, 0x04#8, 0x40#8, 0x92#8,
   0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0xc1#8, 0xfd#8, 0xff#8, 0x54#8]
@[expose] def widget_classify_o3_blk_10 : FnMachBlock :=
  { startOff := 92,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 1#5) (.gpr 1#5) .LSL 2 },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 17#12 false },
      { inst := .logicalImm .W64 .AND (.gpr 8#5) (.gpr 0#5) 0x3#64 },
      { inst := .addSubImm .W64 .SUBS .xzr (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffb8#64 } }

private def widget_classify_o3_blkBytes_11 : List (BitVec 8) :=
  [0x00#8, 0x74#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
@[expose] def widget_classify_o3_blk_11 : FnMachBlock :=
  { startOff := 116,
    insts := [{ inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 29#12 false }],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def widget_classify_o3MachCFG : FnMachCFG :=
  { entry := 0, symSigs := [],
    blocks := [widget_classify_o3_blk_0, widget_classify_o3_blk_1, widget_classify_o3_blk_2,
               widget_classify_o3_blk_3, widget_classify_o3_blk_4, widget_classify_o3_blk_5,
               widget_classify_o3_blk_6, widget_classify_o3_blk_7, widget_classify_o3_blk_8,
               widget_classify_o3_blk_9, widget_classify_o3_blk_10, widget_classify_o3_blk_11] }

@[expose] def widget_classify_o3Hints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0, symLocs := classifyO3CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO3CalleeSymLocs, ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO3CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO3CalleeSymLocs, ssaLocs := [(.gpr 8#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO3CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO3CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO3CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO3CalleeSymLocs, ssaLocs := [(.gpr 2#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO3CalleeSymLocs, ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO3CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO3CalleeSymLocs, ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := classifyO3CalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

abbrev widget_classify_o3_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.pure (.const64 0x63#64) [], .pure .sub64 [3, 0], .pure .subFlags64 [4, 1]],
    term := .condBr (.flags .HI 0) 6 [5, 4, 3] 1 [4, 5, 3] }
abbrev widget_classify_o3_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.pure (.const64 0xc7#64) [], .pure .sub64 [3, 0], .pure .subFlags64 [4, 1]],
    term := .condBr (.flags .HI 0) 6 [4, 5, 3] 2 [4, 5, 3] }
abbrev widget_classify_o3_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.pure (.shl64Imm 1) [2], .pure .add64 [3, 0], .pure .add64 [0, 3], .pure .xor64 [0, 3],
            .pure (.const64 0x3#64) [], .pure .and64 [1, 0], .pure (.const64 0x2#64) [],
            .pure .sub64 [1, 0], .pure .subFlags64 [2, 1]],
    term := .condBr (.flags .EQ 0) 11 [5] 3 [3, 5] }
abbrev widget_classify_o3_ir_3 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [.pure (.const64 0x1#64) [], .pure .sub64 [2, 0], .pure .subFlags64 [3, 1]],
    term := .condBr (.flags .NE 0) 5 [3] 4 [3] }
abbrev widget_classify_o3_ir_4 : BasicBlock :=
  { params := [.i64],
    ops := [.pure (.const64 0xb#64) [], .pure .add64 [1, 0]],
    term := .jump 5 [0] }
abbrev widget_classify_o3_ir_5 : BasicBlock :=
  { params := [.i64], ops := [], term := .ret [0] }
abbrev widget_classify_o3_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.pure (.const64 0x1f4#64) [], .pure .sub64 [3, 0], .pure .subFlags64 [4, 1]],
    term := .condBr (.flags .CC 0) 10 [4, 5] 7 [3, 4, 5] }
abbrev widget_classify_o3_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64], ops := [], term := .condBr (.eqZero64 2) 10 [1, 0] 8 [1, 0, 2] }
abbrev widget_classify_o3_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.pure .xor64 [2, 1], .pure (.lsr64Imm 2) [1], .pure .add64 [1, 0],
            .pure (.const64 0x3#64) [], .pure .and64 [1, 0], .pure (.const64 0x2#64) [],
            .pure .sub64 [1, 0], .pure .subFlags64 [2, 1]],
    term := .condBr (.flags .NE 0) 3 [3, 5] 9 [5] }
abbrev widget_classify_o3_ir_9 : BasicBlock :=
  { params := [.i64], ops := [], term := .jump 11 [0] }
abbrev widget_classify_o3_ir_10 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [.pure (.shl64Imm 2) [1], .pure .add64 [2, 0], .pure .add64 [2, 0],
            .pure (.const64 0x11#64) [], .pure .add64 [1, 0],
            .pure (.const64 0x3#64) [], .pure .and64 [1, 0], .pure (.const64 0x2#64) [],
            .pure .sub64 [1, 0], .pure .subFlags64 [2, 1]],
    term := .condBr (.flags .NE 0) 3 [3, 5] 11 [5] }
abbrev widget_classify_o3_ir_11 : BasicBlock :=
  { params := [.i64],
    ops := [.pure (.const64 0x1d#64) [], .pure .add64 [1, 0]],
    term := .ret [0] }

@[expose] def widget_classify_o3IR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64], retTys := [.i64], allocas := [],
    blocks := [widget_classify_o3_ir_0, widget_classify_o3_ir_1, widget_classify_o3_ir_2,
               widget_classify_o3_ir_3, widget_classify_o3_ir_4, widget_classify_o3_ir_5,
               widget_classify_o3_ir_6, widget_classify_o3_ir_7, widget_classify_o3_ir_8,
               widget_classify_o3_ir_9, widget_classify_o3_ir_10, widget_classify_o3_ir_11] }

private def widget_classify_o3BlockOffs : List Nat := [0, 8, 16, 40, 48, 52, 56, 64, 68, 88, 92, 116]
private def widget_classify_o3Chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], widget_classify_o3_blkBytes_0), ([], widget_classify_o3_blkBytes_1),
   ([], widget_classify_o3_blkBytes_2), ([], widget_classify_o3_blkBytes_3),
   ([], widget_classify_o3_blkBytes_4), ([], widget_classify_o3_blkBytes_5),
   ([], widget_classify_o3_blkBytes_6), ([], widget_classify_o3_blkBytes_7),
   ([], widget_classify_o3_blkBytes_8), ([], widget_classify_o3_blkBytes_9),
   ([], widget_classify_o3_blkBytes_10), ([], widget_classify_o3_blkBytes_11)]
private def widget_classify_o3Tail : List (BitVec 8) := []

private theorem widget_classify_o3_meta_ok :
    checkFnCertMeta widget_classify_o3Atom widget_classify_o3MachCFG widget_classify_o3Hints
      widget_classify_o3IR widget_classify_o3Chunks widget_classify_o3Tail
      widget_classify_o3BlockOffs = true := by decide +kernel
private theorem widget_classify_o3_blk0_mach :
    checkFnMachBlockBytes widget_classify_o3Atom.relocs widget_classify_o3_blkBytes_0 widget_classify_o3_blk_0 = true := by decide +kernel
private theorem widget_classify_o3_blk0_lift :
    (liftFnBlockFast widget_classify_o3BlockOffs widget_classify_o3Hints 0 widget_classify_o3_blk_0 == some widget_classify_o3_ir_0) = true := by decide +kernel
private theorem widget_classify_o3_blk1_mach :
    checkFnMachBlockBytes widget_classify_o3Atom.relocs widget_classify_o3_blkBytes_1 widget_classify_o3_blk_1 = true := by decide +kernel
private theorem widget_classify_o3_blk1_lift :
    (liftFnBlockFast widget_classify_o3BlockOffs widget_classify_o3Hints 1 widget_classify_o3_blk_1 == some widget_classify_o3_ir_1) = true := by decide +kernel
private theorem widget_classify_o3_blk2_mach :
    checkFnMachBlockBytes widget_classify_o3Atom.relocs widget_classify_o3_blkBytes_2 widget_classify_o3_blk_2 = true := by decide +kernel
private theorem widget_classify_o3_blk2_lift :
    (liftFnBlockFast widget_classify_o3BlockOffs widget_classify_o3Hints 2 widget_classify_o3_blk_2 == some widget_classify_o3_ir_2) = true := by decide +kernel
private theorem widget_classify_o3_blk3_mach :
    checkFnMachBlockBytes widget_classify_o3Atom.relocs widget_classify_o3_blkBytes_3 widget_classify_o3_blk_3 = true := by decide +kernel
private theorem widget_classify_o3_blk3_lift :
    (liftFnBlockFast widget_classify_o3BlockOffs widget_classify_o3Hints 3 widget_classify_o3_blk_3 == some widget_classify_o3_ir_3) = true := by decide +kernel
private theorem widget_classify_o3_blk4_mach :
    checkFnMachBlockBytes widget_classify_o3Atom.relocs widget_classify_o3_blkBytes_4 widget_classify_o3_blk_4 = true := by decide +kernel
private theorem widget_classify_o3_blk4_lift :
    (liftFnBlockFast widget_classify_o3BlockOffs widget_classify_o3Hints 4 widget_classify_o3_blk_4 == some widget_classify_o3_ir_4) = true := by decide +kernel
private theorem widget_classify_o3_blk5_mach :
    checkFnMachBlockBytes widget_classify_o3Atom.relocs widget_classify_o3_blkBytes_5 widget_classify_o3_blk_5 = true := by decide +kernel
private theorem widget_classify_o3_blk5_lift :
    (liftFnBlockFast widget_classify_o3BlockOffs widget_classify_o3Hints 5 widget_classify_o3_blk_5 == some widget_classify_o3_ir_5) = true := by decide +kernel
private theorem widget_classify_o3_blk6_mach :
    checkFnMachBlockBytes widget_classify_o3Atom.relocs widget_classify_o3_blkBytes_6 widget_classify_o3_blk_6 = true := by decide +kernel
private theorem widget_classify_o3_blk6_lift :
    (liftFnBlockFast widget_classify_o3BlockOffs widget_classify_o3Hints 6 widget_classify_o3_blk_6 == some widget_classify_o3_ir_6) = true := by decide +kernel
private theorem widget_classify_o3_blk7_mach :
    checkFnMachBlockBytes widget_classify_o3Atom.relocs widget_classify_o3_blkBytes_7 widget_classify_o3_blk_7 = true := by decide +kernel
private theorem widget_classify_o3_blk7_lift :
    (liftFnBlockFast widget_classify_o3BlockOffs widget_classify_o3Hints 7 widget_classify_o3_blk_7 == some widget_classify_o3_ir_7) = true := by decide +kernel
private theorem widget_classify_o3_blk8_mach :
    checkFnMachBlockBytes widget_classify_o3Atom.relocs widget_classify_o3_blkBytes_8 widget_classify_o3_blk_8 = true := by decide +kernel
private theorem widget_classify_o3_blk8_lift :
    (liftFnBlockFast widget_classify_o3BlockOffs widget_classify_o3Hints 8 widget_classify_o3_blk_8 == some widget_classify_o3_ir_8) = true := by decide +kernel
private theorem widget_classify_o3_blk9_mach :
    checkFnMachBlockBytes widget_classify_o3Atom.relocs widget_classify_o3_blkBytes_9 widget_classify_o3_blk_9 = true := by decide +kernel
private theorem widget_classify_o3_blk9_lift :
    (liftFnBlockFast widget_classify_o3BlockOffs widget_classify_o3Hints 9 widget_classify_o3_blk_9 == some widget_classify_o3_ir_9) = true := by decide +kernel
private theorem widget_classify_o3_blk10_mach :
    checkFnMachBlockBytes widget_classify_o3Atom.relocs widget_classify_o3_blkBytes_10 widget_classify_o3_blk_10 = true := by decide +kernel
private theorem widget_classify_o3_blk10_lift :
    (liftFnBlockFast widget_classify_o3BlockOffs widget_classify_o3Hints 10 widget_classify_o3_blk_10 == some widget_classify_o3_ir_10) = true := by decide +kernel
private theorem widget_classify_o3_blk11_mach :
    checkFnMachBlockBytes widget_classify_o3Atom.relocs widget_classify_o3_blkBytes_11 widget_classify_o3_blk_11 = true := by decide +kernel
private theorem widget_classify_o3_blk11_lift :
    (liftFnBlockFast widget_classify_o3BlockOffs widget_classify_o3Hints 11 widget_classify_o3_blk_11 == some widget_classify_o3_ir_11) = true := by decide +kernel

theorem widget_classify_o3_decompiled :
    checkFnDecompiled widget_classify_o3Atom widget_classify_o3MachCFG widget_classify_o3Hints widget_classify_o3IR = true :=
  checkFnDecompiled_of_perBlock widget_classify_o3Chunks widget_classify_o3Tail widget_classify_o3BlockOffs widget_classify_o3_meta_ok
    (.cons widget_classify_o3_blk0_mach (.cons widget_classify_o3_blk1_mach (.cons widget_classify_o3_blk2_mach (.cons widget_classify_o3_blk3_mach (.cons widget_classify_o3_blk4_mach (.cons widget_classify_o3_blk5_mach (.cons widget_classify_o3_blk6_mach (.cons widget_classify_o3_blk7_mach (.cons widget_classify_o3_blk8_mach (.cons widget_classify_o3_blk9_mach (.cons widget_classify_o3_blk10_mach (.cons widget_classify_o3_blk11_mach .nil))))))))))))
    (.cons widget_classify_o3_blk0_lift (.cons widget_classify_o3_blk1_lift (.cons widget_classify_o3_blk2_lift (.cons widget_classify_o3_blk3_lift (.cons widget_classify_o3_blk4_lift (.cons widget_classify_o3_blk5_lift (.cons widget_classify_o3_blk6_lift (.cons widget_classify_o3_blk7_lift (.cons widget_classify_o3_blk8_lift (.cons widget_classify_o3_blk9_lift (.cons widget_classify_o3_blk10_lift (.cons widget_classify_o3_blk11_lift .nil))))))))))))

theorem widget_classify_o3_all64 : widget_classify_o3Hints.allBlockIn64 = true := by decide +kernel

@[expose] def widget_classify_o3PureBlk5 (p0 : BitVec 64) : BitVec 64 := p0
@[expose] def widget_classify_o3PureBlk11 (p0 : BitVec 64) : BitVec 64 := p0 + 0x1d#64
@[expose] def widget_classify_o3PureBlk4 (p0 : BitVec 64) : BitVec 64 :=
  widget_classify_o3PureBlk5 (p0 + 0xb#64)
@[expose] def widget_classify_o3PureBlk9 (p0 : BitVec 64) : BitVec 64 :=
  widget_classify_o3PureBlk11 p0
@[expose] def widget_classify_o3PureBlk3 (p0 p1 : BitVec 64) : BitVec 64 :=
  if Arm64.ConditionHolds .NE (subPState p0 0x1#64) then
    widget_classify_o3PureBlk5 p1
  else
    widget_classify_o3PureBlk4 p1
@[expose] def widget_classify_o3PureBlk2 (p0 p1 p2 : BitVec 64) : BitVec 64 :=
  let v6 : BitVec 64 := ((p0 + (p0 <<< 1)) + p1) ^^^ p2
  let v8 : BitVec 64 := v6 &&& 0x3#64
  if Arm64.ConditionHolds .EQ (subPState v8 0x2#64) then
    widget_classify_o3PureBlk11 v6
  else
    widget_classify_o3PureBlk3 v8 v6
@[expose] def widget_classify_o3PureBlk8 (p0 p1 p2 : BitVec 64) : BitVec 64 :=
  let v5 : BitVec 64 := (p0 ^^^ p1) + (p2 >>> 2)
  let v7 : BitVec 64 := v5 &&& 0x3#64
  if Arm64.ConditionHolds .NE (subPState v7 0x2#64) then
    widget_classify_o3PureBlk3 v7 v5
  else
    widget_classify_o3PureBlk9 v5
@[expose] def widget_classify_o3PureBlk10 (p0 p1 : BitVec 64) : BitVec 64 :=
  let v6 : BitVec 64 := (p1 + (p0 + (p0 <<< 2))) + 0x11#64
  let v8 : BitVec 64 := v6 &&& 0x3#64
  if Arm64.ConditionHolds .NE (subPState v8 0x2#64) then
    widget_classify_o3PureBlk3 v8 v6
  else
    widget_classify_o3PureBlk11 v6
@[expose] def widget_classify_o3PureBlk7 (p0 p1 p2 : BitVec 64) : BitVec 64 :=
  if p0 == 0#64 then widget_classify_o3PureBlk10 p1 p2 else widget_classify_o3PureBlk8 p1 p2 p0
@[expose] def widget_classify_o3PureBlk6 (p0 p1 p2 : BitVec 64) : BitVec 64 :=
  if Arm64.ConditionHolds .CC (subPState p0 0x1f4#64) then
    widget_classify_o3PureBlk10 p1 p0
  else
    widget_classify_o3PureBlk7 p2 p1 p0
@[expose] def widget_classify_o3PureBlk1 (p0 p1 p2 : BitVec 64) : BitVec 64 :=
  if Arm64.ConditionHolds .HI (subPState p0 0xc7#64) then
    widget_classify_o3PureBlk6 p1 p0 p2
  else
    widget_classify_o3PureBlk2 p1 p0 p2
@[expose] def widget_classify_o3PureBlk0 (p0 p1 p2 : BitVec 64) : BitVec 64 :=
  if Arm64.ConditionHolds .HI (subPState p0 0x63#64) then
    widget_classify_o3PureBlk6 p0 p1 p2
  else
    widget_classify_o3PureBlk1 p1 p0 p2

/-- Auto-extracted readable shallow view of Clang `-O3` `widget_classify`. -/
@[expose] def widget_classify_o3Pure (a0 a1 a2 : BitVec 64) : BitVec 64 :=
  widget_classify_o3PureBlk0 a0 a1 a2

theorem widget_classify_o3_extractPure :
    extractPure widget_classify_o3IR = some { fn := widget_classify_o3IR, maxFuel := 12 } := by
  decide +kernel

private theorem widget_classify_o3PureBlk5_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel widget_classify_o3IR symAddr mem (fuel + 1) 5 [.i64 p0] =
      some [.i64 (widget_classify_o3PureBlk5 p0)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o3_ir_5) rfl]
  dsimp only [widget_classify_o3_ir_5, widget_classify_o3PureBlk5]
  ir_pure_blk_ops; ir_pure_blk_ret

private theorem widget_classify_o3PureBlk11_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel widget_classify_o3IR symAddr mem (fuel + 1) 11 [.i64 p0] =
      some [.i64 (widget_classify_o3PureBlk11 p0)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o3_ir_11) rfl]
  dsimp only [widget_classify_o3_ir_11, widget_classify_o3PureBlk11]
  ir_pure_blk_ops; ir_pure_blk_ret

private theorem widget_classify_o3PureBlk4_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel widget_classify_o3IR symAddr mem (fuel + 2) 4 [.i64 p0] =
      some [.i64 (widget_classify_o3PureBlk4 p0)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o3_ir_4) rfl]
  dsimp only [widget_classify_o3_ir_4, widget_classify_o3PureBlk4]
  ir_pure_blk_ops; ir_pure_blk_term
  exact widget_classify_o3PureBlk5_eq symAddr mem fuel _

private theorem widget_classify_o3PureBlk9_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel widget_classify_o3IR symAddr mem (fuel + 2) 9 [.i64 p0] =
      some [.i64 (widget_classify_o3PureBlk9 p0)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o3_ir_9) rfl]
  dsimp only [widget_classify_o3_ir_9, widget_classify_o3PureBlk9]
  ir_pure_blk_ops; ir_pure_blk_term
  exact widget_classify_o3PureBlk11_eq symAddr mem fuel _

private theorem widget_classify_o3PureBlk3_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 : BitVec 64) :
    evalPureFuel widget_classify_o3IR symAddr mem (fuel + 3) 3 [.i64 p0, .i64 p1] =
      some [.i64 (widget_classify_o3PureBlk3 p0 p1)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o3_ir_3) rfl]
  dsimp only [widget_classify_o3_ir_3, widget_classify_o3PureBlk3]
  ir_pure_blk_ops; ir_pure_blk_term
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_classify_o3PureBlk5_eq symAddr mem (fuel + 1) _
  · exact widget_classify_o3PureBlk4_eq symAddr mem fuel _

private theorem widget_classify_o3PureBlk2_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 p2 : BitVec 64) :
    evalPureFuel widget_classify_o3IR symAddr mem (fuel + 4) 2 [.i64 p0, .i64 p1, .i64 p2] =
      some [.i64 (widget_classify_o3PureBlk2 p0 p1 p2)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o3_ir_2) rfl]
  dsimp only [widget_classify_o3_ir_2, widget_classify_o3PureBlk2]
  ir_pure_blk_ops; ir_pure_blk_term
  try rw [show 1 % 64 = 1 from rfl]
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_classify_o3PureBlk11_eq symAddr mem (fuel + 2) _
  · exact widget_classify_o3PureBlk3_eq symAddr mem fuel _ _

private theorem widget_classify_o3PureBlk8_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 p2 : BitVec 64) :
    evalPureFuel widget_classify_o3IR symAddr mem (fuel + 4) 8 [.i64 p0, .i64 p1, .i64 p2] =
      some [.i64 (widget_classify_o3PureBlk8 p0 p1 p2)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o3_ir_8) rfl]
  dsimp only [widget_classify_o3_ir_8, widget_classify_o3PureBlk8]
  ir_pure_blk_ops; ir_pure_blk_term
  try rw [show 2 % 64 = 2 from rfl]
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_classify_o3PureBlk3_eq symAddr mem fuel _ _
  · exact widget_classify_o3PureBlk9_eq symAddr mem (fuel + 1) _

private theorem widget_classify_o3PureBlk10_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 : BitVec 64) :
    evalPureFuel widget_classify_o3IR symAddr mem (fuel + 4) 10 [.i64 p0, .i64 p1] =
      some [.i64 (widget_classify_o3PureBlk10 p0 p1)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o3_ir_10) rfl]
  dsimp only [widget_classify_o3_ir_10, widget_classify_o3PureBlk10]
  ir_pure_blk_ops; ir_pure_blk_term
  try rw [show 2 % 64 = 2 from rfl]
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_classify_o3PureBlk3_eq symAddr mem fuel _ _
  · exact widget_classify_o3PureBlk11_eq symAddr mem (fuel + 2) _

private theorem widget_classify_o3PureBlk7_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 p2 : BitVec 64) :
    evalPureFuel widget_classify_o3IR symAddr mem (fuel + 5) 7 [.i64 p0, .i64 p1, .i64 p2] =
      some [.i64 (widget_classify_o3PureBlk7 p0 p1 p2)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o3_ir_7) rfl]
  dsimp only [widget_classify_o3_ir_7, widget_classify_o3PureBlk7]
  ir_pure_blk_ops; ir_pure_blk_term
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_classify_o3PureBlk10_eq symAddr mem fuel _ _
  · exact widget_classify_o3PureBlk8_eq symAddr mem fuel _ _ _

private theorem widget_classify_o3PureBlk6_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 p2 : BitVec 64) :
    evalPureFuel widget_classify_o3IR symAddr mem (fuel + 6) 6 [.i64 p0, .i64 p1, .i64 p2] =
      some [.i64 (widget_classify_o3PureBlk6 p0 p1 p2)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o3_ir_6) rfl]
  dsimp only [widget_classify_o3_ir_6, widget_classify_o3PureBlk6]
  ir_pure_blk_ops; ir_pure_blk_term
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_classify_o3PureBlk10_eq symAddr mem (fuel + 1) _ _
  · exact widget_classify_o3PureBlk7_eq symAddr mem fuel _ _ _

private theorem widget_classify_o3PureBlk1_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 p2 : BitVec 64) :
    evalPureFuel widget_classify_o3IR symAddr mem (fuel + 7) 1 [.i64 p0, .i64 p1, .i64 p2] =
      some [.i64 (widget_classify_o3PureBlk1 p0 p1 p2)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o3_ir_1) rfl]
  dsimp only [widget_classify_o3_ir_1, widget_classify_o3PureBlk1]
  ir_pure_blk_ops; ir_pure_blk_term
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_classify_o3PureBlk6_eq symAddr mem fuel _ _ _
  · exact widget_classify_o3PureBlk2_eq symAddr mem (fuel + 2) _ _ _

private theorem widget_classify_o3PureBlk0_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 p1 p2 : BitVec 64) :
    evalPureFuel widget_classify_o3IR symAddr mem (fuel + 8) 0 [.i64 p0, .i64 p1, .i64 p2] =
      some [.i64 (widget_classify_o3PureBlk0 p0 p1 p2)] := by
  rw [evalPureFuel_succ_blk (blk := widget_classify_o3_ir_0) rfl]
  dsimp only [widget_classify_o3_ir_0, widget_classify_o3PureBlk0]
  ir_pure_blk_ops; ir_pure_blk_term
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_classify_o3PureBlk6_eq symAddr mem (fuel + 1) _ _ _
  · exact widget_classify_o3PureBlk1_eq symAddr mem fuel _ _ _

theorem widget_classify_o3Pure_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (a0 a1 a2 : BitVec 64) :
    evalPure { fn := widget_classify_o3IR, maxFuel := 12 } symAddr mem [.i64 a0, .i64 a1, .i64 a2] =
      some [.i64 (widget_classify_o3Pure a0 a1 a2)] :=
  widget_classify_o3PureBlk0_eq symAddr mem 4 a0 a1 a2


end VDec.Testing.CrossOpt
