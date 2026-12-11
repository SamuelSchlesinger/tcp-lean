/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import ProofLib.VDec.Extract.State
public import TcpImpl.Generated.Atoms
public import ProofLib.VDec.High.Fuse
public import ProofLib.VDec.High.Norm
public import ProofLib.VDec.High.Control
public import ProofLib.VDec.High.NatLoops

/-!
# Decompiled `LowIR` + Translation Certificate for `tcpExec` (`.text.tcp_exec`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace TcpImpl.Generated.Exec

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract VDec.High TcpImpl

private def tcpExec_blkBytes_0 : List (BitVec 8) :=
  [0x28#8, 0x84#8, 0x40#8, 0xf8#8, 0xa8#8, 0x04#8, 0x00#8, 0xb4#8]

@[expose] def tcpExec_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.PostIndex (.gpr 1#5) 0x8#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 8#5) 0x94#64 } }

private def tcpExec_blkBytes_1 : List (BitVec 8) :=
  [0xe9#8, 0x03#8, 0x1f#8, 0xaa#8]

@[expose] def tcpExec_blk_1 : FnMachBlock :=
  { startOff := 8,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

private def tcpExec_blkBytes_2 : List (BitVec 8) :=
  [0x2a#8, 0x78#8, 0x69#8, 0xf8#8, 0x4b#8, 0x75#8, 0x50#8, 0xd3#8, 0x4c#8, 0xb5#8, 0x60#8, 0xd3#8, 0x4d#8, 0xf5#8, 0x70#8, 0xd3#8, 0x4e#8, 0xfd#8, 0x60#8, 0xd3#8, 0x0b#8, 0x78#8, 0x6b#8, 0xb8#8, 0x0c#8, 0x78#8, 0x6c#8, 0xb8#8, 0x7f#8, 0x01#8, 0x00#8, 0x71#8, 0x0d#8, 0x78#8, 0x6d#8, 0xb8#8, 0xad#8, 0x01#8, 0x8c#8, 0x1a#8, 0x4a#8, 0x09#8, 0x00#8, 0x72#8, 0xcd#8, 0x01#8, 0x8d#8, 0x1a#8, 0x8e#8, 0x01#8, 0x0b#8, 0x0b#8, 0x5f#8, 0x05#8, 0x00#8, 0x71#8, 0xcd#8, 0x01#8, 0x8d#8, 0x1a#8, 0x6e#8, 0x01#8, 0x0c#8, 0x6b#8, 0xef#8, 0x27#8, 0x9f#8, 0x1a#8, 0xf0#8, 0x17#8, 0x9f#8, 0x1a#8, 0x5f#8, 0x09#8, 0x00#8, 0x71#8, 0xcd#8, 0x01#8, 0x8d#8, 0x1a#8, 0x8e#8, 0x01#8, 0x0b#8, 0x0a#8, 0x5f#8, 0x0d#8, 0x00#8, 0x71#8, 0x8b#8, 0x01#8, 0x0b#8, 0x2a#8, 0xcd#8, 0x01#8, 0x8d#8, 0x1a#8, 0x5f#8, 0x11#8, 0x00#8, 0x71#8, 0x6b#8, 0x01#8, 0x8d#8, 0x1a#8, 0x5f#8, 0x15#8, 0x00#8, 0x71#8, 0xeb#8, 0x01#8, 0x8b#8, 0x1a#8, 0x5f#8, 0x19#8, 0x00#8, 0x71#8, 0x0a#8, 0x02#8, 0x8b#8, 0x1a#8, 0x0b#8, 0x08#8, 0x09#8, 0x8b#8, 0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0x6a#8, 0x01#8, 0x02#8, 0xb9#8, 0xc3#8, 0xfb#8, 0xff#8, 0x54#8]

@[expose] def tcpExec_blk_2 : FnMachBlock :=
  { startOff := 12,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.RegOffset (.gpr 1#5) (.gpr 9#5) .UXTX 3) },
      { inst := .bitfield .W64 .UBFM (.gpr 11#5) (.gpr 10#5) 16 29 },
      { inst := .bitfield .W64 .UBFM (.gpr 12#5) (.gpr 10#5) 32 45 },
      { inst := .bitfield .W64 .UBFM (.gpr 13#5) (.gpr 10#5) 48 61 },
      { inst := .bitfield .W64 .UBFM (.gpr 14#5) (.gpr 10#5) 32 63 },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.RegOffset (.gpr 0#5) (.gpr 11#5) .UXTX 2) },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.RegOffset (.gpr 0#5) (.gpr 12#5) .UXTX 2) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 11#5) 0#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.RegOffset (.gpr 0#5) (.gpr 13#5) .UXTX 2) },
      { inst := .condSelect .W32 .CSEL (.gpr 13#5) (.gpr 13#5) (.gpr 12#5) .EQ },
      { inst := .logicalImm .W32 .ANDS (.gpr 10#5) (.gpr 10#5) 0x700000007#64 },
      { inst := .condSelect .W32 .CSEL (.gpr 13#5) (.gpr 14#5) (.gpr 13#5) .EQ },
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 12#5) (.gpr 11#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 1#12 false },
      { inst := .condSelect .W32 .CSEL (.gpr 13#5) (.gpr 14#5) (.gpr 13#5) .EQ },
      { inst := .addSubShift .W32 .SUBS (.gpr 14#5) (.gpr 11#5) (.gpr 12#5) .LSL 0 },
      { inst := .condSelect .W32 .CSINC (.gpr 15#5) (.xzr) (.xzr) .CS },
      { inst := .condSelect .W32 .CSINC (.gpr 16#5) (.xzr) (.xzr) .NE },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 2#12 false },
      { inst := .condSelect .W32 .CSEL (.gpr 13#5) (.gpr 14#5) (.gpr 13#5) .EQ },
      { inst := .logicalShift .W32 .AND (.gpr 14#5) (.gpr 12#5) (.gpr 11#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 3#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.gpr 12#5) (.gpr 11#5) .LSL 0 },
      { inst := .condSelect .W32 .CSEL (.gpr 13#5) (.gpr 14#5) (.gpr 13#5) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 4#12 false },
      { inst := .condSelect .W32 .CSEL (.gpr 11#5) (.gpr 11#5) (.gpr 13#5) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 5#12 false },
      { inst := .condSelect .W32 .CSEL (.gpr 11#5) (.gpr 15#5) (.gpr 11#5) .EQ },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 6#12 false },
      { inst := .condSelect .W32 .CSEL (.gpr 10#5) (.gpr 16#5) (.gpr 11#5) .EQ },
      { inst := .addSubShift .W64 .ADD (.gpr 11#5) (.gpr 0#5) (.gpr 9#5) .LSL 2 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 9#5) (.gpr 8#5) .LSL 0 },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.gpr 11#5) 0x200#64) }
    ],
    term := some { inst := .bCond .CC 0xffffffffffffff78#64 } }

private def tcpExec_blkBytes_3 : List (BitVec 8) :=
  [0x08#8, 0x08#8, 0x08#8, 0x8b#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8]

@[expose] def tcpExec_blk_3 : FnMachBlock :=
  { startOff := 152,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 8#5) .LSL 2 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

private def tcpExec_blkBytes_4 : List (BitVec 8) :=
  [0x0a#8, 0x79#8, 0x69#8, 0xb8#8, 0x0a#8, 0x78#8, 0x29#8, 0xb8#8, 0x29#8, 0x05#8, 0x00#8, 0x91#8, 0x3f#8, 0x01#8, 0x02#8, 0xf1#8, 0x83#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def tcpExec_blk_4 : FnMachBlock :=
  { startOff := 160,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.RegOffset (.gpr 8#5) (.gpr 9#5) .UXTX 2) },
      { inst := .str .W32 (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 9#5) .UXTX 2) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 9#5) 128#12 false }
    ],
    term := some { inst := .bCond .CC 0xfffffffffffffff0#64 } }

private def tcpExec_blkBytes_5 : List (BitVec 8) :=
  [0x0b#8, 0xe0#8, 0x41#8, 0xb9#8, 0x0c#8, 0xe4#8, 0x41#8, 0xb9#8, 0x08#8, 0x40#8, 0x40#8, 0x91#8, 0x09#8, 0xe8#8, 0x41#8, 0xb9#8, 0x29#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def tcpExec_blk_5 : FnMachBlock :=
  { startOff := 180,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x1e0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 0#5) 0x1e4#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 0#5) 16#12 true },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x1e8#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 9#5) 0x24#64 } }

private def tcpExec_blkBytes_6 : List (BitVec 8) :=
  [0xea#8, 0x03#8, 0x1f#8, 0xaa#8, 0x0b#8, 0x01#8, 0x0b#8, 0x8b#8, 0x0c#8, 0x01#8, 0x0c#8, 0x8b#8]

@[expose] def tcpExec_blk_6 : FnMachBlock :=
  { startOff := 200,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 10#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 11#5) (.gpr 8#5) (.gpr 11#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 12#5) (.gpr 8#5) (.gpr 12#5) .LSL 0 }
    ],
    term := none }

private def tcpExec_blkBytes_7 : List (BitVec 8) :=
  [0x6d#8, 0x69#8, 0x6a#8, 0x38#8, 0x8d#8, 0x69#8, 0x2a#8, 0x38#8, 0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0x5f#8, 0x01#8, 0x09#8, 0xeb#8, 0x83#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def tcpExec_blk_7 : FnMachBlock :=
  { startOff := 212,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.RegOffset (.gpr 11#5) (.gpr 10#5) .UXTX 0) },
      { inst := .str .B8 (.gpr 13#5) (.RegOffset (.gpr 12#5) (.gpr 10#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 10#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CC 0xfffffffffffffff0#64 } }

private def tcpExec_blkBytes_8 : List (BitVec 8) :=
  [0x0b#8, 0xec#8, 0x41#8, 0xb9#8, 0x0c#8, 0xf0#8, 0x41#8, 0xb9#8, 0x09#8, 0xf4#8, 0x41#8, 0xb9#8, 0x29#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def tcpExec_blk_8 : FnMachBlock :=
  { startOff := 232,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 0#5) 0x1ec#64) },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 0#5) 0x1f0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x1f4#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 9#5) 0x24#64 } }

private def tcpExec_blkBytes_9 : List (BitVec 8) :=
  [0xea#8, 0x03#8, 0x1f#8, 0xaa#8, 0x0b#8, 0x01#8, 0x0b#8, 0x8b#8, 0x08#8, 0x01#8, 0x0c#8, 0x8b#8]

@[expose] def tcpExec_blk_9 : FnMachBlock :=
  { startOff := 248,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 10#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 11#5) (.gpr 8#5) (.gpr 11#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 12#5) .LSL 0 }
    ],
    term := none }

private def tcpExec_blkBytes_10 : List (BitVec 8) :=
  [0x6c#8, 0x69#8, 0x6a#8, 0x38#8, 0x0c#8, 0x69#8, 0x2a#8, 0x38#8, 0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0x5f#8, 0x01#8, 0x09#8, 0xeb#8, 0x83#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def tcpExec_blk_10 : FnMachBlock :=
  { startOff := 260,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.RegOffset (.gpr 11#5) (.gpr 10#5) .UXTX 0) },
      { inst := .str .B8 (.gpr 12#5) (.RegOffset (.gpr 8#5) (.gpr 10#5) .UXTX 0) },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 10#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CC 0xfffffffffffffff0#64 } }

private def tcpExec_blkBytes_11 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def tcpExec_blk_11 : FnMachBlock :=
  { startOff := 280,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def tcpExecMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [tcpExec_blk_0, tcpExec_blk_1, tcpExec_blk_2, tcpExec_blk_3, tcpExec_blk_4, tcpExec_blk_5, tcpExec_blk_6, tcpExec_blk_7, tcpExec_blk_8, tcpExec_blk_9, tcpExec_blk_10, tcpExec_blk_11] }

@[expose] def tcpExecHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 9#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 9#5, .i64), (.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 12#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def tcpExec_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %2
      .pure .add64 [1, 0],  -- %3
      .load .X64 false true 2  -- %4
    ],
    term := .condBr (.eqZero64 0) 3 [4, 0] 1 [1, 4, 0] }

-- Block 1 (%0=x1, %1=x0, %2=x8)
@[expose] def tcpExec_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [1, 0]  -- %5
    ],
    term := .jump 2 [5, 0, 4, 3] }

-- Block 2 (%0=x1, %1=x9, %2=x0, %3=x8)
@[expose] def tcpExec_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 3) [2],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.ubfm64 16 29) [0],  -- %7
      .pure (.ubfm64 32 45) [1],  -- %8
      .pure (.ubfm64 48 61) [2],  -- %9
      .pure (.lsr64Imm 32) [3],  -- %10
      .pure (.shl64Imm 2) [3],  -- %11
      .pure .add64 [9, 0],  -- %12
      .load .W32 false false 0,  -- %13
      .pure (.shl64Imm 2) [5],  -- %14
      .pure .add64 [12, 0],  -- %15
      .load .W32 false false 0,  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .sub32 [4, 0],  -- %18
      .pure .subFlags32 [5, 1],  -- %19
      .pure (.shl64Imm 2) [10],  -- %20
      .pure .add64 [18, 0],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.csel32 .EQ) [0, 6, 3],  -- %23
      .pure .trunc64to32 [17],  -- %24
      .pure (.const32 0x7#32) [],  -- %25
      .pure .and32 [1, 0],  -- %26
      .pure .andFlags32 [2, 1],  -- %27
      .pure .trunc64to32 [17],  -- %28
      .pure (.csel32 .EQ) [0, 5, 1],  -- %29
      .pure .add32 [13, 16],  -- %30
      .pure (.const32 0x1#32) [],  -- %31
      .pure .sub32 [5, 0],  -- %32
      .pure .subFlags32 [6, 1],  -- %33
      .pure (.csel32 .EQ) [3, 4, 0],  -- %34
      .pure .sub32 [21, 18],  -- %35
      .pure .subFlags32 [22, 19],  -- %36
      .pure (.const32 0x0#32) [],  -- %37
      .pure (.const32 0x0#32) [],  -- %38
      .pure (.csinc32 .CS) [1, 0, 2],  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure (.const32 0x0#32) [],  -- %41
      .pure (.csinc32 .NE) [1, 0, 5],  -- %42
      .pure (.const32 0x2#32) [],  -- %43
      .pure .sub32 [17, 0],  -- %44
      .pure .subFlags32 [18, 1],  -- %45
      .pure (.csel32 .EQ) [10, 11, 0],  -- %46
      .pure .and32 [30, 33],  -- %47
      .pure (.const32 0x3#32) [],  -- %48
      .pure .sub32 [22, 0],  -- %49
      .pure .subFlags32 [23, 1],  -- %50
      .pure .or32 [34, 37],  -- %51
      .pure (.csel32 .EQ) [4, 5, 1],  -- %52
      .pure (.const32 0x4#32) [],  -- %53
      .pure .sub32 [27, 0],  -- %54
      .pure .subFlags32 [28, 1],  -- %55
      .pure (.csel32 .EQ) [4, 3, 0],  -- %56
      .pure (.const32 0x5#32) [],  -- %57
      .pure .sub32 [31, 0],  -- %58
      .pure .subFlags32 [32, 1],  -- %59
      .pure (.csel32 .EQ) [20, 3, 0],  -- %60
      .pure (.const32 0x6#32) [],  -- %61
      .pure .sub32 [35, 0],  -- %62
      .pure .subFlags32 [36, 1],  -- %63
      .pure (.csel32 .EQ) [21, 3, 0],  -- %64
      .pure (.shl64Imm 2) [63],  -- %65
      .pure .add64 [63, 0],  -- %66
      .pure (.const64 0x1#64) [],  -- %67
      .pure .add64 [66, 0],  -- %68
      .pure .sub64 [0, 65],  -- %69
      .pure .subFlags64 [1, 66],  -- %70
      .pure (.const64 0x200#64) [],  -- %71
      .pure .add64 [5, 0],  -- %72
      .store .W32 0 8  -- effect
    ],
    term := .condBr (.flags .CC 2) 2 [72, 4, 70, 69] 3 [70, 69] }

-- Block 3 (%0=x0, %1=x8)
@[expose] def tcpExec_ir_3 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [0],  -- %2
      .pure .add64 [2, 0],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [1, 0]  -- %6
    ],
    term := .jump 4 [3, 0, 6] }

-- Block 4 (%0=x8, %1=x9, %2=x0)
@[expose] def tcpExec_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [1],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.shl64Imm 2) [4],  -- %6
      .pure .add64 [4, 0],  -- %7
      .store .W32 0 2,  -- effect
      .pure (.const64 0x1#64) [],  -- %8
      .pure .add64 [7, 0],  -- %9
      .pure (.const64 0x80#64) [],  -- %10
      .pure .sub64 [1, 0],  -- %11
      .pure .subFlags64 [2, 1]  -- %12
    ],
    term := .condBr (.flags .CC 0) 4 [12, 3, 10] 5 [10] }

-- Block 5 (%0=x0)
@[expose] def tcpExec_ir_5 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x1e0#64) [],  -- %1
      .pure .add64 [1, 0],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.const64 0x1e4#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .W32 false false 0,  -- %6
      .pure (.const64 0x10000#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .pure (.const64 0x1e8#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .pure .zext32to64 [0],  -- %12
      .pure .zext32to64 [9],  -- %13
      .pure .zext32to64 [7],  -- %14
      .pure .zext32to64 [3]  -- %15
    ],
    term := .condBr (.eqZero64 3) 8 [15, 7] 6 [7, 2, 1, 0, 15] }

-- Block 6 (%0=x8, %1=x11, %2=x12, %3=x9, %4=x0)
@[expose] def tcpExec_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [1, 0],  -- %7
      .pure .add64 [7, 6],  -- %8
      .pure .add64 [8, 6]  -- %9
    ],
    term := .jump 7 [1, 2, 0, 6, 5, 9] }

-- Block 7 (%0=x11, %1=x10, %2=x12, %3=x9, %4=x0, %5=x8)
@[expose] def tcpExec_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .load .B8 false false 0,  -- %7
      .pure .add64 [5, 6],  -- %8
      .store .B8 0 1,  -- effect
      .pure (.const64 0x1#64) [],  -- %9
      .pure .add64 [8, 0],  -- %10
      .pure .sub64 [0, 7],  -- %11
      .pure .subFlags64 [1, 8]  -- %12
    ],
    term := .condBr (.flags .CC 0) 7 [12, 2, 10, 9, 8, 7] 8 [8, 7] }

-- Block 8 (%0=x0, %1=x8)
@[expose] def tcpExec_ir_8 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x1ec#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .W32 false false 0,  -- %4
      .pure (.const64 0x1f0#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.const64 0x1f4#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure .zext32to64 [0],  -- %11
      .pure .zext32to64 [7],  -- %12
      .pure .zext32to64 [5],  -- %13
      .pure .zext32to64 [3]  -- %14
    ],
    term := .condBr (.eqZero64 3) 11 [] 9 [13, 2, 1, 0] }

-- Block 9 (%0=x8, %1=x11, %2=x12, %3=x9)
@[expose] def tcpExec_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [1, 0],  -- %6
      .pure .add64 [6, 5],  -- %7
      .pure .add64 [7, 5]  -- %8
    ],
    term := .jump 10 [1, 2, 0, 5] }

-- Block 10 (%0=x11, %1=x10, %2=x8, %3=x9)
@[expose] def tcpExec_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [3, 2],  -- %4
      .load .B8 false false 0,  -- %5
      .pure .add64 [3, 4],  -- %6
      .store .B8 0 1,  -- effect
      .pure (.const64 0x1#64) [],  -- %7
      .pure .add64 [6, 0],  -- %8
      .pure .sub64 [0, 5],  -- %9
      .pure .subFlags64 [1, 6]  -- %10
    ],
    term := .condBr (.flags .CC 0) 10 [10, 2, 8, 7] 11 [] }

-- Block 11 (no params)
@[expose] def tcpExec_ir_11 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

@[expose] def tcpExecIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [],
    allocas := [],
    blocks := [tcpExec_ir_0, tcpExec_ir_1, tcpExec_ir_2, tcpExec_ir_3, tcpExec_ir_4, tcpExec_ir_5, tcpExec_ir_6, tcpExec_ir_7, tcpExec_ir_8, tcpExec_ir_9, tcpExec_ir_10, tcpExec_ir_11] }

private def tcpExecBlockOffs : List Nat := [0, 8, 12, 152, 160, 180, 200, 212, 232, 248, 260, 280]

private def tcpExecChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], tcpExec_blkBytes_0), ([], tcpExec_blkBytes_1), ([], tcpExec_blkBytes_2), ([], tcpExec_blkBytes_3), ([], tcpExec_blkBytes_4), ([], tcpExec_blkBytes_5), ([], tcpExec_blkBytes_6), ([], tcpExec_blkBytes_7), ([], tcpExec_blkBytes_8), ([], tcpExec_blkBytes_9), ([], tcpExec_blkBytes_10), ([], tcpExec_blkBytes_11)]

private def tcpExecTail : List (BitVec 8) := []

private theorem tcpExec_meta_ok :
    checkFnCertMeta tcp_execAtom tcpExecMachCFG tcpExecHints tcpExecIR tcpExecChunks tcpExecTail tcpExecBlockOffs = true := by
  decide +kernel

private theorem tcpExec_blk0_mach :
    checkFnMachBlockBytes tcp_execAtom.relocs tcpExec_blkBytes_0 tcpExec_blk_0 = true := by
  decide +kernel
private theorem tcpExec_blk0_lift :
    (liftFnBlockFast tcpExecBlockOffs tcpExecHints 0 tcpExec_blk_0 == some tcpExec_ir_0) = true := by
  decide +kernel
private theorem tcpExec_blk1_mach :
    checkFnMachBlockBytes tcp_execAtom.relocs tcpExec_blkBytes_1 tcpExec_blk_1 = true := by
  decide +kernel
private theorem tcpExec_blk1_lift :
    (liftFnBlockFast tcpExecBlockOffs tcpExecHints 1 tcpExec_blk_1 == some tcpExec_ir_1) = true := by
  decide +kernel
private theorem tcpExec_blk2_mach :
    checkFnMachBlockBytes tcp_execAtom.relocs tcpExec_blkBytes_2 tcpExec_blk_2 = true := by
  decide +kernel
private theorem tcpExec_blk2_lift :
    (liftFnBlockFast tcpExecBlockOffs tcpExecHints 2 tcpExec_blk_2 == some tcpExec_ir_2) = true := by
  decide +kernel
private theorem tcpExec_blk3_mach :
    checkFnMachBlockBytes tcp_execAtom.relocs tcpExec_blkBytes_3 tcpExec_blk_3 = true := by
  decide +kernel
private theorem tcpExec_blk3_lift :
    (liftFnBlockFast tcpExecBlockOffs tcpExecHints 3 tcpExec_blk_3 == some tcpExec_ir_3) = true := by
  decide +kernel
private theorem tcpExec_blk4_mach :
    checkFnMachBlockBytes tcp_execAtom.relocs tcpExec_blkBytes_4 tcpExec_blk_4 = true := by
  decide +kernel
private theorem tcpExec_blk4_lift :
    (liftFnBlockFast tcpExecBlockOffs tcpExecHints 4 tcpExec_blk_4 == some tcpExec_ir_4) = true := by
  decide +kernel
private theorem tcpExec_blk5_mach :
    checkFnMachBlockBytes tcp_execAtom.relocs tcpExec_blkBytes_5 tcpExec_blk_5 = true := by
  decide +kernel
private theorem tcpExec_blk5_lift :
    (liftFnBlockFast tcpExecBlockOffs tcpExecHints 5 tcpExec_blk_5 == some tcpExec_ir_5) = true := by
  decide +kernel
private theorem tcpExec_blk6_mach :
    checkFnMachBlockBytes tcp_execAtom.relocs tcpExec_blkBytes_6 tcpExec_blk_6 = true := by
  decide +kernel
private theorem tcpExec_blk6_lift :
    (liftFnBlockFast tcpExecBlockOffs tcpExecHints 6 tcpExec_blk_6 == some tcpExec_ir_6) = true := by
  decide +kernel
private theorem tcpExec_blk7_mach :
    checkFnMachBlockBytes tcp_execAtom.relocs tcpExec_blkBytes_7 tcpExec_blk_7 = true := by
  decide +kernel
private theorem tcpExec_blk7_lift :
    (liftFnBlockFast tcpExecBlockOffs tcpExecHints 7 tcpExec_blk_7 == some tcpExec_ir_7) = true := by
  decide +kernel
private theorem tcpExec_blk8_mach :
    checkFnMachBlockBytes tcp_execAtom.relocs tcpExec_blkBytes_8 tcpExec_blk_8 = true := by
  decide +kernel
private theorem tcpExec_blk8_lift :
    (liftFnBlockFast tcpExecBlockOffs tcpExecHints 8 tcpExec_blk_8 == some tcpExec_ir_8) = true := by
  decide +kernel
private theorem tcpExec_blk9_mach :
    checkFnMachBlockBytes tcp_execAtom.relocs tcpExec_blkBytes_9 tcpExec_blk_9 = true := by
  decide +kernel
private theorem tcpExec_blk9_lift :
    (liftFnBlockFast tcpExecBlockOffs tcpExecHints 9 tcpExec_blk_9 == some tcpExec_ir_9) = true := by
  decide +kernel
private theorem tcpExec_blk10_mach :
    checkFnMachBlockBytes tcp_execAtom.relocs tcpExec_blkBytes_10 tcpExec_blk_10 = true := by
  decide +kernel
private theorem tcpExec_blk10_lift :
    (liftFnBlockFast tcpExecBlockOffs tcpExecHints 10 tcpExec_blk_10 == some tcpExec_ir_10) = true := by
  decide +kernel
private theorem tcpExec_blk11_mach :
    checkFnMachBlockBytes tcp_execAtom.relocs tcpExec_blkBytes_11 tcpExec_blk_11 = true := by
  decide +kernel
private theorem tcpExec_blk11_lift :
    (liftFnBlockFast tcpExecBlockOffs tcpExecHints 11 tcpExec_blk_11 == some tcpExec_ir_11) = true := by
  decide +kernel

theorem tcpExec_decompiled :
    checkFnDecompiled tcp_execAtom tcpExecMachCFG tcpExecHints tcpExecIR = true :=
  checkFnDecompiled_of_perBlock tcpExecChunks tcpExecTail tcpExecBlockOffs tcpExec_meta_ok
    (.cons tcpExec_blk0_mach (.cons tcpExec_blk1_mach (.cons tcpExec_blk2_mach (.cons tcpExec_blk3_mach (.cons tcpExec_blk4_mach (.cons tcpExec_blk5_mach (.cons tcpExec_blk6_mach (.cons tcpExec_blk7_mach (.cons tcpExec_blk8_mach (.cons tcpExec_blk9_mach (.cons tcpExec_blk10_mach (.cons tcpExec_blk11_mach .nil))))))))))))
    (.cons tcpExec_blk0_lift (.cons tcpExec_blk1_lift (.cons tcpExec_blk2_lift (.cons tcpExec_blk3_lift (.cons tcpExec_blk4_lift (.cons tcpExec_blk5_lift (.cons tcpExec_blk6_lift (.cons tcpExec_blk7_lift (.cons tcpExec_blk8_lift (.cons tcpExec_blk9_lift (.cons tcpExec_blk10_lift (.cons tcpExec_blk11_lift .nil))))))))))))

theorem tcpExec_all64 : tcpExecHints.allBlockIn64 = true := by
  decide +kernel

theorem tcpExec_relocs_eq : tcp_execAtom.relocs = [] := rfl

/-! ## Extracted Readable Fuel-Indexed Shallow View (`--emit-pure`, Per-SCC / Per-Block TV) -/

@[expose] def tcpExecPureFuelBlk11 (_ro : List ReadRegion) : Nat → List RWRegion → Option (List RWRegion)
  | 0, _ => none
  | _ + 1, rw =>
      some rw

abbrev tcpExecPureFuelBlk11_zero := @tcpExecPureFuelBlk11.eq_1
abbrev tcpExecPureFuelBlk11_succ := @tcpExecPureFuelBlk11.eq_2

theorem tcpExecPureFuelBlk11_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro fuel 11 [] rw =
      (tcpExecPureFuelBlk11 ro fuel rw).map (fun rw' => (([] : List Val), rw')) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalStateFuel_succ_blk (blk := tcpExec_ir_11) rfl, tcpExecPureFuelBlk11.eq_2]
    delta tcpExec_ir_11
    ir_state_blk_ops
    ir_state_blk_ret

@[expose] def tcpExecBlk10Step (ro : List ReadRegion) (kt : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (kf : List RWRegion → Option (List RWRegion)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) := do
  let v4 : BitVec 64 := p0 + p1
  let bs5 ← readStateMem ro rw v4 .B8
  let v5 : BitVec 32 := (bs5.headD 0#8).zeroExtend 32
  let v6 : BitVec 64 := p2 + p1
  let rw ← writeRWRegions rw v6 [v5.truncate 8]
  let v7 : BitVec 64 := 0x1#64
  let v8 : BitVec 64 := p1 + v7
  let v10 : PState := subPState v8 p3
  if Arm64.ConditionHolds .CC v10 then
    kt p0 v8 p2 p3 rw
  else
    kf rw

private theorem tcpExecBlk10Step_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (kt : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (hkt : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (rw : List RWRegion), evalStateFuel tcpExecIR symAddr ro fuel 10 [.i64 q0, .i64 q1, .i64 q2, .i64 q3] rw = (kt q0 q1 q2 q3 rw).map (fun rw' => (([] : List Val), rw'))) (kf : List RWRegion → Option (List RWRegion)) (hkf : ∀ (rw : List RWRegion), evalStateFuel tcpExecIR symAddr ro fuel 11 [] rw = (kf rw).map (fun rw' => (([] : List Val), rw'))) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro (fuel + 1) 10 [.i64 p0, .i64 p1, .i64 p2, .i64 p3] rw =
      (tcpExecBlk10Step ro kt kf p0 p1 p2 p3 rw).map (fun rw' => (([] : List Val), rw')) := by
  rw [evalStateFuel_succ_blk (blk := tcpExec_ir_10) rfl]
  delta tcpExec_ir_10 tcpExecBlk10Step
  ir_state_blk_ops
  ir_state_blk_load
  ir_state_blk_store
  ir_state_blk_term
  refine ite_bool_congr_map _ _ _ _ ?_ ?_
  · exact hkt _ _ _ _ _
  · exact hkf _

mutual
@[expose] def tcpExecPureFuelBlk10 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _, _, _ => none
  | fuel + 1, p0, p1, p2, p3, rw => do
      let v4 : BitVec 64 := p0 + p1
      let bs5 ← readStateMem ro rw v4 .B8
      let v5 : BitVec 32 := (bs5.headD 0#8).zeroExtend 32
      let v6 : BitVec 64 := p2 + p1
      let rw ← writeRWRegions rw v6 [v5.truncate 8]
      let v7 : BitVec 64 := 0x1#64
      let v8 : BitVec 64 := p1 + v7
      let v10 : PState := subPState v8 p3
      if Arm64.ConditionHolds .CC v10 then
        tcpExecPureFuelBlk10 ro fuel p0 v8 p2 p3 rw
      else
        tcpExecPureFuelBlk11 ro fuel rw
end

abbrev tcpExecPureFuelBlk10_zero := @tcpExecPureFuelBlk10.eq_1
abbrev tcpExecPureFuelBlk10_succ := @tcpExecPureFuelBlk10.eq_2

private theorem tcpExecPureFuelScc0_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (fuel : Nat) :
    (∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion), evalStateFuel tcpExecIR symAddr ro fuel 10 [.i64 p0, .i64 p1, .i64 p2, .i64 p3] rw = (tcpExecPureFuelBlk10 ro fuel p0 p1 p2 p3 rw).map (fun rw' => (([] : List Val), rw'))) := by
  induction fuel with
  | zero => exact fun _ _ _ _ _ => rfl
  | succ fuel ih10 =>
      intro p0 p1 p2 p3 rw
      rw [tcpExecPureFuelBlk10.eq_2]; exact tcpExecBlk10Step_eq symAddr ro fuel (tcpExecPureFuelBlk10 ro fuel) ih10 (tcpExecPureFuelBlk11 ro fuel) (tcpExecPureFuelBlk11_eq symAddr ro fuel) p0 p1 p2 p3 rw

theorem tcpExecPureFuelBlk10_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro fuel 10 [.i64 p0, .i64 p1, .i64 p2, .i64 p3] rw =
      (tcpExecPureFuelBlk10 ro fuel p0 p1 p2 p3 rw).map (fun rw' => (([] : List Val), rw')) :=
  tcpExecPureFuelScc0_eq symAddr ro fuel p0 p1 p2 p3 rw

@[expose] def tcpExecPureFuelBlk9 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _, _, _ => none
  | fuel + 1, p0, p1, p2, p3, rw =>
      let v4 : BitVec 64 := 0x0#64
      let v5 : BitVec 64 := 0x0#64
      let v6 : BitVec 64 := v4 ||| v5
      let v7 : BitVec 64 := p0 + p1
      let v8 : BitVec 64 := p0 + p2
      tcpExecPureFuelBlk10 ro fuel v7 v6 v8 p3 rw

abbrev tcpExecPureFuelBlk9_zero := @tcpExecPureFuelBlk9.eq_1
abbrev tcpExecPureFuelBlk9_succ := @tcpExecPureFuelBlk9.eq_2

theorem tcpExecPureFuelBlk9_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro fuel 9 [.i64 p0, .i64 p1, .i64 p2, .i64 p3] rw =
      (tcpExecPureFuelBlk9 ro fuel p0 p1 p2 p3 rw).map (fun rw' => (([] : List Val), rw')) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalStateFuel_succ_blk (blk := tcpExec_ir_9) rfl, tcpExecPureFuelBlk9.eq_2]
    delta tcpExec_ir_9
    ir_state_blk_ops
    ir_state_blk_term
    exact tcpExecPureFuelBlk10_eq symAddr ro fuel _ _ _ _ _

@[expose] def tcpExecPureFuelBlk8 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, rw => do
      let v2 : BitVec 64 := 0x1ec#64
      let v3 : BitVec 64 := p0 + v2
      let bs4 ← readStateMem ro rw v3 .W32
      let v4 : BitVec 32 := Arm64.word32OfBytesLE bs4 0
      let v5 : BitVec 64 := 0x1f0#64
      let v6 : BitVec 64 := p0 + v5
      let bs7 ← readStateMem ro rw v6 .W32
      let v7 : BitVec 32 := Arm64.word32OfBytesLE bs7 0
      let v8 : BitVec 64 := 0x1f4#64
      let v9 : BitVec 64 := p0 + v8
      let bs10 ← readStateMem ro rw v9 .W32
      let v10 : BitVec 32 := Arm64.word32OfBytesLE bs10 0
      let v11 : BitVec 64 := v10.zeroExtend 64
      let v12 : BitVec 64 := v4.zeroExtend 64
      let v13 : BitVec 64 := v7.zeroExtend 64
      let v14 : BitVec 64 := v10.zeroExtend 64
      if v11 == 0#64 then
        tcpExecPureFuelBlk11 ro fuel rw
      else
        tcpExecPureFuelBlk9 ro fuel p1 v12 v13 v14 rw

abbrev tcpExecPureFuelBlk8_zero := @tcpExecPureFuelBlk8.eq_1
abbrev tcpExecPureFuelBlk8_succ := @tcpExecPureFuelBlk8.eq_2

theorem tcpExecPureFuelBlk8_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro fuel 8 [.i64 p0, .i64 p1] rw =
      (tcpExecPureFuelBlk8 ro fuel p0 p1 rw).map (fun rw' => (([] : List Val), rw')) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalStateFuel_succ_blk (blk := tcpExec_ir_8) rfl, tcpExecPureFuelBlk8.eq_2]
    delta tcpExec_ir_8
    ir_state_blk_ops
    ir_state_blk_load
    ir_state_blk_load
    ir_state_blk_load
    ir_state_blk_term
    refine ite_bool_congr_map _ _ _ _ ?_ ?_
    · exact tcpExecPureFuelBlk11_eq symAddr ro fuel _
    · exact tcpExecPureFuelBlk9_eq symAddr ro fuel _ _ _ _ _

@[expose] def tcpExecBlk7Step (ro : List ReadRegion) (kt : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (kf : BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) := do
  let v6 : BitVec 64 := p0 + p1
  let bs7 ← readStateMem ro rw v6 .B8
  let v7 : BitVec 32 := (bs7.headD 0#8).zeroExtend 32
  let v8 : BitVec 64 := p2 + p1
  let rw ← writeRWRegions rw v8 [v7.truncate 8]
  let v9 : BitVec 64 := 0x1#64
  let v10 : BitVec 64 := p1 + v9
  let v12 : PState := subPState v10 p3
  if Arm64.ConditionHolds .CC v12 then
    kt p0 v10 p2 p3 p4 p5 rw
  else
    kf p4 p5 rw

private theorem tcpExecBlk7Step_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (kt : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (hkt : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (rw : List RWRegion), evalStateFuel tcpExecIR symAddr ro fuel 7 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5] rw = (kt q0 q1 q2 q3 q4 q5 rw).map (fun rw' => (([] : List Val), rw'))) (kf : BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (hkf : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (rw : List RWRegion), evalStateFuel tcpExecIR symAddr ro fuel 8 [.i64 q0, .i64 q1] rw = (kf q0 q1 rw).map (fun rw' => (([] : List Val), rw'))) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro (fuel + 1) 7 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5] rw =
      (tcpExecBlk7Step ro kt kf p0 p1 p2 p3 p4 p5 rw).map (fun rw' => (([] : List Val), rw')) := by
  rw [evalStateFuel_succ_blk (blk := tcpExec_ir_7) rfl]
  delta tcpExec_ir_7 tcpExecBlk7Step
  ir_state_blk_ops
  ir_state_blk_load
  ir_state_blk_store
  ir_state_blk_term
  refine ite_bool_congr_map _ _ _ _ ?_ ?_
  · exact hkt _ _ _ _ _ _ _
  · exact hkf _ _ _

mutual
@[expose] def tcpExecPureFuelBlk7 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _, _, _, _, _ => none
  | fuel + 1, p0, p1, p2, p3, p4, p5, rw => do
      let v6 : BitVec 64 := p0 + p1
      let bs7 ← readStateMem ro rw v6 .B8
      let v7 : BitVec 32 := (bs7.headD 0#8).zeroExtend 32
      let v8 : BitVec 64 := p2 + p1
      let rw ← writeRWRegions rw v8 [v7.truncate 8]
      let v9 : BitVec 64 := 0x1#64
      let v10 : BitVec 64 := p1 + v9
      let v12 : PState := subPState v10 p3
      if Arm64.ConditionHolds .CC v12 then
        tcpExecPureFuelBlk7 ro fuel p0 v10 p2 p3 p4 p5 rw
      else
        tcpExecPureFuelBlk8 ro fuel p4 p5 rw
end

abbrev tcpExecPureFuelBlk7_zero := @tcpExecPureFuelBlk7.eq_1
abbrev tcpExecPureFuelBlk7_succ := @tcpExecPureFuelBlk7.eq_2

private theorem tcpExecPureFuelScc1_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (fuel : Nat) :
    (∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (rw : List RWRegion), evalStateFuel tcpExecIR symAddr ro fuel 7 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5] rw = (tcpExecPureFuelBlk7 ro fuel p0 p1 p2 p3 p4 p5 rw).map (fun rw' => (([] : List Val), rw'))) := by
  induction fuel with
  | zero => exact fun _ _ _ _ _ _ _ => rfl
  | succ fuel ih7 =>
      intro p0 p1 p2 p3 p4 p5 rw
      rw [tcpExecPureFuelBlk7.eq_2]; exact tcpExecBlk7Step_eq symAddr ro fuel (tcpExecPureFuelBlk7 ro fuel) ih7 (tcpExecPureFuelBlk8 ro fuel) (tcpExecPureFuelBlk8_eq symAddr ro fuel) p0 p1 p2 p3 p4 p5 rw

theorem tcpExecPureFuelBlk7_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro fuel 7 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5] rw =
      (tcpExecPureFuelBlk7 ro fuel p0 p1 p2 p3 p4 p5 rw).map (fun rw' => (([] : List Val), rw')) :=
  tcpExecPureFuelScc1_eq symAddr ro fuel p0 p1 p2 p3 p4 p5 rw

@[expose] def tcpExecPureFuelBlk6 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, p0, p1, p2, p3, p4, rw =>
      let v5 : BitVec 64 := 0x0#64
      let v6 : BitVec 64 := 0x0#64
      let v7 : BitVec 64 := v5 ||| v6
      let v8 : BitVec 64 := p0 + p1
      let v9 : BitVec 64 := p0 + p2
      tcpExecPureFuelBlk7 ro fuel v8 v7 v9 p3 p4 p0 rw

abbrev tcpExecPureFuelBlk6_zero := @tcpExecPureFuelBlk6.eq_1
abbrev tcpExecPureFuelBlk6_succ := @tcpExecPureFuelBlk6.eq_2

theorem tcpExecPureFuelBlk6_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro fuel 6 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4] rw =
      (tcpExecPureFuelBlk6 ro fuel p0 p1 p2 p3 p4 rw).map (fun rw' => (([] : List Val), rw')) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalStateFuel_succ_blk (blk := tcpExec_ir_6) rfl, tcpExecPureFuelBlk6.eq_2]
    delta tcpExec_ir_6
    ir_state_blk_ops
    ir_state_blk_term
    exact tcpExecPureFuelBlk7_eq symAddr ro fuel _ _ _ _ _ _ _

@[expose] def tcpExecPureFuelBlk5 (ro : List ReadRegion) : Nat → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _ => none
  | fuel + 1, p0, rw => do
      let v1 : BitVec 64 := 0x1e0#64
      let v2 : BitVec 64 := p0 + v1
      let bs3 ← readStateMem ro rw v2 .W32
      let v3 : BitVec 32 := Arm64.word32OfBytesLE bs3 0
      let v4 : BitVec 64 := 0x1e4#64
      let v5 : BitVec 64 := p0 + v4
      let bs6 ← readStateMem ro rw v5 .W32
      let v6 : BitVec 32 := Arm64.word32OfBytesLE bs6 0
      let v7 : BitVec 64 := 0x10000#64
      let v8 : BitVec 64 := p0 + v7
      let v9 : BitVec 64 := 0x1e8#64
      let v10 : BitVec 64 := p0 + v9
      let bs11 ← readStateMem ro rw v10 .W32
      let v11 : BitVec 32 := Arm64.word32OfBytesLE bs11 0
      let v12 : BitVec 64 := v11.zeroExtend 64
      let v13 : BitVec 64 := v3.zeroExtend 64
      let v14 : BitVec 64 := v6.zeroExtend 64
      let v15 : BitVec 64 := v11.zeroExtend 64
      if v12 == 0#64 then
        tcpExecPureFuelBlk8 ro fuel p0 v8 rw
      else
        tcpExecPureFuelBlk6 ro fuel v8 v13 v14 v15 p0 rw

abbrev tcpExecPureFuelBlk5_zero := @tcpExecPureFuelBlk5.eq_1
abbrev tcpExecPureFuelBlk5_succ := @tcpExecPureFuelBlk5.eq_2

theorem tcpExecPureFuelBlk5_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro fuel 5 [.i64 p0] rw =
      (tcpExecPureFuelBlk5 ro fuel p0 rw).map (fun rw' => (([] : List Val), rw')) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalStateFuel_succ_blk (blk := tcpExec_ir_5) rfl, tcpExecPureFuelBlk5.eq_2]
    delta tcpExec_ir_5
    ir_state_blk_ops
    ir_state_blk_load
    ir_state_blk_load
    ir_state_blk_load
    ir_state_blk_term
    refine ite_bool_congr_map _ _ _ _ ?_ ?_
    · exact tcpExecPureFuelBlk8_eq symAddr ro fuel _ _ _
    · exact tcpExecPureFuelBlk6_eq symAddr ro fuel _ _ _ _ _ _

@[expose] def tcpExecBlk4Step (ro : List ReadRegion) (kt : BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (kf : BitVec 64 → List RWRegion → Option (List RWRegion)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) := do
  let v3 : BitVec 64 := p1 <<< 2
  let v4 : BitVec 64 := p0 + v3
  let bs5 ← readStateMem ro rw v4 .W32
  let v5 : BitVec 32 := Arm64.word32OfBytesLE bs5 0
  let v6 : BitVec 64 := p1 <<< 2
  let v7 : BitVec 64 := p2 + v6
  let rw ← writeRWRegions rw v7 (Arm64.leBytes32 v5)
  let v8 : BitVec 64 := 0x1#64
  let v9 : BitVec 64 := p1 + v8
  let v10 : BitVec 64 := 0x80#64
  let v12 : PState := subPState v9 v10
  if Arm64.ConditionHolds .CC v12 then
    kt p0 v9 p2 rw
  else
    kf p2 rw

private theorem tcpExecBlk4Step_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (kt : BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (hkt : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (rw : List RWRegion), evalStateFuel tcpExecIR symAddr ro fuel 4 [.i64 q0, .i64 q1, .i64 q2] rw = (kt q0 q1 q2 rw).map (fun rw' => (([] : List Val), rw'))) (kf : BitVec 64 → List RWRegion → Option (List RWRegion)) (hkf : ∀ (q0 : BitVec 64) (rw : List RWRegion), evalStateFuel tcpExecIR symAddr ro fuel 5 [.i64 q0] rw = (kf q0 rw).map (fun rw' => (([] : List Val), rw'))) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro (fuel + 1) 4 [.i64 p0, .i64 p1, .i64 p2] rw =
      (tcpExecBlk4Step ro kt kf p0 p1 p2 rw).map (fun rw' => (([] : List Val), rw')) := by
  rw [evalStateFuel_succ_blk (blk := tcpExec_ir_4) rfl]
  delta tcpExec_ir_4 tcpExecBlk4Step
  ir_state_blk_ops
  ir_state_blk_load
  ir_state_blk_store
  ir_state_blk_term
  refine ite_bool_congr_map _ _ _ _ ?_ ?_
  · exact hkt _ _ _ _
  · exact hkf _ _

mutual
@[expose] def tcpExecPureFuelBlk4 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _, _ => none
  | fuel + 1, p0, p1, p2, rw => do
      let v3 : BitVec 64 := p1 <<< 2
      let v4 : BitVec 64 := p0 + v3
      let bs5 ← readStateMem ro rw v4 .W32
      let v5 : BitVec 32 := Arm64.word32OfBytesLE bs5 0
      let v6 : BitVec 64 := p1 <<< 2
      let v7 : BitVec 64 := p2 + v6
      let rw ← writeRWRegions rw v7 (Arm64.leBytes32 v5)
      let v8 : BitVec 64 := 0x1#64
      let v9 : BitVec 64 := p1 + v8
      let v10 : BitVec 64 := 0x80#64
      let v12 : PState := subPState v9 v10
      if Arm64.ConditionHolds .CC v12 then
        tcpExecPureFuelBlk4 ro fuel p0 v9 p2 rw
      else
        tcpExecPureFuelBlk5 ro fuel p2 rw
end

abbrev tcpExecPureFuelBlk4_zero := @tcpExecPureFuelBlk4.eq_1
abbrev tcpExecPureFuelBlk4_succ := @tcpExecPureFuelBlk4.eq_2

private theorem tcpExecPureFuelScc2_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (fuel : Nat) :
    (∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (rw : List RWRegion), evalStateFuel tcpExecIR symAddr ro fuel 4 [.i64 p0, .i64 p1, .i64 p2] rw = (tcpExecPureFuelBlk4 ro fuel p0 p1 p2 rw).map (fun rw' => (([] : List Val), rw'))) := by
  induction fuel with
  | zero => exact fun _ _ _ _ => rfl
  | succ fuel ih4 =>
      intro p0 p1 p2 rw
      rw [tcpExecPureFuelBlk4.eq_2]; exact tcpExecBlk4Step_eq symAddr ro fuel (tcpExecPureFuelBlk4 ro fuel) ih4 (tcpExecPureFuelBlk5 ro fuel) (tcpExecPureFuelBlk5_eq symAddr ro fuel) p0 p1 p2 rw

theorem tcpExecPureFuelBlk4_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro fuel 4 [.i64 p0, .i64 p1, .i64 p2] rw =
      (tcpExecPureFuelBlk4 ro fuel p0 p1 p2 rw).map (fun rw' => (([] : List Val), rw')) :=
  tcpExecPureFuelScc2_eq symAddr ro fuel p0 p1 p2 rw

@[expose] def tcpExecPureFuelBlk3 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, rw =>
      let v2 : BitVec 64 := p1 <<< 2
      let v3 : BitVec 64 := p0 + v2
      let v4 : BitVec 64 := 0x0#64
      let v5 : BitVec 64 := 0x0#64
      let v6 : BitVec 64 := v4 ||| v5
      tcpExecPureFuelBlk4 ro fuel v3 v6 p0 rw

abbrev tcpExecPureFuelBlk3_zero := @tcpExecPureFuelBlk3.eq_1
abbrev tcpExecPureFuelBlk3_succ := @tcpExecPureFuelBlk3.eq_2

theorem tcpExecPureFuelBlk3_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro fuel 3 [.i64 p0, .i64 p1] rw =
      (tcpExecPureFuelBlk3 ro fuel p0 p1 rw).map (fun rw' => (([] : List Val), rw')) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalStateFuel_succ_blk (blk := tcpExec_ir_3) rfl, tcpExecPureFuelBlk3.eq_2]
    delta tcpExec_ir_3
    ir_state_blk_ops
    ir_state_blk_term
    exact tcpExecPureFuelBlk4_eq symAddr ro fuel _ _ _ _

@[expose] def tcpExecBlk2Step (ro : List ReadRegion) (kt : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (kf : BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) := do
  let v4 : BitVec 64 := p1 <<< 3
  let v5 : BitVec 64 := p0 + v4
  let bs6 ← readStateMem ro rw v5 .X64
  let v6 : BitVec 64 := Arm64.word64OfBytesLE bs6 0
  let v7 : BitVec 64 := Arm64.evalBitfield .W64 .UBFM 0#64 v6 16 29
  let v8 : BitVec 64 := Arm64.evalBitfield .W64 .UBFM 0#64 v6 32 45
  let v9 : BitVec 64 := Arm64.evalBitfield .W64 .UBFM 0#64 v6 48 61
  let v10 : BitVec 64 := v6 >>> 32
  let v11 : BitVec 64 := v7 <<< 2
  let v12 : BitVec 64 := p2 + v11
  let bs13 ← readStateMem ro rw v12 .W32
  let v13 : BitVec 32 := Arm64.word32OfBytesLE bs13 0
  let v14 : BitVec 64 := v8 <<< 2
  let v15 : BitVec 64 := p2 + v14
  let bs16 ← readStateMem ro rw v15 .W32
  let v16 : BitVec 32 := Arm64.word32OfBytesLE bs16 0
  let v17 : BitVec 32 := 0x0#32
  let v19 : PState := subPState v13 v17
  let v20 : BitVec 64 := v9 <<< 2
  let v21 : BitVec 64 := p2 + v20
  let bs22 ← readStateMem ro rw v21 .W32
  let v22 : BitVec 32 := Arm64.word32OfBytesLE bs22 0
  let v23 : BitVec 32 := if Arm64.ConditionHolds .EQ v19 then v22 else v16
  let v24 : BitVec 32 := v6.truncate 32
  let v25 : BitVec 32 := 0x7#32
  let v26 : BitVec 32 := v24 &&& v25
  let v27 : PState := logicalPState (v24 &&& v25)
  let v28 : BitVec 32 := v10.truncate 32
  let v29 : BitVec 32 := if Arm64.ConditionHolds .EQ v27 then v28 else v23
  let v30 : BitVec 32 := v16 + v13
  let v31 : BitVec 32 := 0x1#32
  let v33 : PState := subPState v26 v31
  let v34 : BitVec 32 := if Arm64.ConditionHolds .EQ v33 then v30 else v29
  let v35 : BitVec 32 := v13 - v16
  let v36 : PState := subPState v13 v16
  let v37 : BitVec 32 := 0x0#32
  let v38 : BitVec 32 := 0x0#32
  let v39 : BitVec 32 := if Arm64.ConditionHolds .CS v36 then v37 else v38 + 1#32
  let v40 : BitVec 32 := 0x0#32
  let v41 : BitVec 32 := 0x0#32
  let v42 : BitVec 32 := if Arm64.ConditionHolds .NE v36 then v40 else v41 + 1#32
  let v43 : BitVec 32 := 0x2#32
  let v45 : PState := subPState v26 v43
  let v46 : BitVec 32 := if Arm64.ConditionHolds .EQ v45 then v35 else v34
  let v47 : BitVec 32 := v16 &&& v13
  let v48 : BitVec 32 := 0x3#32
  let v50 : PState := subPState v26 v48
  let v51 : BitVec 32 := v16 ||| v13
  let v52 : BitVec 32 := if Arm64.ConditionHolds .EQ v50 then v47 else v46
  let v53 : BitVec 32 := 0x4#32
  let v55 : PState := subPState v26 v53
  let v56 : BitVec 32 := if Arm64.ConditionHolds .EQ v55 then v51 else v52
  let v57 : BitVec 32 := 0x5#32
  let v59 : PState := subPState v26 v57
  let v60 : BitVec 32 := if Arm64.ConditionHolds .EQ v59 then v39 else v56
  let v61 : BitVec 32 := 0x6#32
  let v63 : PState := subPState v26 v61
  let v64 : BitVec 32 := if Arm64.ConditionHolds .EQ v63 then v42 else v60
  let v65 : BitVec 64 := p1 <<< 2
  let v66 : BitVec 64 := p2 + v65
  let v67 : BitVec 64 := 0x1#64
  let v68 : BitVec 64 := p1 + v67
  let v70 : PState := subPState v68 p3
  let v71 : BitVec 64 := 0x200#64
  let v72 : BitVec 64 := v66 + v71
  let rw ← writeRWRegions rw v72 (Arm64.leBytes32 v64)
  if Arm64.ConditionHolds .CC v70 then
    kt p0 v68 p2 p3 rw
  else
    kf p2 p3 rw

private theorem tcpExecBlk2Step_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (kt : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (hkt : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (rw : List RWRegion), evalStateFuel tcpExecIR symAddr ro fuel 2 [.i64 q0, .i64 q1, .i64 q2, .i64 q3] rw = (kt q0 q1 q2 q3 rw).map (fun rw' => (([] : List Val), rw'))) (kf : BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (hkf : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (rw : List RWRegion), evalStateFuel tcpExecIR symAddr ro fuel 3 [.i64 q0, .i64 q1] rw = (kf q0 q1 rw).map (fun rw' => (([] : List Val), rw'))) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro (fuel + 1) 2 [.i64 p0, .i64 p1, .i64 p2, .i64 p3] rw =
      (tcpExecBlk2Step ro kt kf p0 p1 p2 p3 rw).map (fun rw' => (([] : List Val), rw')) := by
  rw [evalStateFuel_succ_blk (blk := tcpExec_ir_2) rfl]
  delta tcpExec_ir_2 tcpExecBlk2Step
  ir_state_blk_ops
  ir_state_blk_load
  ir_state_blk_load
  ir_state_blk_load
  ir_state_blk_load
  ir_state_blk_store
  ir_state_blk_term
  refine ite_bool_congr_map _ _ _ _ ?_ ?_
  · exact hkt _ _ _ _ _
  · exact hkf _ _ _

mutual
@[expose] def tcpExecPureFuelBlk2 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _, _, _ => none
  | fuel + 1, p0, p1, p2, p3, rw => do
      let v4 : BitVec 64 := p1 <<< 3
      let v5 : BitVec 64 := p0 + v4
      let bs6 ← readStateMem ro rw v5 .X64
      let v6 : BitVec 64 := Arm64.word64OfBytesLE bs6 0
      let v7 : BitVec 64 := Arm64.evalBitfield .W64 .UBFM 0#64 v6 16 29
      let v8 : BitVec 64 := Arm64.evalBitfield .W64 .UBFM 0#64 v6 32 45
      let v9 : BitVec 64 := Arm64.evalBitfield .W64 .UBFM 0#64 v6 48 61
      let v10 : BitVec 64 := v6 >>> 32
      let v11 : BitVec 64 := v7 <<< 2
      let v12 : BitVec 64 := p2 + v11
      let bs13 ← readStateMem ro rw v12 .W32
      let v13 : BitVec 32 := Arm64.word32OfBytesLE bs13 0
      let v14 : BitVec 64 := v8 <<< 2
      let v15 : BitVec 64 := p2 + v14
      let bs16 ← readStateMem ro rw v15 .W32
      let v16 : BitVec 32 := Arm64.word32OfBytesLE bs16 0
      let v17 : BitVec 32 := 0x0#32
      let v19 : PState := subPState v13 v17
      let v20 : BitVec 64 := v9 <<< 2
      let v21 : BitVec 64 := p2 + v20
      let bs22 ← readStateMem ro rw v21 .W32
      let v22 : BitVec 32 := Arm64.word32OfBytesLE bs22 0
      let v23 : BitVec 32 := if Arm64.ConditionHolds .EQ v19 then v22 else v16
      let v24 : BitVec 32 := v6.truncate 32
      let v25 : BitVec 32 := 0x7#32
      let v26 : BitVec 32 := v24 &&& v25
      let v27 : PState := logicalPState (v24 &&& v25)
      let v28 : BitVec 32 := v10.truncate 32
      let v29 : BitVec 32 := if Arm64.ConditionHolds .EQ v27 then v28 else v23
      let v30 : BitVec 32 := v16 + v13
      let v31 : BitVec 32 := 0x1#32
      let v33 : PState := subPState v26 v31
      let v34 : BitVec 32 := if Arm64.ConditionHolds .EQ v33 then v30 else v29
      let v35 : BitVec 32 := v13 - v16
      let v36 : PState := subPState v13 v16
      let v37 : BitVec 32 := 0x0#32
      let v38 : BitVec 32 := 0x0#32
      let v39 : BitVec 32 := if Arm64.ConditionHolds .CS v36 then v37 else v38 + 1#32
      let v40 : BitVec 32 := 0x0#32
      let v41 : BitVec 32 := 0x0#32
      let v42 : BitVec 32 := if Arm64.ConditionHolds .NE v36 then v40 else v41 + 1#32
      let v43 : BitVec 32 := 0x2#32
      let v45 : PState := subPState v26 v43
      let v46 : BitVec 32 := if Arm64.ConditionHolds .EQ v45 then v35 else v34
      let v47 : BitVec 32 := v16 &&& v13
      let v48 : BitVec 32 := 0x3#32
      let v50 : PState := subPState v26 v48
      let v51 : BitVec 32 := v16 ||| v13
      let v52 : BitVec 32 := if Arm64.ConditionHolds .EQ v50 then v47 else v46
      let v53 : BitVec 32 := 0x4#32
      let v55 : PState := subPState v26 v53
      let v56 : BitVec 32 := if Arm64.ConditionHolds .EQ v55 then v51 else v52
      let v57 : BitVec 32 := 0x5#32
      let v59 : PState := subPState v26 v57
      let v60 : BitVec 32 := if Arm64.ConditionHolds .EQ v59 then v39 else v56
      let v61 : BitVec 32 := 0x6#32
      let v63 : PState := subPState v26 v61
      let v64 : BitVec 32 := if Arm64.ConditionHolds .EQ v63 then v42 else v60
      let v65 : BitVec 64 := p1 <<< 2
      let v66 : BitVec 64 := p2 + v65
      let v67 : BitVec 64 := 0x1#64
      let v68 : BitVec 64 := p1 + v67
      let v70 : PState := subPState v68 p3
      let v71 : BitVec 64 := 0x200#64
      let v72 : BitVec 64 := v66 + v71
      let rw ← writeRWRegions rw v72 (Arm64.leBytes32 v64)
      if Arm64.ConditionHolds .CC v70 then
        tcpExecPureFuelBlk2 ro fuel p0 v68 p2 p3 rw
      else
        tcpExecPureFuelBlk3 ro fuel p2 p3 rw
end

abbrev tcpExecPureFuelBlk2_zero := @tcpExecPureFuelBlk2.eq_1
abbrev tcpExecPureFuelBlk2_succ := @tcpExecPureFuelBlk2.eq_2

private theorem tcpExecPureFuelScc3_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (fuel : Nat) :
    (∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion), evalStateFuel tcpExecIR symAddr ro fuel 2 [.i64 p0, .i64 p1, .i64 p2, .i64 p3] rw = (tcpExecPureFuelBlk2 ro fuel p0 p1 p2 p3 rw).map (fun rw' => (([] : List Val), rw'))) := by
  induction fuel with
  | zero => exact fun _ _ _ _ _ => rfl
  | succ fuel ih2 =>
      intro p0 p1 p2 p3 rw
      rw [tcpExecPureFuelBlk2.eq_2]; exact tcpExecBlk2Step_eq symAddr ro fuel (tcpExecPureFuelBlk2 ro fuel) ih2 (tcpExecPureFuelBlk3 ro fuel) (tcpExecPureFuelBlk3_eq symAddr ro fuel) p0 p1 p2 p3 rw

theorem tcpExecPureFuelBlk2_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro fuel 2 [.i64 p0, .i64 p1, .i64 p2, .i64 p3] rw =
      (tcpExecPureFuelBlk2 ro fuel p0 p1 p2 p3 rw).map (fun rw' => (([] : List Val), rw')) :=
  tcpExecPureFuelScc3_eq symAddr ro fuel p0 p1 p2 p3 rw

@[expose] def tcpExecPureFuelBlk1 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _, _ => none
  | fuel + 1, p0, p1, p2, rw =>
      let v3 : BitVec 64 := 0x0#64
      let v4 : BitVec 64 := 0x0#64
      let v5 : BitVec 64 := v3 ||| v4
      tcpExecPureFuelBlk2 ro fuel p0 v5 p1 p2 rw

abbrev tcpExecPureFuelBlk1_zero := @tcpExecPureFuelBlk1.eq_1
abbrev tcpExecPureFuelBlk1_succ := @tcpExecPureFuelBlk1.eq_2

theorem tcpExecPureFuelBlk1_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro fuel 1 [.i64 p0, .i64 p1, .i64 p2] rw =
      (tcpExecPureFuelBlk1 ro fuel p0 p1 p2 rw).map (fun rw' => (([] : List Val), rw')) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalStateFuel_succ_blk (blk := tcpExec_ir_1) rfl, tcpExecPureFuelBlk1.eq_2]
    delta tcpExec_ir_1
    ir_state_blk_ops
    ir_state_blk_term
    exact tcpExecPureFuelBlk2_eq symAddr ro fuel _ _ _ _ _

@[expose] def tcpExecPureFuelBlk0 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, rw => do
      let v2 : BitVec 64 := 0x8#64
      let v3 : BitVec 64 := p1 + v2
      let bs4 ← readStateMem ro rw p1 .X64
      let v4 : BitVec 64 := Arm64.word64OfBytesLE bs4 0
      if v4 == 0#64 then
        tcpExecPureFuelBlk3 ro fuel p0 v4 rw
      else
        tcpExecPureFuelBlk1 ro fuel v3 p0 v4 rw

abbrev tcpExecPureFuelBlk0_zero := @tcpExecPureFuelBlk0.eq_1
abbrev tcpExecPureFuelBlk0_succ := @tcpExecPureFuelBlk0.eq_2

theorem tcpExecPureFuelBlk0_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro fuel 0 [.i64 p0, .i64 p1] rw =
      (tcpExecPureFuelBlk0 ro fuel p0 p1 rw).map (fun rw' => (([] : List Val), rw')) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalStateFuel_succ_blk (blk := tcpExec_ir_0) rfl, tcpExecPureFuelBlk0.eq_2]
    delta tcpExec_ir_0
    ir_state_blk_ops
    ir_state_blk_load
    ir_state_blk_term
    refine ite_bool_congr_map _ _ _ _ ?_ ?_
    · exact tcpExecPureFuelBlk3_eq symAddr ro fuel _ _ _
    · exact tcpExecPureFuelBlk1_eq symAddr ro fuel _ _ _ _

@[expose] def tcpExecPureFuel (ro : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) :=
  tcpExecPureFuelBlk0 ro fuel a0 a1 rw

theorem tcpExec_noAllocas : tcpExecIR.allocas = [] := rfl

theorem tcpExecPureFuel_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel tcpExecIR symAddr ro fuel tcpExecIR.entry [.i64 a0, .i64 a1] rw =
      (tcpExecPureFuel ro fuel a0 a1 rw).map (fun rw' => (([] : List Val), rw')) :=
  tcpExecPureFuelBlk0_eq symAddr ro fuel a0 a1 rw

theorem tcpExecPureFuel_eq_some (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) {rw' : List RWRegion}
    (h : tcpExecPureFuel ro fuel a0 a1 rw = some rw') :
    evalStateFuel tcpExecIR symAddr ro fuel tcpExecIR.entry [.i64 a0, .i64 a1] rw = some ([], rw') := by
  rw [tcpExecPureFuel_eq, h]; rfl

/-! ## High-Level Fused View & Structured Loops (`--emit-high`, Non-Mutual Per-SCC) -/

@[expose] def tcpExecHighFuelBlk11 (_ro : List ReadRegion) : Nat → List RWRegion → Option (List RWRegion)
  | 0, _ => none
  | _ + 1, rw =>
      some rw

private theorem tcpExecHighFuelBlk11_eq_pure (ro : List ReadRegion) (fuel : Nat) (rw : List RWRegion) :
    tcpExecHighFuelBlk11 ro fuel rw = tcpExecPureFuelBlk11 ro fuel rw := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    dsimp only [tcpExecHighFuelBlk11, tcpExecPureFuelBlk11]
    try vdec_fuse
    try vdec_norm
    try vdec_fuse
    try simp only [decide_eq_true_eq]
    try simp only [BitVec.reduceAdd]
    try rfl

@[expose] def tcpExecHighBlk10Step (ro : List ReadRegion) (kt : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (kf : List RWRegion → Option (List RWRegion)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) := do
  let v4 : BitVec 64 := p0 + p1
  let bs5 ← readStateMem ro rw v4 .B8
  let v5 : BitVec 32 := (bs5.headD 0#8).zeroExtend 32
  let v6 : BitVec 64 := p2 + p1
  let rw ← writeRWRegions rw v6 [v5.truncate 8]
  let v8 : BitVec 64 := p1 + 0x1#64
  if v8 < p3 then
    kt p0 v8 p2 p3 rw
  else
    kf rw

private theorem tcpExecHighBlk10Step_eq_pure (ro : List ReadRegion) (kt1 kt2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (hkt : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (rw : List RWRegion), kt1 q0 q1 q2 q3 rw = kt2 q0 q1 q2 q3 rw) (kf1 kf2 : List RWRegion → Option (List RWRegion)) (hkf : ∀ (rw : List RWRegion), kf1 rw = kf2 rw) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion) :
    tcpExecHighBlk10Step ro kt1 kf1 p0 p1 p2 p3 rw = tcpExecBlk10Step ro kt2 kf2 p0 p1 p2 p3 rw := by
  dsimp only [tcpExecHighBlk10Step, tcpExecBlk10Step]
  try vdec_fuse
  try vdec_norm
  try vdec_fuse
  try simp only [decide_eq_true_eq]
  try simp only [BitVec.reduceAdd]
  try simp only [decide_eq_true_eq]
  try simp only [BitVec.reduceAdd]
  try (have hadd_le_out : ∀ {w : Nat} (x k c2 : BitVec w), (-k).toNat + c2.toNat < 2 ^ w → (c2 ≤ x + k ↔ x < -k ∨ -k + c2 ≤ x) := (fun x k c2 h => by rw [show x + k = x - (-k) from by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]]; exact VDec.High.ule_sub_iff_outside x (-k) c2 h); simp (discharger := decide) only [hadd_le_out]; try simp only [BitVec.reduceNeg, BitVec.reduceAdd])
  try (have hadd_lt_out : ∀ {w : Nat} (x k c2 : BitVec w), (-k).toNat + c2.toNat < 2 ^ w → (c2 < x + k ↔ x < -k ∨ -k + c2 < x) := (fun x k c2 h => by rw [show x + k = x - (-k) from by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]]; exact VDec.High.ult_sub_iff_outside x (-k) c2 h); simp (discharger := decide) only [hadd_lt_out]; try simp only [BitVec.reduceNeg, BitVec.reduceAdd])
  simp only [hkt, hkf]
  try rfl

@[expose] def tcpExecHighFuelBlk10 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _, _, _ => none
  | fuel + 1, p0, p1, p2, p3, rw => tcpExecHighBlk10Step ro (tcpExecHighFuelBlk10 ro fuel) (tcpExecHighFuelBlk11 ro fuel) p0 p1 p2 p3 rw

private theorem tcpExecHighFuelScc0_eq_pure (ro : List ReadRegion) (fuel : Nat) :
    ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion), tcpExecHighFuelBlk10 ro fuel p0 p1 p2 p3 rw = tcpExecPureFuelBlk10 ro fuel p0 p1 p2 p3 rw := by
  induction fuel with
  | zero => exact fun _ _ _ _ _ => rfl
  | succ fuel ih =>
    intro p0 p1 p2 p3 rw
    rw [tcpExecHighFuelBlk10.eq_2, tcpExecPureFuelBlk10.eq_2]
    exact tcpExecHighBlk10Step_eq_pure ro (tcpExecHighFuelBlk10 ro fuel) (tcpExecPureFuelBlk10 ro fuel) ih (tcpExecHighFuelBlk11 ro fuel) (tcpExecPureFuelBlk11 ro fuel) (tcpExecHighFuelBlk11_eq_pure ro fuel) p0 p1 p2 p3 rw

private theorem tcpExecHighFuelBlk10_eq_pure (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion) :
    tcpExecHighFuelBlk10 ro fuel p0 p1 p2 p3 rw = tcpExecPureFuelBlk10 ro fuel p0 p1 p2 p3 rw :=
  tcpExecHighFuelScc0_eq_pure ro fuel p0 p1 p2 p3 rw

@[expose] def tcpExecHighFuelBlk9 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _, _, _ => none
  | fuel + 1, p0, p1, p2, p3, rw =>
      let v7 : BitVec 64 := p0 + p1
      let v8 : BitVec 64 := p0 + p2
      tcpExecHighFuelBlk10 ro fuel v7 0x0#64 v8 p3 rw

private theorem tcpExecHighFuelBlk9_eq_pure (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion) :
    tcpExecHighFuelBlk9 ro fuel p0 p1 p2 p3 rw = tcpExecPureFuelBlk9 ro fuel p0 p1 p2 p3 rw := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    dsimp only [tcpExecHighFuelBlk9, tcpExecPureFuelBlk9]
    try vdec_fuse
    try vdec_norm
    try vdec_fuse
    try simp only [decide_eq_true_eq]
    try simp only [BitVec.reduceAdd]
    simp only [tcpExecHighFuelBlk10_eq_pure]
    try rfl

@[expose] def tcpExecHighFuelBlk8 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, rw => do
      let v3 : BitVec 64 := p0 + 0x1ec#64
      let bs4 ← readStateMem ro rw v3 .W32
      let v4 : BitVec 32 := Arm64.word32OfBytesLE bs4 0
      let v6 : BitVec 64 := p0 + 0x1f0#64
      let bs7 ← readStateMem ro rw v6 .W32
      let v7 : BitVec 32 := Arm64.word32OfBytesLE bs7 0
      let v9 : BitVec 64 := p0 + 0x1f4#64
      let bs10 ← readStateMem ro rw v9 .W32
      let v10 : BitVec 32 := Arm64.word32OfBytesLE bs10 0
      let v11 : BitVec 64 := v10.zeroExtend 64
      let v12 : BitVec 64 := v4.zeroExtend 64
      let v13 : BitVec 64 := v7.zeroExtend 64
      let v14 : BitVec 64 := v10.zeroExtend 64
      if v11 == 0#64 then
        tcpExecHighFuelBlk11 ro fuel rw
      else
        tcpExecHighFuelBlk9 ro fuel p1 v12 v13 v14 rw

private theorem tcpExecHighFuelBlk8_eq_pure (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) :
    tcpExecHighFuelBlk8 ro fuel p0 p1 rw = tcpExecPureFuelBlk8 ro fuel p0 p1 rw := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    dsimp only [tcpExecHighFuelBlk8, tcpExecPureFuelBlk8]
    try vdec_fuse
    try vdec_norm
    try vdec_fuse
    try simp only [decide_eq_true_eq]
    try simp only [BitVec.reduceAdd]
    simp only [tcpExecHighFuelBlk11_eq_pure, tcpExecHighFuelBlk9_eq_pure]
    try rfl

@[expose] def tcpExecHighBlk7Step (ro : List ReadRegion) (kt : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (kf : BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) := do
  let v6 : BitVec 64 := p0 + p1
  let bs7 ← readStateMem ro rw v6 .B8
  let v7 : BitVec 32 := (bs7.headD 0#8).zeroExtend 32
  let v8 : BitVec 64 := p2 + p1
  let rw ← writeRWRegions rw v8 [v7.truncate 8]
  let v10 : BitVec 64 := p1 + 0x1#64
  if v10 < p3 then
    kt p0 v10 p2 p3 p4 p5 rw
  else
    kf p4 p5 rw

private theorem tcpExecHighBlk7Step_eq_pure (ro : List ReadRegion) (kt1 kt2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (hkt : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (rw : List RWRegion), kt1 q0 q1 q2 q3 q4 q5 rw = kt2 q0 q1 q2 q3 q4 q5 rw) (kf1 kf2 : BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (hkf : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (rw : List RWRegion), kf1 q0 q1 rw = kf2 q0 q1 rw) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (rw : List RWRegion) :
    tcpExecHighBlk7Step ro kt1 kf1 p0 p1 p2 p3 p4 p5 rw = tcpExecBlk7Step ro kt2 kf2 p0 p1 p2 p3 p4 p5 rw := by
  dsimp only [tcpExecHighBlk7Step, tcpExecBlk7Step]
  try vdec_fuse
  try vdec_norm
  try vdec_fuse
  try simp only [decide_eq_true_eq]
  try simp only [BitVec.reduceAdd]
  try simp only [decide_eq_true_eq]
  try simp only [BitVec.reduceAdd]
  try (have hadd_le_out : ∀ {w : Nat} (x k c2 : BitVec w), (-k).toNat + c2.toNat < 2 ^ w → (c2 ≤ x + k ↔ x < -k ∨ -k + c2 ≤ x) := (fun x k c2 h => by rw [show x + k = x - (-k) from by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]]; exact VDec.High.ule_sub_iff_outside x (-k) c2 h); simp (discharger := decide) only [hadd_le_out]; try simp only [BitVec.reduceNeg, BitVec.reduceAdd])
  try (have hadd_lt_out : ∀ {w : Nat} (x k c2 : BitVec w), (-k).toNat + c2.toNat < 2 ^ w → (c2 < x + k ↔ x < -k ∨ -k + c2 < x) := (fun x k c2 h => by rw [show x + k = x - (-k) from by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]]; exact VDec.High.ult_sub_iff_outside x (-k) c2 h); simp (discharger := decide) only [hadd_lt_out]; try simp only [BitVec.reduceNeg, BitVec.reduceAdd])
  simp only [hkt, hkf]
  try rfl

@[expose] def tcpExecHighFuelBlk7 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _, _, _, _, _ => none
  | fuel + 1, p0, p1, p2, p3, p4, p5, rw => tcpExecHighBlk7Step ro (tcpExecHighFuelBlk7 ro fuel) (tcpExecHighFuelBlk8 ro fuel) p0 p1 p2 p3 p4 p5 rw

private theorem tcpExecHighFuelScc1_eq_pure (ro : List ReadRegion) (fuel : Nat) :
    ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (rw : List RWRegion), tcpExecHighFuelBlk7 ro fuel p0 p1 p2 p3 p4 p5 rw = tcpExecPureFuelBlk7 ro fuel p0 p1 p2 p3 p4 p5 rw := by
  induction fuel with
  | zero => exact fun _ _ _ _ _ _ _ => rfl
  | succ fuel ih =>
    intro p0 p1 p2 p3 p4 p5 rw
    rw [tcpExecHighFuelBlk7.eq_2, tcpExecPureFuelBlk7.eq_2]
    exact tcpExecHighBlk7Step_eq_pure ro (tcpExecHighFuelBlk7 ro fuel) (tcpExecPureFuelBlk7 ro fuel) ih (tcpExecHighFuelBlk8 ro fuel) (tcpExecPureFuelBlk8 ro fuel) (tcpExecHighFuelBlk8_eq_pure ro fuel) p0 p1 p2 p3 p4 p5 rw

private theorem tcpExecHighFuelBlk7_eq_pure (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (rw : List RWRegion) :
    tcpExecHighFuelBlk7 ro fuel p0 p1 p2 p3 p4 p5 rw = tcpExecPureFuelBlk7 ro fuel p0 p1 p2 p3 p4 p5 rw :=
  tcpExecHighFuelScc1_eq_pure ro fuel p0 p1 p2 p3 p4 p5 rw

@[expose] def tcpExecHighFuelBlk6 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, p0, p1, p2, p3, p4, rw =>
      let v8 : BitVec 64 := p0 + p1
      let v9 : BitVec 64 := p0 + p2
      tcpExecHighFuelBlk7 ro fuel v8 0x0#64 v9 p3 p4 p0 rw

private theorem tcpExecHighFuelBlk6_eq_pure (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (rw : List RWRegion) :
    tcpExecHighFuelBlk6 ro fuel p0 p1 p2 p3 p4 rw = tcpExecPureFuelBlk6 ro fuel p0 p1 p2 p3 p4 rw := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    dsimp only [tcpExecHighFuelBlk6, tcpExecPureFuelBlk6]
    try vdec_fuse
    try vdec_norm
    try vdec_fuse
    try simp only [decide_eq_true_eq]
    try simp only [BitVec.reduceAdd]
    simp only [tcpExecHighFuelBlk7_eq_pure]
    try rfl

@[expose] def tcpExecHighFuelBlk5 (ro : List ReadRegion) : Nat → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _ => none
  | fuel + 1, p0, rw => do
      let v2 : BitVec 64 := p0 + 0x1e0#64
      let bs3 ← readStateMem ro rw v2 .W32
      let v3 : BitVec 32 := Arm64.word32OfBytesLE bs3 0
      let v5 : BitVec 64 := p0 + 0x1e4#64
      let bs6 ← readStateMem ro rw v5 .W32
      let v6 : BitVec 32 := Arm64.word32OfBytesLE bs6 0
      let v8 : BitVec 64 := p0 + 0x10000#64
      let v10 : BitVec 64 := p0 + 0x1e8#64
      let bs11 ← readStateMem ro rw v10 .W32
      let v11 : BitVec 32 := Arm64.word32OfBytesLE bs11 0
      let v12 : BitVec 64 := v11.zeroExtend 64
      let v13 : BitVec 64 := v3.zeroExtend 64
      let v14 : BitVec 64 := v6.zeroExtend 64
      let v15 : BitVec 64 := v11.zeroExtend 64
      if v12 == 0#64 then
        tcpExecHighFuelBlk8 ro fuel p0 v8 rw
      else
        tcpExecHighFuelBlk6 ro fuel v8 v13 v14 v15 p0 rw

private theorem tcpExecHighFuelBlk5_eq_pure (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (rw : List RWRegion) :
    tcpExecHighFuelBlk5 ro fuel p0 rw = tcpExecPureFuelBlk5 ro fuel p0 rw := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    dsimp only [tcpExecHighFuelBlk5, tcpExecPureFuelBlk5]
    try vdec_fuse
    try vdec_norm
    try vdec_fuse
    try simp only [decide_eq_true_eq]
    try simp only [BitVec.reduceAdd]
    simp only [tcpExecHighFuelBlk8_eq_pure, tcpExecHighFuelBlk6_eq_pure]
    try rfl

@[expose] def tcpExecHighBlk4Step (ro : List ReadRegion) (kt : BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (kf : BitVec 64 → List RWRegion → Option (List RWRegion)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) := do
  let v3 : BitVec 64 := p1 <<< 2
  let v4 : BitVec 64 := p0 + v3
  let bs5 ← readStateMem ro rw v4 .W32
  let v5 : BitVec 32 := Arm64.word32OfBytesLE bs5 0
  let v6 : BitVec 64 := p1 <<< 2
  let v7 : BitVec 64 := p2 + v6
  let rw ← writeRWRegions rw v7 (Arm64.leBytes32 v5)
  let v9 : BitVec 64 := p1 + 0x1#64
  if v9 < 0x80#64 then
    kt p0 v9 p2 rw
  else
    kf p2 rw

private theorem tcpExecHighBlk4Step_eq_pure (ro : List ReadRegion) (kt1 kt2 : BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (hkt : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (rw : List RWRegion), kt1 q0 q1 q2 rw = kt2 q0 q1 q2 rw) (kf1 kf2 : BitVec 64 → List RWRegion → Option (List RWRegion)) (hkf : ∀ (q0 : BitVec 64) (rw : List RWRegion), kf1 q0 rw = kf2 q0 rw) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (rw : List RWRegion) :
    tcpExecHighBlk4Step ro kt1 kf1 p0 p1 p2 rw = tcpExecBlk4Step ro kt2 kf2 p0 p1 p2 rw := by
  dsimp only [tcpExecHighBlk4Step, tcpExecBlk4Step]
  try vdec_fuse
  try vdec_norm
  try vdec_fuse
  try simp only [decide_eq_true_eq]
  try simp only [BitVec.reduceAdd]
  try simp only [decide_eq_true_eq]
  try simp only [BitVec.reduceAdd]
  try (have hadd_le_out : ∀ {w : Nat} (x k c2 : BitVec w), (-k).toNat + c2.toNat < 2 ^ w → (c2 ≤ x + k ↔ x < -k ∨ -k + c2 ≤ x) := (fun x k c2 h => by rw [show x + k = x - (-k) from by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]]; exact VDec.High.ule_sub_iff_outside x (-k) c2 h); simp (discharger := decide) only [hadd_le_out]; try simp only [BitVec.reduceNeg, BitVec.reduceAdd])
  try (have hadd_lt_out : ∀ {w : Nat} (x k c2 : BitVec w), (-k).toNat + c2.toNat < 2 ^ w → (c2 < x + k ↔ x < -k ∨ -k + c2 < x) := (fun x k c2 h => by rw [show x + k = x - (-k) from by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]]; exact VDec.High.ult_sub_iff_outside x (-k) c2 h); simp (discharger := decide) only [hadd_lt_out]; try simp only [BitVec.reduceNeg, BitVec.reduceAdd])
  simp only [hkt, hkf]
  try rfl

@[expose] def tcpExecHighFuelBlk4 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _, _ => none
  | fuel + 1, p0, p1, p2, rw => tcpExecHighBlk4Step ro (tcpExecHighFuelBlk4 ro fuel) (tcpExecHighFuelBlk5 ro fuel) p0 p1 p2 rw

private theorem tcpExecHighFuelScc2_eq_pure (ro : List ReadRegion) (fuel : Nat) :
    ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (rw : List RWRegion), tcpExecHighFuelBlk4 ro fuel p0 p1 p2 rw = tcpExecPureFuelBlk4 ro fuel p0 p1 p2 rw := by
  induction fuel with
  | zero => exact fun _ _ _ _ => rfl
  | succ fuel ih =>
    intro p0 p1 p2 rw
    rw [tcpExecHighFuelBlk4.eq_2, tcpExecPureFuelBlk4.eq_2]
    exact tcpExecHighBlk4Step_eq_pure ro (tcpExecHighFuelBlk4 ro fuel) (tcpExecPureFuelBlk4 ro fuel) ih (tcpExecHighFuelBlk5 ro fuel) (tcpExecPureFuelBlk5 ro fuel) (tcpExecHighFuelBlk5_eq_pure ro fuel) p0 p1 p2 rw

private theorem tcpExecHighFuelBlk4_eq_pure (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (rw : List RWRegion) :
    tcpExecHighFuelBlk4 ro fuel p0 p1 p2 rw = tcpExecPureFuelBlk4 ro fuel p0 p1 p2 rw :=
  tcpExecHighFuelScc2_eq_pure ro fuel p0 p1 p2 rw

@[expose] def tcpExecHighFuelBlk3 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, rw =>
      let v2 : BitVec 64 := p1 <<< 2
      let v3 : BitVec 64 := p0 + v2
      tcpExecHighFuelBlk4 ro fuel v3 0x0#64 p0 rw

private theorem tcpExecHighFuelBlk3_eq_pure (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) :
    tcpExecHighFuelBlk3 ro fuel p0 p1 rw = tcpExecPureFuelBlk3 ro fuel p0 p1 rw := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    dsimp only [tcpExecHighFuelBlk3, tcpExecPureFuelBlk3]
    try vdec_fuse
    try vdec_norm
    try vdec_fuse
    try simp only [decide_eq_true_eq]
    try simp only [BitVec.reduceAdd]
    simp only [tcpExecHighFuelBlk4_eq_pure]
    try rfl

@[expose] def tcpExecHighBlk2Step (ro : List ReadRegion) (kt : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (kf : BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) := do
  let v4 : BitVec 64 := p1 <<< 3
  let v5 : BitVec 64 := p0 + v4
  let bs6 ← readStateMem ro rw v5 .X64
  let v6 : BitVec 64 := Arm64.word64OfBytesLE bs6 0
  let v7 : BitVec 64 := Arm64.evalBitfield .W64 .UBFM 0#64 v6 16 29
  let v8 : BitVec 64 := Arm64.evalBitfield .W64 .UBFM 0#64 v6 32 45
  let v9 : BitVec 64 := Arm64.evalBitfield .W64 .UBFM 0#64 v6 48 61
  let v10 : BitVec 64 := v6 >>> 32
  let v11 : BitVec 64 := v7 <<< 2
  let v12 : BitVec 64 := p2 + v11
  let bs13 ← readStateMem ro rw v12 .W32
  let v13 : BitVec 32 := Arm64.word32OfBytesLE bs13 0
  let v14 : BitVec 64 := v8 <<< 2
  let v15 : BitVec 64 := p2 + v14
  let bs16 ← readStateMem ro rw v15 .W32
  let v16 : BitVec 32 := Arm64.word32OfBytesLE bs16 0
  let v20 : BitVec 64 := v9 <<< 2
  let v21 : BitVec 64 := p2 + v20
  let bs22 ← readStateMem ro rw v21 .W32
  let v22 : BitVec 32 := Arm64.word32OfBytesLE bs22 0
  let v23 : BitVec 32 := if v13 == 0x0#32 then v22 else v16
  let v24 : BitVec 32 := v6.truncate 32
  let v26 : BitVec 32 := v24 &&& 0x7#32
  let v28 : BitVec 32 := v10.truncate 32
  let v29 : BitVec 32 := if (v24 &&& 0x7#32) == 0#32 then v28 else v23
  let v30 : BitVec 32 := v16 + v13
  let v34 : BitVec 32 := if v26 == 0x1#32 then v30 else v29
  let v35 : BitVec 32 := v13 - v16
  let v39 : BitVec 32 := if v16 ≤ v13 then 0x0#32 else 0x1#32
  let v42 : BitVec 32 := if v13 != v16 then 0x0#32 else 0x1#32
  let v46 : BitVec 32 := if v26 == 0x2#32 then v35 else v34
  let v47 : BitVec 32 := v16 &&& v13
  let v51 : BitVec 32 := v16 ||| v13
  let v52 : BitVec 32 := if v26 == 0x3#32 then v47 else v46
  let v56 : BitVec 32 := if v26 == 0x4#32 then v51 else v52
  let v60 : BitVec 32 := if v26 == 0x5#32 then v39 else v56
  let v64 : BitVec 32 := if v26 == 0x6#32 then v42 else v60
  let v65 : BitVec 64 := p1 <<< 2
  let v66 : BitVec 64 := p2 + v65
  let v68 : BitVec 64 := p1 + 0x1#64
  let v72 : BitVec 64 := v66 + 0x200#64
  let rw ← writeRWRegions rw v72 (Arm64.leBytes32 v64)
  if v68 < p3 then
    kt p0 v68 p2 p3 rw
  else
    kf p2 p3 rw

private theorem tcpExecHighBlk2Step_eq_pure (ro : List ReadRegion) (kt1 kt2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (hkt : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (rw : List RWRegion), kt1 q0 q1 q2 q3 rw = kt2 q0 q1 q2 q3 rw) (kf1 kf2 : BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (hkf : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (rw : List RWRegion), kf1 q0 q1 rw = kf2 q0 q1 rw) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion) :
    tcpExecHighBlk2Step ro kt1 kf1 p0 p1 p2 p3 rw = tcpExecBlk2Step ro kt2 kf2 p0 p1 p2 p3 rw := by
  dsimp only [tcpExecHighBlk2Step, tcpExecBlk2Step]
  try vdec_fuse
  try vdec_norm
  try vdec_fuse
  try simp only [decide_eq_true_eq]
  try simp only [BitVec.reduceAdd]
  try simp only [decide_eq_true_eq]
  try simp only [BitVec.reduceAdd]
  try (have hadd_le_out : ∀ {w : Nat} (x k c2 : BitVec w), (-k).toNat + c2.toNat < 2 ^ w → (c2 ≤ x + k ↔ x < -k ∨ -k + c2 ≤ x) := (fun x k c2 h => by rw [show x + k = x - (-k) from by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]]; exact VDec.High.ule_sub_iff_outside x (-k) c2 h); simp (discharger := decide) only [hadd_le_out]; try simp only [BitVec.reduceNeg, BitVec.reduceAdd])
  try (have hadd_lt_out : ∀ {w : Nat} (x k c2 : BitVec w), (-k).toNat + c2.toNat < 2 ^ w → (c2 < x + k ↔ x < -k ∨ -k + c2 < x) := (fun x k c2 h => by rw [show x + k = x - (-k) from by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]]; exact VDec.High.ult_sub_iff_outside x (-k) c2 h); simp (discharger := decide) only [hadd_lt_out]; try simp only [BitVec.reduceNeg, BitVec.reduceAdd])
  simp only [hkt, hkf]
  try rfl

@[expose] def tcpExecHighFuelBlk2 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _, _, _ => none
  | fuel + 1, p0, p1, p2, p3, rw => tcpExecHighBlk2Step ro (tcpExecHighFuelBlk2 ro fuel) (tcpExecHighFuelBlk3 ro fuel) p0 p1 p2 p3 rw

private theorem tcpExecHighFuelScc3_eq_pure (ro : List ReadRegion) (fuel : Nat) :
    ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion), tcpExecHighFuelBlk2 ro fuel p0 p1 p2 p3 rw = tcpExecPureFuelBlk2 ro fuel p0 p1 p2 p3 rw := by
  induction fuel with
  | zero => exact fun _ _ _ _ _ => rfl
  | succ fuel ih =>
    intro p0 p1 p2 p3 rw
    rw [tcpExecHighFuelBlk2.eq_2, tcpExecPureFuelBlk2.eq_2]
    exact tcpExecHighBlk2Step_eq_pure ro (tcpExecHighFuelBlk2 ro fuel) (tcpExecPureFuelBlk2 ro fuel) ih (tcpExecHighFuelBlk3 ro fuel) (tcpExecPureFuelBlk3 ro fuel) (tcpExecHighFuelBlk3_eq_pure ro fuel) p0 p1 p2 p3 rw

private theorem tcpExecHighFuelBlk2_eq_pure (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (rw : List RWRegion) :
    tcpExecHighFuelBlk2 ro fuel p0 p1 p2 p3 rw = tcpExecPureFuelBlk2 ro fuel p0 p1 p2 p3 rw :=
  tcpExecHighFuelScc3_eq_pure ro fuel p0 p1 p2 p3 rw

@[expose] def tcpExecHighFuelBlk1 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _, _ => none
  | fuel + 1, p0, p1, p2, rw =>
      tcpExecHighFuelBlk2 ro fuel p0 0x0#64 p1 p2 rw

private theorem tcpExecHighFuelBlk1_eq_pure (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (rw : List RWRegion) :
    tcpExecHighFuelBlk1 ro fuel p0 p1 p2 rw = tcpExecPureFuelBlk1 ro fuel p0 p1 p2 rw := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    dsimp only [tcpExecHighFuelBlk1, tcpExecPureFuelBlk1]
    try vdec_fuse
    try vdec_norm
    try vdec_fuse
    try simp only [decide_eq_true_eq]
    try simp only [BitVec.reduceAdd]
    simp only [tcpExecHighFuelBlk2_eq_pure]
    try rfl

@[expose] def tcpExecHighFuelBlk0 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, rw => do
      let v3 : BitVec 64 := p1 + 0x8#64
      let bs4 ← readStateMem ro rw p1 .X64
      let v4 : BitVec 64 := Arm64.word64OfBytesLE bs4 0
      if v4 == 0#64 then
        tcpExecHighFuelBlk3 ro fuel p0 v4 rw
      else
        tcpExecHighFuelBlk1 ro fuel v3 p0 v4 rw

private theorem tcpExecHighFuelBlk0_eq_pure (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) :
    tcpExecHighFuelBlk0 ro fuel p0 p1 rw = tcpExecPureFuelBlk0 ro fuel p0 p1 rw := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    dsimp only [tcpExecHighFuelBlk0, tcpExecPureFuelBlk0]
    try vdec_fuse
    try vdec_norm
    try vdec_fuse
    try simp only [decide_eq_true_eq]
    try simp only [BitVec.reduceAdd]
    simp only [tcpExecHighFuelBlk3_eq_pure, tcpExecHighFuelBlk1_eq_pure]
    try rfl

@[expose] def tcpExecHighFuel (ro : List ReadRegion) (fuel : Nat) (arg0 : BitVec 64) (arg1 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) :=
  tcpExecHighFuelBlk0 ro fuel arg0 arg1 rw

theorem tcpExecHigh_eq_pure (ro : List ReadRegion) (fuel : Nat) (arg0 : BitVec 64) (arg1 : BitVec 64) (rw : List RWRegion) :
    tcpExecHighFuel ro fuel arg0 arg1 rw = tcpExecPureFuel ro fuel arg0 arg1 rw :=
  tcpExecHighFuelBlk0_eq_pure ro fuel arg0 arg1 rw

end TcpImpl.Generated.Exec
