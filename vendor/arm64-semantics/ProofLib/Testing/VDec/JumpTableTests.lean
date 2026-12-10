/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.Bridge
import ProofLib.VDec.Extract.StateSound
import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.FnCert
import ProofLib.VDec.High.Fuse
import ProofLib.VDec.High.Control
import ProofLib.Sep.Tactics

/-!
# VDec Wave 7.4 Real Clang `-O2` Jump-Table End-to-End Tests (`ProofLib.Testing.VDec.JumpTableTests`)

End-to-end verification tests for real Clang `-O2` (`zig cc -target aarch64-linux-musl -O2`)
`.rodata` jump-table `switch` functions compiled through `rust-obj2lean` and decompiled verbatim
with `arm64-decompile --emit-high`, verified all the way to closed `AtomSep.AbiCallOk` theorems
with strict `[propext, Classical.choice, Quot.sound]` axiom pins:
1. **`dispatch(op, a, b)`**: 10-arm `.rodata` byte jump table (`ADR` anchor + `LDRB` + `ADD` +
   `BR`), lifted via `extractPure` + `liftFnAtom_extractPure_sound` with `.rodata` pulled from
   persistent `RODataAtomLoaded` in `ctx` to `pureRegAbiSpec`.
2. **`vm_step(code, len, acc)`**: cyclic 10-arm bytecode interpreter loop with LICM-hoisted
   `.rodata` table base, negative `ADR` anchor offset, early return on opcode `9`, and
   `VDec.High.whileStepFuel` loop extraction, lifted via `liftFnAtom_pure_sound` to `AtomSep.AbiCallOk`
   for arbitrary bytecode buffers `code : List (BitVec 8)`.
-/

set_option autoImplicit false

namespace VDec.Testing.JumpTable

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract VDec.High

@[expose] public def switch_demo_text_s0AtomId : AtomSep.ObjLink.AtomId := ⟨"switch_demo", 0⟩
@[expose] public def dispatchAtomId : AtomSep.ObjLink.AtomId := ⟨"switch_demo", 1⟩
@[expose] public def vm_stepAtomId : AtomSep.ObjLink.AtomId := ⟨"switch_demo", 3⟩
@[expose] public def switch_demo_dispatchAtomId : AtomSep.ObjLink.AtomId := ⟨"switch_demo", 2⟩
@[expose] public def switch_demo_vm_stepAtomId : AtomSep.ObjLink.AtomId := ⟨"switch_demo", 4⟩

@[expose] public def switch_demo_text_s0Atom : AtomSep.ObjLink.CodeAtom :=
  { id := switch_demo_text_s0AtomId
    debugName := ".text"
    align := 4
    bytes := []
    relocs := []  }

@[expose] public def dispatchAtom : AtomSep.ObjLink.CodeAtom :=
  { id := dispatchAtomId
    debugName := ".text.dispatch"
    align := 4
    bytes := [0x1f#8, 0x24#8, 0x00#8, 0xf1#8, 0xa8#8, 0x03#8, 0x00#8, 0x54#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
      0x89#8, 0x00#8, 0x00#8, 0x10#8, 0x0a#8, 0x69#8, 0x60#8, 0x38#8, 0x29#8, 0x09#8, 0x0a#8, 0x8b#8, 0x20#8, 0x01#8, 0x1f#8, 0xd6#8,
      0x40#8, 0x00#8, 0x01#8, 0x8b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x40#8, 0x00#8, 0x01#8, 0x8a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0x48#8, 0x08#8, 0x00#8, 0x91#8, 0x00#8, 0x21#8, 0x01#8, 0x9b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x40#8, 0x7c#8, 0x01#8, 0x9b#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x40#8, 0x00#8, 0x01#8, 0xca#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x28#8, 0x24#8, 0xc2#8, 0x9a#8,
      0xa9#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x01#8, 0x09#8, 0xca#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x20#8, 0x00#8, 0x02#8, 0xcb#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x40#8, 0x00#8, 0x01#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x28#8, 0x20#8, 0xc2#8, 0x9a#8,
      0x00#8, 0x1d#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xe0#8, 0xdd#8, 0x97#8, 0x52#8, 0xa0#8, 0xd5#8, 0xbb#8, 0x72#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x28#8, 0x04#8, 0x01#8, 0x8b#8, 0x49#8, 0x08#8, 0x02#8, 0x8b#8, 0x08#8, 0x01#8, 0x09#8, 0x8b#8,
      0x00#8, 0x05#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := [
      { offset := 0x8, kind := .adrpHi21, target := .atom switch_demo_dispatchAtomId 0, addend := 0 },
      { offset := 0xc, kind := .addLo12, target := .atom switch_demo_dispatchAtomId 0, addend := 0 }
    ]  }

@[expose] public def vm_stepAtom : AtomSep.ObjLink.CodeAtom :=
  { id := vm_stepAtomId
    debugName := ".text.vm_step"
    align := 4
    bytes := [0xa1#8, 0x04#8, 0x00#8, 0xb4#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8,
      0xaa#8, 0x0a#8, 0x80#8, 0x52#8, 0xcb#8, 0x00#8, 0x80#8, 0x52#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8, 0x42#8, 0xfc#8, 0xc2#8, 0x93#8,
      0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x3f#8, 0x00#8, 0x08#8, 0xeb#8, 0x60#8, 0x03#8, 0x00#8, 0x54#8, 0x0c#8, 0x68#8, 0x68#8, 0x38#8,
      0x9f#8, 0x25#8, 0x00#8, 0x71#8, 0xc8#8, 0x02#8, 0x00#8, 0x54#8, 0x2d#8, 0xff#8, 0xff#8, 0x10#8, 0x2e#8, 0x69#8, 0x6c#8, 0x38#8,
      0xad#8, 0x09#8, 0x0e#8, 0x8b#8, 0xa0#8, 0x01#8, 0x1f#8, 0xd6#8, 0x42#8, 0x04#8, 0x00#8, 0x91#8, 0xf5#8, 0xff#8, 0xff#8, 0x17#8,
      0x42#8, 0x08#8, 0x02#8, 0x8b#8, 0xf3#8, 0xff#8, 0xff#8, 0x17#8, 0x42#8, 0x00#8, 0x0a#8, 0xca#8, 0xf1#8, 0xff#8, 0xff#8, 0x17#8,
      0x42#8, 0x00#8, 0x78#8, 0xb2#8, 0xef#8, 0xff#8, 0xff#8, 0x17#8, 0x42#8, 0x0c#8, 0x00#8, 0xd1#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8,
      0x4c#8, 0xfc#8, 0x42#8, 0xd3#8, 0x82#8, 0x2d#8, 0x00#8, 0x91#8, 0xea#8, 0xff#8, 0xff#8, 0x17#8, 0x42#8, 0x3c#8, 0x40#8, 0x92#8,
      0xe8#8, 0xff#8, 0xff#8, 0x17#8, 0x62#8, 0x01#8, 0x02#8, 0xcb#8, 0xe6#8, 0xff#8, 0xff#8, 0x17#8, 0x42#8, 0x00#8, 0x08#8, 0x8b#8,
      0xe4#8, 0xff#8, 0xff#8, 0x17#8, 0xe0#8, 0x03#8, 0x02#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := [
      { offset := 0x8, kind := .adrpHi21, target := .atom switch_demo_vm_stepAtomId 0, addend := 0 },
      { offset := 0xc, kind := .addLo12, target := .atom switch_demo_vm_stepAtomId 0, addend := 0 }
    ]  }

@[expose] public def switch_demo_dispatchAtom : AtomSep.ObjLink.ObjDataAtom :=
  { id := switch_demo_dispatchAtomId
    debugName := ".rodata.dispatch"
    kind := .rodata
    align := 1
    size := 10
    bytes := [0x00#8, 0x0f#8, 0x07#8, 0x09#8, 0x02#8, 0x11#8, 0x13#8, 0x0b#8, 0x19#8, 0x04#8]
    relocs := []  }

@[expose] public def switch_demo_vm_stepAtom : AtomSep.ObjLink.ObjDataAtom :=
  { id := switch_demo_vm_stepAtomId
    debugName := ".rodata.vm_step"
    kind := .rodata
    align := 1
    size := 10
    bytes := [0x0b#8, 0x13#8, 0x0d#8, 0x0f#8, 0x00#8, 0x15#8, 0x18#8, 0x11#8, 0x1a#8, 0x1e#8]
    relocs := []  }

@[expose] public def dispatchExport : AtomSep.ObjLink.ExportDef :=
  { name := "dispatch", atom := dispatchAtomId, offset := 0, weak := false }

@[expose] public def vm_stepExport : AtomSep.ObjLink.ExportDef :=
  { name := "vm_step", atom := vm_stepAtomId, offset := 0, weak := false }


/-! ## 1. Real Clang `-O2` 10-arm `dispatch` -/

-- SymId 0: atom:switch_demo_dispatchAtomId (0 args -> 0 rets)

private def dispatch_blkBytes_0 : List (BitVec 8) :=
  [0x1f#8, 0x24#8, 0x00#8, 0xf1#8, 0xa8#8, 0x03#8, 0x00#8, 0x54#8]

private def dispatch_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 0#5) 9#12 false }
    ],
    term := some { inst := .bCond .HI 0x74#64 } }

private def dispatch_blkBytes_1 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x89#8, 0x00#8, 0x00#8, 0x10#8, 0x0a#8, 0x69#8, 0x60#8, 0x38#8, 0x29#8, 0x09#8, 0x0a#8, 0x8b#8, 0x20#8, 0x01#8, 0x1f#8, 0xd6#8]

private def dispatch_blk_1 : FnMachBlock :=
  { startOff := 8,
    insts := [
      { inst := .nop, reloc := .adrpAdd 0 (.atom switch_demo_dispatchAtomId 0) 0 (.gpr 8#5) },
      { inst := .adr false (.gpr 9#5) 0x10#64, reloc := .adrAnchor 32 },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 8#5) (.gpr 0#5) .UXTX 0) },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .LSL 2 }
    ],
    term := some { inst := .br (.gpr 9#5), reloc := .jumpTable [(0x0#64, 32), (0xf#64, 92), (0x7#64, 60), (0x9#64, 68), (0x2#64, 40), (0x11#64, 100), (0x13#64, 108), (0xb#64, 76), (0x19#64, 132), (0x4#64, 48)] } }

private def dispatch_blkBytes_2 : List (BitVec 8) :=
  [0x40#8, 0x00#8, 0x01#8, 0x8b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def dispatch_blk_2 : FnMachBlock :=
  { startOff := 32,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 2#5) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def dispatch_blkBytes_3 : List (BitVec 8) :=
  [0x40#8, 0x00#8, 0x01#8, 0x8a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def dispatch_blk_3 : FnMachBlock :=
  { startOff := 40,
    insts := [
      { inst := .logicalShift .W64 .AND (.gpr 0#5) (.gpr 2#5) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def dispatch_blkBytes_4 : List (BitVec 8) :=
  [0x48#8, 0x08#8, 0x00#8, 0x91#8, 0x00#8, 0x21#8, 0x01#8, 0x9b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def dispatch_blk_4 : FnMachBlock :=
  { startOff := 48,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 2#5) 2#12 false },
      { inst := .dataProc3 .W64 .MADD (.gpr 0#5) (.gpr 8#5) (.gpr 1#5) (.gpr 8#5) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def dispatch_blkBytes_5 : List (BitVec 8) :=
  [0x40#8, 0x7c#8, 0x01#8, 0x9b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def dispatch_blk_5 : FnMachBlock :=
  { startOff := 60,
    insts := [
      { inst := .dataProc3 .W64 .MADD (.gpr 0#5) (.gpr 2#5) (.gpr 1#5) (.xzr) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def dispatch_blkBytes_6 : List (BitVec 8) :=
  [0x40#8, 0x00#8, 0x01#8, 0xca#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def dispatch_blk_6 : FnMachBlock :=
  { startOff := 68,
    insts := [
      { inst := .logicalShift .W64 .EOR (.gpr 0#5) (.gpr 2#5) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def dispatch_blkBytes_7 : List (BitVec 8) :=
  [0x28#8, 0x24#8, 0xc2#8, 0x9a#8, 0xa9#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x01#8, 0x09#8, 0xca#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def dispatch_blk_7 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .dataProc2 .W64 .LSRV (.gpr 8#5) (.gpr 1#5) (.gpr 2#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0xd#16 0 },
      { inst := .logicalShift .W64 .EOR (.gpr 0#5) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def dispatch_blkBytes_8 : List (BitVec 8) :=
  [0x20#8, 0x00#8, 0x02#8, 0xcb#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def dispatch_blk_8 : FnMachBlock :=
  { startOff := 92,
    insts := [
      { inst := .addSubShift .W64 .SUB (.gpr 0#5) (.gpr 1#5) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def dispatch_blkBytes_9 : List (BitVec 8) :=
  [0x40#8, 0x00#8, 0x01#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def dispatch_blk_9 : FnMachBlock :=
  { startOff := 100,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.gpr 2#5) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def dispatch_blkBytes_10 : List (BitVec 8) :=
  [0x28#8, 0x20#8, 0xc2#8, 0x9a#8, 0x00#8, 0x1d#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def dispatch_blk_10 : FnMachBlock :=
  { startOff := 108,
    insts := [
      { inst := .dataProc2 .W64 .LSLV (.gpr 8#5) (.gpr 1#5) (.gpr 2#5) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 7#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def dispatch_blkBytes_11 : List (BitVec 8) :=
  [0xe0#8, 0xdd#8, 0x97#8, 0x52#8, 0xa0#8, 0xd5#8, 0xbb#8, 0x72#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def dispatch_blk_11 : FnMachBlock :=
  { startOff := 120,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0xbeef#16 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 0#5) 0xdead#16 16 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def dispatch_blkBytes_12 : List (BitVec 8) :=
  [0x28#8, 0x04#8, 0x01#8, 0x8b#8, 0x49#8, 0x08#8, 0x02#8, 0x8b#8, 0x08#8, 0x01#8, 0x09#8, 0x8b#8, 0x00#8, 0x05#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def dispatch_blk_12 : FnMachBlock :=
  { startOff := 132,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 1#5) (.gpr 1#5) .LSL 1 },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 2#5) (.gpr 2#5) .LSL 2 },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def dispatchMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.atom switch_demo_dispatchAtomId 0, 0, 0)],
    blocks := [dispatch_blk_0, dispatch_blk_1, dispatch_blk_2, dispatch_blk_3, dispatch_blk_4, dispatch_blk_5, dispatch_blk_6, dispatch_blk_7, dispatch_blk_8, dispatch_blk_9, dispatch_blk_10, dispatch_blk_11, dispatch_blk_12] }

private def dispatchHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2)
private def dispatch_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x9#64) [],  -- %3
      .pure .sub64 [3, 0],  -- %4
      .pure .subFlags64 [4, 1]  -- %5
    ],
    term := .condBr (.flags .HI 0) 11 [] 1 [5, 3, 4] }

-- Block 1 (%0=x0, %1=x2, %2=x1)
private def dispatch_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.symAddr 0 0) [],  -- %3
      .pure .add64 [0, 3],  -- %4
      .load .B8 false false 0,  -- %5
      .pure .zext32to64 [0]  -- %6
    ],
    term := .switch 0 [(0x0#64, 2, [5, 4]), (0xf#64, 8, [4, 5]), (0x7#64, 5, [5, 4]), (0x9#64, 6, [5, 4]), (0x2#64, 3, [5, 4]), (0x11#64, 9, [5, 4]), (0x13#64, 10, [4, 5]), (0xb#64, 7, [4, 5]), (0x19#64, 12, [4, 5]), (0x4#64, 4, [5, 4])] }

-- Block 2 (%0=x2, %1=x1)
private def dispatch_ir_2 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure .add64 [1, 0]  -- %2
    ],
    term := .ret [0] }

-- Block 3 (%0=x2, %1=x1)
private def dispatch_ir_3 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure .and64 [1, 0]  -- %2
    ],
    term := .ret [0] }

-- Block 4 (%0=x2, %1=x1)
private def dispatch_ir_4 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x2#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .pure .madd64 [0, 2, 0]  -- %4
    ],
    term := .ret [0] }

-- Block 5 (%0=x2, %1=x1)
private def dispatch_ir_5 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure .mul64 [1, 0]  -- %2
    ],
    term := .ret [0] }

-- Block 6 (%0=x2, %1=x1)
private def dispatch_ir_6 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure .xor64 [1, 0]  -- %2
    ],
    term := .ret [0] }

-- Block 7 (%0=x1, %1=x2)
private def dispatch_ir_7 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure .lsr64 [1, 0],  -- %2
      .pure (.const32 0xd#32) [],  -- %3
      .pure .zext32to64 [0],  -- %4
      .pure .xor64 [2, 0]  -- %5
    ],
    term := .ret [0] }

-- Block 8 (%0=x1, %1=x2)
private def dispatch_ir_8 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure .sub64 [1, 0]  -- %2
    ],
    term := .ret [0] }

-- Block 9 (%0=x2, %1=x1)
private def dispatch_ir_9 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure .or64 [1, 0]  -- %2
    ],
    term := .ret [0] }

-- Block 10 (%0=x1, %1=x2)
private def dispatch_ir_10 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure .shl64 [1, 0],  -- %2
      .pure (.const64 0x7#64) [],  -- %3
      .pure .add64 [1, 0]  -- %4
    ],
    term := .ret [0] }

-- Block 11 (no params)
private def dispatch_ir_11 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.const32 0xbeef#32) [],  -- %0
      .pure (.const32 0xffff#32) [],  -- %1
      .pure .and32 [1, 0],  -- %2
      .pure (.const32 0xdead0000#32) [],  -- %3
      .pure .or32 [1, 0],  -- %4
      .pure .zext32to64 [0]  -- %5
    ],
    term := .ret [0] }

-- Block 12 (%0=x1, %1=x2)
private def dispatch_ir_12 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.shl64Imm 1) [1],  -- %2
      .pure .add64 [2, 0],  -- %3
      .pure (.shl64Imm 2) [2],  -- %4
      .pure .add64 [3, 0],  -- %5
      .pure .add64 [2, 0],  -- %6
      .pure (.const64 0x1#64) [],  -- %7
      .pure .add64 [1, 0]  -- %8
    ],
    term := .ret [0] }

private def dispatchIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [dispatch_ir_0, dispatch_ir_1, dispatch_ir_2, dispatch_ir_3, dispatch_ir_4, dispatch_ir_5, dispatch_ir_6, dispatch_ir_7, dispatch_ir_8, dispatch_ir_9, dispatch_ir_10, dispatch_ir_11, dispatch_ir_12] }

private def dispatchBlockOffs : List Nat := [0, 8, 32, 40, 48, 60, 68, 76, 92, 100, 108, 120, 132]

private def dispatchChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], dispatch_blkBytes_0), ([], dispatch_blkBytes_1), ([], dispatch_blkBytes_2), ([], dispatch_blkBytes_3), ([], dispatch_blkBytes_4), ([], dispatch_blkBytes_5), ([], dispatch_blkBytes_6), ([], dispatch_blkBytes_7), ([], dispatch_blkBytes_8), ([], dispatch_blkBytes_9), ([], dispatch_blkBytes_10), ([], dispatch_blkBytes_11), ([], dispatch_blkBytes_12)]

private def dispatchTail : List (BitVec 8) := []

private theorem dispatch_meta_ok :
    checkFnCertMeta dispatchAtom dispatchMachCFG dispatchHints dispatchIR dispatchChunks dispatchTail dispatchBlockOffs = true := by
  decide +kernel

private theorem dispatch_blk0_mach :
    checkFnMachBlockBytes dispatchAtom.relocs dispatch_blkBytes_0 dispatch_blk_0 = true := by
  decide +kernel
private theorem dispatch_blk0_lift :
    (liftFnBlockFast dispatchBlockOffs dispatchHints 0 dispatch_blk_0 == some dispatch_ir_0) = true := by
  decide +kernel
private theorem dispatch_blk1_mach :
    checkFnMachBlockBytes dispatchAtom.relocs dispatch_blkBytes_1 dispatch_blk_1 = true := by
  decide +kernel
private theorem dispatch_blk1_lift :
    (liftFnBlockFast dispatchBlockOffs dispatchHints 1 dispatch_blk_1 == some dispatch_ir_1) = true := by
  decide +kernel
private theorem dispatch_blk2_mach :
    checkFnMachBlockBytes dispatchAtom.relocs dispatch_blkBytes_2 dispatch_blk_2 = true := by
  decide +kernel
private theorem dispatch_blk2_lift :
    (liftFnBlockFast dispatchBlockOffs dispatchHints 2 dispatch_blk_2 == some dispatch_ir_2) = true := by
  decide +kernel
private theorem dispatch_blk3_mach :
    checkFnMachBlockBytes dispatchAtom.relocs dispatch_blkBytes_3 dispatch_blk_3 = true := by
  decide +kernel
private theorem dispatch_blk3_lift :
    (liftFnBlockFast dispatchBlockOffs dispatchHints 3 dispatch_blk_3 == some dispatch_ir_3) = true := by
  decide +kernel
private theorem dispatch_blk4_mach :
    checkFnMachBlockBytes dispatchAtom.relocs dispatch_blkBytes_4 dispatch_blk_4 = true := by
  decide +kernel
private theorem dispatch_blk4_lift :
    (liftFnBlockFast dispatchBlockOffs dispatchHints 4 dispatch_blk_4 == some dispatch_ir_4) = true := by
  decide +kernel
private theorem dispatch_blk5_mach :
    checkFnMachBlockBytes dispatchAtom.relocs dispatch_blkBytes_5 dispatch_blk_5 = true := by
  decide +kernel
private theorem dispatch_blk5_lift :
    (liftFnBlockFast dispatchBlockOffs dispatchHints 5 dispatch_blk_5 == some dispatch_ir_5) = true := by
  decide +kernel
private theorem dispatch_blk6_mach :
    checkFnMachBlockBytes dispatchAtom.relocs dispatch_blkBytes_6 dispatch_blk_6 = true := by
  decide +kernel
private theorem dispatch_blk6_lift :
    (liftFnBlockFast dispatchBlockOffs dispatchHints 6 dispatch_blk_6 == some dispatch_ir_6) = true := by
  decide +kernel
private theorem dispatch_blk7_mach :
    checkFnMachBlockBytes dispatchAtom.relocs dispatch_blkBytes_7 dispatch_blk_7 = true := by
  decide +kernel
private theorem dispatch_blk7_lift :
    (liftFnBlockFast dispatchBlockOffs dispatchHints 7 dispatch_blk_7 == some dispatch_ir_7) = true := by
  decide +kernel
private theorem dispatch_blk8_mach :
    checkFnMachBlockBytes dispatchAtom.relocs dispatch_blkBytes_8 dispatch_blk_8 = true := by
  decide +kernel
private theorem dispatch_blk8_lift :
    (liftFnBlockFast dispatchBlockOffs dispatchHints 8 dispatch_blk_8 == some dispatch_ir_8) = true := by
  decide +kernel
private theorem dispatch_blk9_mach :
    checkFnMachBlockBytes dispatchAtom.relocs dispatch_blkBytes_9 dispatch_blk_9 = true := by
  decide +kernel
private theorem dispatch_blk9_lift :
    (liftFnBlockFast dispatchBlockOffs dispatchHints 9 dispatch_blk_9 == some dispatch_ir_9) = true := by
  decide +kernel
private theorem dispatch_blk10_mach :
    checkFnMachBlockBytes dispatchAtom.relocs dispatch_blkBytes_10 dispatch_blk_10 = true := by
  decide +kernel
private theorem dispatch_blk10_lift :
    (liftFnBlockFast dispatchBlockOffs dispatchHints 10 dispatch_blk_10 == some dispatch_ir_10) = true := by
  decide +kernel
private theorem dispatch_blk11_mach :
    checkFnMachBlockBytes dispatchAtom.relocs dispatch_blkBytes_11 dispatch_blk_11 = true := by
  decide +kernel
private theorem dispatch_blk11_lift :
    (liftFnBlockFast dispatchBlockOffs dispatchHints 11 dispatch_blk_11 == some dispatch_ir_11) = true := by
  decide +kernel
private theorem dispatch_blk12_mach :
    checkFnMachBlockBytes dispatchAtom.relocs dispatch_blkBytes_12 dispatch_blk_12 = true := by
  decide +kernel
private theorem dispatch_blk12_lift :
    (liftFnBlockFast dispatchBlockOffs dispatchHints 12 dispatch_blk_12 == some dispatch_ir_12) = true := by
  decide +kernel

theorem dispatch_decompiled :
    checkFnDecompiled dispatchAtom dispatchMachCFG dispatchHints dispatchIR = true :=
  checkFnDecompiled_of_perBlock dispatchChunks dispatchTail dispatchBlockOffs dispatch_meta_ok
    (.cons dispatch_blk0_mach (.cons dispatch_blk1_mach (.cons dispatch_blk2_mach (.cons dispatch_blk3_mach (.cons dispatch_blk4_mach (.cons dispatch_blk5_mach (.cons dispatch_blk6_mach (.cons dispatch_blk7_mach (.cons dispatch_blk8_mach (.cons dispatch_blk9_mach (.cons dispatch_blk10_mach (.cons dispatch_blk11_mach (.cons dispatch_blk12_mach .nil)))))))))))))
    (.cons dispatch_blk0_lift (.cons dispatch_blk1_lift (.cons dispatch_blk2_lift (.cons dispatch_blk3_lift (.cons dispatch_blk4_lift (.cons dispatch_blk5_lift (.cons dispatch_blk6_lift (.cons dispatch_blk7_lift (.cons dispatch_blk8_lift (.cons dispatch_blk9_lift (.cons dispatch_blk10_lift (.cons dispatch_blk11_lift (.cons dispatch_blk12_lift .nil)))))))))))))

theorem dispatch_all64 : dispatchHints.allBlockIn64 = true := by
  decide +kernel

/-! ## Extracted Readable Shallow View (`--emit-pure`) -/

private def dispatchPureBlk2 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 + p1
  some v2

private def dispatchPureBlk3 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 &&& p1
  some v2

private def dispatchPureBlk4 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := 0x2#64
  let v3 : BitVec 64 := p0 + v2
  let v4 : BitVec 64 := v3 + v3 * p1
  some v4

private def dispatchPureBlk5 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 * p1
  some v2

private def dispatchPureBlk6 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 ^^^ p1
  some v2

private def dispatchPureBlk7 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 >>> (p1.toNat % 64)
  let v3 : BitVec 32 := 0xd#32
  let v4 : BitVec 64 := v3.zeroExtend 64
  let v5 : BitVec 64 := v2 ^^^ v4
  some v5

private def dispatchPureBlk8 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 - p1
  some v2

private def dispatchPureBlk9 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 ||| p1
  some v2

private def dispatchPureBlk10 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 <<< (p1.toNat % 64)
  let v3 : BitVec 64 := 0x7#64
  let v4 : BitVec 64 := v2 + v3
  some v4

private def dispatchPureBlk11 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) : Option (BitVec 64) :=
  let v0 : BitVec 32 := 0xbeef#32
  let v1 : BitVec 32 := 0xffff#32
  let v2 : BitVec 32 := v0 &&& v1
  let v3 : BitVec 32 := 0xdead0000#32
  let v4 : BitVec 32 := v2 ||| v3
  let v5 : BitVec 64 := v4.zeroExtend 64
  some v5

private def dispatchPureBlk12 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 <<< 1
  let v3 : BitVec 64 := p0 + v2
  let v4 : BitVec 64 := p1 <<< 2
  let v5 : BitVec 64 := p1 + v4
  let v6 : BitVec 64 := v3 + v5
  let v7 : BitVec 64 := 0x1#64
  let v8 : BitVec 64 := v6 + v7
  some v8

private def dispatchPureBlk1 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) : Option (BitVec 64) := do
  let v3 : BitVec 64 := symAddr 0 + BitVec.ofInt 64 0
  let v4 : BitVec 64 := v3 + p0
  let bs5 ← readMemRegions mem v4 .B8
  let v5 : BitVec 32 := (bs5.headD 0#8).zeroExtend 32
  let v6 : BitVec 64 := v5.zeroExtend 64
  match v6 with
  | 0x0#64 => dispatchPureBlk2 symAddr mem p1 p2
  | 0xf#64 => dispatchPureBlk8 symAddr mem p2 p1
  | 0x7#64 => dispatchPureBlk5 symAddr mem p1 p2
  | 0x9#64 => dispatchPureBlk6 symAddr mem p1 p2
  | 0x2#64 => dispatchPureBlk3 symAddr mem p1 p2
  | 0x11#64 => dispatchPureBlk9 symAddr mem p1 p2
  | 0x13#64 => dispatchPureBlk10 symAddr mem p2 p1
  | 0xb#64 => dispatchPureBlk7 symAddr mem p2 p1
  | 0x19#64 => dispatchPureBlk12 symAddr mem p2 p1
  | 0x4#64 => dispatchPureBlk4 symAddr mem p1 p2
  | _ => none

private def dispatchPureBlk0 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) : Option (BitVec 64) :=
  let v3 : BitVec 64 := 0x9#64
  let v5 : PState := subPState p0 v3
  if Arm64.ConditionHolds .HI v5 then
    dispatchPureBlk11 symAddr mem
  else
    dispatchPureBlk1 symAddr mem p0 p2 p1

private def dispatchPure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (a0 : BitVec 64) (a1 : BitVec 64) (a2 : BitVec 64) : Option (BitVec 64) :=
  dispatchPureBlk0 symAddr mem a0 a1 a2

theorem dispatch_extractPure :
    extractPure dispatchIR = some { fn := dispatchIR, maxFuel := 13 } := by
  decide +kernel

private theorem dispatchPureBlk2_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalPureFuel dispatchIR symAddr mem (fuel + 1) 2 [.i64 p0, .i64 p1] =
      (dispatchPureBlk2 symAddr mem p0 p1).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := dispatch_ir_2) rfl]
  dsimp (config := { zeta := false }) only [dispatch_ir_2, dispatchPureBlk2]
  ir_pure_blk_ops
  ir_pure_blk_ret

private theorem dispatchPureBlk3_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalPureFuel dispatchIR symAddr mem (fuel + 1) 3 [.i64 p0, .i64 p1] =
      (dispatchPureBlk3 symAddr mem p0 p1).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := dispatch_ir_3) rfl]
  dsimp (config := { zeta := false }) only [dispatch_ir_3, dispatchPureBlk3]
  ir_pure_blk_ops
  ir_pure_blk_ret

private theorem dispatchPureBlk4_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalPureFuel dispatchIR symAddr mem (fuel + 1) 4 [.i64 p0, .i64 p1] =
      (dispatchPureBlk4 symAddr mem p0 p1).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := dispatch_ir_4) rfl]
  dsimp (config := { zeta := false }) only [dispatch_ir_4, dispatchPureBlk4]
  ir_pure_blk_ops
  ir_pure_blk_ret

private theorem dispatchPureBlk5_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalPureFuel dispatchIR symAddr mem (fuel + 1) 5 [.i64 p0, .i64 p1] =
      (dispatchPureBlk5 symAddr mem p0 p1).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := dispatch_ir_5) rfl]
  dsimp (config := { zeta := false }) only [dispatch_ir_5, dispatchPureBlk5]
  ir_pure_blk_ops
  ir_pure_blk_ret

private theorem dispatchPureBlk6_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalPureFuel dispatchIR symAddr mem (fuel + 1) 6 [.i64 p0, .i64 p1] =
      (dispatchPureBlk6 symAddr mem p0 p1).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := dispatch_ir_6) rfl]
  dsimp (config := { zeta := false }) only [dispatch_ir_6, dispatchPureBlk6]
  ir_pure_blk_ops
  ir_pure_blk_ret

private theorem dispatchPureBlk7_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalPureFuel dispatchIR symAddr mem (fuel + 1) 7 [.i64 p0, .i64 p1] =
      (dispatchPureBlk7 symAddr mem p0 p1).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := dispatch_ir_7) rfl]
  dsimp (config := { zeta := false }) only [dispatch_ir_7, dispatchPureBlk7]
  ir_pure_blk_ops
  ir_pure_blk_ret

private theorem dispatchPureBlk8_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalPureFuel dispatchIR symAddr mem (fuel + 1) 8 [.i64 p0, .i64 p1] =
      (dispatchPureBlk8 symAddr mem p0 p1).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := dispatch_ir_8) rfl]
  dsimp (config := { zeta := false }) only [dispatch_ir_8, dispatchPureBlk8]
  ir_pure_blk_ops
  ir_pure_blk_ret

private theorem dispatchPureBlk9_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalPureFuel dispatchIR symAddr mem (fuel + 1) 9 [.i64 p0, .i64 p1] =
      (dispatchPureBlk9 symAddr mem p0 p1).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := dispatch_ir_9) rfl]
  dsimp (config := { zeta := false }) only [dispatch_ir_9, dispatchPureBlk9]
  ir_pure_blk_ops
  ir_pure_blk_ret

private theorem dispatchPureBlk10_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalPureFuel dispatchIR symAddr mem (fuel + 1) 10 [.i64 p0, .i64 p1] =
      (dispatchPureBlk10 symAddr mem p0 p1).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := dispatch_ir_10) rfl]
  dsimp (config := { zeta := false }) only [dispatch_ir_10, dispatchPureBlk10]
  ir_pure_blk_ops
  ir_pure_blk_ret

private theorem dispatchPureBlk11_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) :
    evalPureFuel dispatchIR symAddr mem (fuel + 1) 11 [] =
      (dispatchPureBlk11 symAddr mem).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := dispatch_ir_11) rfl]
  dsimp (config := { zeta := false }) only [dispatch_ir_11, dispatchPureBlk11]
  ir_pure_blk_ops
  ir_pure_blk_ret

private theorem dispatchPureBlk12_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalPureFuel dispatchIR symAddr mem (fuel + 1) 12 [.i64 p0, .i64 p1] =
      (dispatchPureBlk12 symAddr mem p0 p1).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := dispatch_ir_12) rfl]
  dsimp (config := { zeta := false }) only [dispatch_ir_12, dispatchPureBlk12]
  ir_pure_blk_ops
  ir_pure_blk_ret

private theorem dispatchPureBlk1_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) :
    evalPureFuel dispatchIR symAddr mem (fuel + 2) 1 [.i64 p0, .i64 p1, .i64 p2] =
      (dispatchPureBlk1 symAddr mem p0 p1 p2).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := dispatch_ir_1) rfl]
  dsimp (config := { zeta := false }) only [dispatch_ir_1, dispatchPureBlk1]
  ir_pure_blk_ops
  ir_pure_blk_load
  ir_pure_blk_term
  rw [eq_comm]
  split
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (dispatchPureBlk2_eq symAddr mem fuel _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (dispatchPureBlk8_eq symAddr mem fuel _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (dispatchPureBlk5_eq symAddr mem fuel _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (dispatchPureBlk6_eq symAddr mem fuel _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (dispatchPureBlk3_eq symAddr mem fuel _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (dispatchPureBlk9_eq symAddr mem fuel _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (dispatchPureBlk10_eq symAddr mem fuel _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (dispatchPureBlk7_eq symAddr mem fuel _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (dispatchPureBlk12_eq symAddr mem fuel _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (dispatchPureBlk4_eq symAddr mem fuel _ _).symm
  · simp only [imp_false] at *
    simp [VDec.Extract.lookupSwitch, beq_iff_eq, *]

private theorem dispatchPureBlk0_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) :
    evalPureFuel dispatchIR symAddr mem (fuel + 3) 0 [.i64 p0, .i64 p1, .i64 p2] =
      (dispatchPureBlk0 symAddr mem p0 p1 p2).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := dispatch_ir_0) rfl]
  dsimp (config := { zeta := false }) only [dispatch_ir_0, dispatchPureBlk0]
  ir_pure_blk_ops
  ir_pure_blk_term
  refine ite_bool_congr_map _ _ _ _ ?_ ?_
  · exact dispatchPureBlk11_eq symAddr mem (fuel + 1)
  · exact dispatchPureBlk1_eq symAddr mem fuel _ _ _

theorem dispatchPure_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (a0 : BitVec 64) (a1 : BitVec 64) (a2 : BitVec 64) :
    evalPure { fn := dispatchIR, maxFuel := 13 } symAddr mem [.i64 a0, .i64 a1, .i64 a2] =
      (dispatchPure symAddr mem a0 a1 a2).map (fun r => [.i64 r]) :=
  dispatchPureBlk0_eq symAddr mem 10 a0 a1 a2

theorem dispatchPure_eq_some (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (a0 : BitVec 64) (a1 : BitVec 64) (a2 : BitVec 64) {r : BitVec 64}
    (h : dispatchPure symAddr mem a0 a1 a2 = some r) :
    evalPure { fn := dispatchIR, maxFuel := 13 } symAddr mem [.i64 a0, .i64 a1, .i64 a2] = some [.i64 r] := by
  rw [dispatchPure_eq, h]; rfl

/-! ## High-Level Fused View (`--emit-high`) -/

private def dispatchHighBlk2 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 + p1
  some v2

private def dispatchHighBlk3 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 &&& p1
  some v2

private def dispatchHighBlk4 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v3 : BitVec 64 := p0 + 0x2#64
  let v4 : BitVec 64 := v3 + v3 * p1
  some v4

private def dispatchHighBlk5 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 * p1
  some v2

private def dispatchHighBlk6 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 ^^^ p1
  some v2

private def dispatchHighBlk7 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 >>> (p1.toNat % 64)
  let v4 : BitVec 64 := (0xd#32).zeroExtend 64
  let v5 : BitVec 64 := v2 ^^^ v4
  some v5

private def dispatchHighBlk8 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 - p1
  some v2

private def dispatchHighBlk9 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 ||| p1
  some v2

private def dispatchHighBlk10 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 <<< (p1.toNat % 64)
  let v4 : BitVec 64 := v2 + 0x7#64
  some v4

private def dispatchHighBlk11 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) : Option (BitVec 64) :=
  let v2 : BitVec 32 := 0xbeef#32 &&& 0xffff#32
  let v4 : BitVec 32 := v2 ||| 0xdead0000#32
  let v5 : BitVec 64 := v4.zeroExtend 64
  some v5

private def dispatchHighBlk12 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := p0 <<< 1
  let v3 : BitVec 64 := p0 + v2
  let v4 : BitVec 64 := p1 <<< 2
  let v5 : BitVec 64 := p1 + v4
  let v6 : BitVec 64 := v3 + v5
  let v8 : BitVec 64 := v6 + 0x1#64
  some v8

private def dispatchHighBlk1 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) : Option (BitVec 64) := do
  let v3 : BitVec 64 := symAddr 0 + BitVec.ofInt 64 0
  let v4 : BitVec 64 := v3 + p0
  let bs5 ← readMemRegions mem v4 .B8
  let v6 : BitVec 64 := (bs5.headD 0#8).zeroExtend 64
  match v6 with
  | 0x0#64 => dispatchHighBlk2 symAddr mem p1 p2
  | 0xf#64 => dispatchHighBlk8 symAddr mem p2 p1
  | 0x7#64 => dispatchHighBlk5 symAddr mem p1 p2
  | 0x9#64 => dispatchHighBlk6 symAddr mem p1 p2
  | 0x2#64 => dispatchHighBlk3 symAddr mem p1 p2
  | 0x11#64 => dispatchHighBlk9 symAddr mem p1 p2
  | 0x13#64 => dispatchHighBlk10 symAddr mem p2 p1
  | 0xb#64 => dispatchHighBlk7 symAddr mem p2 p1
  | 0x19#64 => dispatchHighBlk12 symAddr mem p2 p1
  | 0x4#64 => dispatchHighBlk4 symAddr mem p1 p2
  | _ => none

private def dispatchHighBlk0 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (arg0 : BitVec 64) (arg1 : BitVec 64) (arg2 : BitVec 64) : Option (BitVec 64) :=
  if 0x9#64 < arg0 then
    dispatchHighBlk11 symAddr mem
  else
    dispatchHighBlk1 symAddr mem arg0 arg2 arg1

private def dispatchHigh (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (arg0 : BitVec 64) (arg1 : BitVec 64) (arg2 : BitVec 64) : Option (BitVec 64) :=
  dispatchHighBlk0 symAddr mem arg0 arg1 arg2

private theorem dispatchHighBlk2_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) :
    dispatchHighBlk2 symAddr mem p0 p1 = dispatchPureBlk2 symAddr mem p0 p1 := by
  dsimp only [dispatchHighBlk2, dispatchPureBlk2]
  try vdec_fuse
  try rfl

private theorem dispatchHighBlk3_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) :
    dispatchHighBlk3 symAddr mem p0 p1 = dispatchPureBlk3 symAddr mem p0 p1 := by
  dsimp only [dispatchHighBlk3, dispatchPureBlk3]
  try vdec_fuse
  try rfl

private theorem dispatchHighBlk4_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) :
    dispatchHighBlk4 symAddr mem p0 p1 = dispatchPureBlk4 symAddr mem p0 p1 := by
  dsimp only [dispatchHighBlk4, dispatchPureBlk4]
  try vdec_fuse
  try rfl

private theorem dispatchHighBlk5_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) :
    dispatchHighBlk5 symAddr mem p0 p1 = dispatchPureBlk5 symAddr mem p0 p1 := by
  dsimp only [dispatchHighBlk5, dispatchPureBlk5]
  try vdec_fuse
  try rfl

private theorem dispatchHighBlk6_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) :
    dispatchHighBlk6 symAddr mem p0 p1 = dispatchPureBlk6 symAddr mem p0 p1 := by
  dsimp only [dispatchHighBlk6, dispatchPureBlk6]
  try vdec_fuse
  try rfl

private theorem dispatchHighBlk7_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) :
    dispatchHighBlk7 symAddr mem p0 p1 = dispatchPureBlk7 symAddr mem p0 p1 := by
  dsimp only [dispatchHighBlk7, dispatchPureBlk7]
  try vdec_fuse
  try rfl

private theorem dispatchHighBlk8_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) :
    dispatchHighBlk8 symAddr mem p0 p1 = dispatchPureBlk8 symAddr mem p0 p1 := by
  dsimp only [dispatchHighBlk8, dispatchPureBlk8]
  try vdec_fuse
  try rfl

private theorem dispatchHighBlk9_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) :
    dispatchHighBlk9 symAddr mem p0 p1 = dispatchPureBlk9 symAddr mem p0 p1 := by
  dsimp only [dispatchHighBlk9, dispatchPureBlk9]
  try vdec_fuse
  try rfl

private theorem dispatchHighBlk10_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) :
    dispatchHighBlk10 symAddr mem p0 p1 = dispatchPureBlk10 symAddr mem p0 p1 := by
  dsimp only [dispatchHighBlk10, dispatchPureBlk10]
  try vdec_fuse
  try rfl

private theorem dispatchHighBlk11_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) :
    dispatchHighBlk11 symAddr mem = dispatchPureBlk11 symAddr mem := by
  dsimp only [dispatchHighBlk11, dispatchPureBlk11]
  try vdec_fuse
  try rfl

private theorem dispatchHighBlk12_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) :
    dispatchHighBlk12 symAddr mem p0 p1 = dispatchPureBlk12 symAddr mem p0 p1 := by
  dsimp only [dispatchHighBlk12, dispatchPureBlk12]
  try vdec_fuse
  try rfl

private theorem dispatchHighBlk1_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) :
    dispatchHighBlk1 symAddr mem p0 p1 p2 = dispatchPureBlk1 symAddr mem p0 p1 p2 := by
  dsimp only [dispatchHighBlk1, dispatchPureBlk1]
  try vdec_fuse
  simp only [dispatchHighBlk2_eq_pure, dispatchHighBlk8_eq_pure, dispatchHighBlk5_eq_pure, dispatchHighBlk6_eq_pure, dispatchHighBlk3_eq_pure, dispatchHighBlk9_eq_pure, dispatchHighBlk10_eq_pure, dispatchHighBlk7_eq_pure, dispatchHighBlk12_eq_pure, dispatchHighBlk4_eq_pure]
  try rfl

private theorem dispatchHighBlk0_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) :
    dispatchHighBlk0 symAddr mem p0 p1 p2 = dispatchPureBlk0 symAddr mem p0 p1 p2 := by
  dsimp only [dispatchHighBlk0, dispatchPureBlk0]
  try vdec_fuse
  try simp only [decide_eq_true_eq]
  simp only [dispatchHighBlk11_eq_pure, dispatchHighBlk1_eq_pure]
  try rfl

theorem dispatchHigh_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (arg0 : BitVec 64) (arg1 : BitVec 64) (arg2 : BitVec 64) :
    dispatchHigh symAddr mem arg0 arg1 arg2 = dispatchPure symAddr mem arg0 arg1 arg2 :=
  dispatchHighBlk0_eq_pure symAddr mem arg0 arg1 arg2


/-! ## 2. Real Clang `-O2` Cyclic 10-arm `vm_step` -/

-- SymId 0: atom:switch_demo_vm_stepAtomId (0 args -> 0 rets)

private def vm_step_blkBytes_0 : List (BitVec 8) :=
  [0xa1#8, 0x04#8, 0x00#8, 0xb4#8]

private def vm_step_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x94#64 } }

private def vm_step_blkBytes_1 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xaa#8, 0x0a#8, 0x80#8, 0x52#8, 0xcb#8, 0x00#8, 0x80#8, 0x52#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

private def vm_step_blk_1 : FnMachBlock :=
  { startOff := 4,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .nop, reloc := .adrpAdd 0 (.atom switch_demo_vm_stepAtomId 0) 0 (.gpr 9#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x55#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 11#5) 0x6#16 0 }
    ],
    term := some { inst := .b 0x14#64 } }

private def vm_step_blkBytes_2 : List (BitVec 8) :=
  [0x42#8, 0xfc#8, 0xc2#8, 0x93#8]

private def vm_step_blk_2 : FnMachBlock :=
  { startOff := 28,
    insts := [
      { inst := .extr .W64 (.gpr 2#5) (.gpr 2#5) (.gpr 2#5) 63 }
    ],
    term := none }

private def vm_step_blkBytes_3 : List (BitVec 8) :=
  [0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x3f#8, 0x00#8, 0x08#8, 0xeb#8, 0x60#8, 0x03#8, 0x00#8, 0x54#8]

private def vm_step_blk_3 : FnMachBlock :=
  { startOff := 32,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 1#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x6c#64 } }

private def vm_step_blkBytes_4 : List (BitVec 8) :=
  [0x0c#8, 0x68#8, 0x68#8, 0x38#8, 0x9f#8, 0x25#8, 0x00#8, 0x71#8, 0xc8#8, 0x02#8, 0x00#8, 0x54#8]

private def vm_step_blk_4 : FnMachBlock :=
  { startOff := 44,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.RegOffset (.gpr 0#5) (.gpr 8#5) .UXTX 0) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 12#5) 9#12 false }
    ],
    term := some { inst := .bCond .HI 0x58#64 } }

private def vm_step_blkBytes_5 : List (BitVec 8) :=
  [0x2d#8, 0xff#8, 0xff#8, 0x10#8, 0x2e#8, 0x69#8, 0x6c#8, 0x38#8, 0xad#8, 0x09#8, 0x0e#8, 0x8b#8, 0xa0#8, 0x01#8, 0x1f#8, 0xd6#8]

private def vm_step_blk_5 : FnMachBlock :=
  { startOff := 56,
    insts := [
      { inst := .adr false (.gpr 13#5) 0xffffffffffffffe4#64, reloc := .adrAnchor 28 },
      { inst := .ldr .W32 .B8 false (.gpr 14#5) (.RegOffset (.gpr 9#5) (.gpr 12#5) .UXTX 0) },
      { inst := .addSubShift .W64 .ADD (.gpr 13#5) (.gpr 13#5) (.gpr 14#5) .LSL 2 }
    ],
    term := some { inst := .br (.gpr 13#5), reloc := .jumpTable [(0xb#64, 72), (0x13#64, 104), (0xd#64, 80), (0xf#64, 88), (0x0#64, 28), (0x15#64, 112), (0x18#64, 124), (0x11#64, 96), (0x1a#64, 132), (0x1e#64, 148)] } }

private def vm_step_blkBytes_6 : List (BitVec 8) :=
  [0x42#8, 0x04#8, 0x00#8, 0x91#8, 0xf5#8, 0xff#8, 0xff#8, 0x17#8]

private def vm_step_blk_6 : FnMachBlock :=
  { startOff := 72,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 1#12 false }
    ],
    term := some { inst := .b 0xffffffffffffffd4#64 } }

private def vm_step_blkBytes_7 : List (BitVec 8) :=
  [0x42#8, 0x08#8, 0x02#8, 0x8b#8, 0xf3#8, 0xff#8, 0xff#8, 0x17#8]

private def vm_step_blk_7 : FnMachBlock :=
  { startOff := 80,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 2#5) .LSL 2 }
    ],
    term := some { inst := .b 0xffffffffffffffcc#64 } }

private def vm_step_blkBytes_8 : List (BitVec 8) :=
  [0x42#8, 0x00#8, 0x0a#8, 0xca#8, 0xf1#8, 0xff#8, 0xff#8, 0x17#8]

private def vm_step_blk_8 : FnMachBlock :=
  { startOff := 88,
    insts := [
      { inst := .logicalShift .W64 .EOR (.gpr 2#5) (.gpr 2#5) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffffc4#64 } }

private def vm_step_blkBytes_9 : List (BitVec 8) :=
  [0x42#8, 0x00#8, 0x78#8, 0xb2#8, 0xef#8, 0xff#8, 0xff#8, 0x17#8]

private def vm_step_blk_9 : FnMachBlock :=
  { startOff := 96,
    insts := [
      { inst := .logicalImm .W64 .ORR (.gpr 2#5) (.gpr 2#5) 0x100#64 }
    ],
    term := some { inst := .b 0xffffffffffffffbc#64 } }

private def vm_step_blkBytes_10 : List (BitVec 8) :=
  [0x42#8, 0x0c#8, 0x00#8, 0xd1#8, 0xed#8, 0xff#8, 0xff#8, 0x17#8]

private def vm_step_blk_10 : FnMachBlock :=
  { startOff := 104,
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 3#12 false }
    ],
    term := some { inst := .b 0xffffffffffffffb4#64 } }

private def vm_step_blkBytes_11 : List (BitVec 8) :=
  [0x4c#8, 0xfc#8, 0x42#8, 0xd3#8, 0x82#8, 0x2d#8, 0x00#8, 0x91#8, 0xea#8, 0xff#8, 0xff#8, 0x17#8]

private def vm_step_blk_11 : FnMachBlock :=
  { startOff := 112,
    insts := [
      { inst := .bitfield .W64 .UBFM (.gpr 12#5) (.gpr 2#5) 2 63 },
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.gpr 12#5) 11#12 false }
    ],
    term := some { inst := .b 0xffffffffffffffa8#64 } }

private def vm_step_blkBytes_12 : List (BitVec 8) :=
  [0x42#8, 0x3c#8, 0x40#8, 0x92#8, 0xe8#8, 0xff#8, 0xff#8, 0x17#8]

private def vm_step_blk_12 : FnMachBlock :=
  { startOff := 124,
    insts := [
      { inst := .logicalImm .W64 .AND (.gpr 2#5) (.gpr 2#5) 0xffff#64 }
    ],
    term := some { inst := .b 0xffffffffffffffa0#64 } }

private def vm_step_blkBytes_13 : List (BitVec 8) :=
  [0x62#8, 0x01#8, 0x02#8, 0xcb#8, 0xe6#8, 0xff#8, 0xff#8, 0x17#8]

private def vm_step_blk_13 : FnMachBlock :=
  { startOff := 132,
    insts := [
      { inst := .addSubShift .W64 .SUB (.gpr 2#5) (.gpr 11#5) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffff98#64 } }

private def vm_step_blkBytes_14 : List (BitVec 8) :=
  [0x42#8, 0x00#8, 0x08#8, 0x8b#8, 0xe4#8, 0xff#8, 0xff#8, 0x17#8]

private def vm_step_blk_14 : FnMachBlock :=
  { startOff := 140,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .b 0xffffffffffffff90#64 } }

private def vm_step_blkBytes_15 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x02#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def vm_step_blk_15 : FnMachBlock :=
  { startOff := 148,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def vm_stepMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.atom switch_demo_vm_stepAtomId 0, 0, 0)],
    blocks := [vm_step_blk_0, vm_step_blk_1, vm_step_blk_2, vm_step_blk_3, vm_step_blk_4, vm_step_blk_5, vm_step_blk_6, vm_step_blk_7, vm_step_blk_8, vm_step_blk_9, vm_step_blk_10, vm_step_blk_11, vm_step_blk_12, vm_step_blk_13, vm_step_blk_14, vm_step_blk_15] }

private def vm_stepHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 2#5, .i64), (.gpr 9#5, .i64), (.gpr 1#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 12#5, .i64), (.gpr 2#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 2#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2)
private def vm_step_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 15 [0] 1 [2, 0, 1] }

-- Block 1 (%0=x0, %1=x2, %2=x1)
private def vm_step_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [1, 0],  -- %5
      .pure (.symAddr 0 0) [],  -- %6
      .pure (.const32 0x55#32) [],  -- %7
      .pure (.const32 0x6#32) [],  -- %8
      .pure .zext32to64 [1],  -- %9
      .pure .zext32to64 [1]  -- %10
    ],
    term := .jump 4 [10, 5, 9, 4, 8, 1, 0] }

-- Block 2 (%0=x2, %1=x8, %2=x1, %3=x0, %4=x9, %5=x10, %6=x11)
private def vm_step_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.extr64 63) [6, 6]  -- %7
    ],
    term := .jump 3 [6, 5, 0, 4, 3, 2, 1] }

-- Block 3 (%0=x8, %1=x1, %2=x2, %3=x0, %4=x9, %5=x10, %6=x11)
private def vm_step_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .pure .sub64 [7, 0],  -- %9
      .pure .subFlags64 [8, 1]  -- %10
    ],
    term := .condBr (.flags .EQ 0) 15 [8] 4 [7, 2, 8, 6, 9, 5, 4] }

-- Block 4 (%0=x0, %1=x8, %2=x2, %3=x9, %4=x1, %5=x10, %6=x11)
private def vm_step_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [6, 5],  -- %7
      .load .B8 false false 0,  -- %8
      .pure (.const32 0x9#32) [],  -- %9
      .pure .sub32 [1, 0],  -- %10
      .pure .subFlags32 [2, 1],  -- %11
      .pure .zext32to64 [3]  -- %12
    ],
    term := .condBr (.flags .HI 1) 14 [10, 11, 8, 12, 9, 7, 6] 5 [9, 0, 10, 7, 6, 11, 8, 12] }

-- Block 5 (%0=x9, %1=x12, %2=x2, %3=x10, %4=x11, %5=x8, %6=x1, %7=x0)
private def vm_step_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [7, 6],  -- %8
      .load .B8 false false 0,  -- %9
      .pure .zext32to64 [0]  -- %10
    ],
    term := .switch 0 [(0xb#64, 6, [8, 5, 4, 3, 10, 7, 6]), (0x13#64, 10, [8, 5, 4, 3, 10, 7, 6]), (0xd#64, 7, [8, 5, 4, 3, 10, 7, 6]), (0xf#64, 8, [8, 7, 5, 4, 3, 10, 6]), (0x0#64, 2, [8, 5, 4, 3, 10, 7, 6]), (0x15#64, 11, [8, 5, 4, 3, 10, 7, 6]), (0x18#64, 12, [8, 5, 4, 3, 10, 7, 6]), (0x11#64, 9, [8, 5, 4, 3, 10, 7, 6]), (0x1a#64, 13, [6, 8, 5, 4, 3, 10, 7]), (0x1e#64, 15, [8])] }

-- Block 6 (%0=x2, %1=x8, %2=x1, %3=x0, %4=x9, %5=x10, %6=x11)
private def vm_step_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %7
      .pure .add64 [7, 0]  -- %8
    ],
    term := .jump 3 [7, 6, 0, 5, 4, 3, 2] }

-- Block 7 (%0=x2, %1=x8, %2=x1, %3=x0, %4=x9, %5=x10, %6=x11)
private def vm_step_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [6],  -- %7
      .pure .add64 [7, 0]  -- %8
    ],
    term := .jump 3 [7, 6, 0, 5, 4, 3, 2] }

-- Block 8 (%0=x2, %1=x10, %2=x8, %3=x1, %4=x0, %5=x9, %6=x11)
private def vm_step_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .xor64 [6, 5]  -- %7
    ],
    term := .jump 3 [5, 4, 0, 3, 2, 6, 1] }

-- Block 9 (%0=x2, %1=x8, %2=x1, %3=x0, %4=x9, %5=x10, %6=x11)
private def vm_step_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x100#64) [],  -- %7
      .pure .or64 [7, 0]  -- %8
    ],
    term := .jump 3 [7, 6, 0, 5, 4, 3, 2] }

-- Block 10 (%0=x2, %1=x8, %2=x1, %3=x0, %4=x9, %5=x10, %6=x11)
private def vm_step_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x3#64) [],  -- %7
      .pure .sub64 [7, 0]  -- %8
    ],
    term := .jump 3 [7, 6, 0, 5, 4, 3, 2] }

-- Block 11 (%0=x2, %1=x8, %2=x1, %3=x0, %4=x9, %5=x10, %6=x11)
private def vm_step_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.lsr64Imm 2) [6],  -- %7
      .pure (.const64 0xb#64) [],  -- %8
      .pure .add64 [1, 0]  -- %9
    ],
    term := .jump 3 [8, 7, 0, 6, 5, 4, 3] }

-- Block 12 (%0=x2, %1=x8, %2=x1, %3=x0, %4=x9, %5=x10, %6=x11)
private def vm_step_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xffff#64) [],  -- %7
      .pure .and64 [7, 0]  -- %8
    ],
    term := .jump 3 [7, 6, 0, 5, 4, 3, 2] }

-- Block 13 (%0=x11, %1=x2, %2=x8, %3=x1, %4=x0, %5=x9, %6=x10)
private def vm_step_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [6, 5]  -- %7
    ],
    term := .jump 3 [5, 4, 0, 3, 2, 1, 7] }

-- Block 14 (%0=x2, %1=x8, %2=x1, %3=x0, %4=x9, %5=x10, %6=x11)
private def vm_step_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [6, 5]  -- %7
    ],
    term := .jump 3 [6, 5, 0, 4, 3, 2, 1] }

-- Block 15 (%0=x2)
private def vm_step_ir_15 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [0, 1]  -- %2
    ],
    term := .ret [0] }

private def vm_stepIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [vm_step_ir_0, vm_step_ir_1, vm_step_ir_2, vm_step_ir_3, vm_step_ir_4, vm_step_ir_5, vm_step_ir_6, vm_step_ir_7, vm_step_ir_8, vm_step_ir_9, vm_step_ir_10, vm_step_ir_11, vm_step_ir_12, vm_step_ir_13, vm_step_ir_14, vm_step_ir_15] }

private def vm_stepBlockOffs : List Nat := [0, 4, 28, 32, 44, 56, 72, 80, 88, 96, 104, 112, 124, 132, 140, 148]

private def vm_stepChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], vm_step_blkBytes_0), ([], vm_step_blkBytes_1), ([], vm_step_blkBytes_2), ([], vm_step_blkBytes_3), ([], vm_step_blkBytes_4), ([], vm_step_blkBytes_5), ([], vm_step_blkBytes_6), ([], vm_step_blkBytes_7), ([], vm_step_blkBytes_8), ([], vm_step_blkBytes_9), ([], vm_step_blkBytes_10), ([], vm_step_blkBytes_11), ([], vm_step_blkBytes_12), ([], vm_step_blkBytes_13), ([], vm_step_blkBytes_14), ([], vm_step_blkBytes_15)]

private def vm_stepTail : List (BitVec 8) := []

private theorem vm_step_meta_ok :
    checkFnCertMeta vm_stepAtom vm_stepMachCFG vm_stepHints vm_stepIR vm_stepChunks vm_stepTail vm_stepBlockOffs = true := by
  decide +kernel

private theorem vm_step_blk0_mach :
    checkFnMachBlockBytes vm_stepAtom.relocs vm_step_blkBytes_0 vm_step_blk_0 = true := by
  decide +kernel
private theorem vm_step_blk0_lift :
    (liftFnBlockFast vm_stepBlockOffs vm_stepHints 0 vm_step_blk_0 == some vm_step_ir_0) = true := by
  decide +kernel
private theorem vm_step_blk1_mach :
    checkFnMachBlockBytes vm_stepAtom.relocs vm_step_blkBytes_1 vm_step_blk_1 = true := by
  decide +kernel
private theorem vm_step_blk1_lift :
    (liftFnBlockFast vm_stepBlockOffs vm_stepHints 1 vm_step_blk_1 == some vm_step_ir_1) = true := by
  decide +kernel
private theorem vm_step_blk2_mach :
    checkFnMachBlockBytes vm_stepAtom.relocs vm_step_blkBytes_2 vm_step_blk_2 = true := by
  decide +kernel
private theorem vm_step_blk2_lift :
    (liftFnBlockFast vm_stepBlockOffs vm_stepHints 2 vm_step_blk_2 == some vm_step_ir_2) = true := by
  decide +kernel
private theorem vm_step_blk3_mach :
    checkFnMachBlockBytes vm_stepAtom.relocs vm_step_blkBytes_3 vm_step_blk_3 = true := by
  decide +kernel
private theorem vm_step_blk3_lift :
    (liftFnBlockFast vm_stepBlockOffs vm_stepHints 3 vm_step_blk_3 == some vm_step_ir_3) = true := by
  decide +kernel
private theorem vm_step_blk4_mach :
    checkFnMachBlockBytes vm_stepAtom.relocs vm_step_blkBytes_4 vm_step_blk_4 = true := by
  decide +kernel
private theorem vm_step_blk4_lift :
    (liftFnBlockFast vm_stepBlockOffs vm_stepHints 4 vm_step_blk_4 == some vm_step_ir_4) = true := by
  decide +kernel
private theorem vm_step_blk5_mach :
    checkFnMachBlockBytes vm_stepAtom.relocs vm_step_blkBytes_5 vm_step_blk_5 = true := by
  decide +kernel
private theorem vm_step_blk5_lift :
    (liftFnBlockFast vm_stepBlockOffs vm_stepHints 5 vm_step_blk_5 == some vm_step_ir_5) = true := by
  decide +kernel
private theorem vm_step_blk6_mach :
    checkFnMachBlockBytes vm_stepAtom.relocs vm_step_blkBytes_6 vm_step_blk_6 = true := by
  decide +kernel
private theorem vm_step_blk6_lift :
    (liftFnBlockFast vm_stepBlockOffs vm_stepHints 6 vm_step_blk_6 == some vm_step_ir_6) = true := by
  decide +kernel
private theorem vm_step_blk7_mach :
    checkFnMachBlockBytes vm_stepAtom.relocs vm_step_blkBytes_7 vm_step_blk_7 = true := by
  decide +kernel
private theorem vm_step_blk7_lift :
    (liftFnBlockFast vm_stepBlockOffs vm_stepHints 7 vm_step_blk_7 == some vm_step_ir_7) = true := by
  decide +kernel
private theorem vm_step_blk8_mach :
    checkFnMachBlockBytes vm_stepAtom.relocs vm_step_blkBytes_8 vm_step_blk_8 = true := by
  decide +kernel
private theorem vm_step_blk8_lift :
    (liftFnBlockFast vm_stepBlockOffs vm_stepHints 8 vm_step_blk_8 == some vm_step_ir_8) = true := by
  decide +kernel
private theorem vm_step_blk9_mach :
    checkFnMachBlockBytes vm_stepAtom.relocs vm_step_blkBytes_9 vm_step_blk_9 = true := by
  decide +kernel
private theorem vm_step_blk9_lift :
    (liftFnBlockFast vm_stepBlockOffs vm_stepHints 9 vm_step_blk_9 == some vm_step_ir_9) = true := by
  decide +kernel
private theorem vm_step_blk10_mach :
    checkFnMachBlockBytes vm_stepAtom.relocs vm_step_blkBytes_10 vm_step_blk_10 = true := by
  decide +kernel
private theorem vm_step_blk10_lift :
    (liftFnBlockFast vm_stepBlockOffs vm_stepHints 10 vm_step_blk_10 == some vm_step_ir_10) = true := by
  decide +kernel
private theorem vm_step_blk11_mach :
    checkFnMachBlockBytes vm_stepAtom.relocs vm_step_blkBytes_11 vm_step_blk_11 = true := by
  decide +kernel
private theorem vm_step_blk11_lift :
    (liftFnBlockFast vm_stepBlockOffs vm_stepHints 11 vm_step_blk_11 == some vm_step_ir_11) = true := by
  decide +kernel
private theorem vm_step_blk12_mach :
    checkFnMachBlockBytes vm_stepAtom.relocs vm_step_blkBytes_12 vm_step_blk_12 = true := by
  decide +kernel
private theorem vm_step_blk12_lift :
    (liftFnBlockFast vm_stepBlockOffs vm_stepHints 12 vm_step_blk_12 == some vm_step_ir_12) = true := by
  decide +kernel
private theorem vm_step_blk13_mach :
    checkFnMachBlockBytes vm_stepAtom.relocs vm_step_blkBytes_13 vm_step_blk_13 = true := by
  decide +kernel
private theorem vm_step_blk13_lift :
    (liftFnBlockFast vm_stepBlockOffs vm_stepHints 13 vm_step_blk_13 == some vm_step_ir_13) = true := by
  decide +kernel
private theorem vm_step_blk14_mach :
    checkFnMachBlockBytes vm_stepAtom.relocs vm_step_blkBytes_14 vm_step_blk_14 = true := by
  decide +kernel
private theorem vm_step_blk14_lift :
    (liftFnBlockFast vm_stepBlockOffs vm_stepHints 14 vm_step_blk_14 == some vm_step_ir_14) = true := by
  decide +kernel
private theorem vm_step_blk15_mach :
    checkFnMachBlockBytes vm_stepAtom.relocs vm_step_blkBytes_15 vm_step_blk_15 = true := by
  decide +kernel
private theorem vm_step_blk15_lift :
    (liftFnBlockFast vm_stepBlockOffs vm_stepHints 15 vm_step_blk_15 == some vm_step_ir_15) = true := by
  decide +kernel

theorem vm_step_decompiled :
    checkFnDecompiled vm_stepAtom vm_stepMachCFG vm_stepHints vm_stepIR = true :=
  checkFnDecompiled_of_perBlock vm_stepChunks vm_stepTail vm_stepBlockOffs vm_step_meta_ok
    (.cons vm_step_blk0_mach (.cons vm_step_blk1_mach (.cons vm_step_blk2_mach (.cons vm_step_blk3_mach (.cons vm_step_blk4_mach (.cons vm_step_blk5_mach (.cons vm_step_blk6_mach (.cons vm_step_blk7_mach (.cons vm_step_blk8_mach (.cons vm_step_blk9_mach (.cons vm_step_blk10_mach (.cons vm_step_blk11_mach (.cons vm_step_blk12_mach (.cons vm_step_blk13_mach (.cons vm_step_blk14_mach (.cons vm_step_blk15_mach .nil))))))))))))))))
    (.cons vm_step_blk0_lift (.cons vm_step_blk1_lift (.cons vm_step_blk2_lift (.cons vm_step_blk3_lift (.cons vm_step_blk4_lift (.cons vm_step_blk5_lift (.cons vm_step_blk6_lift (.cons vm_step_blk7_lift (.cons vm_step_blk8_lift (.cons vm_step_blk9_lift (.cons vm_step_blk10_lift (.cons vm_step_blk11_lift (.cons vm_step_blk12_lift (.cons vm_step_blk13_lift (.cons vm_step_blk14_lift (.cons vm_step_blk15_lift .nil))))))))))))))))

theorem vm_step_all64 : vm_stepHints.allBlockIn64 = true := by
  decide +kernel

/-! ## Extracted Readable Fuel-Indexed Shallow View (`--emit-pure`, Per-SCC / Per-Block TV) -/

private def vm_stepPureFuelBlk15 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) : Nat → BitVec 64 → Option (BitVec 64)
  | 0, _ => none
  | _ + 1, p0 =>
      let v1 : BitVec 64 := 0x0#64
      let v2 : BitVec 64 := v1 ||| p0
      some v2

abbrev vm_stepPureFuelBlk15_zero := @vm_stepPureFuelBlk15.eq_1
abbrev vm_stepPureFuelBlk15_succ := @vm_stepPureFuelBlk15.eq_2

theorem vm_stepPureFuelBlk15_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel 15 [.i64 p0] =
      (vm_stepPureFuelBlk15 symAddr mem fuel p0).map (fun r => [.i64 r]) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalPureFuel_succ_blk (blk := vm_step_ir_15) rfl, vm_stepPureFuelBlk15.eq_2]
    delta vm_step_ir_15
    ir_pure_blk_ops
    ir_pure_blk_ret

private def vm_stepBlk2Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := ((p0 ++ p0) >>> 63).truncate 64
  k p1 p2 v7 p3 p4 p5 p6

private theorem vm_stepBlk2Step_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 3 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem (fuel + 1) 2 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepBlk2Step k p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := vm_step_ir_2) rfl]
  delta vm_step_ir_2 vm_stepBlk2Step
  ir_pure_blk_ops
  ir_pure_blk_term
  exact hk _ _ _ _ _ _ _

private def vm_stepBlk3Step (kt : BitVec 64 → Option (BitVec 64)) (kf : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := 0x1#64
  let v8 : BitVec 64 := p0 + v7
  let v10 : PState := subPState p1 v8
  if Arm64.ConditionHolds .EQ v10 then
    kt p2
  else
    kf p3 v8 p2 p4 p1 p5 p6

private theorem vm_stepBlk3Step_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (kt : BitVec 64 → Option (BitVec 64)) (hkt : ∀ (q0 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 15 [.i64 q0] = (kt q0).map (fun r => [.i64 r])) (kf : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hkf : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 4 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (kf q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem (fuel + 1) 3 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepBlk3Step kt kf p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := vm_step_ir_3) rfl]
  delta vm_step_ir_3 vm_stepBlk3Step
  ir_pure_blk_ops
  ir_pure_blk_term
  refine ite_bool_congr_map _ _ _ _ ?_ ?_
  · exact hkt _
  · exact hkf _ _ _ _ _ _ _

private def vm_stepBlk4Step (mem : List ReadRegion) (kt : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (kf : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) := do
  let v7 : BitVec 64 := p0 + p1
  let bs8 ← readMemRegions mem v7 .B8
  let v8 : BitVec 32 := (bs8.headD 0#8).zeroExtend 32
  let v9 : BitVec 32 := 0x9#32
  let v11 : PState := subPState v8 v9
  let v12 : BitVec 64 := v8.zeroExtend 64
  if Arm64.ConditionHolds .HI v11 then
    kt p2 p1 p4 p0 p3 p5 p6
  else
    kf p3 v12 p2 p5 p6 p1 p4 p0

private theorem vm_stepBlk4Step_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (kt : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hkt : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 14 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (kt q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (kf : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hkf : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64) (q7 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 5 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6, .i64 q7] = (kf q0 q1 q2 q3 q4 q5 q6 q7).map (fun r => [.i64 r])) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem (fuel + 1) 4 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepBlk4Step mem kt kf p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := vm_step_ir_4) rfl]
  delta vm_step_ir_4 vm_stepBlk4Step
  ir_pure_blk_ops
  ir_pure_blk_load
  ir_pure_blk_term
  refine ite_bool_congr_map _ _ _ _ ?_ ?_
  · exact hkt _ _ _ _ _ _ _
  · exact hkf _ _ _ _ _ _ _ _

private def vm_stepBlk5Step (mem : List ReadRegion) (k_b6 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b10 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b7 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b8 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b11 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b12 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b9 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b13 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b15 : BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) (p7 : BitVec 64) : Option (BitVec 64) := do
  let v8 : BitVec 64 := p0 + p1
  let bs9 ← readMemRegions mem v8 .B8
  let v9 : BitVec 32 := (bs9.headD 0#8).zeroExtend 32
  let v10 : BitVec 64 := v9.zeroExtend 64
  match v10 with
  | 0xb#64 => k_b6 p2 p5 p6 p7 p0 p3 p4
  | 0x13#64 => k_b10 p2 p5 p6 p7 p0 p3 p4
  | 0xd#64 => k_b7 p2 p5 p6 p7 p0 p3 p4
  | 0xf#64 => k_b8 p2 p3 p5 p6 p7 p0 p4
  | 0x0#64 => k_b2 p2 p5 p6 p7 p0 p3 p4
  | 0x15#64 => k_b11 p2 p5 p6 p7 p0 p3 p4
  | 0x18#64 => k_b12 p2 p5 p6 p7 p0 p3 p4
  | 0x11#64 => k_b9 p2 p5 p6 p7 p0 p3 p4
  | 0x1a#64 => k_b13 p4 p2 p5 p6 p7 p0 p3
  | 0x1e#64 => k_b15 p2
  | _ => none

private theorem vm_stepBlk5Step_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (k_b6 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b6 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 6 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k_b6 q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (k_b10 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b10 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 10 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k_b10 q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (k_b7 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b7 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 7 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k_b7 q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (k_b8 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b8 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 8 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k_b8 q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (k_b2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b2 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 2 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k_b2 q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (k_b11 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b11 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 11 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k_b11 q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (k_b12 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b12 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 12 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k_b12 q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (k_b9 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b9 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 9 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k_b9 q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (k_b13 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b13 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 13 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k_b13 q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (k_b15 : BitVec 64 → Option (BitVec 64)) (hk_b15 : ∀ (q0 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 15 [.i64 q0] = (k_b15 q0).map (fun r => [.i64 r])) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) (p7 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem (fuel + 1) 5 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6, .i64 p7] =
      (vm_stepBlk5Step mem k_b6 k_b10 k_b7 k_b8 k_b2 k_b11 k_b12 k_b9 k_b13 k_b15 p0 p1 p2 p3 p4 p5 p6 p7).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := vm_step_ir_5) rfl]
  delta vm_step_ir_5 vm_stepBlk5Step
  ir_pure_blk_ops
  ir_pure_blk_load
  ir_pure_blk_term
  rw [eq_comm]
  split
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (hk_b6 _ _ _ _ _ _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (hk_b10 _ _ _ _ _ _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (hk_b7 _ _ _ _ _ _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (hk_b8 _ _ _ _ _ _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (hk_b2 _ _ _ _ _ _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (hk_b11 _ _ _ _ _ _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (hk_b12 _ _ _ _ _ _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (hk_b9 _ _ _ _ _ _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (hk_b13 _ _ _ _ _ _ _).symm
  · simp [VDec.Extract.lookupSwitch, envGetList, envGet]
    exact (hk_b15 _).symm
  · simp only [imp_false] at *
    simp [VDec.Extract.lookupSwitch, beq_iff_eq, *]

private def vm_stepBlk6Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := 0x1#64
  let v8 : BitVec 64 := p0 + v7
  k p1 p2 v8 p3 p4 p5 p6

private theorem vm_stepBlk6Step_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 3 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem (fuel + 1) 6 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepBlk6Step k p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := vm_step_ir_6) rfl]
  delta vm_step_ir_6 vm_stepBlk6Step
  ir_pure_blk_ops
  ir_pure_blk_term
  exact hk _ _ _ _ _ _ _

private def vm_stepBlk7Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := p0 <<< 2
  let v8 : BitVec 64 := p0 + v7
  k p1 p2 v8 p3 p4 p5 p6

private theorem vm_stepBlk7Step_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 3 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem (fuel + 1) 7 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepBlk7Step k p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := vm_step_ir_7) rfl]
  delta vm_step_ir_7 vm_stepBlk7Step
  ir_pure_blk_ops
  ir_pure_blk_term
  exact hk _ _ _ _ _ _ _

private def vm_stepBlk8Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := p0 ^^^ p1
  k p2 p3 v7 p4 p5 p1 p6

private theorem vm_stepBlk8Step_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 3 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem (fuel + 1) 8 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepBlk8Step k p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := vm_step_ir_8) rfl]
  delta vm_step_ir_8 vm_stepBlk8Step
  ir_pure_blk_ops
  ir_pure_blk_term
  exact hk _ _ _ _ _ _ _

private def vm_stepBlk9Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := 0x100#64
  let v8 : BitVec 64 := p0 ||| v7
  k p1 p2 v8 p3 p4 p5 p6

private theorem vm_stepBlk9Step_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 3 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem (fuel + 1) 9 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepBlk9Step k p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := vm_step_ir_9) rfl]
  delta vm_step_ir_9 vm_stepBlk9Step
  ir_pure_blk_ops
  ir_pure_blk_term
  exact hk _ _ _ _ _ _ _

private def vm_stepBlk10Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := 0x3#64
  let v8 : BitVec 64 := p0 - v7
  k p1 p2 v8 p3 p4 p5 p6

private theorem vm_stepBlk10Step_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 3 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem (fuel + 1) 10 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepBlk10Step k p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := vm_step_ir_10) rfl]
  delta vm_step_ir_10 vm_stepBlk10Step
  ir_pure_blk_ops
  ir_pure_blk_term
  exact hk _ _ _ _ _ _ _

private def vm_stepBlk11Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := p0 >>> 2
  let v8 : BitVec 64 := 0xb#64
  let v9 : BitVec 64 := v7 + v8
  k p1 p2 v9 p3 p4 p5 p6

private theorem vm_stepBlk11Step_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 3 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem (fuel + 1) 11 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepBlk11Step k p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := vm_step_ir_11) rfl]
  delta vm_step_ir_11 vm_stepBlk11Step
  ir_pure_blk_ops
  ir_pure_blk_term
  exact hk _ _ _ _ _ _ _

private def vm_stepBlk12Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := 0xffff#64
  let v8 : BitVec 64 := p0 &&& v7
  k p1 p2 v8 p3 p4 p5 p6

private theorem vm_stepBlk12Step_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 3 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem (fuel + 1) 12 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepBlk12Step k p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := vm_step_ir_12) rfl]
  delta vm_step_ir_12 vm_stepBlk12Step
  ir_pure_blk_ops
  ir_pure_blk_term
  exact hk _ _ _ _ _ _ _

private def vm_stepBlk13Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := p0 - p1
  k p2 p3 v7 p4 p5 p6 p0

private theorem vm_stepBlk13Step_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 3 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem (fuel + 1) 13 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepBlk13Step k p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := vm_step_ir_13) rfl]
  delta vm_step_ir_13 vm_stepBlk13Step
  ir_pure_blk_ops
  ir_pure_blk_term
  exact hk _ _ _ _ _ _ _

private def vm_stepBlk14Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := p0 + p1
  k p1 p2 v7 p3 p4 p5 p6

private theorem vm_stepBlk14Step_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 3 [.i64 q0, .i64 q1, .i64 q2, .i64 q3, .i64 q4, .i64 q5, .i64 q6] = (k q0 q1 q2 q3 q4 q5 q6).map (fun r => [.i64 r])) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem (fuel + 1) 14 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepBlk14Step k p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := vm_step_ir_14) rfl]
  delta vm_step_ir_14 vm_stepBlk14Step
  ir_pure_blk_ops
  ir_pure_blk_term
  exact hk _ _ _ _ _ _ _

structure vm_stepScc0Fns where
  f2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f3 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f4 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f5 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f6 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f7 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f8 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f9 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f10 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f11 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f12 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f13 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f14 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)

private def vm_stepScc0Run (symAddr : SymId → BitVec 64) (mem : List ReadRegion) : Nat → vm_stepScc0Fns
  | 0 => {
      f2 := fun _ _ _ _ _ _ _ => none
      f3 := fun _ _ _ _ _ _ _ => none
      f4 := fun _ _ _ _ _ _ _ => none
      f5 := fun _ _ _ _ _ _ _ _ => none
      f6 := fun _ _ _ _ _ _ _ => none
      f7 := fun _ _ _ _ _ _ _ => none
      f8 := fun _ _ _ _ _ _ _ => none
      f9 := fun _ _ _ _ _ _ _ => none
      f10 := fun _ _ _ _ _ _ _ => none
      f11 := fun _ _ _ _ _ _ _ => none
      f12 := fun _ _ _ _ _ _ _ => none
      f13 := fun _ _ _ _ _ _ _ => none
      f14 := fun _ _ _ _ _ _ _ => none
    }
  | fuel + 1 =>
    let prev := vm_stepScc0Run symAddr mem fuel
    {
      f2 := vm_stepBlk2Step prev.f3
      f3 := vm_stepBlk3Step (vm_stepPureFuelBlk15 symAddr mem fuel) prev.f4
      f4 := vm_stepBlk4Step mem prev.f14 prev.f5
      f5 := vm_stepBlk5Step mem prev.f6 prev.f10 prev.f7 prev.f8 prev.f2 prev.f11 prev.f12 prev.f9 prev.f13 (vm_stepPureFuelBlk15 symAddr mem fuel)
      f6 := vm_stepBlk6Step prev.f3
      f7 := vm_stepBlk7Step prev.f3
      f8 := vm_stepBlk8Step prev.f3
      f9 := vm_stepBlk9Step prev.f3
      f10 := vm_stepBlk10Step prev.f3
      f11 := vm_stepBlk11Step prev.f3
      f12 := vm_stepBlk12Step prev.f3
      f13 := vm_stepBlk13Step prev.f3
      f14 := vm_stepBlk14Step prev.f3
    }

private def vm_stepPureFuelBlk2 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepScc0Run symAddr mem fuel).f2
private def vm_stepPureFuelBlk3 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepScc0Run symAddr mem fuel).f3
private def vm_stepPureFuelBlk4 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepScc0Run symAddr mem fuel).f4
private def vm_stepPureFuelBlk5 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepScc0Run symAddr mem fuel).f5
private def vm_stepPureFuelBlk6 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepScc0Run symAddr mem fuel).f6
private def vm_stepPureFuelBlk7 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepScc0Run symAddr mem fuel).f7
private def vm_stepPureFuelBlk8 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepScc0Run symAddr mem fuel).f8
private def vm_stepPureFuelBlk9 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepScc0Run symAddr mem fuel).f9
private def vm_stepPureFuelBlk10 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepScc0Run symAddr mem fuel).f10
private def vm_stepPureFuelBlk11 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepScc0Run symAddr mem fuel).f11
private def vm_stepPureFuelBlk12 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepScc0Run symAddr mem fuel).f12
private def vm_stepPureFuelBlk13 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepScc0Run symAddr mem fuel).f13
private def vm_stepPureFuelBlk14 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepScc0Run symAddr mem fuel).f14
theorem vm_stepPureFuelBlk2_zero (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepPureFuelBlk2 symAddr mem 0 p0 p1 p2 p3 p4 p5 p6 = none := rfl
abbrev vm_stepPureFuelBlk2_succ (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :=
    Eq.trans (rfl : vm_stepPureFuelBlk2 symAddr mem (fuel + 1) p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk2Step (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6) (vm_stepBlk2Step.eq_1 (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6)
theorem vm_stepPureFuelBlk3_zero (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepPureFuelBlk3 symAddr mem 0 p0 p1 p2 p3 p4 p5 p6 = none := rfl
abbrev vm_stepPureFuelBlk3_succ (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :=
    Eq.trans (rfl : vm_stepPureFuelBlk3 symAddr mem (fuel + 1) p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk3Step (vm_stepPureFuelBlk15 symAddr mem fuel) (vm_stepPureFuelBlk4 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6) (vm_stepBlk3Step.eq_1 (vm_stepPureFuelBlk15 symAddr mem fuel) (vm_stepPureFuelBlk4 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6)
theorem vm_stepPureFuelBlk4_zero (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepPureFuelBlk4 symAddr mem 0 p0 p1 p2 p3 p4 p5 p6 = none := rfl
abbrev vm_stepPureFuelBlk4_succ (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :=
    Eq.trans (rfl : vm_stepPureFuelBlk4 symAddr mem (fuel + 1) p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk4Step mem (vm_stepPureFuelBlk14 symAddr mem fuel) (vm_stepPureFuelBlk5 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6) (vm_stepBlk4Step.eq_1 mem (vm_stepPureFuelBlk14 symAddr mem fuel) (vm_stepPureFuelBlk5 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6)
theorem vm_stepPureFuelBlk5_zero (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) (p7 : BitVec 64) :
    vm_stepPureFuelBlk5 symAddr mem 0 p0 p1 p2 p3 p4 p5 p6 p7 = none := rfl
abbrev vm_stepPureFuelBlk5_succ (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) (p7 : BitVec 64) :=
    Eq.trans (rfl : vm_stepPureFuelBlk5 symAddr mem (fuel + 1) p0 p1 p2 p3 p4 p5 p6 p7 = vm_stepBlk5Step mem (vm_stepPureFuelBlk6 symAddr mem fuel) (vm_stepPureFuelBlk10 symAddr mem fuel) (vm_stepPureFuelBlk7 symAddr mem fuel) (vm_stepPureFuelBlk8 symAddr mem fuel) (vm_stepPureFuelBlk2 symAddr mem fuel) (vm_stepPureFuelBlk11 symAddr mem fuel) (vm_stepPureFuelBlk12 symAddr mem fuel) (vm_stepPureFuelBlk9 symAddr mem fuel) (vm_stepPureFuelBlk13 symAddr mem fuel) (vm_stepPureFuelBlk15 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6 p7) (vm_stepBlk5Step.eq_1 mem (vm_stepPureFuelBlk6 symAddr mem fuel) (vm_stepPureFuelBlk10 symAddr mem fuel) (vm_stepPureFuelBlk7 symAddr mem fuel) (vm_stepPureFuelBlk8 symAddr mem fuel) (vm_stepPureFuelBlk2 symAddr mem fuel) (vm_stepPureFuelBlk11 symAddr mem fuel) (vm_stepPureFuelBlk12 symAddr mem fuel) (vm_stepPureFuelBlk9 symAddr mem fuel) (vm_stepPureFuelBlk13 symAddr mem fuel) (vm_stepPureFuelBlk15 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6 p7)
theorem vm_stepPureFuelBlk6_zero (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepPureFuelBlk6 symAddr mem 0 p0 p1 p2 p3 p4 p5 p6 = none := rfl
abbrev vm_stepPureFuelBlk6_succ (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :=
    Eq.trans (rfl : vm_stepPureFuelBlk6 symAddr mem (fuel + 1) p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk6Step (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6) (vm_stepBlk6Step.eq_1 (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6)
theorem vm_stepPureFuelBlk7_zero (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepPureFuelBlk7 symAddr mem 0 p0 p1 p2 p3 p4 p5 p6 = none := rfl
abbrev vm_stepPureFuelBlk7_succ (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :=
    Eq.trans (rfl : vm_stepPureFuelBlk7 symAddr mem (fuel + 1) p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk7Step (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6) (vm_stepBlk7Step.eq_1 (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6)
theorem vm_stepPureFuelBlk8_zero (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepPureFuelBlk8 symAddr mem 0 p0 p1 p2 p3 p4 p5 p6 = none := rfl
abbrev vm_stepPureFuelBlk8_succ (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :=
    Eq.trans (rfl : vm_stepPureFuelBlk8 symAddr mem (fuel + 1) p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk8Step (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6) (vm_stepBlk8Step.eq_1 (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6)
theorem vm_stepPureFuelBlk9_zero (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepPureFuelBlk9 symAddr mem 0 p0 p1 p2 p3 p4 p5 p6 = none := rfl
abbrev vm_stepPureFuelBlk9_succ (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :=
    Eq.trans (rfl : vm_stepPureFuelBlk9 symAddr mem (fuel + 1) p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk9Step (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6) (vm_stepBlk9Step.eq_1 (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6)
theorem vm_stepPureFuelBlk10_zero (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepPureFuelBlk10 symAddr mem 0 p0 p1 p2 p3 p4 p5 p6 = none := rfl
abbrev vm_stepPureFuelBlk10_succ (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :=
    Eq.trans (rfl : vm_stepPureFuelBlk10 symAddr mem (fuel + 1) p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk10Step (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6) (vm_stepBlk10Step.eq_1 (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6)
theorem vm_stepPureFuelBlk11_zero (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepPureFuelBlk11 symAddr mem 0 p0 p1 p2 p3 p4 p5 p6 = none := rfl
abbrev vm_stepPureFuelBlk11_succ (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :=
    Eq.trans (rfl : vm_stepPureFuelBlk11 symAddr mem (fuel + 1) p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk11Step (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6) (vm_stepBlk11Step.eq_1 (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6)
theorem vm_stepPureFuelBlk12_zero (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepPureFuelBlk12 symAddr mem 0 p0 p1 p2 p3 p4 p5 p6 = none := rfl
abbrev vm_stepPureFuelBlk12_succ (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :=
    Eq.trans (rfl : vm_stepPureFuelBlk12 symAddr mem (fuel + 1) p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk12Step (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6) (vm_stepBlk12Step.eq_1 (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6)
theorem vm_stepPureFuelBlk13_zero (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepPureFuelBlk13 symAddr mem 0 p0 p1 p2 p3 p4 p5 p6 = none := rfl
abbrev vm_stepPureFuelBlk13_succ (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :=
    Eq.trans (rfl : vm_stepPureFuelBlk13 symAddr mem (fuel + 1) p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk13Step (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6) (vm_stepBlk13Step.eq_1 (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6)
theorem vm_stepPureFuelBlk14_zero (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepPureFuelBlk14 symAddr mem 0 p0 p1 p2 p3 p4 p5 p6 = none := rfl
abbrev vm_stepPureFuelBlk14_succ (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :=
    Eq.trans (rfl : vm_stepPureFuelBlk14 symAddr mem (fuel + 1) p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk14Step (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6) (vm_stepBlk14Step.eq_1 (vm_stepPureFuelBlk3 symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6)

private structure vm_stepScc0Inv (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) : Prop where
  h2 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 2 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] = (vm_stepPureFuelBlk2 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r])
  h3 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 3 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] = (vm_stepPureFuelBlk3 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r])
  h4 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 4 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] = (vm_stepPureFuelBlk4 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r])
  h5 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) (p7 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 5 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6, .i64 p7] = (vm_stepPureFuelBlk5 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 p7).map (fun r => [.i64 r])
  h6 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 6 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] = (vm_stepPureFuelBlk6 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r])
  h7 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 7 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] = (vm_stepPureFuelBlk7 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r])
  h8 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 8 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] = (vm_stepPureFuelBlk8 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r])
  h9 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 9 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] = (vm_stepPureFuelBlk9 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r])
  h10 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 10 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] = (vm_stepPureFuelBlk10 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r])
  h11 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 11 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] = (vm_stepPureFuelBlk11 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r])
  h12 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 12 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] = (vm_stepPureFuelBlk12 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r])
  h13 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 13 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] = (vm_stepPureFuelBlk13 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r])
  h14 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), evalPureFuel vm_stepIR symAddr mem fuel 14 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] = (vm_stepPureFuelBlk14 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r])

private theorem vm_stepPureFuelScc0_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) :
    vm_stepScc0Inv symAddr mem fuel := by
  induction fuel with
  | zero => exact {
      h2 := fun _ _ _ _ _ _ _ => rfl
      h3 := fun _ _ _ _ _ _ _ => rfl
      h4 := fun _ _ _ _ _ _ _ => rfl
      h5 := fun _ _ _ _ _ _ _ _ => rfl
      h6 := fun _ _ _ _ _ _ _ => rfl
      h7 := fun _ _ _ _ _ _ _ => rfl
      h8 := fun _ _ _ _ _ _ _ => rfl
      h9 := fun _ _ _ _ _ _ _ => rfl
      h10 := fun _ _ _ _ _ _ _ => rfl
      h11 := fun _ _ _ _ _ _ _ => rfl
      h12 := fun _ _ _ _ _ _ _ => rfl
      h13 := fun _ _ _ _ _ _ _ => rfl
      h14 := fun _ _ _ _ _ _ _ => rfl
    }
  | succ fuel ih => exact {
      h2 := vm_stepBlk2Step_eq symAddr mem fuel (vm_stepPureFuelBlk3 symAddr mem fuel) ih.h3
      h3 := vm_stepBlk3Step_eq symAddr mem fuel (vm_stepPureFuelBlk15 symAddr mem fuel) (vm_stepPureFuelBlk15_eq symAddr mem fuel) (vm_stepPureFuelBlk4 symAddr mem fuel) ih.h4
      h4 := vm_stepBlk4Step_eq symAddr mem fuel (vm_stepPureFuelBlk14 symAddr mem fuel) ih.h14 (vm_stepPureFuelBlk5 symAddr mem fuel) ih.h5
      h5 := vm_stepBlk5Step_eq symAddr mem fuel (vm_stepPureFuelBlk6 symAddr mem fuel) ih.h6 (vm_stepPureFuelBlk10 symAddr mem fuel) ih.h10 (vm_stepPureFuelBlk7 symAddr mem fuel) ih.h7 (vm_stepPureFuelBlk8 symAddr mem fuel) ih.h8 (vm_stepPureFuelBlk2 symAddr mem fuel) ih.h2 (vm_stepPureFuelBlk11 symAddr mem fuel) ih.h11 (vm_stepPureFuelBlk12 symAddr mem fuel) ih.h12 (vm_stepPureFuelBlk9 symAddr mem fuel) ih.h9 (vm_stepPureFuelBlk13 symAddr mem fuel) ih.h13 (vm_stepPureFuelBlk15 symAddr mem fuel) (vm_stepPureFuelBlk15_eq symAddr mem fuel)
      h6 := vm_stepBlk6Step_eq symAddr mem fuel (vm_stepPureFuelBlk3 symAddr mem fuel) ih.h3
      h7 := vm_stepBlk7Step_eq symAddr mem fuel (vm_stepPureFuelBlk3 symAddr mem fuel) ih.h3
      h8 := vm_stepBlk8Step_eq symAddr mem fuel (vm_stepPureFuelBlk3 symAddr mem fuel) ih.h3
      h9 := vm_stepBlk9Step_eq symAddr mem fuel (vm_stepPureFuelBlk3 symAddr mem fuel) ih.h3
      h10 := vm_stepBlk10Step_eq symAddr mem fuel (vm_stepPureFuelBlk3 symAddr mem fuel) ih.h3
      h11 := vm_stepBlk11Step_eq symAddr mem fuel (vm_stepPureFuelBlk3 symAddr mem fuel) ih.h3
      h12 := vm_stepBlk12Step_eq symAddr mem fuel (vm_stepPureFuelBlk3 symAddr mem fuel) ih.h3
      h13 := vm_stepBlk13Step_eq symAddr mem fuel (vm_stepPureFuelBlk3 symAddr mem fuel) ih.h3
      h14 := vm_stepBlk14Step_eq symAddr mem fuel (vm_stepPureFuelBlk3 symAddr mem fuel) ih.h3
    }

theorem vm_stepPureFuelBlk2_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel 2 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepPureFuelBlk2 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) :=
  (vm_stepPureFuelScc0_eq symAddr mem fuel).h2 p0 p1 p2 p3 p4 p5 p6

theorem vm_stepPureFuelBlk3_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel 3 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepPureFuelBlk3 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) :=
  (vm_stepPureFuelScc0_eq symAddr mem fuel).h3 p0 p1 p2 p3 p4 p5 p6

theorem vm_stepPureFuelBlk4_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel 4 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepPureFuelBlk4 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) :=
  (vm_stepPureFuelScc0_eq symAddr mem fuel).h4 p0 p1 p2 p3 p4 p5 p6

theorem vm_stepPureFuelBlk5_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) (p7 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel 5 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6, .i64 p7] =
      (vm_stepPureFuelBlk5 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 p7).map (fun r => [.i64 r]) :=
  (vm_stepPureFuelScc0_eq symAddr mem fuel).h5 p0 p1 p2 p3 p4 p5 p6 p7

theorem vm_stepPureFuelBlk6_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel 6 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepPureFuelBlk6 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) :=
  (vm_stepPureFuelScc0_eq symAddr mem fuel).h6 p0 p1 p2 p3 p4 p5 p6

theorem vm_stepPureFuelBlk7_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel 7 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepPureFuelBlk7 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) :=
  (vm_stepPureFuelScc0_eq symAddr mem fuel).h7 p0 p1 p2 p3 p4 p5 p6

theorem vm_stepPureFuelBlk8_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel 8 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepPureFuelBlk8 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) :=
  (vm_stepPureFuelScc0_eq symAddr mem fuel).h8 p0 p1 p2 p3 p4 p5 p6

theorem vm_stepPureFuelBlk9_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel 9 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepPureFuelBlk9 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) :=
  (vm_stepPureFuelScc0_eq symAddr mem fuel).h9 p0 p1 p2 p3 p4 p5 p6

theorem vm_stepPureFuelBlk10_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel 10 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepPureFuelBlk10 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) :=
  (vm_stepPureFuelScc0_eq symAddr mem fuel).h10 p0 p1 p2 p3 p4 p5 p6

theorem vm_stepPureFuelBlk11_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel 11 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepPureFuelBlk11 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) :=
  (vm_stepPureFuelScc0_eq symAddr mem fuel).h11 p0 p1 p2 p3 p4 p5 p6

theorem vm_stepPureFuelBlk12_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel 12 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepPureFuelBlk12 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) :=
  (vm_stepPureFuelScc0_eq symAddr mem fuel).h12 p0 p1 p2 p3 p4 p5 p6

theorem vm_stepPureFuelBlk13_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel 13 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepPureFuelBlk13 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) :=
  (vm_stepPureFuelScc0_eq symAddr mem fuel).h13 p0 p1 p2 p3 p4 p5 p6

theorem vm_stepPureFuelBlk14_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel 14 [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4, .i64 p5, .i64 p6] =
      (vm_stepPureFuelBlk14 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6).map (fun r => [.i64 r]) :=
  (vm_stepPureFuelScc0_eq symAddr mem fuel).h14 p0 p1 p2 p3 p4 p5 p6

private def vm_stepPureFuelBlk1 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, p2 =>
      let v3 : BitVec 64 := 0x0#64
      let v4 : BitVec 64 := 0x0#64
      let v5 : BitVec 64 := v3 ||| v4
      let v6 : BitVec 64 := symAddr 0 + BitVec.ofInt 64 0
      let v7 : BitVec 32 := 0x55#32
      let v8 : BitVec 32 := 0x6#32
      let v9 : BitVec 64 := v7.zeroExtend 64
      let v10 : BitVec 64 := v8.zeroExtend 64
      vm_stepPureFuelBlk4 symAddr mem fuel p0 v5 p1 v6 p2 v9 v10

abbrev vm_stepPureFuelBlk1_zero := @vm_stepPureFuelBlk1.eq_1
abbrev vm_stepPureFuelBlk1_succ := @vm_stepPureFuelBlk1.eq_2

theorem vm_stepPureFuelBlk1_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel 1 [.i64 p0, .i64 p1, .i64 p2] =
      (vm_stepPureFuelBlk1 symAddr mem fuel p0 p1 p2).map (fun r => [.i64 r]) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalPureFuel_succ_blk (blk := vm_step_ir_1) rfl, vm_stepPureFuelBlk1.eq_2]
    delta vm_step_ir_1
    ir_pure_blk_ops
    ir_pure_blk_term
    exact vm_stepPureFuelBlk4_eq symAddr mem fuel _ _ _ _ _ _ _

private def vm_stepPureFuelBlk0 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, p2 =>
      if p1 == 0#64 then
        vm_stepPureFuelBlk15 symAddr mem fuel p2
      else
        vm_stepPureFuelBlk1 symAddr mem fuel p0 p2 p1

abbrev vm_stepPureFuelBlk0_zero := @vm_stepPureFuelBlk0.eq_1
abbrev vm_stepPureFuelBlk0_succ := @vm_stepPureFuelBlk0.eq_2

theorem vm_stepPureFuelBlk0_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel 0 [.i64 p0, .i64 p1, .i64 p2] =
      (vm_stepPureFuelBlk0 symAddr mem fuel p0 p1 p2).map (fun r => [.i64 r]) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalPureFuel_succ_blk (blk := vm_step_ir_0) rfl, vm_stepPureFuelBlk0.eq_2]
    delta vm_step_ir_0
    ir_pure_blk_ops
    ir_pure_blk_term
    refine ite_bool_congr_map _ _ _ _ ?_ ?_
    · exact vm_stepPureFuelBlk15_eq symAddr mem fuel _
    · exact vm_stepPureFuelBlk1_eq symAddr mem fuel _ _ _

private def vm_stepPureFuel (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) (a2 : BitVec 64) : Option (BitVec 64) :=
  vm_stepPureFuelBlk0 symAddr mem fuel a0 a1 a2

theorem vm_step_noAllocas : vm_stepIR.allocas = [] := rfl

theorem vm_stepPureFuel_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) (a2 : BitVec 64) :
    evalPureFuel vm_stepIR symAddr mem fuel vm_stepIR.entry [.i64 a0, .i64 a1, .i64 a2] =
      (vm_stepPureFuel symAddr mem fuel a0 a1 a2).map (fun r => [.i64 r]) :=
  vm_stepPureFuelBlk0_eq symAddr mem fuel a0 a1 a2

theorem vm_stepPureFuel_eq_some (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) (a2 : BitVec 64) {r : BitVec 64}
    (h : vm_stepPureFuel symAddr mem fuel a0 a1 a2 = some r) :
    evalPureFuel vm_stepIR symAddr mem fuel vm_stepIR.entry [.i64 a0, .i64 a1, .i64 a2] = some [.i64 r] := by
  rw [vm_stepPureFuel_eq, h]; rfl

/-! ## High-Level Fused View & Structured Loops (`--emit-high`, Non-Mutual Per-SCC) -/

private def vm_stepHighLoopBlk3 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64)) :=
  let v8 : BitVec 64 := p0 + 0x1#64
  if p1 == v8 then
    some (.done p2)
  else
    some (.cont (p3, v8, p2, p4, p1, p5, p6))

private def vm_stepHighLoopBlk2 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64)) :=
  let v7 : BitVec 64 := ((p0 ++ p0) >>> 63).truncate 64
  vm_stepHighLoopBlk3 symAddr mem p1 p2 v7 p3 p4 p5 p6

private def vm_stepHighLoopBlk6 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64)) :=
  let v8 : BitVec 64 := p0 + 0x1#64
  vm_stepHighLoopBlk3 symAddr mem p1 p2 v8 p3 p4 p5 p6

private def vm_stepHighLoopBlk7 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64)) :=
  let v7 : BitVec 64 := p0 <<< 2
  let v8 : BitVec 64 := p0 + v7
  vm_stepHighLoopBlk3 symAddr mem p1 p2 v8 p3 p4 p5 p6

private def vm_stepHighLoopBlk8 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64)) :=
  let v7 : BitVec 64 := p0 ^^^ p1
  vm_stepHighLoopBlk3 symAddr mem p2 p3 v7 p4 p5 p1 p6

private def vm_stepHighLoopBlk9 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64)) :=
  let v8 : BitVec 64 := p0 ||| 0x100#64
  vm_stepHighLoopBlk3 symAddr mem p1 p2 v8 p3 p4 p5 p6

private def vm_stepHighLoopBlk10 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64)) :=
  let v8 : BitVec 64 := p0 - 0x3#64
  vm_stepHighLoopBlk3 symAddr mem p1 p2 v8 p3 p4 p5 p6

private def vm_stepHighLoopBlk11 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64)) :=
  let v7 : BitVec 64 := p0 >>> 2
  let v9 : BitVec 64 := v7 + 0xb#64
  vm_stepHighLoopBlk3 symAddr mem p1 p2 v9 p3 p4 p5 p6

private def vm_stepHighLoopBlk12 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64)) :=
  let v8 : BitVec 64 := p0 &&& 0xffff#64
  vm_stepHighLoopBlk3 symAddr mem p1 p2 v8 p3 p4 p5 p6

private def vm_stepHighLoopBlk13 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64)) :=
  let v7 : BitVec 64 := p0 - p1
  vm_stepHighLoopBlk3 symAddr mem p2 p3 v7 p4 p5 p6 p0

private def vm_stepHighLoopBlk14 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64)) :=
  let v7 : BitVec 64 := p0 + p1
  vm_stepHighLoopBlk3 symAddr mem p1 p2 v7 p3 p4 p5 p6

private def vm_stepHighLoopBlk5 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) (p7 : BitVec 64) : Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64)) := do
  let v8 : BitVec 64 := p0 + p1
  let bs9 ← readMemRegions mem v8 .B8
  let v10 : BitVec 64 := (bs9.headD 0#8).zeroExtend 64
  match v10 with
  | 0xb#64 => vm_stepHighLoopBlk6 symAddr mem p2 p5 p6 p7 p0 p3 p4
  | 0x13#64 => vm_stepHighLoopBlk10 symAddr mem p2 p5 p6 p7 p0 p3 p4
  | 0xd#64 => vm_stepHighLoopBlk7 symAddr mem p2 p5 p6 p7 p0 p3 p4
  | 0xf#64 => vm_stepHighLoopBlk8 symAddr mem p2 p3 p5 p6 p7 p0 p4
  | 0x0#64 => vm_stepHighLoopBlk2 symAddr mem p2 p5 p6 p7 p0 p3 p4
  | 0x15#64 => vm_stepHighLoopBlk11 symAddr mem p2 p5 p6 p7 p0 p3 p4
  | 0x18#64 => vm_stepHighLoopBlk12 symAddr mem p2 p5 p6 p7 p0 p3 p4
  | 0x11#64 => vm_stepHighLoopBlk9 symAddr mem p2 p5 p6 p7 p0 p3 p4
  | 0x1a#64 => vm_stepHighLoopBlk13 symAddr mem p4 p2 p5 p6 p7 p0 p3
  | 0x1e#64 => some (.done p2)
  | _ => none

private def vm_stepHighLoopBlk4 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64)) := do
  let v7 : BitVec 64 := p0 + p1
  let bs8 ← readMemRegions mem v7 .B8
  let v8 : BitVec 32 := (bs8.headD 0#8).zeroExtend 32
  let v12 : BitVec 64 := (bs8.headD 0#8).zeroExtend 64
  if 0x9#32 < v8 then
    vm_stepHighLoopBlk14 symAddr mem p2 p1 p4 p0 p3 p5 p6
  else
    vm_stepHighLoopBlk5 symAddr mem p3 v12 p2 p5 p6 p1 p4 p0

/-- Structured `VDec.High.whileStepFuel` loop step for multi-block natural loop at header 4 (13 blocks). -/
private def vm_stepHighLoopStep (symAddr : SymId → BitVec 64) (mem : List ReadRegion) : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) → Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64))
  | (s0, s1, s2, s3, s4, s5, s6) => vm_stepHighLoopBlk4 symAddr mem s0 s1 s2 s3 s4 s5 s6

private def vm_stepHighLoop (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (init : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) : Option (BitVec 64) :=
  VDec.High.whileStepFuel (vm_stepHighLoopStep symAddr mem) fuel init

private def vm_stepHighFuelBlk15 (_symAddr : SymId → BitVec 64) (_mem : List ReadRegion) : Nat → BitVec 64 → Option (BitVec 64)
  | 0, _ => none
  | _ + 1, p0 =>
      some p0

private theorem vm_stepHighFuelBlk15_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    vm_stepHighFuelBlk15 symAddr mem fuel p0 = vm_stepPureFuelBlk15 symAddr mem fuel p0 := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    dsimp only [vm_stepHighFuelBlk15, vm_stepPureFuelBlk15]
    try vdec_fuse
    try rfl

private def vm_stepHighBlk2Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := ((p0 ++ p0) >>> 63).truncate 64
  k p1 p2 v7 p3 p4 p5 p6

private theorem vm_stepHighBlk2Step_eq_pure (k1 k2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k1 q0 q1 q2 q3 q4 q5 q6 = k2 q0 q1 q2 q3 q4 q5 q6) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighBlk2Step k1 p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk2Step k2 p0 p1 p2 p3 p4 p5 p6 := by
  dsimp only [vm_stepHighBlk2Step, vm_stepBlk2Step]
  try vdec_fuse
  simp only [hk]
  try rfl

private def vm_stepHighBlk3Step (kt : BitVec 64 → Option (BitVec 64)) (kf : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v8 : BitVec 64 := p0 + 0x1#64
  if p1 == v8 then
    kt p2
  else
    kf p3 v8 p2 p4 p1 p5 p6

private theorem vm_stepHighBlk3Step_eq_pure (kt1 kt2 : BitVec 64 → Option (BitVec 64)) (hkt : ∀ (q0 : BitVec 64), kt1 q0 = kt2 q0) (kf1 kf2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hkf : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), kf1 q0 q1 q2 q3 q4 q5 q6 = kf2 q0 q1 q2 q3 q4 q5 q6) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighBlk3Step kt1 kf1 p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk3Step kt2 kf2 p0 p1 p2 p3 p4 p5 p6 := by
  dsimp only [vm_stepHighBlk3Step, vm_stepBlk3Step]
  try vdec_fuse
  simp only [hkt, hkf]
  try rfl

private def vm_stepHighBlk4Step (mem : List ReadRegion) (kt : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (kf : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) := do
  let v7 : BitVec 64 := p0 + p1
  let bs8 ← readMemRegions mem v7 .B8
  let v8 : BitVec 32 := (bs8.headD 0#8).zeroExtend 32
  let v12 : BitVec 64 := (bs8.headD 0#8).zeroExtend 64
  if 0x9#32 < v8 then
    kt p2 p1 p4 p0 p3 p5 p6
  else
    kf p3 v12 p2 p5 p6 p1 p4 p0

private theorem vm_stepHighBlk4Step_eq_pure (mem : List ReadRegion) (kt1 kt2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hkt : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), kt1 q0 q1 q2 q3 q4 q5 q6 = kt2 q0 q1 q2 q3 q4 q5 q6) (kf1 kf2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hkf : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64) (q7 : BitVec 64), kf1 q0 q1 q2 q3 q4 q5 q6 q7 = kf2 q0 q1 q2 q3 q4 q5 q6 q7) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighBlk4Step mem kt1 kf1 p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk4Step mem kt2 kf2 p0 p1 p2 p3 p4 p5 p6 := by
  dsimp only [vm_stepHighBlk4Step, vm_stepBlk4Step]
  try vdec_fuse
  try simp only [decide_eq_true_eq]
  simp only [hkt, hkf]
  try rfl

private def vm_stepHighBlk5Step (mem : List ReadRegion) (k_b6 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b10 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b7 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b8 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b11 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b12 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b9 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b13 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (k_b15 : BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) (p7 : BitVec 64) : Option (BitVec 64) := do
  let v8 : BitVec 64 := p0 + p1
  let bs9 ← readMemRegions mem v8 .B8
  let v10 : BitVec 64 := (bs9.headD 0#8).zeroExtend 64
  match v10 with
  | 0xb#64 => k_b6 p2 p5 p6 p7 p0 p3 p4
  | 0x13#64 => k_b10 p2 p5 p6 p7 p0 p3 p4
  | 0xd#64 => k_b7 p2 p5 p6 p7 p0 p3 p4
  | 0xf#64 => k_b8 p2 p3 p5 p6 p7 p0 p4
  | 0x0#64 => k_b2 p2 p5 p6 p7 p0 p3 p4
  | 0x15#64 => k_b11 p2 p5 p6 p7 p0 p3 p4
  | 0x18#64 => k_b12 p2 p5 p6 p7 p0 p3 p4
  | 0x11#64 => k_b9 p2 p5 p6 p7 p0 p3 p4
  | 0x1a#64 => k_b13 p4 p2 p5 p6 p7 p0 p3
  | 0x1e#64 => k_b15 p2
  | _ => none

private theorem vm_stepHighBlk5Step_eq_pure (mem : List ReadRegion) (k_b6_1 k_b6_2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b6 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k_b6_1 q0 q1 q2 q3 q4 q5 q6 = k_b6_2 q0 q1 q2 q3 q4 q5 q6) (k_b10_1 k_b10_2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b10 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k_b10_1 q0 q1 q2 q3 q4 q5 q6 = k_b10_2 q0 q1 q2 q3 q4 q5 q6) (k_b7_1 k_b7_2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b7 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k_b7_1 q0 q1 q2 q3 q4 q5 q6 = k_b7_2 q0 q1 q2 q3 q4 q5 q6) (k_b8_1 k_b8_2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b8 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k_b8_1 q0 q1 q2 q3 q4 q5 q6 = k_b8_2 q0 q1 q2 q3 q4 q5 q6) (k_b2_1 k_b2_2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b2 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k_b2_1 q0 q1 q2 q3 q4 q5 q6 = k_b2_2 q0 q1 q2 q3 q4 q5 q6) (k_b11_1 k_b11_2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b11 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k_b11_1 q0 q1 q2 q3 q4 q5 q6 = k_b11_2 q0 q1 q2 q3 q4 q5 q6) (k_b12_1 k_b12_2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b12 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k_b12_1 q0 q1 q2 q3 q4 q5 q6 = k_b12_2 q0 q1 q2 q3 q4 q5 q6) (k_b9_1 k_b9_2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b9 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k_b9_1 q0 q1 q2 q3 q4 q5 q6 = k_b9_2 q0 q1 q2 q3 q4 q5 q6) (k_b13_1 k_b13_2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk_b13 : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k_b13_1 q0 q1 q2 q3 q4 q5 q6 = k_b13_2 q0 q1 q2 q3 q4 q5 q6) (k_b15_1 k_b15_2 : BitVec 64 → Option (BitVec 64)) (hk_b15 : ∀ (q0 : BitVec 64), k_b15_1 q0 = k_b15_2 q0) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) (p7 : BitVec 64) :
    vm_stepHighBlk5Step mem k_b6_1 k_b10_1 k_b7_1 k_b8_1 k_b2_1 k_b11_1 k_b12_1 k_b9_1 k_b13_1 k_b15_1 p0 p1 p2 p3 p4 p5 p6 p7 = vm_stepBlk5Step mem k_b6_2 k_b10_2 k_b7_2 k_b8_2 k_b2_2 k_b11_2 k_b12_2 k_b9_2 k_b13_2 k_b15_2 p0 p1 p2 p3 p4 p5 p6 p7 := by
  dsimp only [vm_stepHighBlk5Step, vm_stepBlk5Step]
  try vdec_fuse
  simp only [hk_b6, hk_b10, hk_b7, hk_b8, hk_b2, hk_b11, hk_b12, hk_b9, hk_b13, hk_b15]
  try rfl

private def vm_stepHighBlk6Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v8 : BitVec 64 := p0 + 0x1#64
  k p1 p2 v8 p3 p4 p5 p6

private theorem vm_stepHighBlk6Step_eq_pure (k1 k2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k1 q0 q1 q2 q3 q4 q5 q6 = k2 q0 q1 q2 q3 q4 q5 q6) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighBlk6Step k1 p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk6Step k2 p0 p1 p2 p3 p4 p5 p6 := by
  dsimp only [vm_stepHighBlk6Step, vm_stepBlk6Step]
  try vdec_fuse
  simp only [hk]
  try rfl

private def vm_stepHighBlk7Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := p0 <<< 2
  let v8 : BitVec 64 := p0 + v7
  k p1 p2 v8 p3 p4 p5 p6

private theorem vm_stepHighBlk7Step_eq_pure (k1 k2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k1 q0 q1 q2 q3 q4 q5 q6 = k2 q0 q1 q2 q3 q4 q5 q6) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighBlk7Step k1 p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk7Step k2 p0 p1 p2 p3 p4 p5 p6 := by
  dsimp only [vm_stepHighBlk7Step, vm_stepBlk7Step]
  try vdec_fuse
  simp only [hk]
  try rfl

private def vm_stepHighBlk8Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := p0 ^^^ p1
  k p2 p3 v7 p4 p5 p1 p6

private theorem vm_stepHighBlk8Step_eq_pure (k1 k2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k1 q0 q1 q2 q3 q4 q5 q6 = k2 q0 q1 q2 q3 q4 q5 q6) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighBlk8Step k1 p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk8Step k2 p0 p1 p2 p3 p4 p5 p6 := by
  dsimp only [vm_stepHighBlk8Step, vm_stepBlk8Step]
  try vdec_fuse
  simp only [hk]
  try rfl

private def vm_stepHighBlk9Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v8 : BitVec 64 := p0 ||| 0x100#64
  k p1 p2 v8 p3 p4 p5 p6

private theorem vm_stepHighBlk9Step_eq_pure (k1 k2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k1 q0 q1 q2 q3 q4 q5 q6 = k2 q0 q1 q2 q3 q4 q5 q6) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighBlk9Step k1 p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk9Step k2 p0 p1 p2 p3 p4 p5 p6 := by
  dsimp only [vm_stepHighBlk9Step, vm_stepBlk9Step]
  try vdec_fuse
  simp only [hk]
  try rfl

private def vm_stepHighBlk10Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v8 : BitVec 64 := p0 - 0x3#64
  k p1 p2 v8 p3 p4 p5 p6

private theorem vm_stepHighBlk10Step_eq_pure (k1 k2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k1 q0 q1 q2 q3 q4 q5 q6 = k2 q0 q1 q2 q3 q4 q5 q6) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighBlk10Step k1 p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk10Step k2 p0 p1 p2 p3 p4 p5 p6 := by
  dsimp only [vm_stepHighBlk10Step, vm_stepBlk10Step]
  try vdec_fuse
  simp only [hk]
  try rfl

private def vm_stepHighBlk11Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := p0 >>> 2
  let v9 : BitVec 64 := v7 + 0xb#64
  k p1 p2 v9 p3 p4 p5 p6

private theorem vm_stepHighBlk11Step_eq_pure (k1 k2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k1 q0 q1 q2 q3 q4 q5 q6 = k2 q0 q1 q2 q3 q4 q5 q6) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighBlk11Step k1 p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk11Step k2 p0 p1 p2 p3 p4 p5 p6 := by
  dsimp only [vm_stepHighBlk11Step, vm_stepBlk11Step]
  try vdec_fuse
  simp only [hk]
  try rfl

private def vm_stepHighBlk12Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v8 : BitVec 64 := p0 &&& 0xffff#64
  k p1 p2 v8 p3 p4 p5 p6

private theorem vm_stepHighBlk12Step_eq_pure (k1 k2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k1 q0 q1 q2 q3 q4 q5 q6 = k2 q0 q1 q2 q3 q4 q5 q6) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighBlk12Step k1 p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk12Step k2 p0 p1 p2 p3 p4 p5 p6 := by
  dsimp only [vm_stepHighBlk12Step, vm_stepBlk12Step]
  try vdec_fuse
  simp only [hk]
  try rfl

private def vm_stepHighBlk13Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := p0 - p1
  k p2 p3 v7 p4 p5 p6 p0

private theorem vm_stepHighBlk13Step_eq_pure (k1 k2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k1 q0 q1 q2 q3 q4 q5 q6 = k2 q0 q1 q2 q3 q4 q5 q6) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighBlk13Step k1 p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk13Step k2 p0 p1 p2 p3 p4 p5 p6 := by
  dsimp only [vm_stepHighBlk13Step, vm_stepBlk13Step]
  try vdec_fuse
  simp only [hk]
  try rfl

private def vm_stepHighBlk14Step (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 64 := p0 + p1
  k p1 p2 v7 p3 p4 p5 p6

private theorem vm_stepHighBlk14Step_eq_pure (k1 k2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)) (hk : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (q2 : BitVec 64) (q3 : BitVec 64) (q4 : BitVec 64) (q5 : BitVec 64) (q6 : BitVec 64), k1 q0 q1 q2 q3 q4 q5 q6 = k2 q0 q1 q2 q3 q4 q5 q6) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighBlk14Step k1 p0 p1 p2 p3 p4 p5 p6 = vm_stepBlk14Step k2 p0 p1 p2 p3 p4 p5 p6 := by
  dsimp only [vm_stepHighBlk14Step, vm_stepBlk14Step]
  try vdec_fuse
  simp only [hk]
  try rfl

structure vm_stepHighScc0Fns where
  f2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f3 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f4 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f5 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f6 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f7 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f8 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f9 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f10 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f11 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f12 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f13 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f14 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)

private def vm_stepHighScc0Run (symAddr : SymId → BitVec 64) (mem : List ReadRegion) : Nat → vm_stepHighScc0Fns
  | 0 => {
      f2 := fun _ _ _ _ _ _ _ => none
      f3 := fun _ _ _ _ _ _ _ => none
      f4 := fun _ _ _ _ _ _ _ => none
      f5 := fun _ _ _ _ _ _ _ _ => none
      f6 := fun _ _ _ _ _ _ _ => none
      f7 := fun _ _ _ _ _ _ _ => none
      f8 := fun _ _ _ _ _ _ _ => none
      f9 := fun _ _ _ _ _ _ _ => none
      f10 := fun _ _ _ _ _ _ _ => none
      f11 := fun _ _ _ _ _ _ _ => none
      f12 := fun _ _ _ _ _ _ _ => none
      f13 := fun _ _ _ _ _ _ _ => none
      f14 := fun _ _ _ _ _ _ _ => none
    }
  | fuel + 1 =>
    let prev := vm_stepHighScc0Run symAddr mem fuel
    {
      f2 := vm_stepHighBlk2Step prev.f3
      f3 := vm_stepHighBlk3Step (vm_stepHighFuelBlk15 symAddr mem fuel) prev.f4
      f4 := vm_stepHighBlk4Step mem prev.f14 prev.f5
      f5 := vm_stepHighBlk5Step mem prev.f6 prev.f10 prev.f7 prev.f8 prev.f2 prev.f11 prev.f12 prev.f9 prev.f13 (vm_stepHighFuelBlk15 symAddr mem fuel)
      f6 := vm_stepHighBlk6Step prev.f3
      f7 := vm_stepHighBlk7Step prev.f3
      f8 := vm_stepHighBlk8Step prev.f3
      f9 := vm_stepHighBlk9Step prev.f3
      f10 := vm_stepHighBlk10Step prev.f3
      f11 := vm_stepHighBlk11Step prev.f3
      f12 := vm_stepHighBlk12Step prev.f3
      f13 := vm_stepHighBlk13Step prev.f3
      f14 := vm_stepHighBlk14Step prev.f3
    }

private def vm_stepHighFuelBlk2 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepHighScc0Run symAddr mem fuel).f2
private def vm_stepHighFuelBlk3 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepHighScc0Run symAddr mem fuel).f3
private def vm_stepHighFuelBlk4 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepHighScc0Run symAddr mem fuel).f4
private def vm_stepHighFuelBlk5 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepHighScc0Run symAddr mem fuel).f5
private def vm_stepHighFuelBlk6 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepHighScc0Run symAddr mem fuel).f6
private def vm_stepHighFuelBlk7 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepHighScc0Run symAddr mem fuel).f7
private def vm_stepHighFuelBlk8 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepHighScc0Run symAddr mem fuel).f8
private def vm_stepHighFuelBlk9 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepHighScc0Run symAddr mem fuel).f9
private def vm_stepHighFuelBlk10 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepHighScc0Run symAddr mem fuel).f10
private def vm_stepHighFuelBlk11 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepHighScc0Run symAddr mem fuel).f11
private def vm_stepHighFuelBlk12 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepHighScc0Run symAddr mem fuel).f12
private def vm_stepHighFuelBlk13 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepHighScc0Run symAddr mem fuel).f13
private def vm_stepHighFuelBlk14 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) := (vm_stepHighScc0Run symAddr mem fuel).f14

private structure vm_stepHighScc0Inv (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) : Prop where
  h2 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), (vm_stepHighScc0Run symAddr mem fuel).f2 p0 p1 p2 p3 p4 p5 p6 = (vm_stepScc0Run symAddr mem fuel).f2 p0 p1 p2 p3 p4 p5 p6
  h3 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), (vm_stepHighScc0Run symAddr mem fuel).f3 p0 p1 p2 p3 p4 p5 p6 = (vm_stepScc0Run symAddr mem fuel).f3 p0 p1 p2 p3 p4 p5 p6
  h4 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), (vm_stepHighScc0Run symAddr mem fuel).f4 p0 p1 p2 p3 p4 p5 p6 = (vm_stepScc0Run symAddr mem fuel).f4 p0 p1 p2 p3 p4 p5 p6
  h5 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) (p7 : BitVec 64), (vm_stepHighScc0Run symAddr mem fuel).f5 p0 p1 p2 p3 p4 p5 p6 p7 = (vm_stepScc0Run symAddr mem fuel).f5 p0 p1 p2 p3 p4 p5 p6 p7
  h6 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), (vm_stepHighScc0Run symAddr mem fuel).f6 p0 p1 p2 p3 p4 p5 p6 = (vm_stepScc0Run symAddr mem fuel).f6 p0 p1 p2 p3 p4 p5 p6
  h7 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), (vm_stepHighScc0Run symAddr mem fuel).f7 p0 p1 p2 p3 p4 p5 p6 = (vm_stepScc0Run symAddr mem fuel).f7 p0 p1 p2 p3 p4 p5 p6
  h8 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), (vm_stepHighScc0Run symAddr mem fuel).f8 p0 p1 p2 p3 p4 p5 p6 = (vm_stepScc0Run symAddr mem fuel).f8 p0 p1 p2 p3 p4 p5 p6
  h9 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), (vm_stepHighScc0Run symAddr mem fuel).f9 p0 p1 p2 p3 p4 p5 p6 = (vm_stepScc0Run symAddr mem fuel).f9 p0 p1 p2 p3 p4 p5 p6
  h10 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), (vm_stepHighScc0Run symAddr mem fuel).f10 p0 p1 p2 p3 p4 p5 p6 = (vm_stepScc0Run symAddr mem fuel).f10 p0 p1 p2 p3 p4 p5 p6
  h11 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), (vm_stepHighScc0Run symAddr mem fuel).f11 p0 p1 p2 p3 p4 p5 p6 = (vm_stepScc0Run symAddr mem fuel).f11 p0 p1 p2 p3 p4 p5 p6
  h12 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), (vm_stepHighScc0Run symAddr mem fuel).f12 p0 p1 p2 p3 p4 p5 p6 = (vm_stepScc0Run symAddr mem fuel).f12 p0 p1 p2 p3 p4 p5 p6
  h13 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), (vm_stepHighScc0Run symAddr mem fuel).f13 p0 p1 p2 p3 p4 p5 p6 = (vm_stepScc0Run symAddr mem fuel).f13 p0 p1 p2 p3 p4 p5 p6
  h14 : ∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64), (vm_stepHighScc0Run symAddr mem fuel).f14 p0 p1 p2 p3 p4 p5 p6 = (vm_stepScc0Run symAddr mem fuel).f14 p0 p1 p2 p3 p4 p5 p6

private theorem vm_stepHighFuelScc0_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) :
    vm_stepHighScc0Inv symAddr mem fuel := by
  induction fuel with
  | zero =>
    exact {
      h2 := fun _ _ _ _ _ _ _ => rfl
      h3 := fun _ _ _ _ _ _ _ => rfl
      h4 := fun _ _ _ _ _ _ _ => rfl
      h5 := fun _ _ _ _ _ _ _ _ => rfl
      h6 := fun _ _ _ _ _ _ _ => rfl
      h7 := fun _ _ _ _ _ _ _ => rfl
      h8 := fun _ _ _ _ _ _ _ => rfl
      h9 := fun _ _ _ _ _ _ _ => rfl
      h10 := fun _ _ _ _ _ _ _ => rfl
      h11 := fun _ _ _ _ _ _ _ => rfl
      h12 := fun _ _ _ _ _ _ _ => rfl
      h13 := fun _ _ _ _ _ _ _ => rfl
      h14 := fun _ _ _ _ _ _ _ => rfl
    }
  | succ fuel ih =>
    exact {
      h2 := fun p0 p1 p2 p3 p4 p5 p6 => vm_stepHighBlk2Step_eq_pure (vm_stepHighScc0Run symAddr mem fuel).f3 (vm_stepScc0Run symAddr mem fuel).f3 ih.h3 p0 p1 p2 p3 p4 p5 p6
      h3 := fun p0 p1 p2 p3 p4 p5 p6 => vm_stepHighBlk3Step_eq_pure (vm_stepHighFuelBlk15 symAddr mem fuel) (vm_stepPureFuelBlk15 symAddr mem fuel) (vm_stepHighFuelBlk15_eq_pure symAddr mem fuel) (vm_stepHighScc0Run symAddr mem fuel).f4 (vm_stepScc0Run symAddr mem fuel).f4 ih.h4 p0 p1 p2 p3 p4 p5 p6
      h4 := fun p0 p1 p2 p3 p4 p5 p6 => vm_stepHighBlk4Step_eq_pure mem (vm_stepHighScc0Run symAddr mem fuel).f14 (vm_stepScc0Run symAddr mem fuel).f14 ih.h14 (vm_stepHighScc0Run symAddr mem fuel).f5 (vm_stepScc0Run symAddr mem fuel).f5 ih.h5 p0 p1 p2 p3 p4 p5 p6
      h5 := fun p0 p1 p2 p3 p4 p5 p6 p7 => vm_stepHighBlk5Step_eq_pure mem (vm_stepHighScc0Run symAddr mem fuel).f6 (vm_stepScc0Run symAddr mem fuel).f6 ih.h6 (vm_stepHighScc0Run symAddr mem fuel).f10 (vm_stepScc0Run symAddr mem fuel).f10 ih.h10 (vm_stepHighScc0Run symAddr mem fuel).f7 (vm_stepScc0Run symAddr mem fuel).f7 ih.h7 (vm_stepHighScc0Run symAddr mem fuel).f8 (vm_stepScc0Run symAddr mem fuel).f8 ih.h8 (vm_stepHighScc0Run symAddr mem fuel).f2 (vm_stepScc0Run symAddr mem fuel).f2 ih.h2 (vm_stepHighScc0Run symAddr mem fuel).f11 (vm_stepScc0Run symAddr mem fuel).f11 ih.h11 (vm_stepHighScc0Run symAddr mem fuel).f12 (vm_stepScc0Run symAddr mem fuel).f12 ih.h12 (vm_stepHighScc0Run symAddr mem fuel).f9 (vm_stepScc0Run symAddr mem fuel).f9 ih.h9 (vm_stepHighScc0Run symAddr mem fuel).f13 (vm_stepScc0Run symAddr mem fuel).f13 ih.h13 (vm_stepHighFuelBlk15 symAddr mem fuel) (vm_stepPureFuelBlk15 symAddr mem fuel) (vm_stepHighFuelBlk15_eq_pure symAddr mem fuel) p0 p1 p2 p3 p4 p5 p6 p7
      h6 := fun p0 p1 p2 p3 p4 p5 p6 => vm_stepHighBlk6Step_eq_pure (vm_stepHighScc0Run symAddr mem fuel).f3 (vm_stepScc0Run symAddr mem fuel).f3 ih.h3 p0 p1 p2 p3 p4 p5 p6
      h7 := fun p0 p1 p2 p3 p4 p5 p6 => vm_stepHighBlk7Step_eq_pure (vm_stepHighScc0Run symAddr mem fuel).f3 (vm_stepScc0Run symAddr mem fuel).f3 ih.h3 p0 p1 p2 p3 p4 p5 p6
      h8 := fun p0 p1 p2 p3 p4 p5 p6 => vm_stepHighBlk8Step_eq_pure (vm_stepHighScc0Run symAddr mem fuel).f3 (vm_stepScc0Run symAddr mem fuel).f3 ih.h3 p0 p1 p2 p3 p4 p5 p6
      h9 := fun p0 p1 p2 p3 p4 p5 p6 => vm_stepHighBlk9Step_eq_pure (vm_stepHighScc0Run symAddr mem fuel).f3 (vm_stepScc0Run symAddr mem fuel).f3 ih.h3 p0 p1 p2 p3 p4 p5 p6
      h10 := fun p0 p1 p2 p3 p4 p5 p6 => vm_stepHighBlk10Step_eq_pure (vm_stepHighScc0Run symAddr mem fuel).f3 (vm_stepScc0Run symAddr mem fuel).f3 ih.h3 p0 p1 p2 p3 p4 p5 p6
      h11 := fun p0 p1 p2 p3 p4 p5 p6 => vm_stepHighBlk11Step_eq_pure (vm_stepHighScc0Run symAddr mem fuel).f3 (vm_stepScc0Run symAddr mem fuel).f3 ih.h3 p0 p1 p2 p3 p4 p5 p6
      h12 := fun p0 p1 p2 p3 p4 p5 p6 => vm_stepHighBlk12Step_eq_pure (vm_stepHighScc0Run symAddr mem fuel).f3 (vm_stepScc0Run symAddr mem fuel).f3 ih.h3 p0 p1 p2 p3 p4 p5 p6
      h13 := fun p0 p1 p2 p3 p4 p5 p6 => vm_stepHighBlk13Step_eq_pure (vm_stepHighScc0Run symAddr mem fuel).f3 (vm_stepScc0Run symAddr mem fuel).f3 ih.h3 p0 p1 p2 p3 p4 p5 p6
      h14 := fun p0 p1 p2 p3 p4 p5 p6 => vm_stepHighBlk14Step_eq_pure (vm_stepHighScc0Run symAddr mem fuel).f3 (vm_stepScc0Run symAddr mem fuel).f3 ih.h3 p0 p1 p2 p3 p4 p5 p6
    }

private theorem vm_stepHighFuelBlk2_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighFuelBlk2 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 = vm_stepPureFuelBlk2 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 :=
  (vm_stepHighFuelScc0_eq_pure symAddr mem fuel).h2 p0 p1 p2 p3 p4 p5 p6

private theorem vm_stepHighFuelBlk3_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighFuelBlk3 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 = vm_stepPureFuelBlk3 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 :=
  (vm_stepHighFuelScc0_eq_pure symAddr mem fuel).h3 p0 p1 p2 p3 p4 p5 p6

private theorem vm_stepHighFuelBlk4_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighFuelBlk4 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 = vm_stepPureFuelBlk4 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 :=
  (vm_stepHighFuelScc0_eq_pure symAddr mem fuel).h4 p0 p1 p2 p3 p4 p5 p6

private theorem vm_stepHighFuelBlk5_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) (p7 : BitVec 64) :
    vm_stepHighFuelBlk5 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 p7 = vm_stepPureFuelBlk5 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 p7 :=
  (vm_stepHighFuelScc0_eq_pure symAddr mem fuel).h5 p0 p1 p2 p3 p4 p5 p6 p7

private theorem vm_stepHighFuelBlk6_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighFuelBlk6 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 = vm_stepPureFuelBlk6 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 :=
  (vm_stepHighFuelScc0_eq_pure symAddr mem fuel).h6 p0 p1 p2 p3 p4 p5 p6

private theorem vm_stepHighFuelBlk7_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighFuelBlk7 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 = vm_stepPureFuelBlk7 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 :=
  (vm_stepHighFuelScc0_eq_pure symAddr mem fuel).h7 p0 p1 p2 p3 p4 p5 p6

private theorem vm_stepHighFuelBlk8_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighFuelBlk8 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 = vm_stepPureFuelBlk8 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 :=
  (vm_stepHighFuelScc0_eq_pure symAddr mem fuel).h8 p0 p1 p2 p3 p4 p5 p6

private theorem vm_stepHighFuelBlk9_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighFuelBlk9 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 = vm_stepPureFuelBlk9 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 :=
  (vm_stepHighFuelScc0_eq_pure symAddr mem fuel).h9 p0 p1 p2 p3 p4 p5 p6

private theorem vm_stepHighFuelBlk10_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighFuelBlk10 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 = vm_stepPureFuelBlk10 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 :=
  (vm_stepHighFuelScc0_eq_pure symAddr mem fuel).h10 p0 p1 p2 p3 p4 p5 p6

private theorem vm_stepHighFuelBlk11_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighFuelBlk11 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 = vm_stepPureFuelBlk11 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 :=
  (vm_stepHighFuelScc0_eq_pure symAddr mem fuel).h11 p0 p1 p2 p3 p4 p5 p6

private theorem vm_stepHighFuelBlk12_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighFuelBlk12 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 = vm_stepPureFuelBlk12 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 :=
  (vm_stepHighFuelScc0_eq_pure symAddr mem fuel).h12 p0 p1 p2 p3 p4 p5 p6

private theorem vm_stepHighFuelBlk13_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighFuelBlk13 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 = vm_stepPureFuelBlk13 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 :=
  (vm_stepHighFuelScc0_eq_pure symAddr mem fuel).h13 p0 p1 p2 p3 p4 p5 p6

private theorem vm_stepHighFuelBlk14_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    vm_stepHighFuelBlk14 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 = vm_stepPureFuelBlk14 symAddr mem fuel p0 p1 p2 p3 p4 p5 p6 :=
  (vm_stepHighFuelScc0_eq_pure symAddr mem fuel).h14 p0 p1 p2 p3 p4 p5 p6

private def vm_stepHighFuelBlk1 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, p2 =>
      let v6 : BitVec 64 := symAddr 0 + BitVec.ofInt 64 0
      let v9 : BitVec 64 := (0x55#32).zeroExtend 64
      let v10 : BitVec 64 := (0x6#32).zeroExtend 64
      vm_stepHighFuelBlk4 symAddr mem fuel p0 0x0#64 p1 v6 p2 v9 v10

private theorem vm_stepHighFuelBlk1_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) :
    vm_stepHighFuelBlk1 symAddr mem fuel p0 p1 p2 = vm_stepPureFuelBlk1 symAddr mem fuel p0 p1 p2 := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    dsimp only [vm_stepHighFuelBlk1, vm_stepPureFuelBlk1]
    try vdec_fuse
    simp only [vm_stepHighFuelBlk4_eq_pure]
    try rfl

private def vm_stepHighFuelBlk0 (symAddr : SymId → BitVec 64) (mem : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, p2 =>
      if p1 == 0#64 then
        vm_stepHighFuelBlk15 symAddr mem fuel p2
      else
        vm_stepHighFuelBlk1 symAddr mem fuel p0 p2 p1

private theorem vm_stepHighFuelBlk0_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) :
    vm_stepHighFuelBlk0 symAddr mem fuel p0 p1 p2 = vm_stepPureFuelBlk0 symAddr mem fuel p0 p1 p2 := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    dsimp only [vm_stepHighFuelBlk0, vm_stepPureFuelBlk0]
    try vdec_fuse
    simp only [vm_stepHighFuelBlk15_eq_pure, vm_stepHighFuelBlk1_eq_pure]
    try rfl

private def vm_stepHighFuel (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (arg0 : BitVec 64) (arg1 : BitVec 64) (arg2 : BitVec 64) : Option (BitVec 64) :=
  vm_stepHighFuelBlk0 symAddr mem fuel arg0 arg1 arg2

theorem vm_stepHigh_eq_pure (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (arg0 : BitVec 64) (arg1 : BitVec 64) (arg2 : BitVec 64) :
    vm_stepHighFuel symAddr mem fuel arg0 arg1 arg2 = vm_stepPureFuel symAddr mem fuel arg0 arg1 arg2 :=
  vm_stepHighFuelBlk0_eq_pure symAddr mem fuel arg0 arg1 arg2

private theorem vm_stepHighLoopBlk3_step_ok (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (rem : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    ∀ ls : VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64), vm_stepHighLoopBlk3 symAddr mem p0 p1 p2 p3 p4 p5 p6 = some ls →
      match ls with
      | .cont s' => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk3 symAddr mem (rem + 1) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk4 symAddr mem fuel' s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2.1 s'.2.2.2.2.2.2
      | .done r => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk3 symAddr mem (rem + 1) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk15 symAddr mem fuel' r := by
  dsimp only [vm_stepHighLoopBlk3, vm_stepHighFuelBlk3, vm_stepHighScc0Run, vm_stepHighBlk3Step]
  split
  · rename_i hc
    try simp only [hc, ↓reduceIte]
    intro ls hls
    injection hls with hls; subst hls
    exact ⟨rem, by omega, rfl⟩
  · rename_i hc
    try simp only [hc, Bool.false_eq_true, ↓reduceIte]
    intro ls hls
    injection hls with hls; subst hls
    exact ⟨rem, by omega, rfl⟩

private theorem vm_stepHighLoopBlk2_step_ok (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (rem : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    ∀ ls : VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64), vm_stepHighLoopBlk2 symAddr mem p0 p1 p2 p3 p4 p5 p6 = some ls →
      match ls with
      | .cont s' => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk2 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk4 symAddr mem fuel' s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2.1 s'.2.2.2.2.2.2
      | .done r => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk2 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk15 symAddr mem fuel' r := by
  dsimp only [vm_stepHighLoopBlk2, vm_stepHighFuelBlk2, vm_stepHighScc0Run, vm_stepHighBlk2Step]
  intro ls hls
  have hsub := vm_stepHighLoopBlk3_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
  cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩

private theorem vm_stepHighLoopBlk6_step_ok (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (rem : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    ∀ ls : VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64), vm_stepHighLoopBlk6 symAddr mem p0 p1 p2 p3 p4 p5 p6 = some ls →
      match ls with
      | .cont s' => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk6 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk4 symAddr mem fuel' s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2.1 s'.2.2.2.2.2.2
      | .done r => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk6 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk15 symAddr mem fuel' r := by
  dsimp only [vm_stepHighLoopBlk6, vm_stepHighFuelBlk6, vm_stepHighScc0Run, vm_stepHighBlk6Step]
  intro ls hls
  have hsub := vm_stepHighLoopBlk3_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
  cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩

private theorem vm_stepHighLoopBlk7_step_ok (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (rem : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    ∀ ls : VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64), vm_stepHighLoopBlk7 symAddr mem p0 p1 p2 p3 p4 p5 p6 = some ls →
      match ls with
      | .cont s' => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk7 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk4 symAddr mem fuel' s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2.1 s'.2.2.2.2.2.2
      | .done r => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk7 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk15 symAddr mem fuel' r := by
  dsimp only [vm_stepHighLoopBlk7, vm_stepHighFuelBlk7, vm_stepHighScc0Run, vm_stepHighBlk7Step]
  intro ls hls
  have hsub := vm_stepHighLoopBlk3_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
  cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩

private theorem vm_stepHighLoopBlk8_step_ok (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (rem : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    ∀ ls : VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64), vm_stepHighLoopBlk8 symAddr mem p0 p1 p2 p3 p4 p5 p6 = some ls →
      match ls with
      | .cont s' => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk8 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk4 symAddr mem fuel' s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2.1 s'.2.2.2.2.2.2
      | .done r => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk8 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk15 symAddr mem fuel' r := by
  dsimp only [vm_stepHighLoopBlk8, vm_stepHighFuelBlk8, vm_stepHighScc0Run, vm_stepHighBlk8Step]
  intro ls hls
  have hsub := vm_stepHighLoopBlk3_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
  cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩

private theorem vm_stepHighLoopBlk9_step_ok (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (rem : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    ∀ ls : VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64), vm_stepHighLoopBlk9 symAddr mem p0 p1 p2 p3 p4 p5 p6 = some ls →
      match ls with
      | .cont s' => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk9 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk4 symAddr mem fuel' s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2.1 s'.2.2.2.2.2.2
      | .done r => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk9 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk15 symAddr mem fuel' r := by
  dsimp only [vm_stepHighLoopBlk9, vm_stepHighFuelBlk9, vm_stepHighScc0Run, vm_stepHighBlk9Step]
  intro ls hls
  have hsub := vm_stepHighLoopBlk3_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
  cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩

private theorem vm_stepHighLoopBlk10_step_ok (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (rem : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    ∀ ls : VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64), vm_stepHighLoopBlk10 symAddr mem p0 p1 p2 p3 p4 p5 p6 = some ls →
      match ls with
      | .cont s' => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk10 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk4 symAddr mem fuel' s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2.1 s'.2.2.2.2.2.2
      | .done r => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk10 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk15 symAddr mem fuel' r := by
  dsimp only [vm_stepHighLoopBlk10, vm_stepHighFuelBlk10, vm_stepHighScc0Run, vm_stepHighBlk10Step]
  intro ls hls
  have hsub := vm_stepHighLoopBlk3_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
  cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩

private theorem vm_stepHighLoopBlk11_step_ok (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (rem : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    ∀ ls : VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64), vm_stepHighLoopBlk11 symAddr mem p0 p1 p2 p3 p4 p5 p6 = some ls →
      match ls with
      | .cont s' => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk11 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk4 symAddr mem fuel' s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2.1 s'.2.2.2.2.2.2
      | .done r => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk11 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk15 symAddr mem fuel' r := by
  dsimp only [vm_stepHighLoopBlk11, vm_stepHighFuelBlk11, vm_stepHighScc0Run, vm_stepHighBlk11Step]
  intro ls hls
  have hsub := vm_stepHighLoopBlk3_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
  cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩

private theorem vm_stepHighLoopBlk12_step_ok (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (rem : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    ∀ ls : VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64), vm_stepHighLoopBlk12 symAddr mem p0 p1 p2 p3 p4 p5 p6 = some ls →
      match ls with
      | .cont s' => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk12 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk4 symAddr mem fuel' s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2.1 s'.2.2.2.2.2.2
      | .done r => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk12 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk15 symAddr mem fuel' r := by
  dsimp only [vm_stepHighLoopBlk12, vm_stepHighFuelBlk12, vm_stepHighScc0Run, vm_stepHighBlk12Step]
  intro ls hls
  have hsub := vm_stepHighLoopBlk3_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
  cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩

private theorem vm_stepHighLoopBlk13_step_ok (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (rem : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    ∀ ls : VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64), vm_stepHighLoopBlk13 symAddr mem p0 p1 p2 p3 p4 p5 p6 = some ls →
      match ls with
      | .cont s' => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk13 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk4 symAddr mem fuel' s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2.1 s'.2.2.2.2.2.2
      | .done r => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk13 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk15 symAddr mem fuel' r := by
  dsimp only [vm_stepHighLoopBlk13, vm_stepHighFuelBlk13, vm_stepHighScc0Run, vm_stepHighBlk13Step]
  intro ls hls
  have hsub := vm_stepHighLoopBlk3_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
  cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩

private theorem vm_stepHighLoopBlk14_step_ok (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (rem : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    ∀ ls : VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64), vm_stepHighLoopBlk14 symAddr mem p0 p1 p2 p3 p4 p5 p6 = some ls →
      match ls with
      | .cont s' => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk14 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk4 symAddr mem fuel' s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2.1 s'.2.2.2.2.2.2
      | .done r => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk14 symAddr mem (rem + 2) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk15 symAddr mem fuel' r := by
  dsimp only [vm_stepHighLoopBlk14, vm_stepHighFuelBlk14, vm_stepHighScc0Run, vm_stepHighBlk14Step]
  intro ls hls
  have hsub := vm_stepHighLoopBlk3_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
  cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩

private theorem vm_stepHighLoopBlk5_step_ok (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (rem : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) (p7 : BitVec 64) :
    ∀ ls : VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64), vm_stepHighLoopBlk5 symAddr mem p0 p1 p2 p3 p4 p5 p6 p7 = some ls →
      match ls with
      | .cont s' => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk5 symAddr mem (rem + 3) p0 p1 p2 p3 p4 p5 p6 p7 = vm_stepHighFuelBlk4 symAddr mem fuel' s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2.1 s'.2.2.2.2.2.2
      | .done r => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk5 symAddr mem (rem + 3) p0 p1 p2 p3 p4 p5 p6 p7 = vm_stepHighFuelBlk15 symAddr mem fuel' r := by
  dsimp only [vm_stepHighLoopBlk5, vm_stepHighFuelBlk5, vm_stepHighScc0Run, vm_stepHighBlk5Step]
  simp only [Bind.bind]
  have hbind_step : ∀ {α : Type} (m : Option α) (f : α → Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64))) (g : α → Option (BitVec 64)) (P : VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64) → Option (BitVec 64) → Prop), (∀ a ls, f a = some ls → P ls (g a)) → (∀ ls, m.bind f = some ls → P ls (m.bind g)) := by
    intro _ m f g P hstep ls hls; cases m with | none => cases hls | some a => exact hstep a ls hls
  refine hbind_step _ _ _ (fun ls lhs => match ls with | .cont s' => ∃ fuel', rem ≤ fuel' ∧ lhs = vm_stepHighFuelBlk4 symAddr mem fuel' s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2.1 s'.2.2.2.2.2.2 | .done r => ∃ fuel', rem ≤ fuel' ∧ lhs = vm_stepHighFuelBlk15 symAddr mem fuel' r) (fun _b0 => ?_)
  split
  · try simp only [*]
    intro ls hls
    have hsub := vm_stepHighLoopBlk6_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
    cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩
  · try simp only [*]
    intro ls hls
    have hsub := vm_stepHighLoopBlk10_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
    cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩
  · try simp only [*]
    intro ls hls
    have hsub := vm_stepHighLoopBlk7_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
    cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩
  · try simp only [*]
    intro ls hls
    have hsub := vm_stepHighLoopBlk8_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
    cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩
  · try simp only [*]
    intro ls hls
    have hsub := vm_stepHighLoopBlk2_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
    cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩
  · try simp only [*]
    intro ls hls
    have hsub := vm_stepHighLoopBlk11_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
    cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩
  · try simp only [*]
    intro ls hls
    have hsub := vm_stepHighLoopBlk12_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
    cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩
  · try simp only [*]
    intro ls hls
    have hsub := vm_stepHighLoopBlk9_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
    cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩
  · try simp only [*]
    intro ls hls
    have hsub := vm_stepHighLoopBlk13_step_ok symAddr mem rem _ _ _ _ _ _ _ ls hls
    cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩
  · try simp only [*]
    intro ls hls
    injection hls with hls; subst hls
    exact ⟨rem + 2, by omega, rfl⟩
  · intro ls hls; cases hls

private theorem vm_stepHighLoopBlk4_step_ok (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (rem : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : BitVec 64) (p5 : BitVec 64) (p6 : BitVec 64) :
    ∀ ls : VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64), vm_stepHighLoopBlk4 symAddr mem p0 p1 p2 p3 p4 p5 p6 = some ls →
      match ls with
      | .cont s' => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk4 symAddr mem (rem + 4) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk4 symAddr mem fuel' s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2.1 s'.2.2.2.2.2.2
      | .done r => ∃ fuel', rem ≤ fuel' ∧ vm_stepHighFuelBlk4 symAddr mem (rem + 4) p0 p1 p2 p3 p4 p5 p6 = vm_stepHighFuelBlk15 symAddr mem fuel' r := by
  dsimp only [vm_stepHighLoopBlk4, vm_stepHighFuelBlk4, vm_stepHighScc0Run, vm_stepHighBlk4Step]
  simp only [Bind.bind]
  have hbind_step : ∀ {α : Type} (m : Option α) (f : α → Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64))) (g : α → Option (BitVec 64)) (P : VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64) → Option (BitVec 64) → Prop), (∀ a ls, f a = some ls → P ls (g a)) → (∀ ls, m.bind f = some ls → P ls (m.bind g)) := by
    intro _ m f g P hstep ls hls; cases m with | none => cases hls | some a => exact hstep a ls hls
  refine hbind_step _ _ _ (fun ls lhs => match ls with | .cont s' => ∃ fuel', rem ≤ fuel' ∧ lhs = vm_stepHighFuelBlk4 symAddr mem fuel' s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2.1 s'.2.2.2.2.2.1 s'.2.2.2.2.2.2 | .done r => ∃ fuel', rem ≤ fuel' ∧ lhs = vm_stepHighFuelBlk15 symAddr mem fuel' r) (fun _b0 => ?_)
  split
  · rename_i hc
    try simp only [hc, ↓reduceIte]
    intro ls hls
    try rw [show rem + 3 = (rem + 1) + 2 from by omega]
    have hsub := vm_stepHighLoopBlk14_step_ok symAddr mem (rem + 1) _ _ _ _ _ _ _ ls hls
    cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩
  · rename_i hc
    try simp only [hc, Bool.false_eq_true, ↓reduceIte]
    intro ls hls
    have hsub := vm_stepHighLoopBlk5_step_ok symAddr mem rem _ _ _ _ _ _ _ _ ls hls
    cases ls with | cont s' => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩ | done r => obtain ⟨f', hge, heq⟩ := hsub; exact ⟨f', by omega, heq⟩

theorem vm_stepHighLoop_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) {iters fuel : Nat} {init : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64} {res : BitVec 64}
    (hloop : vm_stepHighLoop symAddr mem iters init = some res)
    (hfuel : iters * 4 ≤ fuel) :
    ∃ fuel', fuel - iters * 4 ≤ fuel' ∧ vm_stepHighFuelBlk4 symAddr mem fuel init.1 init.2.1 init.2.2.1 init.2.2.2.1 init.2.2.2.2.1 init.2.2.2.2.2.1 init.2.2.2.2.2.2 = vm_stepHighFuelBlk15 symAddr mem fuel' res := by
  induction iters generalizing fuel init with
  | zero => cases hloop
  | succ iters ih =>
    have hmul : (iters + 1) * 4 = iters * 4 + 4 := by rw [Nat.add_mul, Nat.one_mul]
    obtain ⟨rem, rfl⟩ : ∃ rem, fuel = rem + 4 := ⟨fuel - 4, by omega⟩
    simp only [vm_stepHighLoop, VDec.High.whileStepFuel_succ] at hloop
    rcases init with ⟨s0, s1, s2, s3, s4, s5, s6⟩
    cases hst : vm_stepHighLoopStep symAddr mem (s0, s1, s2, s3, s4, s5, s6) with
    | none => simp only [hst, Option.bind_none] at hloop; cases hloop
    | some ls =>
      have hok := vm_stepHighLoopBlk4_step_ok symAddr mem rem s0 s1 s2 s3 s4 s5 s6 ls hst
      cases ls with
      | done r' =>
        simp only [hst, Option.bind_some, Option.some.injEq] at hloop; subst hloop
        obtain ⟨f', hge', heq⟩ := hok
        exact ⟨f', by omega, heq⟩
      | cont s' =>
        simp only [hst, Option.bind_some] at hloop
        obtain ⟨f1, hge1, heq1⟩ := hok
        obtain ⟨f2, hge2, heq2⟩ := ih (fuel := f1) hloop (by omega)
        exact ⟨f2, by omega, heq1.trans heq2⟩

/-! ## 3. Shared Context & Read-Region Helpers -/

private theorem abiCallOk_conseq_ctx
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {spec target : AbiSpec}
    (hneed : spec.stackNeed ≤ target.stackNeed)
    (hpre : ∀ rb, ctx ∗ target.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ target.post rb rb')
    (hok : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx target := by
  intro rb cap hsp hle
  have hdup :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ target.pre rb) ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) := by
    conv => lhs; rw [pers_dup ctx]
    have hperm :
        ((ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ target.pre rb) =
          ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗ (ctx ∗ target.pre rb)) := by sep_perm
    rw [hperm]
    exact Entails.trans (sepConj_mono_right _ (hpre rb)) (by sep_perm)
  refine Reaches.conseq hdup
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb')))))
    (hok rb cap hsp (Nat.le_trans hneed hle))

private theorem readMemRegions_head_byte (base : BitVec 64) (bs : List (BitVec 8))
    (rest : List ReadRegion) (i : Nat) (hi : i < bs.length) (h64 : i < 2 ^ 64) :
    readMemRegions ((base, bs) :: rest) (base + BitVec.ofNat 64 i) .B8 = some [bs[i]] := by
  have hsub : (base + BitVec.ofNat 64 i - base).toNat = i := by
    rw [show base + BitVec.ofNat 64 i - base = BitVec.ofNat 64 i by bv_omega]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  simp only [readMemRegions, hsub, MemWidth.bytes]
  have hle : i + 1 ≤ bs.length := by omega
  simp only [decide_eq_true hle, ↓reduceIte]
  congr 1
  simp only [AtomSep.Pure.readSlice]
  cases hd : bs.drop i with
  | nil =>
    have := congrArg List.length hd
    simp only [List.length_drop, List.length_nil] at this
    omega
  | cons b tl =>
    have hb : b = bs[i] := by
      have h0 : (bs.drop i)[0]'(by rw [hd]; simp) = b := by simp [hd]
      simpa [List.getElem_drop] using h0.symm
    simp [hb]

private theorem readMemRegions_second_byte (base1 base2 : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (rest : List ReadRegion) (i : Nat) (hi : i < bs2.length) (h64 : i < 2 ^ 64)
    (hno : ¬ ((base2 + BitVec.ofNat 64 i - base1).toNat + 1 ≤ bs1.length)) :
    readMemRegions ((base1, bs1) :: (base2, bs2) :: rest) (base2 + BitVec.ofNat 64 i) .B8 =
      some [bs2[i]] := by
  simp only [readMemRegions, MemWidth.bytes]
  have hf : decide ((base2 + BitVec.ofNat 64 i - base1).toNat + 1 ≤ bs1.length) = false :=
    decide_eq_false hno
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  exact readMemRegions_head_byte base2 bs2 rest i hi h64

/-! ## 4. End-to-End Functional Correctness & `AtomSep.AbiCallOk` for 10-Arm `dispatch` -/

/-- Functional specification of all 10 switch arms + default case of Clang `-O2` `dispatch`. -/
@[expose] public def dispatchSpec (op a b : BitVec 64) : BitVec 64 :=
  match op.toNat with
  | 0 => a + b
  | 1 => a - b
  | 2 => a * b
  | 3 => a ^^^ b
  | 4 => a &&& b
  | 5 => a ||| b
  | 6 => (a <<< (b &&& 63#64).toNat) + 7#64
  | 7 => (a >>> (b &&& 63#64).toNat) ^^^ 13#64
  | 8 => a * 3#64 + b * 5#64 + 1#64
  | 9 => (a + 1#64) * (b + 2#64)
  | _ => 0xdeadbeef#64

private theorem bitvec_and63_toNat (b : BitVec 64) : (b &&& 63#64).toNat = b.toNat % 64 := by
  have : (b &&& 63#64).toNat = b.toNat % 2 ^ 6 := by
    simpa [BitVec.toNat_and] using Nat.and_two_pow_sub_one_eq_mod b.toNat 6
  simpa using this

private theorem dispatch_arm8_arith (a b : BitVec 64) :
    a + (a <<< 1) + (b + (b <<< 2)) + 1#64 = a * 3#64 + b * 5#64 + 1#64 := by
  have ha : a + (a <<< 1) = a * 3#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h1 : a.toNat <<< 1 = a.toNat * 2 := by rw [Nat.shiftLeft_eq]
    rw [h1, Nat.add_mod_mod]; congr 1; omega
  have hb : b + (b <<< 2) = b * 5#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h2 : b.toNat <<< 2 = b.toNat * 4 := by rw [Nat.shiftLeft_eq]
    rw [h2, Nat.add_mod_mod]; congr 1; omega
  rw [ha, hb]

private theorem dispatch_arm9_arith (a b : BitVec 64) :
    (b + 2#64) + (b + 2#64) * a = (a + 1#64) * (b + 2#64) := by
  rw [show (a + 1#64) * (b + 2#64) = a * (b + 2#64) + (b + 2#64) by
    rw [BitVec.add_mul, BitVec.one_mul]]
  rw [BitVec.mul_comm, BitVec.add_comm]

private theorem dispatchHigh_spec (symAddr : SymId → BitVec 64) (roAddr : BitVec 64)
    (hsym : symAddr 0 = roAddr) (op a b : BitVec 64) :
    dispatchHigh symAddr [(roAddr, switch_demo_dispatchAtom.bytes)] op a b =
      some (dispatchSpec op a b) := by
  dsimp only [dispatchHigh, dispatchHighBlk0]
  by_cases hhi : 0x9#64 < op
  · simp only [hhi, ↓reduceIte]
    have hgt : 9 < op.toNat := by simpa [BitVec.lt_def] using hhi
    have hspec : dispatchSpec op a b = 0xdeadbeef#64 := by
      unfold dispatchSpec
      rcases hn : op.toNat with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> first | omega | rfl
    rw [hspec]; rfl
  · simp only [hhi, ↓reduceIte]
    have hle : op.toNat ≤ 9 := by
      have : ¬ (9 < op.toNat) := by simpa [BitVec.lt_def] using hhi
      omega
    have hop_eq : op = BitVec.ofNat 64 op.toNat := by
      apply BitVec.eq_of_toNat_eq; simp
    dsimp only [dispatchHighBlk1]
    rw [hsym, show roAddr + BitVec.ofInt 64 0 = roAddr by bv_omega, hop_eq]
    unfold dispatchSpec
    generalize op.toNat = k at hle ⊢
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    · -- case 0: a + b
      rw [readMemRegions_head_byte roAddr switch_demo_dispatchAtom.bytes [] 0 (by decide) (by decide)]
      change some (b + a) = some (a + b); congr 1; exact BitVec.add_comm b a
    · -- case 1: a - b
      rw [readMemRegions_head_byte roAddr switch_demo_dispatchAtom.bytes [] 1 (by decide) (by decide)]
      rfl
    · -- case 2: a * b
      rw [readMemRegions_head_byte roAddr switch_demo_dispatchAtom.bytes [] 2 (by decide) (by decide)]
      change some (b * a) = some (a * b); congr 1; exact BitVec.mul_comm b a
    · -- case 3: a ^^^ b
      rw [readMemRegions_head_byte roAddr switch_demo_dispatchAtom.bytes [] 3 (by decide) (by decide)]
      change some (b ^^^ a) = some (a ^^^ b); congr 1; exact BitVec.xor_comm b a
    · -- case 4: a &&& b
      rw [readMemRegions_head_byte roAddr switch_demo_dispatchAtom.bytes [] 4 (by decide) (by decide)]
      change some (b &&& a) = some (a &&& b); congr 1; exact BitVec.and_comm b a
    · -- case 5: a ||| b
      rw [readMemRegions_head_byte roAddr switch_demo_dispatchAtom.bytes [] 5 (by decide) (by decide)]
      change some (b ||| a) = some (a ||| b); congr 1; exact BitVec.or_comm b a
    · -- case 6: (a <<< (b &&& 63).toNat) + 7
      rw [readMemRegions_head_byte roAddr switch_demo_dispatchAtom.bytes [] 6 (by decide) (by decide)]
      change some ((a <<< (b.toNat % 64)) + 7#64) = some ((a <<< (b &&& 63#64).toNat) + 7#64)
      rw [bitvec_and63_toNat]
    · -- case 7: (a >>> (b &&& 63).toNat) ^^^ 13
      rw [readMemRegions_head_byte roAddr switch_demo_dispatchAtom.bytes [] 7 (by decide) (by decide)]
      change some ((a >>> (b.toNat % 64)) ^^^ (0xd#32).zeroExtend 64) =
        some ((a >>> (b &&& 63#64).toNat) ^^^ 13#64)
      rw [bitvec_and63_toNat]; rfl
    · -- case 8: a * 3 + b * 5 + 1
      rw [readMemRegions_head_byte roAddr switch_demo_dispatchAtom.bytes [] 8 (by decide) (by decide)]
      change some (a + (a <<< 1) + (b + (b <<< 2)) + 1#64) = some (a * 3#64 + b * 5#64 + 1#64)
      congr 1; exact dispatch_arm8_arith a b
    · -- case 9: (a + 1) * (b + 2)
      rw [readMemRegions_head_byte roAddr switch_demo_dispatchAtom.bytes [] 9 (by decide) (by decide)]
      change some ((b + 2#64) + (b + 2#64) * a) = some ((a + 1#64) * (b + 2#64))
      congr 1; exact dispatch_arm9_arith a b
    · omega

/-- End-to-end `AtomSep.AbiCallOk` for real Clang `-O2` 10-arm `.rodata` jump-table `dispatch`:
    `.rodata.dispatch` is discharged from persistent `RODataAtomLoaded` in `ctx`, yielding a clean
    register-only `pureRegAbiSpec`. -/
public theorem dispatch_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctxCode : ctx ⊢ CodeAtomLoaded dispatchAtom pl)
    (hctxRo : ctx ⊢ RODataAtomLoaded switch_demo_dispatchAtom pl) :
    AbiCallOk onExit (pl.atomAddr dispatchAtom.id) ctx
      (pureRegAbiSpec 0 (fun _ => True) (fun rb => dispatchSpec rb.x0 rb.x1 rb.x2)) := by
  have hbase := liftFnAtom_extractPure_sound (onExit := onExit)
    dispatchAtom dispatchMachCFG dispatchHints dispatchIR { fn := dispatchIR, maxFuel := 13 } 3
    (fun _ => True)
    (fun _ => [(pl.atomAddr switch_demo_dispatchAtomId, .discarded, switch_demo_dispatchAtom.bytes)])
    (fun rb => dispatchSpec rb.x0 rb.x1 rb.x2)
    hctxCode dispatch_decompiled dispatch_all64 rfl rfl rfl (by decide +kernel) {}
    (fun rb _ => by
      rw [show readCallArgVals rb 3 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] from rfl]
      apply dispatchPure_eq_some
      rw [← dispatchHigh_eq_pure]
      exact dispatchHigh_spec (symAddrOfSigs pl dispatchMachCFG.symSigs)
        (pl.atomAddr switch_demo_dispatchAtomId)
        (by
          change pl.atomAddr switch_demo_dispatchAtomId + BitVec.ofNat 64 0 =
            pl.atomAddr switch_demo_dispatchAtomId
          bv_omega)
        rb.x0 rb.x1 rb.x2)
  refine abiCallOk_conseq_ctx (Nat.le_refl 0) (fun rb => ?_) (fun rb rb' => ?_) hbase
  · dsimp only [pureAbiSpec, pureRegAbiSpec, regionsOwn]
    refine Entails.trans (sepConj_mono_left _ (Entails.trans hctxRo roDataAtomLoaded_noRelocs)) ?_
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (by sep_perm))
  · dsimp only [pureAbiSpec, pureRegAbiSpec, regionsOwn]
    exact sepConj_elim_left _ _

/-! ## 5. End-to-End Functional Correctness & `AtomSep.AbiCallOk` for Cyclic 10-Arm `vm_step` -/

/-- Single bytecode instruction semantics for Clang `-O2` `vm_step` (`none` = halt/return `acc`). -/
@[expose] public def vmStepOp (op : BitVec 8) (i acc : BitVec 64) : Option (BitVec 64) :=
  match op.toNat with
  | 0 => some (acc + 1#64)
  | 1 => some (acc - 3#64)
  | 2 => some (acc * 5#64)
  | 3 => some (acc ^^^ 0x55#64)
  | 4 => some ((acc <<< 1) ||| (acc >>> 63))
  | 5 => some ((acc >>> 2) + 11#64)
  | 6 => some (acc &&& 0xffff#64)
  | 7 => some (acc ||| 0x100#64)
  | 8 => some (~~~acc + 7#64)
  | 9 => none
  | _ => some (acc + i)

/-- Functional specification of the `vm_step` bytecode loop starting at index `i`. -/
@[expose] public def vmStepSpecAux : List (BitVec 8) → BitVec 64 → BitVec 64 → BitVec 64
  | [], _, acc => acc
  | op :: rest, i, acc =>
      match vmStepOp op i acc with
      | none => acc
      | some acc' => vmStepSpecAux rest (i + 1#64) acc'

/-- Top-level functional specification of `vm_step(code, len, acc)`. -/
@[expose] public def vmStepSpec (code : List (BitVec 8)) (acc : BitVec 64) : BitVec 64 :=
  vmStepSpecAux code 0#64 acc

/-- `AbiSpec` for `vm_step(x0 = code, x1 = len, x2 = acc)`. -/
@[expose] public def vmStepAbiSpec (code : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x1 = BitVec.ofNat 64 code.length⌝ ∗ ptsTo rb.x0 .full code
  post := fun rb rb' => ⌜rb'.x0 = vmStepSpec code rb.x2⌝ ∗ ptsTo rb.x0 .full code

private theorem vm_arm2_arith (acc : BitVec 64) : acc + (acc <<< 2) = acc * 5#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have h2 : acc.toNat <<< 2 = acc.toNat * 4 := by rw [Nat.shiftLeft_eq]
  rw [h2, Nat.add_mod_mod]; congr 1; omega

private theorem vm_arm4_rotl1 (acc : BitVec 64) :
    ((acc ++ acc) >>> 63).truncate 64 = (acc <<< 1) ||| (acc >>> 63) := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_append,
    BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  have hge64 : ∀ j, 64 ≤ j → acc.toNat.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le acc.isLt (Nat.pow_le_pow_right (by decide) hj))
  by_cases hi : i < 64
  · by_cases h0 : i = 0
    · subst h0; simp
    · simp [hi, show 1 ≤ i by omega, show 64 ≤ 63 + i by omega,
        show 63 + i - 64 = i - 1 by omega, hge64 (63 + i) (by omega)]
  · simp [hi, hge64 (63 + i) (by omega)]

private theorem vm_arm8_not_add7 (acc : BitVec 64) : 6#64 - acc = ~~~acc + 7#64 := by
  bv_omega

private theorem vmStepHighLoop_spec (symAddr : SymId → BitVec 64) (codePtr roAddr : BitVec 64)
    (code : List (BitVec 8)) (hlen : code.length < 2 ^ 64)
    (hnoOv : ∀ off : Nat, off < 10 →
      ¬ ((roAddr + BitVec.ofNat 64 off - codePtr).toNat + 1 ≤ code.length)) :
    ∀ (k i : Nat) (acc : BitVec 64),
      i < code.length →
      k = code.length - i →
      vm_stepHighLoop symAddr [(codePtr, code), (roAddr, switch_demo_vm_stepAtom.bytes)] k
        (codePtr, BitVec.ofNat 64 i, acc, roAddr, BitVec.ofNat 64 code.length, 0x55#64, 0x6#64) =
        some (vmStepSpecAux (code.drop i) (BitVec.ofNat 64 i) acc) := by
  intro k
  induction k with
  | zero => intro i _ hi hk; omega
  | succ k' ih =>
    intro i acc hi hk
    have hdrop : code.drop i = code[i] :: code.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [hdrop, vm_stepHighLoop, VDec.High.whileStepFuel_succ]
    dsimp only [vm_stepHighLoopStep, vm_stepHighLoopBlk4]
    have hrdCode :
        readMemRegions [(codePtr, code), (roAddr, switch_demo_vm_stepAtom.bytes)]
          (codePtr + BitVec.ofNat 64 i) .B8 = some [code[i]] :=
      readMemRegions_head_byte codePtr code [(roAddr, switch_demo_vm_stepAtom.bytes)] i hi (by omega)
    simp only [Bind.bind, hrdCode, Option.bind_some, List.headD_cons]
    have hstep3 : ∀ (acc' : BitVec 64) (cont : _ → Option (BitVec 64)),
        (∀ s', cont (.cont s') =
          VDec.High.whileStepFuel
            (vm_stepHighLoopStep symAddr [(codePtr, code), (roAddr, switch_demo_vm_stepAtom.bytes)])
            k' s') →
        (∀ r, cont (.done r) = some r) →
        (vm_stepHighLoopBlk3 symAddr [(codePtr, code), (roAddr, switch_demo_vm_stepAtom.bytes)]
            (BitVec.ofNat 64 i) (BitVec.ofNat 64 code.length) acc' codePtr roAddr 0x55#64 0x6#64).bind cont =
          some (vmStepSpecAux (code.drop (i + 1)) (BitVec.ofNat 64 i + 1#64) acc') := by
      intro acc' cont hc hd
      dsimp only [vm_stepHighLoopBlk3]
      have hinc : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
      rw [hinc]
      by_cases hlast : k' = 0
      · subst hlast
        have heq : code.length = i + 1 := by omega
        have hcmp : (BitVec.ofNat 64 code.length == BitVec.ofNat 64 (i + 1)) = true := by
          rw [heq]; simp
        simp only [hcmp, ↓reduceIte, Option.bind_some, hd]
        have hnil : code.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hnil]; rfl
      · have hne : (BitVec.ofNat 64 code.length == BitVec.ofNat 64 (i + 1)) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,
            Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)] at this
          omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.bind_some, hc]
        exact ih (i + 1) acc' (by omega) (by omega)
    have hcodeLt : (code[i]).toNat < 256 := (code[i]).isLt
    by_cases hgt : 0x9#32 < (code[i]).zeroExtend 32
    · simp only [hgt, ↓reduceIte]
      have hgtNat : 9 < (code[i]).toNat := by
        have hlt := (BitVec.lt_def (x := 0x9#32) (y := (code[i]).zeroExtend 32)).mp hgt
        simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by omega : (code[i]).toNat < 2 ^ 32)] at hlt
        omega
      have hop : vmStepOp code[i] (BitVec.ofNat 64 i) acc = some (acc + BitVec.ofNat 64 i) := by
        unfold vmStepOp
        rcases hci : (code[i]).toNat with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> first | omega | rfl
      dsimp only [vmStepSpecAux]
      rw [hop]
      dsimp only [vm_stepHighLoopBlk14]
      exact hstep3 (acc + BitVec.ofNat 64 i) _ (fun _ => rfl) (fun _ => rfl)
    · simp only [hgt, ↓reduceIte]
      have hleNat : (code[i]).toNat ≤ 9 := by
        have hnlt : ¬ (9 < (code[i]).toNat) := by
          intro hlt
          apply hgt
          rw [BitVec.lt_def]
          simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (by omega : (code[i]).toNat < 2 ^ 32)]
          omega
        omega
      dsimp only [vm_stepHighLoopBlk5]
      have hze : (code[i]).zeroExtend 64 = BitVec.ofNat 64 (code[i]).toNat := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : (code[i]).toNat < 2 ^ 64)]
      rw [hze]
      dsimp only [vmStepSpecAux, vmStepOp]
      generalize (code[i]).toNat = m at hleNat ⊢
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
      · -- case 0: acc + 1
        rw [readMemRegions_second_byte codePtr roAddr code switch_demo_vm_stepAtom.bytes [] 0
          (by decide) (by decide) (hnoOv 0 (by omega))]
        exact hstep3 (acc + 1#64) _ (fun _ => rfl) (fun _ => rfl)
      · -- case 1: acc - 3
        rw [readMemRegions_second_byte codePtr roAddr code switch_demo_vm_stepAtom.bytes [] 1
          (by decide) (by decide) (hnoOv 1 (by omega))]
        exact hstep3 (acc - 3#64) _ (fun _ => rfl) (fun _ => rfl)
      · -- case 2: acc * 5
        rw [readMemRegions_second_byte codePtr roAddr code switch_demo_vm_stepAtom.bytes [] 2
          (by decide) (by decide) (hnoOv 2 (by omega))]
        rw [← vm_arm2_arith acc]
        exact hstep3 (acc + (acc <<< 2)) _ (fun _ => rfl) (fun _ => rfl)
      · -- case 3: acc ^^^ 0x55
        rw [readMemRegions_second_byte codePtr roAddr code switch_demo_vm_stepAtom.bytes [] 3
          (by decide) (by decide) (hnoOv 3 (by omega))]
        exact hstep3 (acc ^^^ 0x55#64) _ (fun _ => rfl) (fun _ => rfl)
      · -- case 4: (acc <<< 1) ||| (acc >>> 63)
        rw [readMemRegions_second_byte codePtr roAddr code switch_demo_vm_stepAtom.bytes [] 4
          (by decide) (by decide) (hnoOv 4 (by omega))]
        rw [← vm_arm4_rotl1 acc]
        exact hstep3 (((acc ++ acc) >>> 63).truncate 64) _ (fun _ => rfl) (fun _ => rfl)
      · -- case 5: (acc >>> 2) + 11
        rw [readMemRegions_second_byte codePtr roAddr code switch_demo_vm_stepAtom.bytes [] 5
          (by decide) (by decide) (hnoOv 5 (by omega))]
        exact hstep3 ((acc >>> 2) + 11#64) _ (fun _ => rfl) (fun _ => rfl)
      · -- case 6: acc &&& 0xffff
        rw [readMemRegions_second_byte codePtr roAddr code switch_demo_vm_stepAtom.bytes [] 6
          (by decide) (by decide) (hnoOv 6 (by omega))]
        exact hstep3 (acc &&& 0xffff#64) _ (fun _ => rfl) (fun _ => rfl)
      · -- case 7: acc ||| 0x100
        rw [readMemRegions_second_byte codePtr roAddr code switch_demo_vm_stepAtom.bytes [] 7
          (by decide) (by decide) (hnoOv 7 (by omega))]
        exact hstep3 (acc ||| 0x100#64) _ (fun _ => rfl) (fun _ => rfl)
      · -- case 8: ~~~acc + 7
        rw [readMemRegions_second_byte codePtr roAddr code switch_demo_vm_stepAtom.bytes [] 8
          (by decide) (by decide) (hnoOv 8 (by omega))]
        rw [← vm_arm8_not_add7 acc]
        exact hstep3 (6#64 - acc) _ (fun _ => rfl) (fun _ => rfl)
      · -- case 9: halt & return acc
        rw [readMemRegions_second_byte codePtr roAddr code switch_demo_vm_stepAtom.bytes [] 9
          (by decide) (by decide) (hnoOv 9 (by omega))]
        rfl
      · omega

private theorem vmStepHighFuel_spec (symAddr : SymId → BitVec 64) (codePtr roAddr : BitVec 64)
    (hsym : symAddr 0 = roAddr) (code : List (BitVec 8)) (acc : BitVec 64)
    (hlen : code.length < 2 ^ 64)
    (hnoOv : ∀ off : Nat, off < 10 →
      ¬ ((roAddr + BitVec.ofNat 64 off - codePtr).toNat + 1 ≤ code.length)) :
    vm_stepHighFuel symAddr [(codePtr, code), (roAddr, switch_demo_vm_stepAtom.bytes)]
      (code.length * 4 + 3) codePtr (BitVec.ofNat 64 code.length) acc =
      some (vmStepSpec code acc) := by
  dsimp only [vm_stepHighFuel, vm_stepHighFuelBlk0]
  cases code with
  | nil =>
    dsimp only [List.length_nil, vmStepSpec, vmStepSpecAux]
    simp only [beq_self_eq_true, ↓reduceIte]
    rfl
  | cons b tl =>
    have hpos : 0 < (b :: tl).length := Nat.succ_pos _
    have hne : (BitVec.ofNat 64 (b :: tl).length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen] at this
      change (b :: tl).length = 0 at this
      omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    dsimp only [vm_stepHighFuelBlk1]
    rw [hsym, show roAddr + BitVec.ofInt 64 0 = roAddr by bv_omega]
    have hloop := vmStepHighLoop_spec symAddr codePtr roAddr (b :: tl) hlen hnoOv
      (b :: tl).length 0 acc hpos (by omega)
    have hloop' :
        vm_stepHighLoop symAddr [(codePtr, b :: tl), (roAddr, switch_demo_vm_stepAtom.bytes)]
          (b :: tl).length
          (codePtr, 0#64, acc, roAddr, BitVec.ofNat 64 (b :: tl).length,
            (0x55#32).zeroExtend 64, (0x6#32).zeroExtend 64) =
          some (vmStepSpec (b :: tl) acc) := by
      simpa [vmStepSpec] using hloop
    obtain ⟨fuel', hge, heq⟩ :=
      vm_stepHighLoop_eq symAddr [(codePtr, b :: tl), (roAddr, switch_demo_vm_stepAtom.bytes)]
        hloop' (fuel := (b :: tl).length * 4 + 1) (by omega)
    rw [heq]
    obtain ⟨f, rfl⟩ : ∃ f, fuel' = f + 1 := ⟨fuel' - 1, by omega⟩
    rfl

/-- End-to-end `AtomSep.AbiCallOk` for real Clang `-O2` cyclic 10-arm bytecode VM `vm_step`
    (LICM-hoisted `.rodata.vm_step` base, negative `ADR` offset, early return on opcode `9`,
    arbitrary bytecode buffer `code : List (BitVec 8)`). -/
public theorem vm_step_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (code : List (BitVec 8))
    (hctxCode : ctx ⊢ CodeAtomLoaded vm_stepAtom pl)
    (hctxRo : ctx ⊢ RODataAtomLoaded switch_demo_vm_stepAtom pl) :
    AbiCallOk onExit (pl.atomAddr vm_stepAtom.id) ctx (vmStepAbiSpec code) := by
  let roAddr := pl.atomAddr switch_demo_vm_stepAtomId
  let preP : MachineRegs → Prop := fun rb =>
    rb.x1 = BitVec.ofNat 64 code.length ∧
    code.length < 2 ^ 64 ∧
    (∀ off : Nat, off < 10 →
      ¬ ((roAddr + BitVec.ofNat 64 off - rb.x0).toNat + 1 ≤ code.length))
  have hbase := liftFnAtom_pure_sound (onExit := onExit)
    vm_stepAtom vm_stepMachCFG vm_stepHints vm_stepIR 3
    preP
    (fun rb => [(rb.x0, .full, code), (roAddr, .discarded, switch_demo_vm_stepAtom.bytes)])
    (fun rb => vmStepSpec code rb.x2)
    (fun _ => code.length * 4 + 3)
    hctxCode vm_step_decompiled vm_step_all64 rfl rfl rfl {}
    (fun rb ⟨hx1, hlen, hnoOv⟩ => by
      rw [show readCallArgVals rb 3 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] from rfl, hx1]
      apply vm_stepPureFuel_eq_some
      rw [← vm_stepHigh_eq_pure]
      exact vmStepHighFuel_spec (symAddrOfSigs pl vm_stepMachCFG.symSigs) rb.x0 roAddr
        (by
          change pl.atomAddr switch_demo_vm_stepAtomId + BitVec.ofNat 64 0 = roAddr
          dsimp only [roAddr]; bv_omega)
        code rb.x2 hlen hnoOv)
  refine abiCallOk_conseq_ctx (Nat.le_refl 0) (fun rb => ?_) (fun rb rb' => ?_) hbase
  · dsimp only [vmStepAbiSpec, pureAbiSpec, regionsOwn, preP]
    have hfront :
        (ctx ∗ ⌜rb.x1 = BitVec.ofNat 64 code.length⌝ ∗ ptsTo rb.x0 .full code) =
          (⌜rb.x1 = BitVec.ofNat 64 code.length⌝ ∗ ctx ∗ ptsTo rb.x0 .full code) := by sep_perm
    rw [hfront]
    apply pure_sepConj_elim_left; intro hx1
    have hro :
        (ctx ∗ ptsTo rb.x0 .full code) ⊢
          (ptsTo rb.x0 .full code ∗ ptsTo roAddr .discarded switch_demo_vm_stepAtom.bytes) :=
      Entails.trans (sepConj_mono_left _ (Entails.trans hctxRo roDataAtomLoaded_noRelocs)) (by sep_perm)
    refine Entails.trans hro ?_
    have hlenEnt :
        (ptsTo rb.x0 .full code ∗ ptsTo roAddr .discarded switch_demo_vm_stepAtom.bytes) ⊢
          ⌜code.length < 2 ^ 64⌝ := by
      cases code with
      | nil => exact pure_intro (by decide)
      | cons b tl =>
        refine Entails.trans (sepConj_elim_left _ _) ?_
        refine Entails.trans (ptsTo_va_bound (by simp)) (pure_elim fun h => pure_intro ?_)
        have hlim : USER_VA_LIMIT < 2 ^ 64 := by decide
        omega
    have hnoOvEnt :
        (ptsTo rb.x0 .full code ∗ ptsTo roAddr .discarded switch_demo_vm_stepAtom.bytes) ⊢
          ⌜∀ off : Nat, off < 10 →
            ¬ ((roAddr + BitVec.ofNat 64 off - rb.x0).toNat + 1 ≤ code.length)⌝ := by
      refine Entails.trans (sepConj_mono_left _ (ptsTo_to_rwBytesOwn rb.x0 code)) ?_
      refine Entails.trans
        (rwBytesOwn_ptsTo_noOverlap rb.x0 (code.map some) roAddr .discarded switch_demo_vm_stepAtom.bytes) ?_
      exact pure_elim fun h => pure_intro fun off hoff => by
        have := h off 1 (by omega) (by change off + 1 ≤ 10; omega)
        simpa only [List.length_map] using this
    refine Entails.trans (assert_pure_left hlenEnt) ?_
    apply pure_sepConj_elim_left; intro hlen
    refine Entails.trans (assert_pure_left hnoOvEnt) ?_
    apply pure_sepConj_elim_left; intro hnoOv
    exact pure_sepConj_intro_left ⟨hx1, hlen, hnoOv⟩ (by sep_perm)
  · dsimp only [vmStepAbiSpec, pureAbiSpec, regionsOwn]
    have hperm :
        (⌜rb'.x0 = vmStepSpec code rb.x2⌝ ∗
          (ptsTo rb.x0 .full code ∗ ptsTo roAddr .discarded switch_demo_vm_stepAtom.bytes ∗ emp)) =
          ((⌜rb'.x0 = vmStepSpec code rb.x2⌝ ∗ ptsTo rb.x0 .full code) ∗
            (ptsTo roAddr .discarded switch_demo_vm_stepAtom.bytes ∗ emp)) := by sep_perm
    rw [hperm]
    exact sepConj_elim_left _ _

/-! ## 6. Strict 3-Axiom Soundness Pins -/

/-- info: 'VDec.Testing.JumpTable.dispatch_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dispatch_abiCallOk

/-- info: 'VDec.Testing.JumpTable.vm_step_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vm_step_abiCallOk

end VDec.Testing.JumpTable
