/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.Lift.LeafSound
import ProofLib.VDec.IR.Loop
import ProofLib.VDec.IR.SimdLib
import ProofLib.VDec.IR.Tactics

/-!
# Positive & Negative Regression Tests for the Full-Function Lifter (`ProofLib.Testing.VDec.FnLiftTests`)

Verifies via `by decide +kernel` that `FrameLayout.checkValid` and `liftFn` accept valid
prologues/epilogues/calls/fallthroughs and reject unsound layouts, unaligned SP updates,
unrestored callee-saved registers, and post-call clobbered register reads.
-/

public section

set_option autoImplicit false

namespace VDec.Testing

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift

private def validFrame32 : FrameLayout := {
  frameSize := 32
  maxCalleeStack := 64
  regions := [
    .alloca 0 0 16,
    .slot 0 16 8,
    .slot 1 24 8
  ]
}

/-- Valid total partition `[0..16) alloca, [16..24) slot 0, [24..32) slot 1`. -/
private theorem validFrame32_ok : validFrame32.checkValid = true := by decide +kernel

/-- Rejects frame with a gap (`[0..16)` then `[24..32)`). -/
private theorem gapFrame_rejected :
    ({ frameSize := 32, maxCalleeStack := 0,
       regions := [.alloca 0 0 16, .slot 0 24 8] } : FrameLayout).checkValid = false := by
  decide +kernel

/-- Rejects frame whose size is not 16-byte aligned. -/
private theorem unalignedFrame_rejected :
    ({ frameSize := 24, maxCalleeStack := 0,
       regions := [.alloca 0 0 16, .slot 0 16 8] } : FrameLayout).checkValid = false := by
  decide +kernel

/-- Rejects overlapping regions. -/
private theorem overlapFrame_rejected :
    ({ frameSize := 32, maxCalleeStack := 0,
       regions := [.alloca 0 0 24, .slot 0 16 8] } : FrameLayout).checkValid = false := by
  decide +kernel

private def allCalleeSymLocs : List (Loc × SymVal) :=
  CalleeReg.all.map (fun c => (.gpr c.toIdx, .savedCallee c))

/-- Valid pre-index `stp x29, x30, [sp, #-16]!` + `bl foo` + `ldp x29, x30, [sp], #16` + `ret`. -/
private def callSaveRestoreCfg : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "callee" false, 1, 1)]
  blocks := [
    { startOff := 0
      insts := [
        { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
        { inst := .bl 0#64, reloc := .call26 0 (.sym "callee" false) 1 1 },
        { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def callSaveRestoreHints : FnHints := {
  layout := { frameSize := 16, maxCalleeStack := 64, regions := [.slot 0 0 8, .slot 1 8 8] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private theorem callSaveRestore_lifts : (liftFn callSaveRestoreCfg callSaveRestoreHints).isSome = true := by
  decide +kernel

/-- Negative test: forgetting to restore `x29`/`x30` before `ret` MUST fail lifting. -/
private def unrestoredCalleeCfg : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "callee" false, 1, 1)]
  blocks := [
    { startOff := 0
      insts := [
        { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
        { inst := .bl 0#64, reloc := .call26 0 (.sym "callee" false) 1 1 },
        { inst := .addSubImm .W64 .ADD .sp .sp 16#12 false }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private theorem unrestoredCallee_rejected :
    (liftFn unrestoredCalleeCfg callSaveRestoreHints).isNone = true := by
  decide +kernel

/-- Negative test: reading a caller-saved register (`x9`) after `bl` MUST fail lifting. -/
private def readClobberedAfterCallCfg : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "callee" false, 1, 0)]
  blocks := [
    { startOff := 0
      insts := [
        { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
        { inst := .moveWide .W64 .MOVZ (.gpr 9#5) 42#16 0 },
        { inst := .bl 0#64, reloc := .call26 0 (.sym "callee" false) 1 0 },
        { inst := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 9#5) .LSL 0 },
        { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private theorem readClobberedAfterCall_rejected :
    (liftFn readClobberedAfterCallCfg callSaveRestoreHints).isNone = true := by
  decide +kernel

/-- Negative test: unaligned SP adjustment (`sub sp, sp, #8`) MUST fail lifting. -/
private def unalignedSpCfg : FnMachCFG := {
  entry := 0
  blocks := [
    { startOff := 0
      insts := [
        { inst := .addSubImm .W64 .SUB .sp .sp 8#12 false },
        { inst := .addSubImm .W64 .ADD .sp .sp 8#12 false }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private theorem unalignedSp_rejected :
    (liftFn unalignedSpCfg callSaveRestoreHints).isNone = true := by
  decide +kernel

/-- Negative test: returning with `spOff ≠ 0` (leaked stack frame) MUST fail lifting. -/
private def leakedFrameCfg : FnMachCFG := {
  entry := 0
  blocks := [
    { startOff := 0
      insts := [
        { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
        { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0#64) }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private theorem leakedFrame_rejected :
    (liftFn leakedFrameCfg callSaveRestoreHints).isNone = true := by
  decide +kernel

/-- Positive test: fallthrough block (`term := none`) transfers symbolic/SSA state cleanly. -/
private def fallthroughCfg : FnMachCFG := {
  entry := 0
  blocks := [
    { startOff := 0
      insts := [{ inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false }]
      term := none },
    { startOff := 4
      insts := []
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def fallthroughHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [
    { spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)] },
    { spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)] }
  ]
  retRegs := [(.gpr 0#5, .i64)]
}

private theorem fallthrough_lifts : (liftFn fallthroughCfg fallthroughHints).isSome = true := by
  decide +kernel

/-- Positive test: extended ALU (`mul`, `lsr`, `rbit`, `clz`), general non-private
    `ldp`/`stp`, and caller-saved NEON (`movi`, `dup`, `ldr d`, `cmeq`, `cmlt #0`, `umaxv`, `fmov`). -/
private def simdPairAluCfg : FnMachCFG := {
  entry := 0
  blocks := [
    { startOff := 0
      insts := [
        -- ldp x9, x8, [x0]
        { inst := .ldp .W64 false (.gpr 9#5) (.gpr 8#5) (.Offset (.gpr 0#5) 0#64) },
        -- mul x10, x9, x8
        { inst := .dataProc3 .W64 .MADD (.gpr 10#5) (.gpr 9#5) (.gpr 8#5) .xzr },
        -- lsr x10, x10, #57 (UBFM immr=57 imms=63)
        { inst := .bitfield .W64 .UBFM (.gpr 10#5) (.gpr 10#5) 57 63 },
        -- rbit x11, x10 ; clz x11, x11
        { inst := .dataProc1 .W64 .RBIT (.gpr 11#5) (.gpr 10#5) },
        { inst := .dataProc1 .W64 .CLZ (.gpr 11#5) (.gpr 11#5) },
        -- movi v1.2d, #0xffffffffffffffff ; dup v0.8b, w10 ; ldr d2, [x0, x11]
        { inst := .simdImmShift true true 0#4 7#3 28#5 31#5 1#5 },
        { inst := .simdInsDup false false 1#5 1#4 10#5 0#5 },
        { inst := .ldrSimd .D64 2#5 (.RegOffset (.gpr 0#5) (.gpr 11#5) .UXTX 0) },
        -- cmeq v3.8b, v2.8b, v0.8b ; cmlt v4.8b, v2.8b, #0 ; umaxv b2, v3.8b
        { inst := .simdThreeSame false true 0#2 0#5 17#5 2#5 3#5 },
        { inst := .simdTwoRegMisc false false 0#2 10#5 2#5 4#5 },
        { inst := .simdAcrossLanes false true 0#2 10#5 3#5 2#5 },
        -- fmov x0, d3 ; fmov w1, s2 ; fmov d5, x11
        { inst := .fmovGprVec true 1#2 0#2 6#3 3#5 0#5 },
        { inst := .fmovGprVec false 0#2 0#2 6#3 2#5 1#5 },
        { inst := .fmovGprVec true 1#2 0#2 7#3 11#5 5#5 },
        -- stp x0, x1, [x2]
        { inst := .stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset (.gpr 2#5) 0#64) }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def simdPairAluHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs,
                 ssaLocs := [(.gpr 0#5, .i64), (.gpr 2#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)]
}

private theorem simdPairAlu_lifts :
    (liftFn simdPairAluCfg simdPairAluHints).isSome = true := by
  decide +kernel

/-- Negative test: writing to callee-saved SIMD register `v8` MUST fail lifting. -/
private def writeCalleeVregCfg : FnMachCFG := {
  entry := 0
  blocks := [
    { startOff := 0
      insts := [{ inst := .simdImmShift true true 0#4 7#3 28#5 31#5 8#5 }]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private theorem writeCalleeVreg_rejected :
    (liftFn writeCalleeVregCfg fallthroughHints).isNone = true := by
  decide +kernel

/-- Negative test: reading a caller-saved SIMD register (`v2`) across `bl` MUST fail lifting. -/
private def readClobberedVregAfterCallCfg : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "callee" false, 1, 0)]
  blocks := [
    { startOff := 0
      insts := [
        { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
        { inst := .simdImmShift true true 0#4 7#3 28#5 31#5 2#5 },
        { inst := .bl 0#64, reloc := .call26 0 (.sym "callee" false) 1 0 },
        { inst := .fmovGprVec true 1#2 0#2 6#3 2#5 0#5 },
        { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private theorem readClobberedVregAfterCall_rejected :
    (liftFn readClobberedVregAfterCallCfg callSaveRestoreHints).isNone = true := by
  decide +kernel

/-! ## Tests for `TargetRef` `.atom` Calls, 2-Word `.adrpAdd`, and Extended ALU / Memory Lifting -/

/-- Positive test: `.call26` targeting a local `.atom` relocation site checks and lifts cleanly. -/
private def atomCallAtom : CodeAtom := {
  id := ⟨"test", 1⟩
  debugName := "atom_caller"
  align := 4
  bytes := leBytes32 0x94000000#32 ++ leBytes32 0xd65f03c0#32
  relocs := [{ offset := 0, kind := .call26, target := .atom ⟨"test", 7⟩ 0, addend := 0 }]
}

private def atomCallCfg : FnMachCFG := {
  entry := 0
  symSigs := [(.atom ⟨"test", 7⟩ 0, 1, 1)]
  blocks := [
    { startOff := 0
      insts := [{ inst := .bl 0#64, reloc := .call26 0 (.atom ⟨"test", 7⟩ 0) 1 1 }]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private theorem atomCall_checkMach_ok : checkFnMachAtom atomCallAtom atomCallCfg = true := by
  decide +kernel

private theorem atomCall_checkBlockBytes_ok :
    checkFnMachBlockBytes atomCallAtom.relocs atomCallAtom.bytes atomCallCfg.blocks[0] = true := by
  decide +kernel

/-- Negative test: mismatched `.atom` target ID is rejected by `checkFnMachAtom`. -/
private theorem atomCall_wrongTarget_rejected :
    checkFnMachAtom atomCallAtom
      { atomCallCfg with
        symSigs := [(.atom ⟨"test", 8⟩ 0, 1, 1)]
        blocks := [{ startOff := 0
                     insts := [{ inst := .bl 0#64, reloc := .call26 0 (.atom ⟨"test", 8⟩ 0) 1 1 }]
                     term := some { inst := .ret (.gpr 30#5) } }] } = false := by
  decide +kernel

/-- Positive test: 2-word `.adrpAdd` (`ADRP x0, sym+16; ADD x0, x0, :lo12:(sym+16); RET`)
    advances the block offset by 8 bytes, checks via both `checkFnMachAtom` and `checkFnMachBlockBytes`,
    and lifts to `PureOp.symAddr 0 16`. -/
private def adrpAddAtom : CodeAtom := {
  id := ⟨"test", 2⟩
  debugName := "adrp_add_fn"
  align := 4
  bytes := leBytes32 0x90000000#32 ++ leBytes32 0x91000000#32 ++ leBytes32 0xd65f03c0#32
  relocs := [
    { offset := 0, kind := .adrpHi21, target := .atom ⟨"test", 12⟩ 0, addend := 16 },
    { offset := 4, kind := .addLo12, target := .atom ⟨"test", 12⟩ 0, addend := 16 }
  ]
}

private def adrpAddCfg : FnMachCFG := {
  entry := 0
  symSigs := [(.atom ⟨"test", 12⟩ 0, 0, 0)]
  blocks := [
    { startOff := 0
      insts := [{ inst := .nop, reloc := .adrpAdd 0 (.atom ⟨"test", 12⟩ 0) 16 (.gpr 0#5) }]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def adrpAddHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private theorem adrpAdd_checkMach_ok : checkFnMachAtom adrpAddAtom adrpAddCfg = true := by
  decide +kernel

private theorem adrpAdd_checkBlockBytes_ok :
    checkFnMachBlockBytes adrpAddAtom.relocs adrpAddAtom.bytes adrpAddCfg.blocks[0] = true := by
  decide +kernel

private theorem adrpAdd_lifts_exact :
    liftFn adrpAddCfg adrpAddHints = some {
      name := ""
      entry := 0
      params := []
      retTys := [.i64]
      allocas := []
      blocks := [{
        params := []
        ops := [.pure (.symAddr 0 16) []]
        term := .ret [0]
      }]
    } := by
  decide +kernel

/-- Negative test: `.adrpAdd` with mismatched destination register is rejected by `checkFnMachAtom`. -/
private theorem adrpAdd_wrongRd_rejected :
    checkFnMachAtom adrpAddAtom
      { adrpAddCfg with
        blocks := [{ startOff := 0
                     insts := [{ inst := .nop, reloc := .adrpAdd 0 (.atom ⟨"test", 12⟩ 0) 16 (.gpr 1#5) }]
                     term := some { inst := .ret (.gpr 30#5) } }] } = false := by
  decide +kernel

/-- Negative test: `.adrpAdd` targeting `.sp` is rejected by `liftFn`. -/
private theorem adrpAdd_sp_rejected :
    (liftFn
      { adrpAddCfg with
        blocks := [{ startOff := 0
                     insts := [{ inst := .nop, reloc := .adrpAdd 0 (.atom ⟨"test", 12⟩ 0) 16 .sp }]
                     term := some { inst := .ret (.gpr 30#5) } }] }
      adrpAddHints).isNone = true := by
  decide +kernel

/-- Positive test: `addSubExt .UXTW`, `dataProc2 .LSLV`, `ubfx`, `RegOffset .UXTW`, and `ldp .W32`. -/
private def extAluMemCfg : FnMachCFG := {
  entry := 0
  blocks := [
    { startOff := 0
      insts := [
        -- add x2, x0, w1, uxtw #2
        { inst := .addSubExt .W64 .ADD (.gpr 2#5) (.gpr 0#5) (.gpr 1#5) .UXTW 2 },
        -- add x3, x0, w1, uxtw #0
        { inst := .addSubExt .W64 .ADD (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) .UXTW 0 },
        -- lsl w4, w1, w1
        { inst := .dataProc2 .W32 .LSLV (.gpr 4#5) (.gpr 1#5) (.gpr 1#5) },
        -- ubfx w5, w4, #4, #8 (immr=4, imms=11)
        { inst := .bitfield .W32 .UBFM (.gpr 5#5) (.gpr 4#5) 4 11 },
        -- ubfx w6, w5, #0, #8 (immr=0, imms=7)
        { inst := .bitfield .W32 .UBFM (.gpr 6#5) (.gpr 5#5) 0 7 },
        -- ldr w7, [x2, w6, uxtw #2]
        { inst := .ldr .W32 .W32 false (.gpr 7#5) (.RegOffset (.gpr 2#5) (.gpr 6#5) .UXTW 2) },
        -- ldr w8, [x3, w7, uxtw #0]
        { inst := .ldr .W32 .W32 false (.gpr 8#5) (.RegOffset (.gpr 3#5) (.gpr 7#5) .UXTW 0) },
        -- ldp w9, w10, [x0, #8]
        { inst := .ldp .W32 false (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 0#5) 8#64) },
        -- add w0, w9, w10
        { inst := .addSubShift .W32 .ADD (.gpr 0#5) (.gpr 9#5) (.gpr 10#5) .LSL 0 }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def extAluMemHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs,
                 ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private theorem extAluMem_lifts : (liftFn extAluMemCfg extAluMemHints).isSome = true := by
  decide +kernel

/-- Positive test: `ldp .W32` emits exact single 8-byte load + 32-bit low/high extraction ops. -/
private def ldp32ExactCfg : FnMachCFG := {
  entry := 0
  blocks := [
    { startOff := 0
      insts := [{ inst := .ldp .W32 false (.gpr 1#5) (.gpr 2#5) (.Offset (.gpr 0#5) 0#64) }]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def ldp32ExactHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)] }]
  retRegs := [(.gpr 1#5, .i64)]
}

private theorem ldp32Exact_lifts :
    liftFn ldp32ExactCfg ldp32ExactHints = some {
      name := ""
      entry := 0
      params := [.i64]
      retTys := [.i64]
      allocas := []
      blocks := [{
        params := [.i64]
        ops := [
          .load .X64 false true 0,
          .pure .trunc64to32 [0],
          .pure (.lsr64Imm 32) [1],
          .pure .trunc64to32 [0],
          .pure .zext32to64 [2]
        ]
        term := .ret [0]
      }]
    } := by
  decide +kernel

/-- Negative tests for the 5 new instruction/addressing-mode extensions. -/
private theorem addSubExt_shift5_rejected :
    (liftFn
      { entry := 0
        blocks := [{ startOff := 0
                     insts := [{ inst := .addSubExt .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .UXTW 5 }]
                     term := some { inst := .ret (.gpr 30#5) } }] }
      extAluMemHints).isNone = true := by
  decide +kernel

private theorem dataProc2_w32_rorv_lifts :
    (liftFn
      { entry := 0
        blocks := [{ startOff := 0
                     insts := [{ inst := .dataProc2 .W32 .RORV (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) }]
                     term := some { inst := .ret (.gpr 30#5) } }] }
      extAluMemHints).isSome = true := by
  decide +kernel

private theorem ubfm_invalid_range_rejected :
    (liftFn
      { entry := 0
        blocks := [{ startOff := 0
                     insts := [{ inst := .bitfield .W32 .UBFM (.gpr 0#5) (.gpr 1#5) 32 5 }]
                     term := some { inst := .ret (.gpr 30#5) } }] }
      extAluMemHints).isNone = true := by
  decide +kernel

private theorem regOffset_uxtw_shift5_rejected :
    (liftFn
      { entry := 0
        blocks := [{ startOff := 0
                     insts := [{ inst := .ldr .W32 .W32 false (.gpr 0#5) (.RegOffset (.gpr 0#5) (.gpr 1#5) .UXTW 5) }]
                     term := some { inst := .ret (.gpr 30#5) } }] }
      extAluMemHints).isNone = true := by
  decide +kernel

private theorem ldp32_sameReg_rejected :
    (liftFn
      { entry := 0
        blocks := [{ startOff := 0
                     insts := [{ inst := .ldp .W32 false (.gpr 1#5) (.gpr 1#5) (.Offset (.gpr 0#5) 0#64) }]
                     term := some { inst := .ret (.gpr 30#5) } }] }
      extAluMemHints).isNone = true := by
  decide +kernel

private theorem ldp32_signed_rejected :
    (liftFn
      { entry := 0
        blocks := [{ startOff := 0
                     insts := [{ inst := .ldp .W32 true (.gpr 1#5) (.gpr 2#5) (.Offset (.gpr 0#5) 0#64) }]
                     term := some { inst := .ret (.gpr 30#5) } }] }
      extAluMemHints).isNone = true := by
  decide +kernel

/-! ## Tests for Indirect Call (`.blr` → `Op.callIndirect`) & Indirect Tail Call (`.tailBr` → `Term.tailCallIndirect`) -/

/-- Positive test: `stp x29, x30, [sp, #-16]!; blr x1; ldp x29, x30, [sp], #16; ret` checks via both
    `checkFnMachAtom` and `checkFnMachBlockBytes`, and lifts to exact `Op.callIndirect`. -/
private def blrCallAtom : CodeAtom := {
  id := ⟨"test", 20⟩
  debugName := "blr_caller"
  align := 4
  bytes :=
    leBytes32 0xa9bf7bfd#32 ++ -- stp x29, x30, [sp, #-16]!
    leBytes32 0xd63f0020#32 ++ -- blr x1
    leBytes32 0xa8c17bfd#32 ++ -- ldp x29, x30, [sp], #16
    leBytes32 0xd65f03c0#32    -- ret
  relocs := []
}

private def blrCallCfg : FnMachCFG := {
  entry := 0
  blocks := [
    { startOff := 0
      insts := [
        { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
        { inst := .blr (.gpr 1#5), reloc := .blr 1 1 },
        { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def blrCallHints : FnHints := {
  layout := { frameSize := 16, maxCalleeStack := 64, regions := [.slot 0 0 8, .slot 1 8 8] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs,
                 ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private theorem blrCall_checkMach_ok : checkFnMachAtom blrCallAtom blrCallCfg = true := by
  decide +kernel

private theorem blrCall_checkBlockBytes_ok :
    checkFnMachBlockBytes blrCallAtom.relocs blrCallAtom.bytes blrCallCfg.blocks[0] = true := by
  decide +kernel

private theorem blrCall_lifts_exact :
    liftFn blrCallCfg blrCallHints = some {
      name := ""
      entry := 0
      params := [.i64, .i64]
      retTys := [.i64]
      allocas := []
      blocks := [{
        params := [.i64, .i64]
        ops := [.callIndirect 0 [1] 1]
        term := .ret [0]
      }]
    } := by
  decide +kernel

/-- Positive test: `.blr` with `retCount = 2` binds both `x0` and `x1`. -/
private def blrRet2Cfg : FnMachCFG := {
  entry := 0
  blocks := [
    { startOff := 0
      insts := [
        { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
        { inst := .blr (.gpr 1#5), reloc := .blr 1 2 },
        { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private theorem blrRet2_lifts_exact :
    liftFn blrRet2Cfg { blrCallHints with retRegs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)] } = some {
      name := ""
      entry := 0
      params := [.i64, .i64]
      retTys := [.i64, .i64]
      allocas := []
      blocks := [{
        params := [.i64, .i64]
        ops := [.callIndirect 0 [1] 2]
        term := .ret [1, 0]
      }]
    } := by
  decide +kernel

/-- Negative test: `.blr` with `argCount > 8` is rejected by both `checkFnMachAtom` and `liftFn`. -/
private theorem blr_argCount9_rejected :
    checkFnMachAtom blrCallAtom
      { blrCallCfg with
        blocks := [{ startOff := 0
                     insts := [
                       { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
                       { inst := .blr (.gpr 1#5), reloc := .blr 9 1 },
                       { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
                     ]
                     term := some { inst := .ret (.gpr 30#5) } }] } = false ∧
    (liftFn
      { blrCallCfg with
        blocks := [{ startOff := 0
                     insts := [
                       { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
                       { inst := .blr (.gpr 1#5), reloc := .blr 9 1 },
                       { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
                     ]
                     term := some { inst := .ret (.gpr 30#5) } }] }
      blrCallHints).isNone = true := by
  decide +kernel

/-- Negative test: `.blr` with `retCount > 2` is rejected by both `checkFnMachAtom` and `liftFn`. -/
private theorem blr_retCount3_rejected :
    checkFnMachAtom blrCallAtom
      { blrCallCfg with
        blocks := [{ startOff := 0
                     insts := [
                       { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
                       { inst := .blr (.gpr 1#5), reloc := .blr 1 3 },
                       { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
                     ]
                     term := some { inst := .ret (.gpr 30#5) } }] } = false ∧
    (liftFn
      { blrCallCfg with
        blocks := [{ startOff := 0
                     insts := [
                       { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
                       { inst := .blr (.gpr 1#5), reloc := .blr 1 3 },
                       { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
                     ]
                     term := some { inst := .ret (.gpr 30#5) } }] }
      blrCallHints).isNone = true := by
  decide +kernel

/-- Negative test: `.blr` reloc on a non-`.blr` instruction is rejected by `liftFn`. -/
private theorem blr_nonBlrInst_rejected :
    (liftFn
      { blrCallCfg with
        blocks := [{ startOff := 0
                     insts := [
                       { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
                       { inst := .nop, reloc := .blr 1 1 },
                       { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
                     ]
                     term := some { inst := .ret (.gpr 30#5) } }] }
      blrCallHints).isNone = true := by
  decide +kernel

/-- Negative test: reading a caller-saved register (`x9`) across `.blr` MUST fail lifting. -/
private theorem blr_readClobbered_rejected :
    (liftFn
      { entry := 0
        blocks := [{ startOff := 0
                     insts := [
                       { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
                       { inst := .moveWide .W64 .MOVZ (.gpr 9#5) 7#16 0 },
                       { inst := .blr (.gpr 1#5), reloc := .blr 1 0 },
                       { inst := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 9#5) .LSL 0 },
                       { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
                     ]
                     term := some { inst := .ret (.gpr 30#5) } }] }
      blrCallHints).isNone = true := by
  decide +kernel

/-- Positive test: indirect tail call `br x2` (`RelocExpect.tailBr`) checks via both
    `checkFnMachAtom` and `checkFnMachBlockBytes`, and lifts to exact `Term.tailCallIndirect`. -/
private def tailBrAtom : CodeAtom := {
  id := ⟨"test", 21⟩
  debugName := "tail_br_dispatch"
  align := 4
  bytes := leBytes32 0xd61f0040#32 -- br x2
  relocs := []
}

private def tailBrCfg : FnMachCFG := {
  entry := 0
  blocks := [
    { startOff := 0
      insts := []
      term := some { inst := .br (.gpr 2#5), reloc := .tailBr 2 } }
  ]
}

private def tailBrHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 64, regions := [] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs,
                 ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private theorem tailBr_checkMach_ok : checkFnMachAtom tailBrAtom tailBrCfg = true := by
  decide +kernel

private theorem tailBr_checkBlockBytes_ok :
    checkFnMachBlockBytes tailBrAtom.relocs tailBrAtom.bytes tailBrCfg.blocks[0] = true := by
  decide +kernel

private theorem tailBr_lifts_exact :
    liftFn tailBrCfg tailBrHints = some {
      name := ""
      entry := 0
      params := [.i64, .i64, .i64]
      retTys := [.i64]
      allocas := []
      blocks := [{
        params := [.i64, .i64, .i64]
        ops := []
        term := .tailCallIndirect 0 [2, 1]
      }]
    } := by
  decide +kernel

/-- Negative test: `.tailBr` with unrestored callee-saved register (`x19`) MUST fail lifting. -/
private theorem tailBr_unrestoredCallee_rejected :
    (liftFn
      { entry := 0
        blocks := [{ startOff := 0
                     insts := [{ inst := .moveWide .W64 .MOVZ (.gpr 19#5) 1#16 0 }]
                     term := some { inst := .br (.gpr 2#5), reloc := .tailBr 2 } }] }
      tailBrHints).isNone = true := by
  decide +kernel

/-- Negative test: `.tailBr` with non-zero `spOff` (leaked stack frame) MUST fail lifting. -/
private theorem tailBr_nonZeroSpOff_rejected :
    (liftFn
      { entry := 0
        blocks := [{ startOff := 0
                     insts := [
                       { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
                       { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0#64) }
                     ]
                     term := some { inst := .br (.gpr 1#5), reloc := .tailBr 1 } }] }
      blrCallHints).isNone = true := by
  decide +kernel

/-- Positive test: `.tailBr` with escaped stack allocas is supported by `liftFn`. -/
private theorem tailBr_withAlloca_accepted :
    (liftFn tailBrCfg
      { tailBrHints with
        layout := { frameSize := 16, maxCalleeStack := 64, regions := [.alloca 0 0 16] } }).isSome = true := by
  decide +kernel

/-- Negative test: `.tailBr` with `argCount > 8` is rejected by both `checkFnMachAtom` and `liftFn`. -/
private theorem tailBr_argCount9_rejected :
    checkFnMachAtom tailBrAtom
      { entry := 0
        blocks := [{ startOff := 0, insts := [],
                     term := some { inst := .br (.gpr 2#5), reloc := .tailBr 9 } }] } = false ∧
    (liftFn
      { entry := 0
        blocks := [{ startOff := 0, insts := [],
                     term := some { inst := .br (.gpr 2#5), reloc := .tailBr 9 } }] }
      tailBrHints).isNone = true := by
  decide +kernel

/-- End-to-end `liftFnAtom_abi_sound` smoke test for `.blr` (`Op.callIndirect` + `calleeAddrOk_abi`). -/
private def blrCallIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [{
    params := [.i64, .i64]
    ops := [.callIndirect 0 [1] 1]
    term := .ret [0]
  }]
}

private theorem blrCall_decompiled : checkFnDecompiled blrCallAtom blrCallCfg blrCallHints blrCallIR = true := by
  decide +kernel

private theorem blrCall_all64 : blrCallHints.allBlockIn64 = true := by decide +kernel

private theorem blrCall_e2e_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fnPtr : BitVec 64) (calleeSpec : AbiSpec)
    (honly : OnlyArgsRets 1 1 calleeSpec) (hstack : calleeSpec.stackNeed ≤ 64)
    (hcode : ctx ⊢ CodeAtomLoaded blrCallAtom pl)
    (hcallee : AbiCallOk onExit fnPtr ctx calleeSpec) :
    AbiCallOk onExit (pl.atomAddr blrCallAtom.id) ctx
      { stackNeed := 80
        pre := fun rb => ⌜rb.x1 = fnPtr⌝ ∗ calleeSpec.pre { x0 := rb.x0 }
        post := fun rb rb' => calleeSpec.post { x0 := rb.x0 } { x0 := rb'.x0 } } := by
  let callerSpec : AbiSpec :=
    { stackNeed := 80
      pre := fun rb => ⌜rb.x1 = fnPtr⌝ ∗ calleeSpec.pre { x0 := rb.x0 }
      post := fun rb rb' => calleeSpec.post { x0 := rb.x0 } { x0 := rb'.x0 } }
  let callees : CalleeEnv :=
    calleeEnvOfListWithAddr pl [] [] (fun tgt s => tgt = fnPtr ∧ s = abiCallSpecAddr 1 1 calleeSpec)
  refine liftFnAtom_abi_sound blrCallAtom blrCallCfg blrCallHints blrCallIR callees callerSpec 2 1
    hcode blrCall_decompiled blrCall_all64 rfl rfl rfl rfl {}
    (calleeAbiEnv_ofListWithAddr fun _ _ h => by cases h)
    (irFnOk_abi2 fun ab a0 a1 => irReaches_noAllocas rfl ?_)
    (by decide)
    (calleeAddrOk_abi fun tgt irSpec ⟨htgt, hsp⟩ =>
      ⟨1, 1, calleeSpec, by decide, by decide, hsp, honly, hstack, htgt ▸ hcallee⟩)
  exact IRReaches.pure_left fun hfn => by
    subst hfn
    refine IRReaches.step rfl ?_
    refine wpOps_callIndirect1 (R := emp) ⟨rfl, rfl⟩ ?_ ?_
    · rw [sepConj_emp]; exact Entails.rfl
    · intro v0; exact .nil (by rw [sepConj_emp]; exact Entails.rfl)

/-- Positive test: indirect `x8` `sret` call (`add x8, sp, #16; blr x1; ldr x0, [sp, #16]`)
    lifts `.blr 1 0 0#8 true` to `Op.callIndirect ... 0 true` with `[x8, x0]` arguments and proves
    end-to-end `AbiCallOk` via `abiCallSpecAddrSret` + `calleeAddrOk_abiSret` + `ir_call`. -/
private def blrSretCallAtom : CodeAtom := {
  id := ⟨"test", 22⟩
  debugName := "blr_sret_caller"
  align := 4
  bytes :=
    leBytes32 0xa9be7bfd#32 ++ -- stp x29, x30, [sp, #-32]!
    leBytes32 0x910043e8#32 ++ -- add x8, sp, #16
    leBytes32 0xd63f0020#32 ++ -- blr x1
    leBytes32 0xf9400be0#32 ++ -- ldr x0, [sp, #16]
    leBytes32 0xa8c27bfd#32 ++ -- ldp x29, x30, [sp], #32
    leBytes32 0xd65f03c0#32    -- ret
  relocs := []
}

private def blrSretCallCfg : FnMachCFG := {
  entry := 0
  blocks := [
    { startOff := 0
      insts := [
        { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-32))) },
        { inst := .addSubImm .W64 .ADD (.gpr 8#5) .sp 16#12 false },
        { inst := .blr (.gpr 1#5), reloc := .blr 1 0 0#8 true },
        { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 16#64) },
        { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64) }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def blrSretCallHints : FnHints := {
  layout := { frameSize := 32, maxCalleeStack := 64,
              regions := [.slot 0 0 8, .slot 1 8 8, .alloca 0 16 16] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs,
                 ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def blrSretCallIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64]
  allocas := [16]
  blocks := [{
    params := [.i64, .i64]
    ops := [
      .pure (.allocaAddr 0 0) [],
      .callIndirect 1 [0, 2] 0 true,
      .pure (.allocaAddr 0 0) [],
      .load .X64 false true 0
    ]
    term := .ret [0]
  }]
}

private theorem blrSretCall_decompiled :
    checkFnDecompiled blrSretCallAtom blrSretCallCfg blrSretCallHints blrSretCallIR = true := by
  decide +kernel

private theorem blrSretCall_all64 : blrSretCallHints.allBlockIn64 = true := by decide +kernel

private theorem blrSretCall_e2e_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fnPtr : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded blrSretCallAtom pl)
    (hcallee : AbiCallOk onExit fnPtr ctx
      { stackNeed := 64
        pre := fun rb => ptsToUninit rb.x8 16
        post := fun rb _ => ptsToU64 rb.x8 .full (rb.x0 + 42#64) ∗ ptsToUninit (rb.x8 + 8#64) 8 }) :
    AbiCallOk onExit (pl.atomAddr blrSretCallAtom.id) ctx
      { stackNeed := 96
        pre := fun rb => ⌜rb.x1 = fnPtr⌝
        post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 42#64⌝ } := by
  let calleeSpec : AbiSpec :=
    { stackNeed := 64
      pre := fun rb => ptsToUninit rb.x8 16
      post := fun rb _ => ptsToU64 rb.x8 .full (rb.x0 + 42#64) ∗ ptsToUninit (rb.x8 + 8#64) 8 }
  let callerSpec : AbiSpec :=
    { stackNeed := 96
      pre := fun rb => ⌜rb.x1 = fnPtr⌝
      post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 42#64⌝ }
  let callees : CalleeEnv :=
    calleeEnvOfListWithAddr pl [] [] (fun tgt s => tgt = fnPtr ∧ s = abiCallSpecAddrSret 1 0 calleeSpec)
  refine liftFnAtom_abi_sound blrSretCallAtom blrSretCallCfg blrSretCallHints blrSretCallIR
    callees callerSpec 2 1
    hcode blrSretCall_decompiled blrSretCall_all64 rfl rfl rfl rfl {}
    (calleeAbiEnv_ofListWithAddr fun _ _ h => by cases h)
    (irFnOk_abi2 fun ab a0 a1 => ?_)
    (by decide)
    (calleeAddrOk_abiSret fun tgt irSpec ⟨htgt, hsp⟩ =>
      ⟨1, 0, calleeSpec, by decide, by decide, hsp, {}, Nat.le_refl 64, htgt ▸ hcallee⟩)
  refine IRReaches.pure_left fun hfn => ?_
  subst hfn
  refine IRReaches.step rfl ?_
  ir_steps
  refine wpOps.conseq (Q := calleeSpec.pre { x0 := a0, x8 := ab 0 })
    (by simp only [blrSretCallIR, allocasUninit, sepConj_emp, calleeSpec]; exact Entails.rfl) ?_
  ir_call calleeSpec
  · simp only [calleeSpec, sepConj_emp]
    ir_pure
    ir_step_mem
    refine wpOps.conseq (Q := |==> ptsToUninit (ab 0) 16) ?_ (wpOps.bupd (.nil ?_))
    · refine Entails.trans (sepConj_mono_left _ (by
          rw [ptsToU64]
          exact ptsTo_uninit_of_full (ab 0) _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono (ptsToUninit_merge_at (m := 8) (n := 8) (k := 16) rfl rfl)))
    · simp only [blrSretCallIR, allocasUninit, callerSpec]
      ir_abi_simp
      exact pure_sepConj_intro_left rfl (by sep_perm)
  · exact ⟨rfl, rfl⟩

/-- Negative test: `.blr` with `isSret = true` and clobbered/uninitialized `x8` fails lifting. -/
private theorem blrSret_uninitX8_rejected :
    (liftFn
      { blrCallCfg with
        blocks := [{ startOff := 0
                     insts := [
                       { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
                       { inst := .blr (.gpr 1#5), reloc := .blr 1 0 0#8 true },
                       { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
                     ]
                     term := some { inst := .ret (.gpr 30#5) } }] }
      blrCallHints).isNone = true := by
  decide +kernel

/-- Negative test: `wpOpStep` rejects `abiCallSpecAddr` (`isSret = false`) for `.callIndirect ... true`,
    and rejects `abiCallSpecAddrSret` (`isSret = true`) for `.callIndirect ... false`. -/
private theorem callIndirect_sret_mismatch_unsat (pl : LinkPlacement) (fnPtr : BitVec 64)
    (calleeSpec : AbiSpec) (ab : AllocaId → BitVec 64) (env : List Val) (P : SepProp)
    (k : List Val → SepProp → Prop) :
    ¬ wpOpStep
        (calleeEnvOfListWithAddr pl [] [] (fun tgt s => tgt = fnPtr ∧ s = abiCallSpecAddr 1 0 calleeSpec))
        ab (.callIndirect 0 [1, 2] 0 true) env P k ∧
    ¬ wpOpStep
        (calleeEnvOfListWithAddr pl [] [] (fun tgt s => tgt = fnPtr ∧ s = abiCallSpecAddrSret 1 0 calleeSpec))
        ab (.callIndirect 0 [1] 0 false) env P k := by
  constructor
  · rintro ⟨sp, _, ⟨_, hsp⟩, hsret, _, _⟩
    subst hsp
    simp [abiCallSpecAddr] at hsret
  · rintro ⟨sp, _, ⟨_, hsp⟩, hsret, _, _⟩
    subst hsp
    simp [abiCallSpecAddrSret] at hsret

/-- End-to-end `liftFnAtom_abi_sound` smoke test for `.tailBr` (`Term.tailCallIndirect` + `calleeAddrOk_abi`). -/
private def tailBrIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [{
    params := [.i64, .i64, .i64]
    ops := []
    term := .tailCallIndirect 0 [2, 1]
  }]
}

private theorem tailBr_decompiled : checkFnDecompiled tailBrAtom tailBrCfg tailBrHints tailBrIR = true := by
  decide +kernel

private theorem tailBr_all64 : tailBrHints.allBlockIn64 = true := by decide +kernel

private theorem tailBr_e2e_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fnPtr : BitVec 64) (calleeSpec : AbiSpec)
    (honly : OnlyArgsRets 2 1 calleeSpec) (hstack : calleeSpec.stackNeed ≤ 64)
    (hcode : ctx ⊢ CodeAtomLoaded tailBrAtom pl)
    (hcallee : AbiCallOk onExit fnPtr ctx calleeSpec) :
    AbiCallOk onExit (pl.atomAddr tailBrAtom.id) ctx
      { stackNeed := 64
        pre := fun rb => ⌜rb.x2 = fnPtr⌝ ∗ calleeSpec.pre { x0 := rb.x0, x1 := rb.x1 }
        post := fun rb rb' => calleeSpec.post { x0 := rb.x0, x1 := rb.x1 } { x0 := rb'.x0 } } := by
  let callerSpec : AbiSpec :=
    { stackNeed := 64
      pre := fun rb => ⌜rb.x2 = fnPtr⌝ ∗ calleeSpec.pre { x0 := rb.x0, x1 := rb.x1 }
      post := fun rb rb' => calleeSpec.post { x0 := rb.x0, x1 := rb.x1 } { x0 := rb'.x0 } }
  let callees : CalleeEnv :=
    calleeEnvOfListWithAddr pl [] [] (fun tgt s => tgt = fnPtr ∧ s = abiCallSpecAddr 2 1 calleeSpec)
  refine liftFnAtom_sound tailBrAtom tailBrCfg tailBrHints tailBrIR callees
    (abiCallSpecAddr 3 1 callerSpec) callerSpec (tailBrHints.blockIns.head (by decide))
    hcode tailBr_decompiled tailBr_all64 rfl
    (calleeAbiEnv_ofListWithAddr fun _ _ h => by cases h)
    (fnAbiBridge_of_only_addr rfl rfl rfl {} (by decide))
    (fun ab args => ?_)
    (calleeAddrOk_abi fun tgt irSpec ⟨htgt, hsp⟩ =>
      ⟨2, 1, calleeSpec, by decide, by decide, hsp, honly, hstack, htgt ▸ hcallee⟩)
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
  · exact IRReaches.pure_left False.elim
  · cases v0 <;> exact IRReaches.pure_left False.elim
  · cases v0 <;> try exact IRReaches.pure_left False.elim
    cases v1 <;> exact IRReaches.pure_left False.elim
  · cases v0 with
    | i32 _ | v128 _ | flags _ => exact IRReaches.pure_left False.elim
    | i64 a0 =>
      cases v1 with
      | i32 _ | v128 _ | flags _ => exact IRReaches.pure_left False.elim
      | i64 a1 =>
        cases v2 with
        | i32 _ | v128 _ | flags _ => exact IRReaches.pure_left False.elim
        | i64 a2 =>
          refine irReaches_noAllocas rfl (IRReaches.pure_left fun hfn => ?_)
          subst hfn
          refine IRReaches.step rfl (.nil ?_)
          refine ⟨abiCallSpecAddr 2 1 calleeSpec, emp, ⟨rfl, rfl⟩, rfl, ?_, fun rv => ?_⟩
          · rw [sepConj_emp]; exact Entails.rfl
          · rw [sepConj_emp]
            cases rv with
            | nil => exact Entails.rfl
            | cons r0 _ =>
              cases r0 with
              | i64 _ | i32 _ | v128 _ | flags _ => exact Entails.rfl
  · cases v0 <;> try exact IRReaches.pure_left False.elim
    cases v1 <;> try exact IRReaches.pure_left False.elim
    cases v2 <;> exact IRReaches.pure_left False.elim

/-! ## Standalone `.adrpPage`, `.addLo12`, & `.ldstLo12` Regression Tests -/

/-- Positive test: split/hoisted `.adrpPage` (block 0) + `.addLo12` (block 1) propagating
    `SymVal.symPage` across a block edge via `symLocs` with zero SSA block parameters. -/
private def splitAdrpAddAtom : CodeAtom := {
  id := ⟨"test", 30⟩
  debugName := "split_adrp_add"
  align := 4
  bytes :=
    leBytes32 0x90000008#32 ++ -- adrp x8, g_sym+8
    leBytes32 0xd503201f#32 ++ -- nop
    leBytes32 0x91000100#32 ++ -- add x0, x8, :lo12:g_sym+8
    leBytes32 0xd65f03c0#32    -- ret
  relocs := [
    { offset := 0, kind := .adrpHi21, target := .sym "g_sym" false, addend := 8 },
    { offset := 8, kind := .addLo12,  target := .sym "g_sym" false, addend := 8 }
  ]
}

private def splitAdrpAddCfg : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "g_sym" false, 0, 0)]
  blocks := [
    { startOff := 0
      insts := [
        { inst := .nop, reloc := .adrpPage 0 (.sym "g_sym" false) 8 (.gpr 8#5) },
        { inst := .nop }
      ]
      term := none },
    { startOff := 8
      insts := [
        { inst := .nop, reloc := .addLo12 0 (.sym "g_sym" false) 8 (.gpr 0#5) (.gpr 8#5) }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def splitAdrpAddHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [
    { spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [] },
    { spOff := 0
      symLocs := allCalleeSymLocs ++ [(.gpr 8#5, .symPage 0 (.sym "g_sym" false) 8)]
      ssaLocs := [] }
  ]
  retRegs := [(.gpr 0#5, .i64)]
}

private def splitAdrpAddIR : IRFn := {
  name := ""
  entry := 0
  params := []
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := [], ops := [], term := .jump 1 [] },
    { params := [], ops := [.pure (.symAddr 0 8) []], term := .ret [0] }
  ]
}

private theorem splitAdrpAdd_decompiled_ok :
    checkFnMachAtom splitAdrpAddAtom splitAdrpAddCfg = true ∧
    checkFnMachBlockBytes splitAdrpAddAtom.relocs (splitAdrpAddAtom.bytes.take 8) splitAdrpAddCfg.blocks[0] = true ∧
    checkFnMachBlockBytes splitAdrpAddAtom.relocs (splitAdrpAddAtom.bytes.drop 8) splitAdrpAddCfg.blocks[1] = true ∧
    checkFnDecompiled splitAdrpAddAtom splitAdrpAddCfg splitAdrpAddHints splitAdrpAddIR = true := by
  decide +kernel

/-- Positive test: `.adrpPage` + `.ldstLo12` 64-bit load & store RMW reusing one page register `x8`. -/
private def ldstLo12Rmw64Atom : CodeAtom := {
  id := ⟨"test", 31⟩
  debugName := "ldst_lo12_rmw64"
  align := 4
  bytes :=
    leBytes32 0x90000008#32 ++ -- adrp x8, g_cnt
    leBytes32 0xf9400100#32 ++ -- ldr  x0, [x8, :lo12:g_cnt]
    leBytes32 0xf9000101#32 ++ -- str  x1, [x8, :lo12:g_cnt]
    leBytes32 0xd65f03c0#32    -- ret
  relocs := [
    { offset := 0, kind := .adrpHi21,   target := .sym "g_cnt" false, addend := 0 },
    { offset := 4, kind := .ldst64Lo12, target := .sym "g_cnt" false, addend := 0 },
    { offset := 8, kind := .ldst64Lo12, target := .sym "g_cnt" false, addend := 0 }
  ]
}

private def ldstLo12Rmw64Cfg : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "g_cnt" false, 0, 0)]
  blocks := [
    { startOff := 0
      insts := [
        { inst := .nop, reloc := .adrpPage 0 (.sym "g_cnt" false) 0 (.gpr 8#5) },
        { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 8#5) 0#64),
          reloc := .ldstLo12 0 (.sym "g_cnt" false) 0 .ldst64Lo12 },
        { inst := .str .X64 (.gpr 1#5) (.Offset (.gpr 8#5) 0#64),
          reloc := .ldstLo12 0 (.sym "g_cnt" false) 0 .ldst64Lo12 }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def ldstLo12Rmw64Hints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [(.gpr 1#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def ldstLo12Rmw64IR : IRFn := {
  name := ""
  entry := 0
  params := [.i64]
  retTys := [.i64]
  allocas := []
  blocks := [{
    params := [.i64]
    ops := [
      .pure (.symAddr 0 0) [],
      .load .X64 false true 0,
      .pure (.symAddr 0 0) [],
      .store .X64 0 3
    ]
    term := .ret [1]
  }]
}

private theorem ldstLo12Rmw64_decompiled_ok :
    checkFnMachAtom ldstLo12Rmw64Atom ldstLo12Rmw64Cfg = true ∧
    checkFnMachBlockBytes ldstLo12Rmw64Atom.relocs ldstLo12Rmw64Atom.bytes ldstLo12Rmw64Cfg.blocks[0] = true ∧
    checkFnDecompiled ldstLo12Rmw64Atom ldstLo12Rmw64Cfg ldstLo12Rmw64Hints ldstLo12Rmw64IR = true := by
  decide +kernel

/-- Positive test: `.adrpPage` + `.ldstLo12` 32-bit load & store RMW reusing one page register `x8`. -/
private def ldstLo12Rmw32Atom : CodeAtom := {
  id := ⟨"test", 32⟩
  debugName := "ldst_lo12_rmw32"
  align := 4
  bytes :=
    leBytes32 0x90000008#32 ++ -- adrp x8, g_u32
    leBytes32 0xb9400100#32 ++ -- ldr  w0, [x8, :lo12:g_u32]
    leBytes32 0xb9000101#32 ++ -- str  w1, [x8, :lo12:g_u32]
    leBytes32 0xd65f03c0#32    -- ret
  relocs := [
    { offset := 0, kind := .adrpHi21,   target := .sym "g_u32" false, addend := 0 },
    { offset := 4, kind := .ldst32Lo12, target := .sym "g_u32" false, addend := 0 },
    { offset := 8, kind := .ldst32Lo12, target := .sym "g_u32" false, addend := 0 }
  ]
}

private def ldstLo12Rmw32Cfg : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "g_u32" false, 0, 0)]
  blocks := [
    { startOff := 0
      insts := [
        { inst := .nop, reloc := .adrpPage 0 (.sym "g_u32" false) 0 (.gpr 8#5) },
        { inst := .ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 8#5) 0#64),
          reloc := .ldstLo12 0 (.sym "g_u32" false) 0 .ldst32Lo12 },
        { inst := .str .W32 (.gpr 1#5) (.Offset (.gpr 8#5) 0#64),
          reloc := .ldstLo12 0 (.sym "g_u32" false) 0 .ldst32Lo12 }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def ldstLo12Rmw32IR : IRFn := {
  name := ""
  entry := 0
  params := [.i64]
  retTys := [.i64]
  allocas := []
  blocks := [{
    params := [.i64]
    ops := [
      .pure (.symAddr 0 0) [],
      .load .W32 false false 0,
      .pure (.symAddr 0 0) [],
      .pure .trunc64to32 [3],
      .store .W32 1 0,
      .pure .zext32to64 [2]
    ]
    term := .ret [0]
  }]
}

private theorem ldstLo12Rmw32_decompiled_ok :
    checkFnMachAtom ldstLo12Rmw32Atom ldstLo12Rmw32Cfg = true ∧
    checkFnMachBlockBytes ldstLo12Rmw32Atom.relocs ldstLo12Rmw32Atom.bytes ldstLo12Rmw32Cfg.blocks[0] = true ∧
    checkFnDecompiled ldstLo12Rmw32Atom ldstLo12Rmw32Cfg ldstLo12Rmw64Hints ldstLo12Rmw32IR = true := by
  decide +kernel

/-- Negative tests: wrong `symId`, wrong `target`, or wrong `addend` in block-entry `.symPage` hint
    MUST fail `checkFnDecompiled` and `liftFn`. -/
private theorem splitAdrpAdd_wrongPageHints_rejected :
    let badSymIdHints : FnHints := { splitAdrpAddHints with
      blockIns := [
        { spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [] },
        { spOff := 0
          symLocs := allCalleeSymLocs ++ [(.gpr 8#5, .symPage 1 (.sym "g_sym" false) 8)]
          ssaLocs := [] }
      ] }
    let badTargetHints : FnHints := { splitAdrpAddHints with
      blockIns := [
        { spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [] },
        { spOff := 0
          symLocs := allCalleeSymLocs ++ [(.gpr 8#5, .symPage 0 (.sym "other" false) 8)]
          ssaLocs := [] }
      ] }
    let badAddendHints : FnHints := { splitAdrpAddHints with
      blockIns := [
        { spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [] },
        { spOff := 0
          symLocs := allCalleeSymLocs ++ [(.gpr 8#5, .symPage 0 (.sym "g_sym" false) 16)]
          ssaLocs := [] }
      ] }
    checkFnDecompiled splitAdrpAddAtom splitAdrpAddCfg badSymIdHints splitAdrpAddIR = false ∧
    checkFnDecompiled splitAdrpAddAtom splitAdrpAddCfg badTargetHints splitAdrpAddIR = false ∧
    checkFnDecompiled splitAdrpAddAtom splitAdrpAddCfg badAddendHints splitAdrpAddIR = false := by
  decide +kernel

/-- Negative test: using `.ldstLo12` on a register without a matching `.symPage` MUST fail lifting. -/
private theorem ldstLo12_missingSymPage_rejected :
    let badCfg : FnMachCFG := {
      entry := 0
      symSigs := [(.sym "g_cnt" false, 0, 0)]
      blocks := [{
        startOff := 0
        insts := [
          { inst := .nop, reloc := .adrpPage 0 (.sym "g_cnt" false) 0 (.gpr 8#5) },
          { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 9#5) 0#64),
            reloc := .ldstLo12 0 (.sym "g_cnt" false) 0 .ldst64Lo12 }
        ]
        term := some { inst := .ret (.gpr 30#5) }
      }]
    }
    (liftFn badCfg ldstLo12Rmw64Hints).isNone = true ∧
    checkFnDecompiled ldstLo12Rmw64Atom badCfg ldstLo12Rmw64Hints ldstLo12Rmw64IR = false := by
  decide +kernel

/-- Negative test: mismatched `kind` vs `MemWidth` (`.ldst32Lo12` on `.X64` `ldr`) MUST fail lifting. -/
private theorem ldstLo12_mismatchedWidth_rejected :
    let badCfg : FnMachCFG := {
      entry := 0
      symSigs := [(.sym "g_cnt" false, 0, 0)]
      blocks := [{
        startOff := 0
        insts := [
          { inst := .nop, reloc := .adrpPage 0 (.sym "g_cnt" false) 0 (.gpr 8#5) },
          { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 8#5) 0#64),
            reloc := .ldstLo12 0 (.sym "g_cnt" false) 0 .ldst32Lo12 }
        ]
        term := some { inst := .ret (.gpr 30#5) }
      }]
    }
    (liftFn badCfg ldstLo12Rmw64Hints).isNone = true ∧
    checkFnDecompiled ldstLo12Rmw64Atom badCfg ldstLo12Rmw64Hints ldstLo12Rmw64IR = false := by
  decide +kernel

/-- info: 'VDec.Lift.liftLeafAtom_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Lift.liftLeafAtom_sound

/-! ## Expanded Instruction & Direct Tail-Call (`.jump26`) Regression Tests -/

/-- Positive test: direct `.jump26` tail call (`add x0, x0, #1; b helper`) lifts to `.tailCall`,
    passes both `checkFnDecompiled` and `checkFnDecompiled_of_perBlock`, and proves end-to-end
    `AtomSep.AbiCallOk` via `liftFnAtom_abi_sound`. -/
private def jump26TailBytes : List (BitVec 8) :=
  leBytes32 0x91000400#32 ++ -- add x0, x0, #1
  leBytes32 0x14000000#32    -- b helper (reloc .jump26)

private def jump26TailAtom : CodeAtom := {
  id := ⟨"test", 40⟩
  debugName := "jump26_tail"
  align := 4
  bytes := jump26TailBytes
  relocs := [{ offset := 4, kind := .jump26, target := .sym "tail_helper" false, addend := 0 }]
}

private def jump26TailCfg : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "tail_helper" false, 1, 1)]
  blocks := [{
    startOff := 0
    insts := [{ inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false }]
    term := some { inst := .b 0#64, reloc := .jump26 0 (.sym "tail_helper" false) 1 }
  }]
}

private def jump26TailHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 32, regions := [] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def jump26TailIR : IRFn := {
  name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := []
  blocks := [{
    params := [.i64]
    ops := [.pure (.const64 1#64) [], .pure .add64 [1, 0]]
    term := .tailCall 0 [0]
  }]
}

private theorem jump26Tail_decompiled_ok :
    checkFnDecompiled jump26TailAtom jump26TailCfg jump26TailHints jump26TailIR = true :=
  checkFnDecompiled_of_perBlock [([], jump26TailBytes)] [] [0]
    (by decide +kernel)
    (.cons (by decide +kernel) .nil)
    (.cons (by decide +kernel) .nil)

private def jump26HelperSpec : AbiSpec :=
  { pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 10#64⌝, stackNeed := 32 }

private def jump26TailSpec : AbiSpec :=
  { pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 11#64⌝, stackNeed := 32 }

private def jump26TailCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl jump26TailCfg.symSigs [fun s => s = abiCallSpec 1 1 jump26HelperSpec]

private theorem jump26Tail_ir_ok (pl : LinkPlacement) :
    IRFnOk jump26TailIR (jump26TailCallees pl) (abiCallSpec 1 1 jump26TailSpec) := by
  apply irFnOk_abi1; intro ab a0; apply irReaches_noAllocas rfl
  ir_enter; ir_steps
  refine ⟨abiCallSpec 1 1 jump26HelperSpec, emp,
    by simp [jump26TailCallees, calleeEnvOfList, calleePredAt],
    by ir_abi_simp; dsimp only [jump26HelperSpec]; ir_frame, ?_⟩
  intro retVals
  ir_abi_simp
  dsimp only [jump26HelperSpec, jump26TailSpec, regsOfRets]
  have h11 : a0 + 1#64 + 10#64 = a0 + 11#64 := by rw [BitVec.add_assoc]; rfl
  rw [h11]
  exact sepConj_elim_left _ _

private theorem jump26Tail_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded jump26TailAtom pl)
    (hnoVen : pl.veneerAt jump26TailAtom.id 4 = none)
    (hhelp : AbiCallOk onExit (pl.symAddr "tail_helper") ctx jump26HelperSpec) :
    AbiCallOk onExit (pl.atomAddr jump26TailAtom.id) ctx jump26TailSpec :=
  liftFnAtom_abi_sound jump26TailAtom jump26TailCfg jump26TailHints jump26TailIR
    (jump26TailCallees pl) jump26TailSpec 1 1
    hctx jump26Tail_decompiled_ok (by decide +kernel) rfl rfl rfl rfl {}
    (calleeAbiEnv_ofList fun i P hget => by
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        exact calleeEntryOk_abi rfl (fun r hr _ _ => by simp [jump26TailAtom] at hr; rw [hr]; exact hnoVen)
          (fun _ hs => ⟨jump26HelperSpec, hs, {}, Nat.le_refl _, hhelp⟩)
      · simp at hget)
    (jump26Tail_ir_ok pl)

/-- Negative tests for `.jump26` direct tail calls: wrong `spOff`, unrestored callee-saved reg,
    non-empty `allocaSizes`, mismatched `symSigs` return count, and non-zero branch immediate
    MUST all fail lifting / checking. -/
private theorem jump26Tail_negative_tests :
    let badSpCfg : FnMachCFG := {
      entry := 0, symSigs := [(.sym "tail_helper" false, 1, 1)]
      blocks := [{
        startOff := 0
        insts := [{ inst := .addSubImm .W64 .SUB .sp .sp 16#12 false }]
        term := some { inst := .b 0#64, reloc := .jump26 0 (.sym "tail_helper" false) 1 }
      }]
    }
    let badSpHints : FnHints := {
      layout := { frameSize := 16, maxCalleeStack := 32, regions := [.slot 0 0 8, .slot 1 8 8] }
      blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)] }]
      retRegs := [(.gpr 0#5, .i64)]
    }
    let badCalleeCfg : FnMachCFG := {
      entry := 0, symSigs := [(.sym "tail_helper" false, 1, 1)]
      blocks := [{
        startOff := 0
        insts := [{ inst := .moveWide .W64 .MOVZ (.gpr 19#5) 7#16 0 }]
        term := some { inst := .b 0#64, reloc := .jump26 0 (.sym "tail_helper" false) 1 }
      }]
    }
    let badAllocaHints : FnHints := {
      layout := { frameSize := 16, maxCalleeStack := 32, regions := [.alloca 0 0 16] }
      blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)] }]
      retRegs := [(.gpr 0#5, .i64)]
    }
    let badSigCfg : FnMachCFG := {
      jump26TailCfg with symSigs := [(.sym "tail_helper" false, 1, 0)]
    }
    let badImmCfg : FnMachCFG := {
      entry := 0, symSigs := [(.sym "tail_helper" false, 1, 1)]
      blocks := [{
        startOff := 0, insts := []
        term := some { inst := .b 4#64, reloc := .jump26 0 (.sym "tail_helper" false) 1 }
      }]
    }
    (liftFn badSpCfg badSpHints).isNone = true ∧
    (liftFn badCalleeCfg jump26TailHints).isNone = true ∧
    (liftFn jump26TailCfg badAllocaHints).isSome = true ∧
    (liftFn badSigCfg jump26TailHints).isNone = true ∧
    checkFnCertMeta jump26TailAtom badSigCfg jump26TailHints jump26TailIR [([], jump26TailBytes)] [] [0] = false ∧
    (liftFn badImmCfg jump26TailHints).isNone = true := by
  decide +kernel

/-- Positive test: all 10 new `DataProc3` forms + existing `MADD .xzr` → `mul64`/`mul32` lift to the
    exact expected `PureOp` sequence. -/
private def dp3AllCfg : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .dataProc3 .W64 .MADD   (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) .xzr },
      { inst := .dataProc3 .W32 .MADD   (.gpr 4#5) (.gpr 0#5) (.gpr 1#5) .xzr },
      { inst := .dataProc3 .W64 .MADD   (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) (.gpr 2#5) },
      { inst := .dataProc3 .W64 .MSUB   (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) (.gpr 2#5) },
      { inst := .dataProc3 .W32 .MADD   (.gpr 4#5) (.gpr 0#5) (.gpr 1#5) (.gpr 2#5) },
      { inst := .dataProc3 .W32 .MSUB   (.gpr 4#5) (.gpr 0#5) (.gpr 1#5) (.gpr 2#5) },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) (.gpr 2#5) },
      { inst := .dataProc3 .W64 .UMSUBL (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) (.gpr 2#5) },
      { inst := .dataProc3 .W64 .SMADDL (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) (.gpr 2#5) },
      { inst := .dataProc3 .W64 .SMSUBL (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) (.gpr 2#5) },
      { inst := .dataProc3 .W64 .UMULH  (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) .xzr },
      { inst := .dataProc3 .W64 .SMULH  (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .xzr }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def threeArgHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs,
                 ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private theorem dp3All_lifts_ok :
    (match liftFn dp3AllCfg threeArgHints with
     | some fn =>
         match fn.blocks[0]? with
         | some b =>
             b.ops.filterMap (fun | .pure op _ => some op | _ => none) ==
               [.mul64, .trunc64to32, .trunc64to32, .mul32,
                .madd64, .msub64,
                .trunc64to32, .trunc64to32, .trunc64to32, .madd32,
                .trunc64to32, .trunc64to32, .trunc64to32, .msub32,
                .trunc64to32, .trunc64to32, .umaddl,
                .trunc64to32, .trunc64to32, .umsubl,
                .trunc64to32, .trunc64to32, .smaddl,
                .trunc64to32, .trunc64to32, .smsubl,
                .umulh, .smulh]
         | none => false
     | none => false) = true := by
  decide +kernel

/-- Positive + negative tests for general `Bitfield` (`ubfm64`/`ubfm32`/`sbfm64`/`sbfm32`) and
    `Extr` (`extr64`/`extr32`). -/
private def bitfieldExtrCfg : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .bitfield .W64 .UBFM (.gpr 3#5) (.gpr 0#5) 4 11 },
      { inst := .bitfield .W32 .UBFM (.gpr 4#5) (.gpr 0#5) 20 5 },
      { inst := .bitfield .W64 .SBFM (.gpr 3#5) (.gpr 0#5) 4 11 },
      { inst := .bitfield .W32 .SBFM (.gpr 4#5) (.gpr 0#5) 4 11 },
      { inst := .extr .W64 (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) 7 },
      { inst := .extr .W32 (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) 5 }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private theorem bitfieldExtr_lifts_and_rejects :
    (match liftFn bitfieldExtrCfg threeArgHints with
     | some fn =>
         match fn.blocks[0]? with
         | some b =>
             b.ops.filterMap (fun | .pure op _ => some op | _ => none) ==
               [.ubfm64 4 11, .trunc64to32, .ubfm32 20 5, .sbfm64 4 11,
                .trunc64to32, .sbfm32 4 11, .extr64 7,
                .trunc64to32, .trunc64to32, .extr32 5, .zext32to64]
         | none => false
     | none => false) = true ∧
    (liftFn { entry := 0, symSigs := [], blocks := [{
      startOff := 0,
      insts := [{ inst := .extr .W64 (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) 64 }],
      term := some { inst := .ret (.gpr 30#5) } }] } threeArgHints).isNone = true ∧
    (liftFn { entry := 0, symSigs := [], blocks := [{
      startOff := 0,
      insts := [{ inst := .extr .W32 (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) 32 }],
      term := some { inst := .ret (.gpr 30#5) } }] } threeArgHints).isNone = true ∧
    (liftFn { entry := 0, symSigs := [], blocks := [{
      startOff := 0,
      insts := [{ inst := .bitfield .W64 .UBFM (.gpr 0#5) (.gpr 0#5) 64 5 }],
      term := some { inst := .ret (.gpr 30#5) } }] } threeArgHints).isNone = true ∧
    (liftFn { entry := 0, symSigs := [], blocks := [{
      startOff := 0,
      insts := [{ inst := .bitfield .W32 .SBFM (.gpr 0#5) (.gpr 0#5) 4 32 }],
      term := some { inst := .ret (.gpr 30#5) } }] } threeArgHints).isNone = true := by
  decide +kernel

/-- Positive test: new `DataProc1` (`rev*`, `cls32`), `DataProc2 .W32` (`udiv32`, `sdiv32`, `ror32`),
    `LogicalShift` (`orn*`, `eon*`), `CondSelect .W32` (`csinv32`, `csneg32`), and
    `CondCompareReg` / `CondCompareImm` (`ccmp*`, `ccmn*`). -/
private def aluNewOpsCfg : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .dataProc1 .W64 .REV   (.gpr 3#5) (.gpr 0#5) },
      { inst := .dataProc1 .W32 .REV   (.gpr 4#5) (.gpr 0#5) },
      { inst := .dataProc1 .W64 .REV16 (.gpr 3#5) (.gpr 0#5) },
      { inst := .dataProc1 .W32 .REV16 (.gpr 4#5) (.gpr 0#5) },
      { inst := .dataProc1 .W64 .REV32 (.gpr 3#5) (.gpr 0#5) },
      { inst := .dataProc1 .W32 .CLS   (.gpr 4#5) (.gpr 0#5) },
      { inst := .dataProc2 .W32 .UDIV  (.gpr 4#5) (.gpr 0#5) (.gpr 1#5) },
      { inst := .dataProc2 .W32 .SDIV  (.gpr 4#5) (.gpr 0#5) (.gpr 1#5) },
      { inst := .dataProc2 .W32 .RORV  (.gpr 4#5) (.gpr 0#5) (.gpr 1#5) },
      { inst := .logicalShift .W64 .ORN (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORN (.gpr 4#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .EON (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W32 .EON (.gpr 4#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUBS .xzr (.gpr 0#5) 1#12 false },
      { inst := .condCompareReg .W64 true  (.gpr 0#5) (.gpr 1#5) 0b0100#4 .NE },
      { inst := .condCompareReg .W64 false (.gpr 0#5) (.gpr 1#5) 0b0010#4 .EQ },
      { inst := .condCompareReg .W32 true  (.gpr 0#5) (.gpr 1#5) 0b0100#4 .LT },
      { inst := .condCompareReg .W32 false (.gpr 0#5) (.gpr 1#5) 0b0001#4 .GE },
      { inst := .condCompareImm .W64 true  (.gpr 0#5) 5#5 0b0100#4 .NE },
      { inst := .condCompareImm .W64 false (.gpr 0#5) 3#5 0b0010#4 .EQ },
      { inst := .condCompareImm .W32 true  (.gpr 0#5) 7#5 0b0100#4 .CC },
      { inst := .condCompareImm .W32 false (.gpr 0#5) 2#5 0b0001#4 .CS },
      { inst := .condSelect .W32 .CSINV (.gpr 4#5) (.gpr 0#5) (.gpr 1#5) .EQ },
      { inst := .condSelect .W32 .CSNEG (.gpr 0#5) (.gpr 4#5) (.gpr 1#5) .NE }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private theorem aluNewOps_lifts_ok :
    (match liftFn aluNewOpsCfg threeArgHints with
     | some fn =>
         match fn.blocks[0]? with
         | some b =>
             let ops := b.ops.filterMap (fun | .pure op _ => some op | _ => none)
             ops.contains .rev64 && ops.contains .rev32 &&
             ops.contains .rev16_64 && ops.contains .rev16_32 &&
             ops.contains .rev32_64 && ops.contains .cls32 &&
             ops.contains .udiv32 && ops.contains .sdiv32 && ops.contains .ror32 &&
             ops.contains .orn64 && ops.contains .orn32 &&
             ops.contains .eon64 && ops.contains .eon32 &&
             ops.contains (.ccmp64 .NE 0b0100#4) && ops.contains (.ccmn64 .EQ 0b0010#4) &&
             ops.contains (.ccmp32 .LT 0b0100#4) && ops.contains (.ccmn32 .GE 0b0001#4) &&
             ops.contains (.ccmp32 .CC 0b0100#4) && ops.contains (.ccmn32 .CS 0b0001#4) &&
             ops.contains (.csinv32 .EQ) && ops.contains (.csneg32 .NE)
         | none => false
     | none => false) = true := by
  decide +kernel

/-- Positive + negative tests for full `AddSubExt`, `RegOffset` addressing, and `stp .W32`. -/
private def extRegOffStp32Cfg : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .addSubExt .W64 .ADD  (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) .SXTW 3 },
      { inst := .addSubExt .W64 .ADDS (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) .UXTB 0 },
      { inst := .addSubExt .W64 .SUB  (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) .SXTH 2 },
      { inst := .addSubExt .W64 .SUBS (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) .UXTX 1 },
      { inst := .addSubExt .W32 .ADD  (.gpr 4#5) (.gpr 0#5) (.gpr 1#5) .SXTB 2 },
      { inst := .addSubExt .W32 .SUBS (.gpr 4#5) (.gpr 0#5) (.gpr 1#5) .UXTH 0 },
      { inst := .ldr .W64 .X64 false (.gpr 3#5) (.RegOffset (.gpr 0#5) (.gpr 1#5) .UXTX 3) },
      { inst := .ldr .W32 .W32 false (.gpr 4#5) (.RegOffset (.gpr 0#5) (.gpr 1#5) .SXTX 0) },
      { inst := .ldr .W64 .H16 true  (.gpr 3#5) (.RegOffset (.gpr 0#5) (.gpr 1#5) .SXTW 1) },
      { inst := .str .W32 (.gpr 4#5) (.RegOffset (.gpr 0#5) (.gpr 1#5) .UXTW 2) },
      { inst := .stp .W32 (.gpr 4#5) (.gpr 2#5) (.Offset (.gpr 0#5) 8#64) },
      { inst := .stp .W32 (.gpr 4#5) (.gpr 2#5) (.UnscaledOffset (.gpr 0#5) 0#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private theorem extRegOffStp32_lifts_and_rejects :
    (liftFn extRegOffStp32Cfg threeArgHints).isSome = true ∧
    (liftFn { entry := 0, symSigs := [], blocks := [{
      startOff := 0,
      insts := [{ inst := .addSubExt .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .UXTW 5 }],
      term := some { inst := .ret (.gpr 30#5) } }] } threeArgHints).isNone = true ∧
    (liftFn { entry := 0, symSigs := [], blocks := [{
      startOff := 0,
      insts := [{ inst := .ldr .W64 .X64 false (.gpr 0#5) (.RegOffset (.gpr 0#5) (.gpr 1#5) .UXTX 5) }],
      term := some { inst := .ret (.gpr 30#5) } }] } threeArgHints).isNone = true := by
  decide +kernel

/-- Positive `ir_steps` test: signed scalar loads (`ldrsh` 64/32, `ldrsb` 64/32, `ldrsw` 64)
    step cleanly via `ir_steps`! -/
private theorem ir_steps_signed_loads (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (p16 p8 p32 : BitVec 64) (v16 : BitVec 16) (v8 : BitVec 8) (v32 : BitVec 32) :
    wpOps callees ab
      [.load .H16 true true 2,   -- id3: ldrsh x (signExtend 64 v16)
       .load .H16 true false 3,  -- id4: ldrsh w (signExtend 32 v16)
       .load .B8  true true 3,   -- id5: ldrsb x (signExtend 64 v8)
       .load .B8  true false 4,  -- id6: ldrsb w (signExtend 32 v8)
       .load .W32 true true 4]   -- id7: ldrsw x (signExtend 64 v32)
      [.i64 p32, .i64 p8, .i64 p16]
      (ptsToU16 p16 .full v16 ∗ ptsToU8 p8 .full v8 ∗ ptsToU32 p32 .full v32)
      (fun env' P' =>
        env' = [.i64 (v32.signExtend 64), .i32 (v8.signExtend 32), .i64 (v8.signExtend 64),
                .i32 (v16.signExtend 32), .i64 (v16.signExtend 64),
                .i64 p32, .i64 p8, .i64 p16] ∧
        (P' ⊢ ptsToU16 p16 .full v16 ∗ ptsToU8 p8 .full v8 ∗ ptsToU32 p32 .full v32)) := by
  ir_steps
  exact ⟨rfl, by ir_frame⟩

/-- Positive `ir_steps` test: `stp .W32` lowered ops (`zext32to64`, `shl64Imm 32`, `or64`,
    `store .X64`) step cleanly over adjacent `ptsToU32 p _ ∗ ptsToU32 (p + 4#64) _`! -/
private theorem ir_steps_stp32_pair (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (p : BitVec 64) (old1 old2 v1 v2 : BitVec 32) :
    wpOps callees ab
      [.pure .zext32to64 [1],
       .pure .zext32to64 [1],
       .pure (.shl64Imm 32) [0],
       .pure .or64 [2, 0],
       .store .X64 6 0]
      [.i32 v2, .i32 v1, .i64 p]
      (ptsToU32 p .full old1 ∗ ptsToU32 (p + 4#64) .full old2)
      (fun _ P' => P' ⊢ ptsToU32 p .full v1 ∗ ptsToU32 (p + 4#64) .full v2) := by
  ir_steps
  ir_frame

/-- error: unsolved goals
callees : CalleeEnv
ab : AllocaId → BitVec 64
p16 : BitVec 64
v16 : BitVec 16
⊢ Val.i64 (BitVec.signExtend 64 v16) = Val.i64 (BitVec.zeroExtend 64 v16) -/
#guard_msgs in
private theorem ir_steps_signed_load_wrong_ext_rejected (callees : CalleeEnv) (ab : AllocaId → BitVec 64)
    (p16 : BitVec 64) (v16 : BitVec 16) :
    wpOps callees ab
      [.load .H16 true true 0]
      [.i64 p16]
      (ptsToU16 p16 .full v16)
      (fun env' _ => envGet env' 0 = .i64 (v16.zeroExtend 64)) := by
  ir_steps

/-! ## Sorted Relocation Cursor Unit & 200-Reloc Stress Tests (`FnCert`) -/

private def cursorSampleSortedRelocs : List RelocSite := [
  { offset := 0,  kind := .call26,   target := .sym "callee" false, addend := 0 },
  { offset := 4,  kind := .adrpHi21, target := .sym "g_pair" false, addend := 0 },
  { offset := 8,  kind := .addLo12,  target := .sym "g_pair" false, addend := 0 },
  { offset := 12, kind := .adrpHi21, target := .sym "g_split" false, addend := 8 },
  { offset := 20, kind := .addLo12,  target := .sym "g_split" false, addend := 8 },
  { offset := 24, kind := .jump26,   target := .sym "tail_fn" false, addend := 0 }
]

private def cursorSampleUnsortedRelocs : List RelocSite :=
  cursorSampleSortedRelocs.reverse

private def cursorSampleDupRelocs : List RelocSite := [
  { offset := 0, kind := .call26, target := .sym "callee" false, addend := 0 },
  { offset := 0, kind := .call26, target := .sym "callee" false, addend := 0 }
]

private def cursorSampleBlock : FnMachBlock := {
  startOff := 0
  insts := [
    { inst := .bl 0#64, reloc := .call26 0 (.sym "callee" false) 1 1 },
    { inst := .nop, reloc := .adrpAdd 1 (.sym "g_pair" false) 0 (.gpr 0#5) },
    { inst := .nop, reloc := .adrpPage 2 (.sym "g_split" false) 8 (.gpr 8#5) },
    { inst := .nop },
    { inst := .nop, reloc := .addLo12 2 (.sym "g_split" false) 8 (.gpr 0#5) (.gpr 8#5) }
  ]
  term := some { inst := .b 0#64, reloc := .jump26 3 (.sym "tail_fn" false) 1 }
}

private def cursorSampleBytes : List (BitVec 8) :=
  leBytes32 0x94000000#32 ++ -- off 0:  bl callee
  leBytes32 0x90000000#32 ++ -- off 4:  adrp x0, g_pair
  leBytes32 0x91000000#32 ++ -- off 8:  add x0, x0, :lo12:g_pair
  leBytes32 0x90000008#32 ++ -- off 12: adrp x8, g_split+8
  leBytes32 0xd503201f#32 ++ -- off 16: nop
  leBytes32 0x91000100#32 ++ -- off 20: add x0, x8, :lo12:g_split+8
  leBytes32 0x14000000#32    -- off 24: b tail_fn

/-- Unit test: `relocsStrictlySorted` accepts strictly sorted relocs and rejects unsorted / duplicate
    offsets; `peekRelocAt` agrees with `relocSiteAt` across hit, miss, and out-of-range offsets. -/
private theorem cursor_sorted_and_peek_ok :
    relocsStrictlySorted ([] : List RelocSite) = true ∧
    relocsStrictlySorted cursorSampleSortedRelocs = true ∧
    relocsStrictlySorted cursorSampleUnsortedRelocs = false ∧
    relocsStrictlySorted cursorSampleDupRelocs = false ∧
    ([0, 2, 4, 8, 12, 16, 20, 24, 28].all fun off =>
      (peekRelocAt off cursorSampleSortedRelocs).1 == relocSiteAt cursorSampleSortedRelocs off) = true := by
  decide +kernel

/-- Soundness equivalence test: `checkFnMachBlockBytes` agrees with `checkFnMachBytes` on both
    sorted relocs (cursor fast path) and unsorted relocs (linear fallback path), including negative cases. -/
private theorem cursor_sorted_vs_unsorted_fallback_ok :
    checkFnMachBlockBytes cursorSampleSortedRelocs cursorSampleBytes cursorSampleBlock = true ∧
    checkFnMachBlockBytes cursorSampleUnsortedRelocs cursorSampleBytes cursorSampleBlock = true ∧
    checkFnMachBlockBytes cursorSampleSortedRelocs cursorSampleBytes cursorSampleBlock =
      checkFnMachBytes cursorSampleSortedRelocs 0 cursorSampleBytes
        (cursorSampleBlock.insts ++ cursorSampleBlock.term.toList) ∧
    checkFnMachBlockBytes cursorSampleUnsortedRelocs cursorSampleBytes cursorSampleBlock =
      checkFnMachBytes cursorSampleUnsortedRelocs 0 cursorSampleBytes
        (cursorSampleBlock.insts ++ cursorSampleBlock.term.toList) ∧
    checkFnMachBlockBytes (cursorSampleSortedRelocs.dropLast) cursorSampleBytes cursorSampleBlock = false ∧
    checkFnMachBlockBytes (cursorSampleUnsortedRelocs.drop 1) cursorSampleBytes cursorSampleBlock = false := by
  decide +kernel

/-- Boundary lookbehind test: a relaxable `.adrpHi21` at `startOff - 4` (= 12) right before a
    matching `.addLo12` at `startOff` (= 16) MUST be rejected as standalone `.addLo12` by both the
    sorted cursor (`advanceRelocs (startOff - 4)`) and the unsorted fallback; a non-matching
    `.adrpHi21` at `12` (different addend) is accepted. -/
private def boundaryAddLo12Block : FnMachBlock := {
  startOff := 16
  insts := [{ inst := .nop, reloc := .addLo12 0 (.sym "g_bnd" false) 8 (.gpr 0#5) (.gpr 8#5) }]
  term := some { inst := .ret (.gpr 30#5) }
}

private def boundaryAddLo12Bytes : List (BitVec 8) :=
  leBytes32 0x91000100#32 ++ -- off 16: add x0, x8, :lo12:g_bnd+8
  leBytes32 0xd65f03c0#32    -- off 20: ret

private def boundaryRelaxableRelocs : List RelocSite := [
  { offset := 0,  kind := .call26,   target := .sym "pre" false,   addend := 0 },
  { offset := 12, kind := .adrpHi21, target := .sym "g_bnd" false, addend := 8 },
  { offset := 16, kind := .addLo12,  target := .sym "g_bnd" false, addend := 8 }
]

private def boundaryNonRelaxableRelocs : List RelocSite := [
  { offset := 0,  kind := .call26,   target := .sym "pre" false,   addend := 0 },
  { offset := 12, kind := .adrpHi21, target := .sym "g_bnd" false, addend := 0 },
  { offset := 16, kind := .addLo12,  target := .sym "g_bnd" false, addend := 8 }
]

private theorem cursor_addLo12_boundary_ok :
    checkFnMachBlockBytes boundaryRelaxableRelocs boundaryAddLo12Bytes boundaryAddLo12Block = false ∧
    checkFnMachBlockBytes boundaryRelaxableRelocs.reverse boundaryAddLo12Bytes boundaryAddLo12Block = false ∧
    checkFnMachBlockBytes boundaryNonRelaxableRelocs boundaryAddLo12Bytes boundaryAddLo12Block = true ∧
    checkFnMachBlockBytes boundaryNonRelaxableRelocs.reverse boundaryAddLo12Bytes boundaryAddLo12Block = true := by
  decide +kernel

/-- Synthetic 200-reloc / 200-instruction stress fixture for linear-time `O(N + |relocs|)`
    `checkFnMachBlockBytes` under `decide +kernel`. -/
private def mkStressCallRelocs (n : Nat) : List RelocSite :=
  (List.range n).map fun i =>
    { offset := 4 * i, kind := .call26, target := .sym "stress_callee" false, addend := 0 }

private def mkStressCallInsts (n : Nat) : List FnMachInst :=
  List.replicate n { inst := .bl 0#64, reloc := .call26 0 (.sym "stress_callee" false) 1 1 }

private def mkStressCallBytes (n : Nat) : List (BitVec 8) :=
  ((List.replicate n (leBytes32 0x94000000#32)).flatten) ++ leBytes32 0xd65f03c0#32

private def stress200Relocs : List RelocSite := mkStressCallRelocs 200

private def stress200Bytes : List (BitVec 8) := mkStressCallBytes 200

private def stress200Block : FnMachBlock := {
  startOff := 0
  insts := mkStressCallInsts 200
  term := some { inst := .ret (.gpr 30#5) }
}

private theorem cursor_stress_200_relocs_sorted :
    relocsStrictlySorted stress200Relocs = true := by
  decide +kernel

private theorem cursor_stress_200_relocs_ok :
    checkFnMachBlockBytes stress200Relocs stress200Bytes stress200Block = true := by
  decide +kernel

private theorem cursor_stress_200_relocs_missing_last_rejected :
    checkFnMachBlockBytes stress200Relocs.dropLast stress200Bytes stress200Block = false := by
  decide +kernel

/-- info: 'VDec.Lift.liftFnAtom_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Lift.liftFnAtom_sound

/-- info: 'VDec.Lift.checkFnDecompiled_of_perBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Lift.checkFnDecompiled_of_perBlock

/-- info: 'VDec.Lift.checkFnMachBlockBytes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Lift.checkFnMachBlockBytes_eq

/-- info: 'VDec.Lift.peekRelocAt_fst_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Lift.peekRelocAt_fst_eq

end VDec.Testing
