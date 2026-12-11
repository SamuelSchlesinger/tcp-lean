/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.IR.Tactics
import ProofLib.Sep.Tactics
import ProofLib.Pure.Bytes

/-!
# Generic NEON ALU & Structure Memory VDec Tests (`ProofLib.Testing.VDec.GenericNeonLd1Tests`)

End-to-end `checkFnDecompiled` (`by decide +kernel`), `liftFnAtom_abi_sound`, negative-case,
and strict-axiom tests covering:
1. Generic NEON ALU ISA-class lifting (`fmovSFrom32`, `fmov64FromHiD`, `fmovHiDFrom64`,
   `simdThreeSame` non-RMW & RMW, `simdTwoRegMisc`, `simdImmShift` non-RMW & RMW,
   `simdModImmRmw`, `simdInsDup`, `simdAcrossLanes`, `simdPermute`, `simdExt`,
   `simdTbl` 1-reg & 2-reg, `simdThreeDiff` non-RMW & RMW, `simdDupScalar`,
   `simdAddpScalar`, `simdShlScalar`, `simdPmull`), while keeping existing fast-path
   `PureOp`s (`dup8b`, `cmeq8b`, `umaxv8b`, `fmovDFrom64`) intact.
2. AdvSIMD structure memory lifting (`simdLd1r`, `simdLd4r`, `simdLdSt1Single`,
   `st1SinglePost`, `simdLdSt1Multi` 1/2/4-reg + post-index, `simdLdStMulti`
   `ld2`/`st2`/`ld4`/`st4` + post-index via `Op.loadVecN`/`Op.storeVecN`).
3. End-to-end `AbiCallOk` machine soundness via `liftFnAtom_abi_sound` and strict axiom
   checks (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

namespace VDec.Testing.GenericNeonLd1

open Arm64 Arm64.Process Arm64.Obj AtomSep AtomSep.ObjLink AtomSep.Pure
open VDec.IR VDec.Lift

private abbrev leBytes32 (w : BitVec 32) : List (BitVec 8) :=
  [w.truncate 8, (w >>> 8).truncate 8, (w >>> 16).truncate 8, (w >>> 24).truncate 8]

private def encodeWords (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap leBytes32

private def retWord : BitVec 32 := 0xd65f03c0#32

private def packFmov (sf : Bool) (ftype rmode : BitVec 2) (opc : BitVec 3) (rn rd : BitVec 5) : BitVec 32 :=
  (if sf then 0x80000000#32 else 0#32) ||| 0x1e200000#32 |||
  (ftype.zeroExtend 32 <<< 22) ||| (rmode.zeroExtend 32 <<< 19) |||
  (opc.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

private def packThreeSame (q u : Bool) (sz : BitVec 2) (rm opc rn rd : BitVec 5) : BitVec 32 :=
  (if q then 0x40000000#32 else 0#32) ||| (if u then 0x20000000#32 else 0#32) ||| 0x0e200400#32 |||
  (sz.zeroExtend 32 <<< 22) ||| (rm.zeroExtend 32 <<< 16) ||| (opc.zeroExtend 32 <<< 11) |||
  (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

private def packTwoRegMisc (q u : Bool) (sz : BitVec 2) (opc rn rd : BitVec 5) : BitVec 32 :=
  (if q then 0x40000000#32 else 0#32) ||| (if u then 0x20000000#32 else 0#32) ||| 0x0e200800#32 |||
  (sz.zeroExtend 32 <<< 22) ||| (opc.zeroExtend 32 <<< 12) |||
  (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

private def packImmShift (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc rn rd : BitVec 5) : BitVec 32 :=
  (if q then 0x40000000#32 else 0#32) ||| (if op then 0x20000000#32 else 0#32) ||| 0x0f000400#32 |||
  (immh.zeroExtend 32 <<< 19) ||| (immb.zeroExtend 32 <<< 16) ||| (opc.zeroExtend 32 <<< 11) |||
  (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

private def packInsDup (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) : BitVec 32 :=
  (if q then 0x40000000#32 else 0#32) ||| (if op then 0x20000000#32 else 0#32) ||| 0x0e000400#32 |||
  (imm5.zeroExtend 32 <<< 16) ||| (imm4.zeroExtend 32 <<< 11) |||
  (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

private def packAcrossLanes (q u : Bool) (sz : BitVec 2) (opc rn rd : BitVec 5) : BitVec 32 :=
  (if q then 0x40000000#32 else 0#32) ||| (if u then 0x20000000#32 else 0#32) ||| 0x0e300800#32 |||
  (sz.zeroExtend 32 <<< 22) ||| (opc.zeroExtend 32 <<< 12) |||
  (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

private def packPermute (q : Bool) (sz : BitVec 2) (rm : BitVec 5) (opc : BitVec 3) (rn rd : BitVec 5) : BitVec 32 :=
  (if q then 0x40000000#32 else 0#32) ||| 0x0e000800#32 |||
  (sz.zeroExtend 32 <<< 22) ||| (rm.zeroExtend 32 <<< 16) ||| (opc.zeroExtend 32 <<< 12) |||
  (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

private def packExt (q : Bool) (rm : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) : BitVec 32 :=
  (if q then 0x40000000#32 else 0#32) ||| 0x2e000000#32 |||
  (rm.zeroExtend 32 <<< 16) ||| (imm4.zeroExtend 32 <<< 11) |||
  (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

private def packTbl (q : Bool) (rm : BitVec 5) (len : BitVec 2) (isTbx : Bool) (rn rd : BitVec 5) : BitVec 32 :=
  (if q then 0x40000000#32 else 0#32) ||| 0x0e000000#32 |||
  (rm.zeroExtend 32 <<< 16) ||| (len.zeroExtend 32 <<< 13) |||
  (if isTbx then 0x00001000#32 else 0#32) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

private def packThreeDiff (q u : Bool) (sz : BitVec 2) (rm : BitVec 5) (opc : BitVec 4) (rn rd : BitVec 5) : BitVec 32 :=
  (if q then 0x40000000#32 else 0#32) ||| (if u then 0x20000000#32 else 0#32) ||| 0x0e200000#32 |||
  (sz.zeroExtend 32 <<< 22) ||| (rm.zeroExtend 32 <<< 16) ||| (opc.zeroExtend 32 <<< 12) |||
  (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

private def packDupScalar (imm5 rn rd : BitVec 5) : BitVec 32 :=
  0x5e000400#32 ||| (imm5.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

private def packAddpScalar (rn rd : BitVec 5) : BitVec 32 :=
  0x5ef1b800#32 ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

private def packShlScalar (shift : BitVec 6) (rn rd : BitVec 5) : BitVec 32 :=
  0x5f405400#32 ||| (shift.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

private def packPmull (q is64 : Bool) (rm rn rd : BitVec 5) : BitVec 32 :=
  (if q then 0x40000000#32 else 0#32) ||| 0x0e20e000#32 ||| (if is64 then 0x00c00000#32 else 0#32) |||
  (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

private def packLdStStruct (base : BitVec 32) (q post isLoad : Bool) (rm : BitVec 5)
    (opc : BitVec 4) (sz : BitVec 2) (rn vt : BitVec 5) : BitVec 32 :=
  base ||| (if q then 0x40000000#32 else 0#32) ||| (if post then 0x00800000#32 else 0#32) |||
  (if isLoad then 0x00400000#32 else 0#32) ||| (rm.zeroExtend 32 <<< 16) |||
  (opc.zeroExtend 32 <<< 12) ||| (sz.zeroExtend 32 <<< 10) |||
  (rn.zeroExtend 32 <<< 5) ||| vt.zeroExtend 32

private def packLdSt1Single (isLoad q post : Bool) (rm : BitVec 5) (opc : BitVec 3)
    (sBit : Bool) (sz : BitVec 2) (rn vt : BitVec 5) : BitVec 32 :=
  (if q then 0x40000000#32 else 0#32) ||| 0x0d000000#32 |||
  (if post then 0x00800000#32 else 0#32) ||| (if isLoad then 0x00400000#32 else 0#32) |||
  (rm.zeroExtend 32 <<< 16) ||| (opc.zeroExtend 32 <<< 13) |||
  (if sBit then 0x00001000#32 else 0#32) ||| (sz.zeroExtend 32 <<< 10) |||
  (rn.zeroExtend 32 <<< 5) ||| vt.zeroExtend 32

private def packLdStSingleStruct (isLoad q post : Bool) (selem : Nat) (rm : BitVec 5)
    (scale : BitVec 2) (sBit : Bool) (sz : BitVec 2) (rn vt : BitVec 5) : BitVec 32 :=
  let rBit := selem == 2 || selem == 4
  let opc0 := selem == 3 || selem == 4
  let opc : BitVec 3 := (scale.zeroExtend 3 <<< 1) ||| (if opc0 then 1#3 else 0#3)
  (if q then 0x40000000#32 else 0#32) ||| 0x0d000000#32 |||
  (if post then 0x00800000#32 else 0#32) ||| (if isLoad then 0x00400000#32 else 0#32) |||
  (if rBit then 0x00200000#32 else 0#32) |||
  (rm.zeroExtend 32 <<< 16) ||| (opc.zeroExtend 32 <<< 13) |||
  (if sBit then 0x00001000#32 else 0#32) ||| (sz.zeroExtend 32 <<< 10) |||
  (rn.zeroExtend 32 <<< 5) ||| vt.zeroExtend 32

private def calleeSavedSymLocs : List (Loc × SymVal) :=
  [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
   (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
   (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
   (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
   (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
   (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]

private def leafHints (nArgs nRets : Nat) : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs nArgs }]
  retRegs := abiRetRegs nRets
}

/-! ## 1. Generic NEON ALU ISA-Class Lifting -/

section NeonAluTests

/-- Covers `fmovSFrom32`, `fmovDFrom64`, `fmovHiDFrom64`, `fmov64FromHiD`,
    `simdThreeSame` (`orr`, `eor`, `sqdmulh`, `mla` RMW, `bsl` RMW),
    `simdTwoRegMisc` (`cmge #0`, `rev64`, `fneg v.2d`),
    `simdImmShift` (`shl`, `usra` RMW, `shrn`), and `simdModImmRmw` (`bic #imm`). -/
private def aluCoreInsts : List (BitVec 32 × Instr) := [
  -- 0: fmov s0, w0 (fmovSFrom32)
  (packFmov false 0#2 0#2 7#3 0#5 0#5, .fmovGprVec false 0#2 0#2 7#3 0#5 0#5),
  -- 1: fmov d1, x1 (fast-path fmovDFrom64)
  (packFmov true 1#2 0#2 7#3 1#5 1#5, .fmovGprVec true 1#2 0#2 7#3 1#5 1#5),
  -- 2: fmov v0.d[1], x1 (fmovHiDFrom64)
  (packFmov true 2#2 1#2 7#3 1#5 0#5, .fmovGprVec true 2#2 1#2 7#3 1#5 0#5),
  -- 3: orr v2.16b, v0.16b, v1.16b (simdThreeSame: q=T u=F sz=2 opc=0b00011)
  (packThreeSame true false 2#2 1#5 3#5 0#5 2#5, .simdThreeSame true false 2#2 1#5 3#5 0#5 2#5),
  -- 4: eor v2.16b, v2.16b, v1.16b (simdThreeSame: q=T u=T sz=0 opc=0b00011)
  (packThreeSame true true 0#2 1#5 3#5 2#5 2#5, .simdThreeSame true true 0#2 1#5 3#5 2#5 2#5),
  -- 5: sqdmulh v2.4s, v2.4s, v1.4s (simdThreeSame: q=T u=F sz=2 opc=0b10110)
  (packThreeSame true false 2#2 1#5 22#5 2#5 2#5, .simdThreeSame true false 2#2 1#5 22#5 2#5 2#5),
  -- 6: mla v2.4s, v0.4s, v1.4s (simdThreeSame RMW: q=T u=F sz=2 opc=0b10010)
  (packThreeSame true false 2#2 1#5 18#5 0#5 2#5, .simdThreeSame true false 2#2 1#5 18#5 0#5 2#5),
  -- 7: bsl v2.16b, v0.16b, v1.16b (simdThreeSame RMW: q=T u=T sz=1 opc=0b00011)
  (packThreeSame true true 1#2 1#5 3#5 0#5 2#5, .simdThreeSame true true 1#2 1#5 3#5 0#5 2#5),
  -- 8: cmge v3.4s, v2.4s, #0 (simdTwoRegMisc: q=T u=F sz=2 opc=0b01000)
  (packTwoRegMisc true false 2#2 8#5 2#5 3#5, .simdTwoRegMisc true false 2#2 8#5 2#5 3#5),
  -- 9: rev64 v3.16b, v3.16b (simdTwoRegMisc: q=T u=F sz=0 opc=0b00000)
  (packTwoRegMisc true false 0#2 0#5 3#5 3#5, .simdTwoRegMisc true false 0#2 0#5 3#5 3#5),
  -- 10: fneg v3.2d, v3.2d (simdTwoRegMisc: q=T u=T sz=3 opc=0b01111)
  (packTwoRegMisc true true 3#2 15#5 3#5 3#5, .simdTwoRegMisc true true 3#2 15#5 3#5 3#5),
  -- 11: shl v4.4s, v3.4s, #3 (simdImmShift: q=T op=F immh=4 immb=3 opc=0b01010)
  (packImmShift true false 4#4 3#3 10#5 3#5 4#5, .simdImmShift true false 4#4 3#3 10#5 3#5 4#5),
  -- 12: usra v4.4s, v1.4s, #2 (simdImmShift RMW: q=T op=T immh=7 immb=6 opc=0b00010)
  (packImmShift true true 7#4 6#3 2#5 1#5 4#5, .simdImmShift true true 7#4 6#3 2#5 1#5 4#5),
  -- 13: shrn v4.4h, v4.4s, #4 (simdImmShift: q=F op=F immh=3 immb=4 opc=0b10000)
  (packImmShift false false 3#4 4#3 16#5 4#5 4#5, .simdImmShift false false 3#4 4#3 16#5 4#5 4#5),
  -- 14: bic v4.4s, #0x55 (simdModImmRmw: q=T op=T immh=0 immb=2 opc=0b00010 rn=0x15)
  (packImmShift true true 0#4 2#3 2#5 21#5 4#5, .simdImmShift true true 0#4 2#3 2#5 21#5 4#5),
  -- 15: fmov x0, v4.d[1] (fmov64FromHiD)
  (packFmov true 2#2 1#2 6#3 4#5 0#5, .fmovGprVec true 2#2 1#2 6#3 4#5 0#5)
]

private def aluCoreAtom : CodeAtom := {
  id := { unit := "neon_generic_test", idx := 1 }
  debugName := ".text.neon_alu_core"
  bytes := encodeWords (aluCoreInsts.map Prod.fst ++ [retWord])
  relocs := []
}

private def aluCoreCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := aluCoreInsts.map fun p => { inst := p.2 }
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def aluCoreIR : IRFn :=
  match liftFn aluCoreCFG (leafHints 2 1) with
  | some fn => fn
  | none => { name := "", entry := 0, params := [], retTys := [], allocas := [], blocks := [] }

/-- Every instruction in `aluCoreInsts` decodes, lifts to the expected `PureOp`, and passes `checkFnDecompiled`. -/
private theorem aluCore_decompiled :
    checkFnDecompiled aluCoreAtom aluCoreCFG (leafHints 2 1) aluCoreIR = true ∧
    (aluCoreIR.blocks.head?.map (fun b => b.ops.map fun
      | .pure op _ => some op
      | _ => none)) = some [
      some .trunc64to32, some .fmovSFrom32,
      some .fmovDFrom64,
      some .fmovHiDFrom64,
      some (.simdThreeSame true false 2#2 3#5),
      some (.simdThreeSame true true 0#2 3#5),
      some (.simdThreeSame true false 2#2 22#5),
      some (.simdThreeSame true false 2#2 18#5),
      some (.simdThreeSame true true 1#2 3#5),
      some (.simdTwoRegMisc true false 2#2 8#5),
      some (.simdTwoRegMisc true false 0#2 0#5),
      some (.simdTwoRegMisc true true 3#2 15#5),
      some (.simdImmShift true false 4#4 3#3 10#5),
      some (.simdImmShift true true 7#4 6#3 2#5),
      some (.simdImmShift false false 3#4 4#3 16#5),
      some (.simdModImmRmw true true 2#3 2#5 21#5),
      some .fmov64FromHiD
    ] := by
  decide +kernel

/-- Covers `simdInsDup` (`dup` GPR/elem, `ins` GPR/elem, `umov`), `simdAcrossLanes` (`addv`),
    `simdPermute` (`zip1`/`uzp1`/`trn1`), `simdExt`, `simdTbl` (1-reg & 2-reg),
    `simdThreeDiff` (`smull`/`smlal` RMW), `simdDupScalar`, `simdAddpScalar`,
    `simdShlScalar`, and `simdPmull`. -/
private def aluPermTblInsts : List (BitVec 32 × Instr) := [
  -- dup v0.16b, w0 (q=T op=F imm5=1 imm4=1)
  (packInsDup true false 1#5 1#4 0#5 0#5, .simdInsDup true false 1#5 1#4 0#5 0#5),
  -- ins v0.d[1], x1 (q=T op=F imm5=0b11000 imm4=3)
  (packInsDup true false 24#5 3#4 1#5 0#5, .simdInsDup true false 24#5 3#4 1#5 0#5),
  -- dup v1.16b, v0.b[3] (q=T op=F imm5=0b00111 imm4=0)
  (packInsDup true false 7#5 0#4 0#5 1#5, .simdInsDup true false 7#5 0#4 0#5 1#5),
  -- ins v1.b[2], v0.b[1] (q=T op=T imm5=0b00101 imm4=1)
  (packInsDup true true 5#5 1#4 0#5 1#5, .simdInsDup true true 5#5 1#4 0#5 1#5),
  -- addv b2, v0.16b (q=T u=F sz=0 opc=0b11011)
  (packAcrossLanes true false 0#2 27#5 0#5 2#5, .simdAcrossLanes true false 0#2 27#5 0#5 2#5),
  -- zip1 v2.16b, v0.16b, v1.16b (opc=3)
  (packPermute true 0#2 1#5 3#3 0#5 2#5, .simdPermute true 0#2 1#5 3#3 0#5 2#5),
  -- uzp1 v3.16b, v0.16b, v1.16b (opc=1)
  (packPermute true 0#2 1#5 1#3 0#5 3#5, .simdPermute true 0#2 1#5 1#3 0#5 3#5),
  -- trn1 v4.16b, v0.16b, v1.16b (opc=2)
  (packPermute true 0#2 1#5 2#3 0#5 4#5, .simdPermute true 0#2 1#5 2#3 0#5 4#5),
  -- ext v2.16b, v0.16b, v1.16b, #4
  (packExt true 1#5 4#4 0#5 2#5, .simdExt true 1#5 4#4 0#5 2#5),
  -- tbl v3.16b, {v0.16b}, v2.16b (1-reg, len=0)
  (packTbl true 2#5 0#2 false 0#5 3#5, .simdTbl true 2#5 0#2 false 0#5 3#5),
  -- tbl v4.16b, {v0.16b, v1.16b}, v2.16b (2-reg, len=1)
  (packTbl true 2#5 1#2 false 0#5 4#5, .simdTbl true 2#5 1#2 false 0#5 4#5),
  -- smull v3.4s, v0.4h, v1.4h (q=F u=F sz=1 opc=0b1100)
  (packThreeDiff false false 1#2 1#5 12#4 0#5 3#5, .simdThreeDiff false false 1#2 1#5 12#4 0#5 3#5),
  -- smlal v3.4s, v0.4h, v1.4h (RMW: q=F u=F sz=1 opc=0b1000)
  (packThreeDiff false false 1#2 1#5 8#4 0#5 3#5, .simdThreeDiff false false 1#2 1#5 8#4 0#5 3#5),
  -- dup d3, v0.d[1] (imm5=0b11000)
  (packDupScalar 24#5 0#5 3#5, .simdDupScalar 24#5 0#5 3#5),
  -- addp d3, v0.2d
  (packAddpScalar 0#5 3#5, .simdAddpScalar 0#5 3#5),
  -- shl d3, d3, #5
  (packShlScalar 5#6 3#5 3#5, .simdShlScalar 5#6 3#5 3#5),
  -- pmull v3.1q, v0.1d, v1.1d (q=F is64=T)
  (packPmull false true 1#5 0#5 3#5, .simdPmull false true 1#5 0#5 3#5),
  -- umov x0, v3.d[0] (q=T op=F imm5=0b01000 imm4=7)
  (packInsDup true false 8#5 7#4 3#5 0#5, .simdInsDup true false 8#5 7#4 3#5 0#5)
]

private def aluPermTblAtom : CodeAtom := {
  id := { unit := "neon_generic_test", idx := 2 }
  debugName := ".text.neon_alu_perm_tbl"
  bytes := encodeWords (aluPermTblInsts.map Prod.fst ++ [retWord])
  relocs := []
}

private def aluPermTblCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := aluPermTblInsts.map fun p => { inst := p.2 }
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def aluPermTblIR : IRFn :=
  match liftFn aluPermTblCFG (leafHints 2 1) with
  | some fn => fn
  | none => { name := "", entry := 0, params := [], retTys := [], allocas := [], blocks := [] }

private theorem aluPermTbl_decompiled :
    checkFnDecompiled aluPermTblAtom aluPermTblCFG (leafHints 2 1) aluPermTblIR = true ∧
    (aluPermTblIR.blocks.head?.map (fun b => b.ops.map fun
      | .pure op _ => some op
      | _ => none)) = some [
      some (.simdInsDup true false 1#5 1#4),
      some (.simdInsDup true false 24#5 3#4),
      some (.simdInsDup true false 7#5 0#4),
      some (.simdInsDup true true 5#5 1#4),
      some (.simdAcrossLanes true false 0#2 27#5),
      some (.simdPermute true 0#2 3#3),
      some (.simdPermute true 0#2 1#3),
      some (.simdPermute true 0#2 2#3),
      some (.simdExt true 4#4),
      some (.simdTbl true 0#2 false),
      some (.simdTbl true 1#2 false),
      some (.simdThreeDiff false false 1#2 12#4),
      some (.simdThreeDiff false false 1#2 8#4),
      some (.simdDupScalar 24#5),
      some .simdAddpScalar,
      some (.simdShlScalar 5#6),
      some (.simdPmull false true),
      some (.simdInsDup true false 8#5 7#4)
    ] := by
  decide +kernel

/-- Verify existing fast-path `PureOp`s (`dup8b`, `cmeq8b`, `umaxv8b`) stay first and unchanged. -/
private def fastPathInsts : List (BitVec 32 × Instr) := [
  -- dup v0.8b, w0 (q=F op=F imm5=1 imm4=1 -> .dup8b)
  (packInsDup false false 1#5 1#4 0#5 0#5, .simdInsDup false false 1#5 1#4 0#5 0#5),
  -- cmeq v0.8b, v0.8b, v0.8b (q=F u=T sz=0 opc=17 -> .cmeq8b)
  (packThreeSame false true 0#2 0#5 17#5 0#5 0#5, .simdThreeSame false true 0#2 0#5 17#5 0#5 0#5),
  -- umaxv b0, v0.8b (q=F u=T sz=0 opc=10 -> .umaxv8b)
  (packAcrossLanes false true 0#2 10#5 0#5 0#5, .simdAcrossLanes false true 0#2 10#5 0#5 0#5),
  -- fmov x0, d0 -> .fmov64FromD
  (packFmov true 1#2 0#2 6#3 0#5 0#5, .fmovGprVec true 1#2 0#2 6#3 0#5 0#5)
]

private def fastPathAtom : CodeAtom := {
  id := { unit := "neon_generic_test", idx := 3 }
  debugName := ".text.neon_fast_path"
  bytes := encodeWords (fastPathInsts.map Prod.fst ++ [retWord])
  relocs := []
}

private def fastPathCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := fastPathInsts.map fun p => { inst := p.2 }
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def fastPathIR : IRFn :=
  match liftFn fastPathCFG (leafHints 1 1) with
  | some fn => fn
  | none => { name := "", entry := 0, params := [], retTys := [], allocas := [], blocks := [] }

private theorem fastPath_preserved :
    checkFnDecompiled fastPathAtom fastPathCFG (leafHints 1 1) fastPathIR = true ∧
    (fastPathIR.blocks.head?.map (fun b => b.ops.map fun
      | .pure op _ => some op
      | _ => none)) = some [
      some .trunc64to32, some .dup8b, some .cmeq8b, some .umaxv8b, some .fmov64FromD
    ] := by
  decide +kernel

/-- End-to-end `AbiCallOk` soundness for a generic NEON ALU function:
    `fmov d0, x0; fmov v0.d[1], x1; eor v0.16b, v0.16b, v0.16b; fmov x0, v0.d[1]; ret`
    always returns `0#64`. -/
private def aluAbiAtom : CodeAtom := {
  id := { unit := "neon_generic_test", idx := 4 }
  debugName := ".text.neon_alu_abi"
  bytes := encodeWords [
    packFmov true 1#2 0#2 7#3 0#5 0#5,
    packFmov true 2#2 1#2 7#3 1#5 0#5,
    packThreeSame true true 0#2 0#5 3#5 0#5 0#5,
    packFmov true 2#2 1#2 6#3 0#5 0#5,
    retWord
  ]
  relocs := []
}

private def aluAbiCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .fmovGprVec true 1#2 0#2 7#3 0#5 0#5 },
      { inst := .fmovGprVec true 2#2 1#2 7#3 1#5 0#5 },
      { inst := .simdThreeSame true true 0#2 0#5 3#5 0#5 0#5 },
      { inst := .fmovGprVec true 2#2 1#2 6#3 0#5 0#5 }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def aluAbiIR : IRFn := {
  name := "", entry := 0, params := [.i64, .i64], retTys := [.i64], allocas := []
  blocks := [{
    params := [.i64, .i64]
    ops := [
      .pure .fmovDFrom64 [1],
      .pure .fmovHiDFrom64 [0, 1],
      .pure (.simdThreeSame true true 0#2 3#5) [0, 0],
      .pure .fmov64FromHiD [0]
    ]
    term := .ret [0]
  }]
}

private theorem aluAbi_decompiled :
    checkFnDecompiled aluAbiAtom aluAbiCFG (leafHints 2 1) aluAbiIR = true := by
  decide +kernel

private def aluAbiSpec : AbiSpec := {
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝
}

private theorem aluAbi_sound
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded aluAbiAtom pl) :
    AbiCallOk onExit (pl.atomAddr aluAbiAtom.id) ctx aluAbiSpec := by
  refine liftFnAtom_abi_sound aluAbiAtom aluAbiCFG (leafHints 2 1) aluAbiIR
    (calleeEnvEmpty pl) aluAbiSpec 2 1 hctx aluAbi_decompiled (by decide) rfl rfl rfl rfl
    {} calleeAbiEnv_empty ?_
  refine irFnOk_abi2 fun ab a0 a1 => ?_
  apply IRReaches.step_block rfl
  · refine wpOps_step ?_
    refine wpOps_step ?_
    refine wpOps_step ?_
    refine wpOps_step ?_
    refine wpOps.nil ?_
    simp only [wpTerm, envGetList, envGet, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, evalPureOp, Val.as64, Val.as128, evalSimdThreeSameVal,
      BitVec.xor_self, beq_self_eq_true, ↓reduceIte, abiCallPost, regsOfArgs,
      aluAbiSpec, aluAbiIR, allocasUninit, sepConj_emp]
    exact pure_intro rfl
  · intro _ _ _ h; exact False.elim h

/--
info: '_private.ProofLib.Testing.VDec.GenericNeonLd1Tests.0.VDec.Testing.GenericNeonLd1.aluAbi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms aluAbi_sound

end NeonAluTests

/-! ## 2. AdvSIMD Structure Memory Lifting -/

section NeonMemTests

/-- Covers `simdLd1r`, `simdLd4r`, `simdLdSt1Single` (load + post-index & store),
    and `st1SinglePost`. -/
private def neonLd1rSingleInsts : List (BitVec 32 × Instr) := [
  -- ld1r {v0.16b}, [x0], #1 (postIdx=T rm=31)
  (packLdStStruct 0x0d000000#32 true true true 31#5 12#4 0#2 0#5 0#5,
   .simdLd1r true 0#2 .x0 true 31#5 0#5),
  -- ld4r {v0.4s..v3.4s}, [x1], #16 (postIdx=T rm=31)
  (packLdStStruct 0x0d200000#32 true true true 31#5 14#4 2#2 1#5 0#5,
   .simdLd4r true 2#2 .x1 true 31#5 0#5),
  -- ld1 {v0.b}[3], [x0], #1 (isLoad=T q=F postIdx=T rm=31 opc=0 sBit=F sz=3)
  (packLdSt1Single true false true 31#5 0#3 false 3#2 0#5 0#5,
   .simdLdSt1Single true false true 31#5 0#3 false 3#2 .x0 0#5),
  -- st1 {v0.b}[3], [x1] (isLoad=F q=F postIdx=F rm=0 opc=0 sBit=F sz=3)
  (packLdSt1Single false false false 0#5 0#3 false 3#2 1#5 0#5,
   .simdLdSt1Single false false false 0#5 0#3 false 3#2 .x1 0#5),
  -- st1 {v0.d}[1], [x1], #8 (st1SinglePost: q=T rm=31 opc=4 sBit=F sz=1)
  (packLdSt1Single false true true 31#5 4#3 false 1#2 1#5 0#5,
   .st1SinglePost true 31#5 4#3 false 1#2 .x1 0#5)
]

private def neonLd1rSingleAtom : CodeAtom := {
  id := { unit := "neon_generic_test", idx := 5 }
  debugName := ".text.neon_ld1r_single"
  bytes := encodeWords (neonLd1rSingleInsts.map Prod.fst ++ [retWord])
  relocs := []
}

private def neonLd1rSingleCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := neonLd1rSingleInsts.map fun p => { inst := p.2 }
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def neonLd1rSingleIR : IRFn :=
  match liftFn neonLd1rSingleCFG (leafHints 2 1) with
  | some fn => fn
  | none => { name := "", entry := 0, params := [], retTys := [], allocas := [], blocks := [] }

private theorem neonLd1rSingle_decompiled :
    checkFnDecompiled neonLd1rSingleAtom neonLd1rSingleCFG (leafHints 2 1) neonLd1rSingleIR = true := by
  decide +kernel

/-- Covers `simdLdSt1Multi` (1/2/4-reg + post-index) and `simdLdStMulti` (`ld2`/`st2`,
    `ld4 {v2..v5.16b}, [x9], #64` post-index, and `st4`). -/
private def neonMultiStructInsts : List (BitVec 32 × Instr) := [
  -- mov x9, x2 (initialize x9 from entry arg x2)
  (0xaa0203e9#32, .logicalShift .W64 .ORR (.gpr 9#5) .xzr (.gpr 2#5) .LSL 0),
  -- ld1 {v0.16b}, [x0], #16 (1-reg, opc=7)
  (packLdStStruct 0x0c000000#32 true true true 31#5 7#4 0#2 0#5 0#5,
   .simdLdSt1Multi true true 0#2 1 .x0 true 31#5 0#5),
  -- ld1 {v0.16b, v1.16b}, [x0], #32 (2-reg, opc=10)
  (packLdStStruct 0x0c000000#32 true true true 31#5 10#4 0#2 0#5 0#5,
   .simdLdSt1Multi true true 0#2 2 .x0 true 31#5 0#5),
  -- ld1 {v0.16b..v3.16b}, [x0], #64 (4-reg, opc=2)
  (packLdStStruct 0x0c000000#32 true true true 31#5 2#4 0#2 0#5 0#5,
   .simdLdSt1Multi true true 0#2 4 .x0 true 31#5 0#5),
  -- st1 {v0.16b..v3.16b}, [x1], #64 (4-reg, opc=2)
  (packLdStStruct 0x0c000000#32 true true false 31#5 2#4 0#2 1#5 0#5,
   .simdLdSt1Multi false true 0#2 4 .x1 true 31#5 0#5),
  -- ld2 {v0.16b, v1.16b}, [x0], #32 (selem=2, opc=8)
  (packLdStStruct 0x0c000000#32 true true true 31#5 8#4 0#2 0#5 0#5,
   .simdLdStMulti true true 0#2 2 .x0 true 31#5 0#5),
  -- st2 {v0.16b, v1.16b}, [x1], #32 (selem=2, opc=8)
  (packLdStStruct 0x0c000000#32 true true false 31#5 8#4 0#2 1#5 0#5,
   .simdLdStMulti false true 0#2 2 .x1 true 31#5 0#5),
  -- ld4 {v2.16b, v3.16b, v4.16b, v5.16b}, [x9], #64 (selem=4, opc=0)
  (packLdStStruct 0x0c000000#32 true true true 31#5 0#4 0#2 9#5 2#5,
   .simdLdStMulti true true 0#2 4 .x9 true 31#5 2#5),
  -- st4 {v2.16b, v3.16b, v4.16b, v5.16b}, [x1], #64 (selem=4, opc=0)
  (packLdStStruct 0x0c000000#32 true true false 31#5 0#4 0#2 1#5 2#5,
   .simdLdStMulti false true 0#2 4 .x1 true 31#5 2#5)
]

private def neonMultiStructAtom : CodeAtom := {
  id := { unit := "neon_generic_test", idx := 6 }
  debugName := ".text.neon_multi_struct"
  bytes := encodeWords (neonMultiStructInsts.map Prod.fst ++ [retWord])
  relocs := []
}

private def neonMultiStructCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := neonMultiStructInsts.map fun p => { inst := p.2 }
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def neonMultiStructIR : IRFn :=
  match liftFn neonMultiStructCFG (leafHints 3 1) with
  | some fn => fn
  | none => { name := "", entry := 0, params := [], retTys := [], allocas := [], blocks := [] }

private theorem neonMultiStruct_decompiled :
    checkFnDecompiled neonMultiStructAtom neonMultiStructCFG (leafHints 3 1) neonMultiStructIR = true := by
  decide +kernel

/-- End-to-end `AbiCallOk` machine proof for `ld4 {v2..v5.16b}, [x0], #64; st4 {v2..v5.16b}, [x1], #64; ret`. -/
private def ld4St4Atom : CodeAtom := {
  id := { unit := "neon_generic_test", idx := 7 }
  debugName := ".text.neon_ld4_st4"
  bytes := encodeWords [
    packLdStStruct 0x0c000000#32 true true true 31#5 0#4 0#2 0#5 2#5,
    packLdStStruct 0x0c000000#32 true true false 31#5 0#4 0#2 1#5 2#5,
    retWord
  ]
  relocs := []
}

private def ld4St4CFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .simdLdStMulti true true 0#2 4 .x0 true 31#5 2#5 },
      { inst := .simdLdStMulti false true 0#2 4 .x1 true 31#5 2#5 }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def ld4St4IR : IRFn := {
  name := "", entry := 0, params := [.i64, .i64], retTys := [.i64], allocas := []
  blocks := [{
    params := [.i64, .i64]
    ops := [
      .pure (.const64 64#64) [],
      .pure .add64 [2, 0],
      .loadVecN true 4 3,
      .pure (.simdDeinterleave true 0#2 4 0) [3, 2, 1, 0],
      .pure (.simdDeinterleave true 0#2 4 1) [4, 3, 2, 1],
      .pure (.simdDeinterleave true 0#2 4 2) [5, 4, 3, 2],
      .pure (.simdDeinterleave true 0#2 4 3) [6, 5, 4, 3],
      .pure (.const64 64#64) [],
      .pure .add64 [11, 0],
      .pure (.simdInterleave true 0#2 4 0) [5, 4, 3, 2],
      .pure (.simdInterleave true 0#2 4 1) [6, 5, 4, 3],
      .pure (.simdInterleave true 0#2 4 2) [7, 6, 5, 4],
      .pure (.simdInterleave true 0#2 4 3) [8, 7, 6, 5],
      .storeVecN true 16 [3, 2, 1, 0]
    ]
    term := .ret [14]
  }]
}

private theorem ld4St4_decompiled :
    checkFnDecompiled ld4St4Atom ld4St4CFG (leafHints 2 1) ld4St4IR = true := by
  decide +kernel

private def ld4St4Spec (dq : Dfrac) (srcBs oldDstBs : List (BitVec 8)) : AbiSpec := {
  stackNeed := 0
  pre := fun rb => ptsTo rb.x0 dq srcBs ∗ ptsTo rb.x1 .full oldDstBs
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0 + 64#64⌝ ∗
    ptsTo rb.x0 dq srcBs ∗
    (∃ₛ newBs, ⌜newBs.length = 64⌝ ∗ ptsTo rb.x1 .full newBs)
}

private theorem ld4St4_abi_sound
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded ld4St4Atom pl)
    (dq : Dfrac) (srcBs oldDstBs : List (BitVec 8))
    (hsrc : srcBs.length = 64) (hdst : oldDstBs.length = 64) :
    AbiCallOk onExit (pl.atomAddr ld4St4Atom.id) ctx
      (ld4St4Spec dq srcBs oldDstBs) := by
  refine liftFnAtom_abi_sound ld4St4Atom ld4St4CFG (leafHints 2 1) ld4St4IR
    (calleeEnvEmpty pl) (ld4St4Spec dq srcBs oldDstBs) 2 1
    hctx ld4St4_decompiled (by decide) rfl rfl rfl rfl {} calleeAbiEnv_empty ?_
  refine irFnOk_abi2 fun ab a0 a1 => ?_
  apply IRReaches.step_block rfl
  · -- const64 64; add64 (x0 + 64); loadVecN true 4; 4× simdDeinterleave;
    -- const64 64; add64 (x1 + 64); 4× simdInterleave; storeVecN true
    refine wpOps_step ?_
    refine wpOps_step ?_
    refine wpOps_step ?_
    refine ⟨dq, srcBs, ptsTo a1 .full oldDstBs, hsrc, ?_, ?_⟩
    · simp only [envGet, Val.as64, ld4St4IR, allocasUninit, sepConj_emp, ld4St4Spec]
      exact Entails.rfl
    · refine wpOps_step ?_
      refine wpOps_step ?_
      refine wpOps_step ?_
      refine wpOps_step ?_
      refine wpOps_step ?_
      refine wpOps_step ?_
      refine wpOps_step ?_
      refine wpOps_step ?_
      refine wpOps_step ?_
      refine wpOps_step ?_
      refine wpOps_step ?_
      refine ⟨ptsTo a0 dq srcBs, .inr ⟨oldDstBs, hdst, ?_⟩, ?_⟩
      · simp only [envGet, decodeVecN, decodeVecNAux, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, Val.as64]
        exact Entails.of_eq (by sep_perm)
      · refine wpOps.nil ?_
        simp only [wpTerm, envGetList, envGet, decodeVecN, decodeVecNAux, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.cons_append, evalPureOp, Val.as64, Val.as128,
          abiCallPost, regsOfArgs, ld4St4Spec, ld4St4IR, allocasUninit, sepConj_emp]
        refine sepPure_intro trivial ?_
        refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
        refine sepConj_mono_right _ ?_
        refine Entails.trans (sepPure_intro ?_ Entails.rfl)
          (sepExists_intro (fun newBs => ⌜newBs.length = 64⌝ ∗ ptsTo a1 .full newBs) _)
        simp only [encodeVecN, ↓reduceIte, leBytes128, leBytes64, List.length_append,
          List.length_cons, List.length_nil]
  · intro _ _ _ h; exact False.elim h

/--
info: '_private.ProofLib.Testing.VDec.GenericNeonLd1Tests.0.VDec.Testing.GenericNeonLd1.ld4St4_abi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ld4St4_abi_sound

/-- Covers `simdLdStSingle` (`LD2`/`ST2` and `LD4`/`ST4`) across all element widths (`B`/`H`/`S`/`D`),
    no-offset, post-index immediate, and post-index register offset (`Xm`). -/
private def neonSingleStruct24Insts : List (BitVec 32 × Instr) := [
  -- Initialize v0..v3 via ld4r {v0.4s..v3.4s}, [x0]
  (packLdStStruct 0x0d200000#32 true false true 0#5 14#4 2#2 0#5 0#5,
   .simdLd4r true 2#2 .x0 false 0#5 0#5),
  -- ld2 {v0.b, v1.b}[3], [x0], #2
  (packLdStSingleStruct true false true 2 31#5 0#2 false 3#2 0#5 0#5,
   .simdLdStSingle true false true 2 31#5 0#2 false 3#2 .x0 0#5),
  -- st2 {v0.b, v1.b}[3], [x1], #2
  (packLdStSingleStruct false false true 2 31#5 0#2 false 3#2 1#5 0#5,
   .simdLdStSingle false false true 2 31#5 0#2 false 3#2 .x1 0#5),
  -- ld2 {v0.h, v1.h}[2], [x0]
  (packLdStSingleStruct true false false 2 0#5 1#2 true 0#2 0#5 0#5,
   .simdLdStSingle true false false 2 0#5 1#2 true 0#2 .x0 0#5),
  -- st2 {v0.h, v1.h}[2], [x1], x2
  (packLdStSingleStruct false false true 2 2#5 1#2 true 0#2 1#5 0#5,
   .simdLdStSingle false false true 2 2#5 1#2 true 0#2 .x1 0#5),
  -- ld2 {v0.s, v1.s}[1], [x0], #8
  (packLdStSingleStruct true false true 2 31#5 2#2 true 0#2 0#5 0#5,
   .simdLdStSingle true false true 2 31#5 2#2 true 0#2 .x0 0#5),
  -- st2 {v0.s, v1.s}[1], [x1], #8
  (packLdStSingleStruct false false true 2 31#5 2#2 true 0#2 1#5 0#5,
   .simdLdStSingle false false true 2 31#5 2#2 true 0#2 .x1 0#5),
  -- ld2 {v0.d, v1.d}[1], [x0], #16
  (packLdStSingleStruct true true true 2 31#5 2#2 false 1#2 0#5 0#5,
   .simdLdStSingle true true true 2 31#5 2#2 false 1#2 .x0 0#5),
  -- st2 {v0.d, v1.d}[1], [x1], #16
  (packLdStSingleStruct false true true 2 31#5 2#2 false 1#2 1#5 0#5,
   .simdLdStSingle false true true 2 31#5 2#2 false 1#2 .x1 0#5),
  -- ld4 {v0.b..v3.b}[0], [x0], #4
  (packLdStSingleStruct true false true 4 31#5 0#2 false 0#2 0#5 0#5,
   .simdLdStSingle true false true 4 31#5 0#2 false 0#2 .x0 0#5),
  -- st4 {v0.b..v3.b}[0], [x1], #4
  (packLdStSingleStruct false false true 4 31#5 0#2 false 0#2 1#5 0#5,
   .simdLdStSingle false false true 4 31#5 0#2 false 0#2 .x1 0#5),
  -- ld4 {v0.h..v3.h}[1], [x0], #8
  (packLdStSingleStruct true false true 4 31#5 1#2 false 2#2 0#5 0#5,
   .simdLdStSingle true false true 4 31#5 1#2 false 2#2 .x0 0#5),
  -- st4 {v0.h..v3.h}[1], [x1], #8
  (packLdStSingleStruct false false true 4 31#5 1#2 false 2#2 1#5 0#5,
   .simdLdStSingle false false true 4 31#5 1#2 false 2#2 .x1 0#5),
  -- ld4 {v0.s..v3.s}[0], [x0], #16
  (0x0dffa000#32,
   .simdLdStSingle true false true 4 31#5 2#2 false 0#2 .x0 0#5),
  -- st4 {v0.s, v1.s, v2.s, v3.s}[0], [x1], #16
  (0x0dbfa020#32,
   .simdLdStSingle false false true 4 31#5 2#2 false 0#2 .x1 0#5),
  -- ld4 {v0.d..v3.d}[1], [x0], #32
  (packLdStSingleStruct true true true 4 31#5 2#2 false 1#2 0#5 0#5,
   .simdLdStSingle true true true 4 31#5 2#2 false 1#2 .x0 0#5),
  -- st4 {v0.d..v3.d}[1], [x1], #32
  (packLdStSingleStruct false true true 4 31#5 2#2 false 1#2 1#5 0#5,
   .simdLdStSingle false true true 4 31#5 2#2 false 1#2 .x1 0#5)
]

private def neonSingleStruct24Atom : CodeAtom := {
  id := { unit := "neon_generic_test", idx := 8 }
  debugName := ".text.neon_single_struct_24"
  bytes := encodeWords (neonSingleStruct24Insts.map Prod.fst ++ [retWord])
  relocs := []
}

private def neonSingleStruct24CFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := neonSingleStruct24Insts.map fun p => { inst := p.2 }
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def neonSingleStruct24IR : IRFn :=
  match liftFn neonSingleStruct24CFG (leafHints 3 1) with
  | some fn => fn
  | none => { name := "", entry := 0, params := [], retTys := [], allocas := [], blocks := [] }

private theorem neonSingleStruct24_decompiled :
    checkFnDecompiled neonSingleStruct24Atom neonSingleStruct24CFG (leafHints 3 1) neonSingleStruct24IR = true := by
  decide +kernel

/-- End-to-end `AbiCallOk` machine proof for
    `ld4r {v0.4s..v3.4s}, [x0]; st4 {v0.s, v1.s, v2.s, v3.s}[0], [x1], #16; ret`. -/
private def st4SingleAtom : CodeAtom := {
  id := { unit := "neon_generic_test", idx := 9 }
  debugName := ".text.neon_st4_single"
  bytes := encodeWords [
    packLdStStruct 0x0d200000#32 true false true 0#5 14#4 2#2 0#5 0#5,
    0x0dbfa020#32,
    retWord
  ]
  relocs := []
}

private def st4SingleCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .simdLd4r true 2#2 .x0 false 0#5 0#5 },
      { inst := .simdLdStSingle false false true 4 31#5 2#2 false 0#2 .x1 0#5 }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def st4SingleIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [{
    params := [.i64, .i64]
    ops := [
      .loadQ 1,
      .pure (.simdLd4rLane true 2#2 0) [0],
      .pure (.simdLd4rLane true 2#2 1) [1],
      .pure (.simdLd4rLane true 2#2 2) [2],
      .pure (.simdLd4rLane true 2#2 3) [3],
      .pure (.const64 16#64) [],
      .pure .add64 [6, 0],
      .pure (.simdPackSingle .W32 0) [5, 4, 3, 2],
      .storeQ 8 0
    ]
    term := .ret [9]
  }]
}

private theorem st4Single_decompiled :
    checkFnDecompiled st4SingleAtom st4SingleCFG (leafHints 2 1) st4SingleIR = true := by
  decide +kernel

private def st4SingleSpec (dq : Dfrac) (srcBs oldDstBs : List (BitVec 8)) : AbiSpec := {
  stackNeed := 0
  pre := fun rb => ptsTo rb.x0 dq srcBs ∗ ptsTo rb.x1 .full oldDstBs
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    ptsTo rb.x0 dq srcBs ∗
    (∃ₛ newBs, ⌜newBs.length = 16⌝ ∗ ptsTo rb.x1 .full newBs)
}

private theorem st4Single_abi_sound
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded st4SingleAtom pl)
    (dq : Dfrac) (srcBs oldDstBs : List (BitVec 8))
    (hsrc : srcBs.length = 16) (hdst : oldDstBs.length = 16) :
    AbiCallOk onExit (pl.atomAddr st4SingleAtom.id) ctx
      (st4SingleSpec dq srcBs oldDstBs) := by
  refine liftFnAtom_abi_sound st4SingleAtom st4SingleCFG (leafHints 2 1) st4SingleIR
    (calleeEnvEmpty pl) (st4SingleSpec dq srcBs oldDstBs) 2 1
    hctx st4Single_decompiled (by decide) rfl rfl rfl rfl {} calleeAbiEnv_empty ?_
  refine irFnOk_abi2 fun ab a0 a1 => ?_
  apply IRReaches.step_block rfl
  · refine wpOps_step ?_
    refine ⟨dq, srcBs, ptsTo a1 .full oldDstBs, hsrc, ?_, ?_⟩
    · simp only [Val.as64, st4SingleIR, allocasUninit, sepConj_emp, st4SingleSpec]
      exact Entails.rfl
    · refine wpOps_step ?_
      refine wpOps_step ?_
      refine wpOps_step ?_
      refine wpOps_step ?_
      refine wpOps_step ?_
      refine wpOps_step ?_
      refine wpOps_step ?_
      refine wpOps_step ?_
      refine ⟨ptsTo a0 dq srcBs, .inr ⟨oldDstBs, hdst, ?_⟩, ?_⟩
      · simp only [envGet, Val.as64]
        exact Entails.of_eq (by sep_perm)
      · refine wpOps.nil ?_
        simp only [wpTerm, envGetList, envGet, evalPureOp, Val.as64, Val.as128,
          abiCallPost, regsOfArgs, st4SingleSpec, st4SingleIR, allocasUninit, sepConj_emp]
        refine sepPure_intro rfl ?_
        refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
        refine sepConj_mono_right _ ?_
        refine Entails.trans (sepPure_intro ?_ Entails.rfl)
          (sepExists_intro (fun newBs => ⌜newBs.length = 16⌝ ∗ ptsTo a1 .full newBs) _)
        simp only [leBytes128, leBytes64, List.length_append, List.length_cons, List.length_nil]
  · intro _ _ _ h; exact False.elim h

/--
info: '_private.ProofLib.Testing.VDec.GenericNeonLd1Tests.0.VDec.Testing.GenericNeonLd1.st4Single_abi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms st4Single_abi_sound

end NeonMemTests

/-! ## 3. Negative Tests -/

section NegativeTests

/-- Post-index NEON structure load with `rn = .sp` is rejected by `liftFn`. -/
private def badSpPostCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [{ inst := .simdLdStMulti true true 0#2 4 .sp true 31#5 2#5 }]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private theorem badSpPost_rejected :
    liftFn badSpPostCFG (leafHints 1 0) = none := by
  decide +kernel

/-- Architecturally undefined `simdLdStMulti` (`size = 3#2, q = false`) is rejected by `liftFn`. -/
private def badSizeQCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [{ inst := .simdLdStMulti true false 3#2 2 .x0 false 0#5 0#5 }]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private theorem badSizeQ_rejected :
    liftFn badSizeQCFG (leafHints 1 0) = none := by
  decide +kernel

/-- Single-structure `ST3` (`selem = 3`) is rejected by `liftFn` (non-power-of-two contiguous store). -/
private def st3SingleCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .simdLd4r true 2#2 .x0 false 0#5 0#5 },
      { inst := .simdLdStSingle false false true 3 31#5 2#2 false 0#2 .x1 0#5 }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private theorem st3Single_rejected :
    liftFn st3SingleCFG (leafHints 2 0) = none := by
  decide +kernel

/-- Architecturally reserved `simdLdStSingle` (`scale = 2, sBit = true, size = 1`) is rejected by `liftFn`. -/
private def badSingleScaleSizeCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .simdLd4r true 2#2 .x0 false 0#5 0#5 },
      { inst := .simdLdStSingle false false false 4 0#5 2#2 true 1#2 .x1 0#5 }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private theorem badSingleScaleSize_rejected :
    liftFn badSingleScaleSizeCFG (leafHints 2 0) = none := by
  decide +kernel

/-- Post-index `simdLdStSingle` with `rn = .sp` is rejected by `liftFn`. -/
private def badSpPostSingleCFG : FnMachCFG := {
  entry := 0
  blocks := [{
    startOff := 0
    insts := [
      { inst := .simdLd4r true 2#2 .x0 false 0#5 0#5 },
      { inst := .simdLdStSingle false false true 4 31#5 2#2 false 0#2 .sp 0#5 }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private theorem badSpPostSingle_rejected :
    liftFn badSpPostSingleCFG (leafHints 2 0) = none := by
  decide +kernel

end NegativeTests

end VDec.Testing.GenericNeonLd1
