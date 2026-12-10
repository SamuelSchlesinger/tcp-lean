/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.Bridge
import ProofLib.Sep.Tactics

/-!
# End-to-End & Negative Regression Tests for `VDec.Extract` (`ProofLib.Testing.VDec.ExtractTests`)

Exercises the full verified pure / read-only decompilation-into-logic pipeline with **zero manual
IR proof lines**:
1. Pure register-only 10-instruction AArch64 DAG (`cmp`, `b.cc`, `madd`, `extr`/`ror`, `cset`, `ret`)
   → `checkFnDecompiled` (`decide +kernel`) + `extractPure` (`decide +kernel`) + `evalPure`
   translation validation + `liftFnAtom_extractPure_reg_sound` → `AtomSep.AbiCallOk`, with axioms
   pinned strictly to `[propext, Classical.choice, Quot.sound]`.
2. Read-only struct DAG (`ldrsh`, `ldr x`, `cmp`, `ccmp`, `cset`, `ret`) over `ptsTo base dq bs`
   → `regionsOwn [(base, dq, bs)]` → `liftFnAtom_extractPure_sound` → `AtomSep.AbiCallOk`, plus
   `abiCallOk_of_pure_spec_conseq` transfer to a custom `AbiSpec`.
3. Fuel-indexed byte-slice sum loop over `ptsTo base dq bs` → `evalPureFuel_sound` with
   `fuel := len + 2` → `liftFnAtom_pure_sound` → `AtomSep.AbiCallOk`.
4. `#guard_msgs` negative tests confirming `extractPure` rejects functions with `.store`, `.call`,
   `.allocaAddr`, or CFG cycles.
-/

public section

set_option autoImplicit false

namespace VDec.Testing

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

private def extractCalleeSymLocs : List (Loc × SymVal) :=
  CalleeReg.all.map (fun c => (.gpr c.toIdx, .savedCallee c))

/-! ## Test 1: Pure Register-Only 10-Instruction AArch64 DAG -/

private def pureRegDagBytes : List (BitVec 8) :=
  leBytes32 0xeb01001f#32 ++ -- cmp x0, x1
  leBytes32 0x540000a3#32 ++ -- b.cc #20 (off 4 -> 24)
  leBytes32 0x9b010803#32 ++ -- madd x3, x0, x1, x2
  leBytes32 0x93c01c64#32 ++ -- extr x4, x3, x0, #7
  leBytes32 0x93c43480#32 ++ -- ror x0, x4, #13
  leBytes32 0xd65f03c0#32 ++ -- ret
  leBytes32 0xca010003#32 ++ -- eor x3, x0, x1
  leBytes32 0xeb02007f#32 ++ -- cmp x3, x2
  leBytes32 0x9a9f17e0#32 ++ -- cset x0, eq
  leBytes32 0xd65f03c0#32    -- ret

def pureRegDagAtom : CodeAtom := {
  id := ⟨"extract_test", 1⟩
  debugName := "pure_reg_dag"
  align := 4
  bytes := pureRegDagBytes
  relocs := []
}

private def pureRegDagCfg : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [
    { startOff := 0
      insts := [{ inst := .addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 1#5) .LSL 0 }]
      term := some { inst := .bCond .CC 20#64 } },
    { startOff := 8
      insts := [
        { inst := .dataProc3 .W64 .MADD (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) (.gpr 2#5) },
        { inst := .extr .W64 (.gpr 4#5) (.gpr 3#5) (.gpr 0#5) 7 },
        { inst := .extr .W64 (.gpr 0#5) (.gpr 4#5) (.gpr 4#5) 13 }
      ]
      term := some { inst := .ret (.gpr 30#5) } },
    { startOff := 24
      insts := [
        { inst := .logicalShift .W64 .EOR (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 },
        { inst := .addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 2#5) .LSL 0 },
        { inst := .condSelect .W64 .CSINC (.gpr 0#5) .xzr .xzr .NE }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def pureRegDagHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [
    { spOff := 0, symLocs := extractCalleeSymLocs,
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)] },
    { spOff := 0, symLocs := extractCalleeSymLocs,
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)] },
    { spOff := 0, symLocs := extractCalleeSymLocs,
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)] }
  ]
  retRegs := [(.gpr 0#5, .i64)]
}

private def pureRegDagIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := [.i64, .i64, .i64]
      ops := [
        .pure .sub64 [2, 1],
        .pure .subFlags64 [3, 2]
      ]
      term := .condBr (.flags .CC 0) 2 [4, 3, 2] 1 [4, 3, 2] },
    { params := [.i64, .i64, .i64]
      ops := [
        .pure .madd64 [2, 1, 0],
        .pure (.extr64 7) [0, 3],
        .pure (.extr64 13) [0, 0]
      ]
      term := .ret [0] },
    { params := [.i64, .i64, .i64]
      ops := [
        .pure .xor64 [2, 1],
        .pure .sub64 [0, 1],
        .pure .subFlags64 [1, 2],
        .pure (.const64 0#64) [],
        .pure (.const64 0#64) [],
        .pure (.csinc64 .NE) [1, 0, 2]
      ]
      term := .ret [0] }
  ]
}

private def pureRegDagProg : PureProg :=
  { fn := pureRegDagIR, maxFuel := 3 }

private theorem pureRegDag_decompiled_ok :
    checkFnDecompiled pureRegDagAtom pureRegDagCfg pureRegDagHints pureRegDagIR = true := by
  decide +kernel

private theorem pureRegDag_extracted_ok :
    extractPure pureRegDagIR = some pureRegDagProg := by
  decide +kernel

/-- Clean pure functional specification for the 10-instruction register-only DAG. -/
def pureRegDagModel (x0 x1 x2 : BitVec 64) : BitVec 64 :=
  if x0 < x1 then
    if (x0 ^^^ x1) == x2 then 1#64 else 0#64
  else
    let m := x2 + x0 * x1
    let e := ((m ++ x0) >>> 7).truncate 64
    ((e ++ e) >>> 13).truncate 64

/-- Pure translation validation of `evalPure pureRegDagProg`: zero separation logic, zero IR tactics. -/
private theorem pureRegDag_eval_eq (symAddr : SymId → BitVec 64) (x0 x1 x2 : BitVec 64) :
    evalPure pureRegDagProg symAddr [] [.i64 x0, .i64 x1, .i64 x2] =
      some [.i64 (pureRegDagModel x0 x1 x2)] := by
  dsimp only [pureRegDagProg, pureRegDagIR, pureRegDagModel]
  ir_extract_eq
  have hcc : ConditionHolds .CC (subPState x0 x1) = decide (x0 < x1) := by
    simp [ConditionHolds, subPState_c]
    by_cases h : x0 < x1
    · have hnot : ¬ (x1 ≤ x0) := BitVec.not_le.mpr h
      simp [h, hnot]
    · have hle : x1 ≤ x0 := BitVec.not_lt.mp h
      simp [h, hle]
  rw [hcc]
  by_cases hlt : x0 < x1
  · simp only [hlt, decide_true, ↓reduceIte]
    have hne : ConditionHolds .NE (subPState (x0 ^^^ x1) x2) = !((x0 ^^^ x1) == x2) := by
      simp [ConditionHolds, subPState_z]
    rw [hne]
    cases (x0 ^^^ x1) == x2 <;> rfl
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- End-to-end `CodeAtom` → `AtomSep.AbiCallOk` with **0 manual IR proof lines**. -/
theorem pureRegDag_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded pureRegDagAtom pl) :
    AbiCallOk onExit (pl.atomAddr pureRegDagAtom.id) ctx
      (pureRegAbiSpec 0 (fun _ => True) (fun rb => pureRegDagModel rb.x0 rb.x1 rb.x2)) :=
  liftFnAtom_extractPure_reg_sound
    pureRegDagAtom pureRegDagCfg pureRegDagHints pureRegDagIR pureRegDagProg 3
    (fun _ => True) (fun rb => pureRegDagModel rb.x0 rb.x1 rb.x2)
    hctx pureRegDag_decompiled_ok (by decide +kernel) rfl rfl rfl
    pureRegDag_extracted_ok {}
    (fun rb _ => pureRegDag_eval_eq (symAddrOfSigs pl pureRegDagCfg.symSigs) rb.x0 rb.x1 rb.x2)

/-- info: 'VDec.Testing.pureRegDag_atom_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pureRegDag_atom_ok

/-! ## Test 2: Read-Only Struct DAG (`ldrsh` + `ldr x` + `ccmp` + `cset`) -/

private def readStructDagBytes : List (BitVec 8) :=
  leBytes32 0x79800002#32 ++ -- ldrsh x2, [x0, #0]
  leBytes32 0xf9400403#32 ++ -- ldr x3, [x0, #8]
  leBytes32 0xf100005f#32 ++ -- cmp x2, #0
  leBytes32 0xfa41a060#32 ++ -- ccmp x3, x1, #0, ge
  leBytes32 0x9a9f17e0#32 ++ -- cset x0, eq
  leBytes32 0xd65f03c0#32    -- ret

def readStructDagAtom : CodeAtom := {
  id := ⟨"extract_test", 2⟩
  debugName := "read_struct_dag"
  align := 4
  bytes := readStructDagBytes
  relocs := []
}

private def readStructDagCfg : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [{
    startOff := 0
    insts := [
      { inst := .ldr .W64 .H16 true (.gpr 2#5) (.Offset (.gpr 0#5) 0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 8#64) },
      { inst := .addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0#12 false },
      { inst := .condCompareReg .W64 true (.gpr 3#5) (.gpr 1#5) 0#4 .GE },
      { inst := .condSelect .W64 .CSINC (.gpr 0#5) .xzr .xzr .NE }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def readStructDagHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [
    { spOff := 0, symLocs := extractCalleeSymLocs,
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)] }
  ]
  retRegs := [(.gpr 0#5, .i64)]
}

private def readStructDagIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [{
    params := [.i64, .i64]
    ops := [
      .load .H16 true true 1,
      .pure (.const64 8#64) [],
      .pure .add64 [3, 0],
      .load .X64 false true 0,
      .pure (.const64 0#64) [],
      .pure .sub64 [4, 0],
      .pure .subFlags64 [5, 1],
      .pure (.ccmp64 .GE 0#4) [3, 7, 0],
      .pure (.const64 0#64) [],
      .pure (.const64 0#64) [],
      .pure (.csinc64 .NE) [1, 0, 2]
    ]
    term := .ret [0]
  }]
}

private def readStructDagProg : PureProg :=
  { fn := readStructDagIR, maxFuel := 1 }

private theorem readStructDag_decompiled_ok :
    checkFnDecompiled readStructDagAtom readStructDagCfg readStructDagHints readStructDagIR = true := by
  decide +kernel

private theorem readStructDag_extracted_ok :
    extractPure readStructDagIR = some readStructDagProg := by
  decide +kernel

/-- Pure functional model for the read-only struct inspection DAG. -/
def readStructDagModel (bs : List (BitVec 8)) (thresh : BitVec 64) : BitVec 64 :=
  let h16 : BitVec 64 := (word16OfBytesLE (AtomSep.Pure.readSlice bs 0 2) 0).signExtend 64
  let u64 : BitVec 64 := word64OfBytesLE (AtomSep.Pure.readSlice bs 8 8) 0
  if ConditionHolds .GE (subPState h16 0#64) && (u64 == thresh) then 1#64 else 0#64

private theorem readStructDag_eval_eq (symAddr : SymId → BitVec 64)
    (base thresh : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 16) :
    evalPure readStructDagProg symAddr [(base, bs)] [.i64 base, .i64 thresh] =
      some [.i64 (readStructDagModel bs thresh)] := by
  have hread0 : readMemRegions [(base, bs)] base .H16 = some (AtomSep.Pure.readSlice bs 0 2) := by
    simp [readMemRegions, MemWidth.bytes, hlen]
  have hread8 : readMemRegions [(base, bs)] (base + 8#64) .X64 = some (AtomSep.Pure.readSlice bs 8 8) := by
    have hsub : (base + 8#64 - base).toNat = 8 := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
    simp [readMemRegions, MemWidth.bytes, hsub, hlen]
  dsimp only [readStructDagProg, readStructDagIR, readStructDagModel]
  ir_extract_eq
  rw [hread0]
  ir_extract_eq
  rw [hread8]
  ir_extract_eq
  cases hge : ConditionHolds .GE (subPState ((word16OfBytesLE (AtomSep.Pure.readSlice bs 0 2) 0).signExtend 64) 0#64)
  · simp [ConditionHolds, PState.ofBits4]
  · simp only [↓reduceIte, Bool.true_and]
    have hne : ConditionHolds .NE (subPState (word64OfBytesLE (AtomSep.Pure.readSlice bs 8 8) 0) thresh) =
        !(word64OfBytesLE (AtomSep.Pure.readSlice bs 8 8) 0 == thresh) := by
      simp [ConditionHolds, subPState_z]
    rw [hne]
    cases (word64OfBytesLE (AtomSep.Pure.readSlice bs 8 8) 0 == thresh) <;> rfl

/-- End-to-end `CodeAtom` → `AtomSep.AbiCallOk` via `liftFnAtom_extractPure_sound` (0 manual IR proof lines). -/
theorem readStructDag_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (dq : Dfrac) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded readStructDagAtom pl) :
    AbiCallOk onExit (pl.atomAddr readStructDagAtom.id) ctx
      (pureAbiSpec 0 (fun _ => bs.length = 16) (fun rb => [(rb.x0, dq, bs)])
        (fun rb => readStructDagModel bs rb.x1)) :=
  liftFnAtom_extractPure_sound
    readStructDagAtom readStructDagCfg readStructDagHints readStructDagIR readStructDagProg 2
    (fun _ => bs.length = 16) (fun rb => [(rb.x0, dq, bs)])
    (fun rb => readStructDagModel bs rb.x1)
    hctx readStructDag_decompiled_ok (by decide +kernel) rfl rfl rfl
    readStructDag_extracted_ok {}
    (fun rb hlen =>
      readStructDag_eval_eq (symAddrOfSigs pl readStructDagCfg.symSigs) rb.x0 rb.x1 bs hlen)

/-- Consequence transfer to a custom campaign `AbiSpec` using `abiCallOk_of_pure_spec_conseq`. -/
def readStructCustomSpec (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb => ⌜bs.length = 16⌝ ∗ ptsTo rb.x0 dq bs
  post := fun rb rb' => ⌜rb'.x0 = readStructDagModel bs rb.x1⌝ ∗ ptsTo rb.x0 dq bs

theorem readStructDag_custom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (dq : Dfrac) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded readStructDagAtom pl) :
    AbiCallOk onExit (pl.atomAddr readStructDagAtom.id) ctx (readStructCustomSpec dq bs) :=
  abiCallOk_of_pure_spec_conseq
    (Nat.zero_le _)
    (fun _ => by dsimp only [readStructCustomSpec, regionsOwn]; sep_perm)
    (fun _ _ => by dsimp only [readStructCustomSpec, regionsOwn]; sep_perm)
    (readStructDag_atom_ok onExit pl ctx dq bs hctx)

/-! ## Test 3: Fuel-Indexed Byte-Slice Sum Loop (`fuel := len + 2`) -/

private def byteSumLoopBytes : List (BitVec 8) :=
  leBytes32 0xd2800002#32 ++ -- mov x2, #0
  leBytes32 0xb40000c1#32 ++ -- cbz x1, #24 (off 4 -> 28)
  leBytes32 0x39400003#32 ++ -- ldrb w3, [x0, #0]
  leBytes32 0x8b030042#32 ++ -- add x2, x2, x3
  leBytes32 0x91000400#32 ++ -- add x0, x0, #1
  leBytes32 0xf1000421#32 ++ -- subs x1, x1, #1
  leBytes32 0x54ffff81#32 ++ -- b.ne #-16 (off 24 -> 8)
  leBytes32 0xaa0203e0#32 ++ -- mov x0, x2
  leBytes32 0xd65f03c0#32    -- ret

def byteSumLoopAtom : CodeAtom := {
  id := ⟨"extract_test", 3⟩
  debugName := "byte_sum_loop"
  align := 4
  bytes := byteSumLoopBytes
  relocs := []
}

private def byteSumLoopCfg : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [
    { startOff := 0
      insts := [{ inst := .moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0 }]
      term := some { inst := .cbz .W64 false (.gpr 1#5) 24#64 } },
    { startOff := 8
      insts := [
        { inst := .ldr .W32 .B8 false (.gpr 3#5) (.Offset (.gpr 0#5) 0#64) },
        { inst := .addSubShift .W64 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 3#5) .LSL 0 },
        { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false },
        { inst := .addSubImm .W64 .SUBS (.gpr 1#5) (.gpr 1#5) 1#12 false }
      ]
      term := some { inst := .bCond .NE (BitVec.ofInt 64 (-16)) } },
    { startOff := 28
      insts := [{ inst := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 2#5) .LSL 0 }]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def byteSumLoopHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [
    { spOff := 0, symLocs := extractCalleeSymLocs,
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)] },
    { spOff := 0, symLocs := extractCalleeSymLocs,
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)] },
    { spOff := 0, symLocs := extractCalleeSymLocs,
      ssaLocs := [(.gpr 2#5, .i64)] }
  ]
  retRegs := [(.gpr 0#5, .i64)]
}

private def byteSumLoopIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := [.i64, .i64]
      ops := [.pure (.const64 0#64) []]
      term := .condBr (.eqZero64 1) 2 [0] 1 [2, 1, 0] },
    { params := [.i64, .i64, .i64]
      ops := [
        .load .B8 false false 2,
        .pure .zext32to64 [0],
        .pure .add64 [2, 0],
        .pure (.const64 1#64) [],
        .pure .add64 [6, 0],
        .pure (.const64 1#64) [],
        .pure .sub64 [7, 0],
        .pure .subFlags64 [8, 1]
      ]
      term := .condBr (.flags .NE 0) 1 [3, 1, 5] 2 [5] },
    { params := [.i64]
      ops := [
        .pure (.const64 0#64) [],
        .pure .or64 [0, 1]
      ]
      term := .ret [0] }
  ]
}

private theorem byteSumLoop_decompiled_ok :
    checkFnDecompiled byteSumLoopAtom byteSumLoopCfg byteSumLoopHints byteSumLoopIR = true := by
  decide +kernel

/-- Pure recursive byte-sum specification. -/
def sumBytes : List (BitVec 8) → BitVec 64
  | [] => 0#64
  | b :: rest => b.zeroExtend 64 + sumBytes rest

private theorem byteSumLoop_blk0 : byteSumLoopIR.blocks[0]? = some
    { params := [.i64, .i64]
      ops := [.pure (.const64 0#64) []]
      term := .condBr (.eqZero64 1) 2 [0] 1 [2, 1, 0] } := rfl

private theorem byteSumLoop_blk1 : byteSumLoopIR.blocks[1]? = some
    { params := [.i64, .i64, .i64]
      ops := [
        .load .B8 false false 2,
        .pure .zext32to64 [0],
        .pure .add64 [2, 0],
        .pure (.const64 1#64) [],
        .pure .add64 [6, 0],
        .pure (.const64 1#64) [],
        .pure .sub64 [7, 0],
        .pure .subFlags64 [8, 1]
      ]
      term := .condBr (.flags .NE 0) 1 [3, 1, 5] 2 [5] } := rfl

private theorem byteSumLoop_blk2 : byteSumLoopIR.blocks[2]? = some
    { params := [.i64]
      ops := [
        .pure (.const64 0#64) [],
        .pure .or64 [0, 1]
      ]
      term := .ret [0] } := rfl

/-- Pure functional induction for the loop body (zero separation logic, zero IR tactics). -/
private theorem byteSumLoop_body_eval (symAddr : SymId → BitVec 64)
    (base : BitVec 64) (bs : List (BitVec 8)) (hlt : bs.length < 2 ^ 64) :
    ∀ (rem off : Nat) (acc : BitVec 64),
      0 < rem → off + rem = bs.length →
      evalPureFuel byteSumLoopIR symAddr [(base, bs)] (rem + 1) 1
        [.i64 (base + BitVec.ofNat 64 off), .i64 (BitVec.ofNat 64 rem), .i64 acc] =
        some [.i64 (acc + sumBytes (bs.drop off))] := by
  intro rem
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ k ih =>
      intro off acc _ hoff
      have hoffLt : off < bs.length := by omega
      have hoff64 : off < 2 ^ 64 := by omega
      have hsub : (base + BitVec.ofNat 64 off - base).toNat = off := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64]
      have hdrop : bs.drop off = bs[off] :: bs.drop (off + 1) :=
        List.drop_eq_getElem_cons hoffLt
      have hread : readMemRegions [(base, bs)] (base + BitVec.ofNat 64 off) .B8 = some [bs[off]] := by
        have hslice : AtomSep.Pure.readSlice bs off 1 = [bs[off]] := by
          rw [AtomSep.Pure.readSlice, hdrop]; rfl
        have hbnd : off + 1 ≤ bs.length := by omega
        simp [readMemRegions, MemWidth.bytes, hsub, hbnd, hslice]
      rw [evalPureFuel_succ, byteSumLoop_blk1]
      ir_extract_step
      rw [hread]
      ir_extract_step
      simp only [List.headD_cons]
      have hzext : ((bs[off]).zeroExtend 32).zeroExtend 64 = (bs[off]).zeroExtend 64 := by
        apply BitVec.eq_of_toNat_eq
        simp
      rw [hzext]
      have hne : ConditionHolds .NE (subPState (BitVec.ofNat 64 (k + 1)) 1#64) =
          !(BitVec.ofNat 64 (k + 1) == 1#64) := by
        simp [ConditionHolds, subPState_z]
      simp only [hne]
      have hstepPtr : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hstepRem : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq
        have hk64 : k + 1 < 2 ^ 64 := by omega
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
        omega
      cases k with
      | zero =>
          simp only [Nat.zero_add, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [evalPureFuel_succ, byteSumLoop_blk2]
          ir_extract_step
          have hdrop1 : bs.drop (off + 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [hdrop, hdrop1]
          simp [sumBytes]
      | succ k' =>
          have hnotOne : (BitVec.ofNat 64 (k' + 1 + 1) == 1#64) = false := by
            apply beq_false_of_ne
            intro heq
            have htn := congrArg BitVec.toNat heq
            have hk64 : k' + 1 + 1 < 2 ^ 64 := by omega
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at htn
          simp only [hnotOne, Bool.not_false, ↓reduceIte]
          rw [hstepPtr, hstepRem]
          have hrec := ih (off + 1) (acc + (bs[off]).zeroExtend 64) (by omega) (by omega)
          rw [hrec, hdrop]
          simp [sumBytes, BitVec.add_assoc]

/-- Whole-function `evalPureFuel` equation with `fuel := len + 2`. -/
private theorem byteSumLoop_eval (symAddr : SymId → BitVec 64)
    (base len : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = len.toNat) :
    evalPureFuel byteSumLoopIR symAddr [(base, bs)] (len.toNat + 2) 0 [.i64 base, .i64 len] =
      some [.i64 (sumBytes bs)] := by
  have hlt : bs.length < 2 ^ 64 := by rw [hlen]; exact len.isLt
  rw [evalPureFuel_succ, byteSumLoop_blk0]
  ir_extract_step
  by_cases hz : len = 0#64
  · subst hz
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [evalPureFuel_succ, byteSumLoop_blk2]
    ir_extract_step
    simp [sumBytes]
  · have hbeq : (len == 0#64) = false := beq_false_of_ne hz
    have hpos : 0 < len.toNat := by
      rcases Nat.eq_zero_or_pos len.toNat with h0 | hp
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hz
      · exact hp
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hbase0 : base = base + BitVec.ofNat 64 0 := by simp
    have hlenOf : len = BitVec.ofNat 64 len.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp
    rw [hbase0, hlenOf]
    have hbody := byteSumLoop_body_eval symAddr base bs hlt len.toNat 0 0#64 hpos (by omega)
    simpa [List.drop_zero] using hbody

/-- End-to-end loop `CodeAtom` → `AtomSep.AbiCallOk` via `liftFnAtom_pure_sound` (0 manual IR proof lines). -/
theorem byteSumLoop_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (dq : Dfrac) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded byteSumLoopAtom pl) :
    AbiCallOk onExit (pl.atomAddr byteSumLoopAtom.id) ctx
      (pureAbiSpec 0 (fun rb => bs.length = rb.x1.toNat) (fun rb => [(rb.x0, dq, bs)])
        (fun _ => sumBytes bs)) :=
  liftFnAtom_pure_sound
    byteSumLoopAtom byteSumLoopCfg byteSumLoopHints byteSumLoopIR 2
    (fun rb => bs.length = rb.x1.toNat)
    (fun rb => [(rb.x0, dq, bs)])
    (fun _ => sumBytes bs)
    (fun rb => rb.x1.toNat + 2)
    hctx byteSumLoop_decompiled_ok (by decide +kernel) rfl rfl rfl {}
    (fun rb hlen =>
      byteSumLoop_eval (symAddrOfSigs pl byteSumLoopCfg.symSigs) rb.x0 rb.x1 bs hlen)

/-- info: 'VDec.Testing.byteSumLoop_atom_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms byteSumLoop_atom_ok

/-! ## Test 4: Negative Tests (`extractPure` Rejects Store, Call, Alloca, and Cycles) -/

private def storeFn : IRFn := {
  entry := 0, params := [.i64, .i64], retTys := [.i64], allocas := []
  blocks := [{
    params := [.i64, .i64]
    ops := [.store .X64 1 0]
    term := .ret [0]
  }]
}

private def callFn : IRFn := {
  entry := 0, params := [.i64], retTys := [.i64], allocas := []
  blocks := [{
    params := [.i64]
    ops := [.call 0 [0] 1]
    term := .ret [0]
  }]
}

private def cycleFn : IRFn := {
  entry := 0, params := [.i64], retTys := [.i64], allocas := []
  blocks := [{
    params := [.i64]
    ops := []
    term := .jump 0 [0]
  }]
}

private def allocaAddrFn : IRFn := {
  entry := 0, params := [.i64], retTys := [.i64], allocas := []
  blocks := [{
    params := [.i64]
    ops := [.pure (.allocaAddr 0 0) []]
    term := .ret [0]
  }]
}

private theorem extractPure_rejects_impure_and_cyclic :
    extractPure storeFn = none ∧
    extractPure callFn = none ∧
    extractPure cycleFn = none ∧
    extractPure byteSumLoopIR = none ∧
    extractPure allocaAddrFn = none := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (extractPure storeFn).isSome = true
is false -/
#guard_msgs in
private theorem extractPure_store_not_some : (extractPure storeFn).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (extractPure callFn).isSome = true
is false -/
#guard_msgs in
private theorem extractPure_call_not_some : (extractPure callFn).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (extractPure cycleFn).isSome = true
is false -/
#guard_msgs in
private theorem extractPure_cycle_not_some : (extractPure cycleFn).isSome = true := by
  decide +kernel

/-- error: Tactic `decide` proved that the proposition
  (extractPure byteSumLoopIR).isSome = true
is false -/
#guard_msgs in
private theorem extractPure_loop_not_some : (extractPure byteSumLoopIR).isSome = true := by
  decide +kernel

end VDec.Testing
