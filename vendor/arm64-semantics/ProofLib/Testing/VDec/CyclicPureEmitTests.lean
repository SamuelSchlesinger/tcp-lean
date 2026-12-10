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
import ProofLib.Pure.Slice

/-!
# End-to-End Tests for Cyclic `--emit-pure` (`ProofLib.Testing.VDec.CyclicPureEmitTests`)

Exercises verbatim `arm64-decompile --mode fn --emit-pure` output on two cyclic loops:
1. `scanByte` (cyclic RO loop counting `0x0a` bytes in a buffer): proves loop correctness directly
   over the generated `mutual` function `scanBytePureFuelBlk1` / `scanBytePureFuel` and bridges to
   `AtomSep.AbiCallOk` via `scanBytePureFuel_eq_some` + `liftFnAtom_pure_sound`.
2. `incBuf` (cyclic RW void loop incrementing every byte in place): proves loop correctness
   directly over `incBufPureFuelBlk1` / `incBufPureFuel` and bridges to `AtomSep.AbiCallOk` via
   `incBufPureFuel_eq_some` + `liftFnAtom_state_void_sound`.
3. Pins `#print axioms` strictly to `[propext, Classical.choice, Quot.sound]`.
-/

public section

set_option autoImplicit false

namespace VDec.Testing

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

/-! ## Test 1: Cyclic RO Byte-Scanning Loop (`scanByte`) -/

@[expose] def scanByteAtom : CodeAtom := {
  id := ⟨"cyclic_pure_emit_test", 1⟩
  debugName := ".text.scan_byte"
  align := 4
  bytes := [
    0xe8#8, 0x03#8, 0x1f#8, 0xaa#8,
    0xc1#8, 0x00#8, 0x00#8, 0xb4#8,
    0x09#8, 0x14#8, 0x40#8, 0x38#8,
    0x3f#8, 0x29#8, 0x00#8, 0x71#8,
    0x08#8, 0x15#8, 0x88#8, 0x9a#8,
    0x21#8, 0x04#8, 0x00#8, 0xf1#8,
    0x81#8, 0xff#8, 0xff#8, 0x54#8,
    0xe0#8, 0x03#8, 0x08#8, 0xaa#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

-- Verbatim `arm64-decompile --mode fn --emit-pure` output for `scanByteAtom`:

private def scanByte_blkBytes_0 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xc1#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def scanByte_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x18#64 } }

private def scanByte_blkBytes_1 : List (BitVec 8) :=
  [0x09#8, 0x14#8, 0x40#8, 0x38#8, 0x3f#8, 0x29#8, 0x00#8, 0x71#8, 0x08#8, 0x15#8, 0x88#8, 0x9a#8, 0x21#8, 0x04#8, 0x00#8, 0xf1#8, 0x81#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def scanByte_blk_1 : FnMachBlock :=
  { startOff := 8,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.PostIndex (.gpr 0#5) 0x1#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 10#12 false },
      { inst := .condSelect .W64 .CSINC (.gpr 8#5) (.gpr 8#5) (.gpr 8#5) .NE },
      { inst := .addSubImm .W64 .SUBS (.gpr 1#5) (.gpr 1#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff0#64 } }

private def scanByte_blkBytes_2 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def scanByte_blk_2 : FnMachBlock :=
  { startOff := 28,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def scanByteMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [scanByte_blk_0, scanByte_blk_1, scanByte_blk_2] }

@[expose] def scanByteHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 8#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

abbrev scanByte_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],
      .pure (.const64 0x0#64) [],
      .pure .or64 [1, 0]
    ],
    term := .condBr (.eqZero64 3) 2 [0] 1 [4, 0, 3] }

abbrev scanByte_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],
      .pure .add64 [3, 0],
      .load .B8 false false 4,
      .pure (.const32 0xa#32) [],
      .pure .sub32 [1, 0],
      .pure .subFlags32 [2, 1],
      .pure (.csinc64 .NE) [7, 7, 0],
      .pure (.const64 0x1#64) [],
      .pure .sub64 [8, 0],
      .pure .subFlags64 [9, 1]
    ],
    term := .condBr (.flags .NE 0) 1 [8, 3, 1] 2 [3] }

abbrev scanByte_ir_2 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],
      .pure .or64 [0, 1]
    ],
    term := .ret [0] }

@[expose] def scanByteIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [scanByte_ir_0, scanByte_ir_1, scanByte_ir_2] }

private def scanByteBlockOffs : List Nat := [0, 8, 28]

private def scanByteChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], scanByte_blkBytes_0), ([], scanByte_blkBytes_1), ([], scanByte_blkBytes_2)]

private def scanByteTail : List (BitVec 8) := []

private theorem scanByte_meta_ok :
    checkFnCertMeta scanByteAtom scanByteMachCFG scanByteHints scanByteIR scanByteChunks scanByteTail scanByteBlockOffs = true := by
  decide +kernel

private theorem scanByte_blk0_mach :
    checkFnMachBlockBytes scanByteAtom.relocs scanByte_blkBytes_0 scanByte_blk_0 = true := by
  decide +kernel
private theorem scanByte_blk0_lift :
    (liftFnBlockFast scanByteBlockOffs scanByteHints 0 scanByte_blk_0 == some scanByte_ir_0) = true := by
  decide +kernel
private theorem scanByte_blk1_mach :
    checkFnMachBlockBytes scanByteAtom.relocs scanByte_blkBytes_1 scanByte_blk_1 = true := by
  decide +kernel
private theorem scanByte_blk1_lift :
    (liftFnBlockFast scanByteBlockOffs scanByteHints 1 scanByte_blk_1 == some scanByte_ir_1) = true := by
  decide +kernel
private theorem scanByte_blk2_mach :
    checkFnMachBlockBytes scanByteAtom.relocs scanByte_blkBytes_2 scanByte_blk_2 = true := by
  decide +kernel
private theorem scanByte_blk2_lift :
    (liftFnBlockFast scanByteBlockOffs scanByteHints 2 scanByte_blk_2 == some scanByte_ir_2) = true := by
  decide +kernel

theorem scanByte_decompiled :
    checkFnDecompiled scanByteAtom scanByteMachCFG scanByteHints scanByteIR = true :=
  checkFnDecompiled_of_perBlock scanByteChunks scanByteTail scanByteBlockOffs scanByte_meta_ok
    (.cons scanByte_blk0_mach (.cons scanByte_blk1_mach (.cons scanByte_blk2_mach .nil)))
    (.cons scanByte_blk0_lift (.cons scanByte_blk1_lift (.cons scanByte_blk2_lift .nil)))

theorem scanByte_all64 : scanByteHints.allBlockIn64 = true := by
  decide +kernel

mutual
@[expose] def scanBytePureFuelBlk0 (mem : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → Option (BitVec 64)
  | 0, _, _ => none
  | fuel + 1, p0, p1 =>
      let v2 : BitVec 64 := 0x0#64
      let v3 : BitVec 64 := 0x0#64
      let v4 : BitVec 64 := v2 ||| v3
      if p1 == 0#64 then
        scanBytePureFuelBlk2 mem fuel v4
      else
        scanBytePureFuelBlk1 mem fuel p0 v4 p1

@[expose] def scanBytePureFuelBlk1 (mem : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, p2 => do
      let v3 : BitVec 64 := 0x1#64
      let v4 : BitVec 64 := p0 + v3
      let bs5 ← readMemRegions mem p0 .B8
      let v5 : BitVec 32 := (bs5.headD 0#8).zeroExtend 32
      let v6 : BitVec 32 := 0xa#32
      let v8 : PState := subPState v5 v6
      let v9 : BitVec 64 := if Arm64.ConditionHolds .NE v8 then p1 else p1 + 1#64
      let v10 : BitVec 64 := 0x1#64
      let v11 : BitVec 64 := p2 - v10
      let v12 : PState := subPState p2 v10
      if Arm64.ConditionHolds .NE v12 then
        scanBytePureFuelBlk1 mem fuel v4 v9 v11
      else
        scanBytePureFuelBlk2 mem fuel v9

@[expose] def scanBytePureFuelBlk2 (_mem : List ReadRegion) : Nat → BitVec 64 → Option (BitVec 64)
  | 0, _ => none
  | _ + 1, p0 =>
      let v1 : BitVec 64 := 0x0#64
      let v2 : BitVec 64 := v1 ||| p0
      some v2
end

@[expose] def scanBytePureFuel (mem : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) : Option (BitVec 64) :=
  scanBytePureFuelBlk0 mem fuel a0 a1

theorem scanByte_noAllocas : scanByteIR.allocas = [] := rfl

private theorem scanBytePureFuelBlks_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion)
    (fuel : Nat) :
    (∀ (p0 : BitVec 64) (p1 : BitVec 64),
      evalPureFuel scanByteIR symAddr mem fuel 0 [.i64 p0, .i64 p1] =
        (scanBytePureFuelBlk0 mem fuel p0 p1).map (fun r => [.i64 r])) ∧
    (∀ (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64),
      evalPureFuel scanByteIR symAddr mem fuel 1 [.i64 p0, .i64 p1, .i64 p2] =
        (scanBytePureFuelBlk1 mem fuel p0 p1 p2).map (fun r => [.i64 r])) ∧
    (∀ (p0 : BitVec 64),
      evalPureFuel scanByteIR symAddr mem fuel 2 [.i64 p0] =
        (scanBytePureFuelBlk2 mem fuel p0).map (fun r => [.i64 r])) := by
  induction fuel with
  | zero =>
      exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  | succ fuel ih =>
      rcases ih with ⟨_, ih1, ih2⟩
      refine ⟨?_, ?_, ?_⟩
      · intro p0 p1
        rw [evalPureFuel_succ_blk (blk := scanByte_ir_0) rfl, scanBytePureFuelBlk0.eq_2]
        dsimp only [scanByte_ir_0]
        ir_pure_blk_ops
        ir_pure_blk_term
        refine ite_bool_congr_map _ _ _ _ ?_ ?_
        · exact ih2 _
        · exact ih1 _ _ _
      · intro p0 p1 p2
        rw [evalPureFuel_succ_blk (blk := scanByte_ir_1) rfl, scanBytePureFuelBlk1.eq_2]
        dsimp only [scanByte_ir_1]
        ir_pure_blk_ops
        ir_pure_blk_load
        ir_pure_blk_term
        refine ite_bool_congr_map _ _ _ _ ?_ ?_
        · exact ih1 _ _ _
        · exact ih2 _
      · intro p0
        rw [evalPureFuel_succ_blk (blk := scanByte_ir_2) rfl, scanBytePureFuelBlk2.eq_2]
        dsimp only [scanByte_ir_2]
        ir_pure_blk_ops
        ir_pure_blk_ret

theorem scanBytePureFuelBlk0_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalPureFuel scanByteIR symAddr mem fuel 0 [.i64 p0, .i64 p1] =
      (scanBytePureFuelBlk0 mem fuel p0 p1).map (fun r => [.i64 r]) :=
  (scanBytePureFuelBlks_eq symAddr mem fuel).1 p0 p1

theorem scanBytePureFuelBlk1_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) :
    evalPureFuel scanByteIR symAddr mem fuel 1 [.i64 p0, .i64 p1, .i64 p2] =
      (scanBytePureFuelBlk1 mem fuel p0 p1 p2).map (fun r => [.i64 r]) :=
  (scanBytePureFuelBlks_eq symAddr mem fuel).2.1 p0 p1 p2

theorem scanBytePureFuelBlk2_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel scanByteIR symAddr mem fuel 2 [.i64 p0] =
      (scanBytePureFuelBlk2 mem fuel p0).map (fun r => [.i64 r]) :=
  (scanBytePureFuelBlks_eq symAddr mem fuel).2.2 p0

theorem scanBytePureFuel_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) :
    evalPureFuel scanByteIR symAddr mem fuel scanByteIR.entry [.i64 a0, .i64 a1] =
      (scanBytePureFuel mem fuel a0 a1).map (fun r => [.i64 r]) :=
  scanBytePureFuelBlk0_eq symAddr mem fuel a0 a1

theorem scanBytePureFuel_eq_some (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) {r : BitVec 64}
    (h : scanBytePureFuel mem fuel a0 a1 = some r) :
    evalPureFuel scanByteIR symAddr mem fuel scanByteIR.entry [.i64 a0, .i64 a1] = some [.i64 r] := by
  rw [scanBytePureFuel_eq, h]; rfl

-- Functional proof directly over `scanBytePureFuelBlk*` (zero `evalPureFuel` boilerplate):

@[expose] def countNL (bs : List (BitVec 8)) : Nat :=
  bs.countP (fun b => b == 0x0a#8)

private theorem scanBytePureFuelBlk1_ok (base : BitVec 64) (bs : List (BitVec 8))
    (hlt : bs.length < 2 ^ 64) :
    ∀ (rem off acc : Nat), 0 < rem → off + rem = bs.length →
      scanBytePureFuelBlk1 [(base, bs)] (rem + 1)
        (base + BitVec.ofNat 64 off) (BitVec.ofNat 64 acc) (BitVec.ofNat 64 rem) =
        some (BitVec.ofNat 64 (acc + countNL (bs.drop off)))
  | 0, _, _, hpos, _ => by omega
  | k + 1, off, acc, _, hoff => by
      have hoff_lt : off < bs.length := by omega
      have hdrop : bs.drop off = bs[off]'hoff_lt :: bs.drop (off + 1) :=
        List.drop_eq_getElem_cons hoff_lt
      have hread : readMemRegions [(base, bs)] (base + BitVec.ofNat 64 off) .B8 =
          some [bs[off]'hoff_lt] := by
        have hsub : (base + BitVec.ofNat 64 off - base).toNat = off := by
          rw [BitVec.add_comm, BitVec.add_sub_cancel]
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega)]
        have hslice : AtomSep.Pure.readSlice bs off 1 = [bs[off]'hoff_lt] := by
          rw [AtomSep.Pure.readSlice, hdrop]; rfl
        simp [readMemRegions, MemWidth.bytes, hsub, show off + 1 ≤ bs.length by omega, hslice]
      rw [scanBytePureFuelBlk1.eq_2, hread]
      simp only [Bind.bind, Option.bind_some, List.headD_cons, ConditionHolds, subPState_z]
      have hcmp : ((bs[off]'hoff_lt).zeroExtend 32 == 0x0a#32) = (bs[off]'hoff_lt == 0x0a#8) := by
        cases h : (bs[off]'hoff_lt == 0x0a#8)
        · simp only [beq_eq_false_iff_ne] at h ⊢
          intro heq
          apply h
          have hnat := congrArg BitVec.toNat heq
          have hlt8 : (bs[off]'hoff_lt).toNat < 2 ^ 32 := Nat.lt_trans (bs[off]'hoff_lt).isLt (by decide)
          simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt8] at hnat
          exact BitVec.eq_of_toNat_eq (by simpa using hnat)
        · simp only [beq_iff_eq] at h ⊢; rw [h]; rfl
      simp only [hcmp]
      have hstep :
          (if (!(bs[off]'hoff_lt == 0x0a#8)) = true then BitVec.ofNat 64 acc
           else BitVec.ofNat 64 acc + 1#64) =
          BitVec.ofNat 64 (acc + if bs[off]'hoff_lt == 0x0a#8 then 1 else 0) := by
        cases (bs[off]'hoff_lt == 0x0a#8) <;> simp [BitVec.ofNat_add]
      rw [hstep]
      cases k with
      | zero =>
          simp only [Nat.zero_add, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [scanBytePureFuelBlk2.eq_2, hdrop, List.drop_eq_nil_of_le (by omega)]
          simp [countNL]
      | succ k' =>
          have hne : (BitVec.ofNat 64 (k' + 2) == 0x1#64) = false := beq_false_of_ne fun heq => by
            have := congrArg BitVec.toNat heq
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k' + 2 < 2 ^ 64 by omega)] at this
          have hptr : base + BitVec.ofNat 64 off + 0x1#64 = base + BitVec.ofNat 64 (off + 1) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have hrem : BitVec.ofNat 64 (k' + 2) - 0x1#64 = BitVec.ofNat 64 (k' + 1) := by
            rw [show BitVec.ofNat 64 (k' + 2) = BitVec.ofNat 64 (k' + 1) + 0x1#64 by
                  rw [← BitVec.ofNat_add]]
            exact BitVec.add_sub_cancel _ _
          simp only [hne, Bool.not_false, ↓reduceIte, hptr, hrem]
          rw [scanBytePureFuelBlk1_ok base bs hlt (k' + 1) (off + 1)
                (acc + if bs[off]'hoff_lt == 0x0a#8 then 1 else 0) (by omega) (by omega)]
          simp only [countNL, hdrop, List.countP_cons]
          cases (bs[off]'hoff_lt == 0x0a#8) <;> simp [Nat.add_assoc, Nat.add_comm]

private theorem scanBytePureFuel_ok (base len : BitVec 64) (bs : List (BitVec 8))
    (hlen : len.toNat = bs.length) :
    scanBytePureFuel [(base, bs)] (bs.length + 2) base len =
      some (BitVec.ofNat 64 (countNL bs)) := by
  have hlt : bs.length < 2 ^ 64 := hlen ▸ len.isLt
  unfold scanBytePureFuel
  rw [scanBytePureFuelBlk0.eq_2]
  by_cases hz : len = 0#64
  · subst hz
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hnil
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [scanBytePureFuelBlk2.eq_2]
    simp [countNL]
  · have hpos : 0 < bs.length :=
      Nat.pos_of_ne_zero fun h0 => hz (BitVec.eq_of_toNat_eq (by simpa [h0] using hlen))
    have hlen_bv : len = BitVec.ofNat 64 bs.length :=
      BitVec.eq_of_toNat_eq (by simp [hlen, Nat.mod_eq_of_lt hlt])
    simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
    rw [show (0x0#64 ||| 0x0#64) = BitVec.ofNat 64 0 from rfl,
        show base = base + BitVec.ofNat 64 0 by simp, hlen_bv]
    simpa [List.drop_zero, Nat.zero_add] using
      scanBytePureFuelBlk1_ok base bs hlt bs.length 0 0 hpos (by omega)

theorem scanByte_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr scanByteAtom.id) (CodeAtomLoaded scanByteAtom pl)
      (pureAbiSpec 0 (fun rb => rb.x1.toNat = bs.length)
        (fun rb => [(rb.x0, dq, bs)]) (fun _ => BitVec.ofNat 64 (countNL bs))) :=
  liftFnAtom_pure_sound scanByteAtom scanByteMachCFG scanByteHints scanByteIR 2
    (fun rb => rb.x1.toNat = bs.length) (fun rb => [(rb.x0, dq, bs)])
    (fun _ => BitVec.ofNat 64 (countNL bs)) (fun _ => bs.length + 2)
    (Entails.refl _) scanByte_decompiled scanByte_all64 rfl rfl rfl {}
    (fun rb hlen => scanBytePureFuel_eq_some _ _ _ rb.x0 rb.x1
      (scanBytePureFuel_ok rb.x0 rb.x1 bs hlen))
    (by decide) scanByte_noAllocas

/-! ## Test 2: Cyclic RW Void In-Place Loop (`incBuf`) -/

@[expose] def incBufAtom : CodeAtom := {
  id := ⟨"cyclic_pure_emit_test", 2⟩
  debugName := ".text.inc_buf"
  align := 4
  bytes := [
    0xc1#8, 0x00#8, 0x00#8, 0xb4#8,
    0x08#8, 0x00#8, 0x40#8, 0x39#8,
    0x08#8, 0x05#8, 0x00#8, 0x11#8,
    0x08#8, 0x14#8, 0x00#8, 0x38#8,
    0x21#8, 0x04#8, 0x00#8, 0xf1#8,
    0x81#8, 0xff#8, 0xff#8, 0x54#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

-- Verbatim `arm64-decompile --mode fn --emit-pure` output for `incBufAtom`:

private def incBuf_blkBytes_0 : List (BitVec 8) :=
  [0xc1#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def incBuf_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x18#64 } }

private def incBuf_blkBytes_1 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x40#8, 0x39#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0x08#8, 0x14#8, 0x00#8, 0x38#8, 0x21#8, 0x04#8, 0x00#8, 0xf1#8, 0x81#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def incBuf_blk_1 : FnMachBlock :=
  { startOff := 4,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .B8 (.gpr 8#5) (.PostIndex (.gpr 0#5) 0x1#64) },
      { inst := .addSubImm .W64 .SUBS (.gpr 1#5) (.gpr 1#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff0#64 } }

private def incBuf_blkBytes_2 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def incBuf_blk_2 : FnMachBlock :=
  { startOff := 24,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def incBufMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [incBuf_blk_0, incBuf_blk_1, incBuf_blk_2] }

@[expose] def incBufHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [], hasFlags := false }
    ],
    retRegs := [] }

abbrev incBuf_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 0) 2 [] 1 [1, 0] }

abbrev incBuf_ir_1 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .load .B8 false false 1,
      .pure (.const32 0x1#32) [],
      .pure .add32 [1, 0],
      .pure (.const64 0x1#64) [],
      .pure .add64 [5, 0],
      .store .B8 6 2,
      .pure (.const64 0x1#64) [],
      .pure .sub64 [6, 0],
      .pure .subFlags64 [7, 1]
    ],
    term := .condBr (.flags .NE 0) 1 [3, 1] 2 [] }

abbrev incBuf_ir_2 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

@[expose] def incBufIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [],
    allocas := [],
    blocks := [incBuf_ir_0, incBuf_ir_1, incBuf_ir_2] }

private def incBufBlockOffs : List Nat := [0, 4, 24]

private def incBufChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], incBuf_blkBytes_0), ([], incBuf_blkBytes_1), ([], incBuf_blkBytes_2)]

private def incBufTail : List (BitVec 8) := []

private theorem incBuf_meta_ok :
    checkFnCertMeta incBufAtom incBufMachCFG incBufHints incBufIR incBufChunks incBufTail incBufBlockOffs = true := by
  decide +kernel

private theorem incBuf_blk0_mach :
    checkFnMachBlockBytes incBufAtom.relocs incBuf_blkBytes_0 incBuf_blk_0 = true := by
  decide +kernel
private theorem incBuf_blk0_lift :
    (liftFnBlockFast incBufBlockOffs incBufHints 0 incBuf_blk_0 == some incBuf_ir_0) = true := by
  decide +kernel
private theorem incBuf_blk1_mach :
    checkFnMachBlockBytes incBufAtom.relocs incBuf_blkBytes_1 incBuf_blk_1 = true := by
  decide +kernel
private theorem incBuf_blk1_lift :
    (liftFnBlockFast incBufBlockOffs incBufHints 1 incBuf_blk_1 == some incBuf_ir_1) = true := by
  decide +kernel
private theorem incBuf_blk2_mach :
    checkFnMachBlockBytes incBufAtom.relocs incBuf_blkBytes_2 incBuf_blk_2 = true := by
  decide +kernel
private theorem incBuf_blk2_lift :
    (liftFnBlockFast incBufBlockOffs incBufHints 2 incBuf_blk_2 == some incBuf_ir_2) = true := by
  decide +kernel

theorem incBuf_decompiled :
    checkFnDecompiled incBufAtom incBufMachCFG incBufHints incBufIR = true :=
  checkFnDecompiled_of_perBlock incBufChunks incBufTail incBufBlockOffs incBuf_meta_ok
    (.cons incBuf_blk0_mach (.cons incBuf_blk1_mach (.cons incBuf_blk2_mach .nil)))
    (.cons incBuf_blk0_lift (.cons incBuf_blk1_lift (.cons incBuf_blk2_lift .nil)))

theorem incBuf_all64 : incBufHints.allBlockIn64 = true := by
  decide +kernel

mutual
@[expose] def incBufPureFuelBlk0 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, rw =>
      if p1 == 0#64 then
        incBufPureFuelBlk2 ro fuel rw
      else
        incBufPureFuelBlk1 ro fuel p0 p1 rw

@[expose] def incBufPureFuelBlk1 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, rw => do
      let bs2 ← readStateMem ro rw p0 .B8
      let v2 : BitVec 32 := (bs2.headD 0#8).zeroExtend 32
      let v3 : BitVec 32 := 0x1#32
      let v4 : BitVec 32 := v2 + v3
      let v5 : BitVec 64 := 0x1#64
      let v6 : BitVec 64 := p0 + v5
      let rw ← writeRWRegions rw p0 [v4.truncate 8]
      let v7 : BitVec 64 := 0x1#64
      let v8 : BitVec 64 := p1 - v7
      let v9 : PState := subPState p1 v7
      if Arm64.ConditionHolds .NE v9 then
        incBufPureFuelBlk1 ro fuel v6 v8 rw
      else
        incBufPureFuelBlk2 ro fuel rw

@[expose] def incBufPureFuelBlk2 (_ro : List ReadRegion) : Nat → List RWRegion → Option (List RWRegion)
  | 0, _ => none
  | _ + 1, rw =>
      some rw
end

@[expose] def incBufPureFuel (ro : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) :=
  incBufPureFuelBlk0 ro fuel a0 a1 rw

theorem incBuf_noAllocas : incBufIR.allocas = [] := rfl

private theorem incBufPureFuelBlks_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (fuel : Nat) :
    (∀ (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion),
      evalStateFuel incBufIR symAddr ro fuel 0 [.i64 p0, .i64 p1] rw =
        (incBufPureFuelBlk0 ro fuel p0 p1 rw).map (fun rw' => ([], rw'))) ∧
    (∀ (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion),
      evalStateFuel incBufIR symAddr ro fuel 1 [.i64 p0, .i64 p1] rw =
        (incBufPureFuelBlk1 ro fuel p0 p1 rw).map (fun rw' => ([], rw'))) ∧
    (∀ (rw : List RWRegion),
      evalStateFuel incBufIR symAddr ro fuel 2 [] rw =
        (incBufPureFuelBlk2 ro fuel rw).map (fun rw' => ([], rw'))) := by
  induction fuel with
  | zero =>
      exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  | succ fuel ih =>
      rcases ih with ⟨_, ih1, ih2⟩
      refine ⟨?_, ?_, ?_⟩
      · intro p0 p1 rw
        rw [evalStateFuel_succ_blk (blk := incBuf_ir_0) rfl, incBufPureFuelBlk0.eq_2]
        dsimp only [incBuf_ir_0]
        ir_state_blk_ops
        ir_state_blk_term
        refine ite_bool_congr_map _ _ _ _ ?_ ?_
        · exact ih2 _
        · exact ih1 _ _ _
      · intro p0 p1 rw
        rw [evalStateFuel_succ_blk (blk := incBuf_ir_1) rfl, incBufPureFuelBlk1.eq_2]
        dsimp only [incBuf_ir_1]
        ir_state_blk_ops
        ir_state_blk_load
        ir_state_blk_store
        ir_state_blk_term
        refine ite_bool_congr_map _ _ _ _ ?_ ?_
        · exact ih1 _ _ _
        · exact ih2 _
      · intro rw
        rw [evalStateFuel_succ_blk (blk := incBuf_ir_2) rfl, incBufPureFuelBlk2.eq_2]
        dsimp only [incBuf_ir_2]
        ir_state_blk_ops
        ir_state_blk_ret

theorem incBufPureFuelBlk0_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel incBufIR symAddr ro fuel 0 [.i64 p0, .i64 p1] rw =
      (incBufPureFuelBlk0 ro fuel p0 p1 rw).map (fun rw' => ([], rw')) :=
  (incBufPureFuelBlks_eq symAddr ro fuel).1 p0 p1 rw

theorem incBufPureFuelBlk1_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel incBufIR symAddr ro fuel 1 [.i64 p0, .i64 p1] rw =
      (incBufPureFuelBlk1 ro fuel p0 p1 rw).map (fun rw' => ([], rw')) :=
  (incBufPureFuelBlks_eq symAddr ro fuel).2.1 p0 p1 rw

theorem incBufPureFuelBlk2_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (rw : List RWRegion) :
    evalStateFuel incBufIR symAddr ro fuel 2 [] rw =
      (incBufPureFuelBlk2 ro fuel rw).map (fun rw' => ([], rw')) :=
  (incBufPureFuelBlks_eq symAddr ro fuel).2.2 rw

theorem incBufPureFuel_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel incBufIR symAddr ro fuel incBufIR.entry [.i64 a0, .i64 a1] rw =
      (incBufPureFuel ro fuel a0 a1 rw).map (fun rw' => ([], rw')) :=
  incBufPureFuelBlk0_eq symAddr ro fuel a0 a1 rw

theorem incBufPureFuel_eq_some (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) {rw' : List RWRegion}
    (h : incBufPureFuel ro fuel a0 a1 rw = some rw') :
    evalStateFuel incBufIR symAddr ro fuel incBufIR.entry [.i64 a0, .i64 a1] rw = some ([], rw') := by
  rw [incBufPureFuel_eq, h]; rfl

-- Functional proof directly over `incBufPureFuelBlk*` (zero `evalStateFuel` boilerplate):

private def incPrefix (k : Nat) (bs : List (BitVec 8)) : List (BitVec 8) :=
  (bs.take k).map (· + 1#8) ++ bs.drop k

private theorem incPrefix_length (k : Nat) (bs : List (BitVec 8)) :
    (incPrefix k bs).length = bs.length := by
  simp [incPrefix]; omega

private theorem incPrefix_step {k : Nat} {bs : List (BitVec 8)} (hk : k < bs.length) :
    AtomSep.Pure.writeSlice (incPrefix k bs) k [bs[k]'hk + 1#8] = incPrefix (k + 1) bs := by
  have htake_len : ((bs.take k).map (· + 1#8)).length = k := by simp; omega
  have hdrop : bs.drop k = bs[k]'hk :: bs.drop (k + 1) := List.drop_eq_getElem_cons hk
  simp only [AtomSep.Pure.writeSlice, incPrefix, List.length_singleton]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [List.drop_append, htake_len, List.drop_eq_nil_of_le (by omega), List.nil_append]
  rw [show k + 1 - k = 1 by omega, hdrop, List.drop_succ_cons, List.drop_zero]
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton, List.append_assoc]

private theorem incBufPureFuelBlk1_ok (base : BitVec 64) (bs : List (BitVec 8))
    (hlt : bs.length < 2 ^ 64) :
    ∀ (rem off : Nat), 0 < rem → off + rem = bs.length →
      incBufPureFuelBlk1 [] (rem + 1)
        (base + BitVec.ofNat 64 off) (BitVec.ofNat 64 rem)
        [RWRegion.init base (incPrefix off bs)] =
        some [RWRegion.init base (bs.map (· + 1#8))]
  | 0, _, hpos, _ => by omega
  | k + 1, off, _, hoff => by
      have hoff_lt : off < bs.length := by omega
      have hsub : (base + BitVec.ofNat 64 off - base).toNat = off := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega)]
      have hdrop_pre : (incPrefix off bs).drop off = bs[off]'hoff_lt :: bs.drop (off + 1) := by
        have hlen_t : ((bs.take off).map (· + 1#8)).length = off := by simp; omega
        simp only [incPrefix]
        rw [List.drop_append, hlen_t, List.drop_eq_nil_of_le (by omega), List.nil_append,
          Nat.sub_self, List.drop_zero]
        exact List.drop_eq_getElem_cons hoff_lt
      have hread : readStateMem [] [RWRegion.init base (incPrefix off bs)]
          (base + BitVec.ofNat 64 off) .B8 = some [bs[off]'hoff_lt] := by
        simp only [readStateMem, readRWRegions, RWRegion.init, MemWidth.bytes, List.length_map,
          incPrefix_length, hsub, show off + 1 ≤ bs.length by omega, decide_true, ↓reduceIte,
          readSlice_map_some, readOptBytes_map_some, AtomSep.Pure.readSlice, hdrop_pre,
          List.take_succ_cons, List.take_zero]
      have htrunc : ((bs[off]'hoff_lt).zeroExtend 32 + 0x1#32).truncate 8 = bs[off]'hoff_lt + 1#8 := by
        apply BitVec.eq_of_toNat_eq
        have hlt8 : (bs[off]'hoff_lt).toNat < 2 ^ 32 := Nat.lt_trans (bs[off]'hoff_lt).isLt (by decide)
        simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt8]
        omega
      have hwrite : writeRWRegions [RWRegion.init base (incPrefix off bs)]
          (base + BitVec.ofNat 64 off) [bs[off]'hoff_lt + 1#8] =
          some [RWRegion.init base (incPrefix (off + 1) bs)] := by
        simp only [writeRWRegions, RWRegion.init, List.length_map, List.length_singleton,
          incPrefix_length, hsub, show off + 1 ≤ bs.length by omega, decide_true, ↓reduceIte,
          writeSlice_map_some, incPrefix_step hoff_lt]
      rw [incBufPureFuelBlk1.eq_2, hread]
      simp only [Bind.bind, Option.bind_some, List.headD_cons, htrunc]
      rw [hwrite]
      simp only [Option.bind_some, ConditionHolds, subPState_z]
      cases k with
      | zero =>
          simp only [Nat.zero_add, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [incBufPureFuelBlk2.eq_2]
          simp [incPrefix, List.take_of_length_le (show bs.length ≤ off + 1 by omega),
            List.drop_eq_nil_of_le (show bs.length ≤ off + 1 by omega)]
      | succ k' =>
          have hne : (BitVec.ofNat 64 (k' + 2) == 0x1#64) = false := beq_false_of_ne fun heq => by
            have := congrArg BitVec.toNat heq
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k' + 2 < 2 ^ 64 by omega)] at this
          have hptr : base + BitVec.ofNat 64 off + 0x1#64 = base + BitVec.ofNat 64 (off + 1) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have hrem : BitVec.ofNat 64 (k' + 2) - 0x1#64 = BitVec.ofNat 64 (k' + 1) := by
            rw [show BitVec.ofNat 64 (k' + 2) = BitVec.ofNat 64 (k' + 1) + 0x1#64 by
                  rw [← BitVec.ofNat_add]]
            exact BitVec.add_sub_cancel _ _
          simp only [hne, Bool.not_false, ↓reduceIte, hptr, hrem]
          exact incBufPureFuelBlk1_ok base bs hlt (k' + 1) (off + 1) (by omega) (by omega)

private theorem incBufPureFuel_ok (base len : BitVec 64) (bs : List (BitVec 8))
    (hlen : len.toNat = bs.length) :
    incBufPureFuel [] (bs.length + 2) base len [RWRegion.init base bs] =
      some [RWRegion.init base (bs.map (· + 1#8))] := by
  have hlt : bs.length < 2 ^ 64 := hlen ▸ len.isLt
  unfold incBufPureFuel
  rw [incBufPureFuelBlk0.eq_2]
  by_cases hz : len = 0#64
  · subst hz
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hnil
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [incBufPureFuelBlk2.eq_2]
    rfl
  · have hpos : 0 < bs.length :=
      Nat.pos_of_ne_zero fun h0 => hz (BitVec.eq_of_toNat_eq (by simpa [h0] using hlen))
    have hlen_bv : len = BitVec.ofNat 64 bs.length :=
      BitVec.eq_of_toNat_eq (by simp [hlen, Nat.mod_eq_of_lt hlt])
    simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
    rw [show base = base + BitVec.ofNat 64 0 by simp, hlen_bv]
    simpa [incPrefix] using incBufPureFuelBlk1_ok base bs hlt bs.length 0 hpos (by omega)

theorem incBuf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr incBufAtom.id) (CodeAtomLoaded incBufAtom pl)
      (stateVoidAbiSpec 0 (fun rb => rb.x1.toNat = bs.length) (fun _ => [])
        (fun rb => [RWRegion.init rb.x0 bs])
        (fun rb => [RWRegion.init rb.x0 (bs.map (· + 1#8))])) :=
  liftFnAtom_state_void_sound incBufAtom incBufMachCFG incBufHints incBufIR 2
    (fun rb => rb.x1.toNat = bs.length) (fun _ => [])
    (fun rb => [RWRegion.init rb.x0 bs])
    (fun rb => [RWRegion.init rb.x0 (bs.map (· + 1#8))])
    (fun _ => bs.length + 2)
    (Entails.refl _) incBuf_decompiled incBuf_all64 rfl rfl rfl {}
    (fun rb hlen => incBufPureFuel_eq_some _ _ _ rb.x0 rb.x1 _
      (incBufPureFuel_ok rb.x0 rb.x1 bs hlen))
    (by decide) incBuf_noAllocas

/-! ## Strict Axiom Audit -/

/--
info: 'VDec.Testing.scanBytePureFuel_eq_some' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms scanBytePureFuel_eq_some

/--
info: 'VDec.Testing.scanByte_atom_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms scanByte_atom_ok

/--
info: 'VDec.Testing.incBufPureFuel_eq_some' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms incBufPureFuel_eq_some

/--
info: 'VDec.Testing.incBuf_atom_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms incBuf_atom_ok

end VDec.Testing
