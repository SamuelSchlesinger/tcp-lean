/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import ProofLib.VDec.Extract.Bridge
public import ProofLib.VDec.Extract.StateBridge
public import ProofLib.VDec.High.Control
public import ProofLib.VDec.Transfer.Imperative
import ProofLib.VDec.High.Fuse
import ProofLib.Sep.Tactics

/-!
# Real-Binary High-IR (`--emit-high`), `vdec_fuse`, & Structured Loop Regression Tests

End-to-end real-binary regression & soundness suite for `VDec.High.Fuse`, `VDec.High.Control`,
and `tools/arm64-decompile --mode fn --emit-pure --emit-high --dwarf`:

1. **`vdec_fuse` normalizer tests**: covers signed & unsigned `subPState`, `addPState`,
   `logicalPState`, and 8/16/32/64/128-bit width-cast simplifications.
2. **Real compiled in-place byte-buffer loop (`upper_ascii`)**: compiled with
   `clang --target=aarch64-linux-gnu -g -O2 -c`, producing `ldrb`, `cmp`/`csel lo`, `subs`/`b.ne`,
   32↔64 width casts, DWARF parameter names (`buf`, `len`), and a structured `VDec.High.whileFuel`
   loop (`upper_asciiHighLoop`). Proved functionally equivalent to `bs.map asciiToUpper` via
   `VDec.High.whileFuel_eq_of_rec_k_some`, `VDec.High.whileFuel_inv`, and `VDec.High.forRange`,
   closed all the way to `AtomSep.AbiCallOk`.
3. **Real compiled multi-branch signed/unsigned classifier (`widget_clamp_classify`)**: compiled
   with `clang --target=aarch64-linux-gnu -g -O2 -c`, exercising signed `LT`/`GE` and unsigned
   `EQ`/`CC` (`lo`) flag fusion + DWARF parameter names (`val`, `lo`, `hi`, `tag`), closed to
   `AtomSep.AbiCallOk`.
4. **Multi-block `if`/`break`/`continue` `whileStepFuel` loop (`scanSumHighFuelBlk1`)**: verifies a
   4-block cyclic SCC with variable per-iteration fuel (early `break` on NUL, `continue` skipping
   ASCII space) using `VDec.High.LoopStep`, `VDec.High.whileStepFuel`, `whileStepFuel_inv`, and
   `whileStepFuel_eq_of_rec_le_k` against a flat non-mutual `Nat.rec` SCC dispatcher.
5. **Monadic `whileStepM` + `readElemM`/`writeElemM` structured loop (`arrayXorAccumLoop`)**:
   verifies an early-exit in-place `MProg` loop over an inline `ArrayLens.u32` alongside a disjoint
   header field via `VDec.Transfer.whileStepM_ok`.
6. **Strict 3-axiom pinning** via `#guard_msgs in #print axioms` on all top-level theorems.
-/

public section

set_option autoImplicit false

namespace VDec.Testing.HighIR

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract VDec.High

/-! ## 1. `vdec_fuse` Normalizer Regression Tests -/

section FuseTests

theorem test_fuse_sub_unsigned (a b : BitVec 64) :
    (ConditionHolds .EQ (subPState a b) = (a == b)) ∧
    (ConditionHolds .NE (subPState a b) = (a != b)) ∧
    (ConditionHolds .CS (subPState a b) = decide (b ≤ a)) ∧
    (ConditionHolds .CC (subPState a b) = decide (a < b)) ∧
    (ConditionHolds .HI (subPState a b) = decide (b < a)) ∧
    (ConditionHolds .LS (subPState a b) = decide (a ≤ b)) := by
  vdec_fuse
  simp only [and_self]

theorem test_fuse_sub_signed (a b : BitVec 64) (x y : BitVec 32) :
    (ConditionHolds .GE (subPState a b) = b.sle a) ∧
    (ConditionHolds .LT (subPState a b) = a.slt b) ∧
    (ConditionHolds .GT (subPState a b) = b.slt a) ∧
    (ConditionHolds .LE (subPState a b) = a.sle b) ∧
    (ConditionHolds .GE (subPState x y) = y.sle x) ∧
    (ConditionHolds .LT (subPState x y) = x.slt y) := by
  vdec_fuse
  simp only [and_self]

theorem test_fuse_add (a b : BitVec 32) :
    (ConditionHolds .EQ (addPState a b) = ((a + b) == 0#32)) ∧
    (ConditionHolds .NE (addPState a b) = ((a + b) != 0#32)) ∧
    (ConditionHolds .CS (addPState a b) = decide (2 ^ 32 ≤ a.toNat + b.toNat)) ∧
    (ConditionHolds .CC (addPState a b) = decide (a.toNat + b.toNat < 2 ^ 32)) ∧
    (ConditionHolds .HI (addPState a b) = decide (2 ^ 32 < a.toNat + b.toNat)) ∧
    (ConditionHolds .LS (addPState a b) = decide (a.toNat + b.toNat ≤ 2 ^ 32)) ∧
    (ConditionHolds .MI (addPState a b) = (a + b).msb) ∧
    (ConditionHolds .PL (addPState a b) = !(a + b).msb) := by
  vdec_fuse
  simp only [and_self]

theorem test_fuse_logical (r : BitVec 64) :
    (ConditionHolds .EQ (logicalPState r) = (r == 0#64)) ∧
    (ConditionHolds .NE (logicalPState r) = (r != 0#64)) ∧
    (ConditionHolds .MI (logicalPState r) = r.msb) ∧
    (ConditionHolds .PL (logicalPState r) = !r.msb) ∧
    (ConditionHolds .GE (logicalPState r) = !r.msb) ∧
    (ConditionHolds .LT (logicalPState r) = r.msb) ∧
    (ConditionHolds .HI (logicalPState r) = false) ∧
    (ConditionHolds .LS (logicalPState r) = true) := by
  vdec_fuse
  simp only [and_self]

theorem test_fuse_width_casts (b8 : BitVec 8) (b16 : BitVec 16) (w32 : BitVec 32) (x64 : BitVec 64) :
    ((w32.zeroExtend 64).truncate 32 = w32) ∧
    ((b8.zeroExtend 32).zeroExtend 64 = b8.zeroExtend 64) ∧
    ((b16.zeroExtend 32).zeroExtend 64 = b16.zeroExtend 64) ∧
    ((b8.zeroExtend 64).truncate 8 = b8) ∧
    ((b16.zeroExtend 64).truncate 16 = b16) ∧
    ((x64.zeroExtend 128).truncate 64 = x64) ∧
    (((x64 ||| 0#64) + 0#64) - 0#64 = x64) := by
  vdec_fuse
  simp only [and_self]

theorem test_vdec_bv_solve_align8_up (p : BitVec 64) (hp : p.toNat + 7 < 2 ^ 64) :
    ((p + 7#64) &&& ~~~7#64).toNat = ((p.toNat + 7) / 8) * 8 := by
  vdec_bv_solve_fast

theorem test_vdec_bv_solve_align16_page (p : BitVec 64) :
    (p &&& 0xfffffffffffff000#64) + (p &&& 0xfff#64) = p := by
  vdec_bv_solve_fast

theorem test_vdec_bv_solve_sub_cs_nowrap (a b : BitVec 64)
    (h : ConditionHolds .CS (subPState a b) = true) :
    (a - b).toNat = a.toNat - b.toNat := by
  vdec_bv_solve_fast

theorem test_vdec_bv_solve_add_cc_nowrap (a b : BitVec 64)
    (h : ConditionHolds .CC (addPState a b) = true) :
    (a + b).toNat = a.toNat + b.toNat := by
  vdec_bv_solve_fast

theorem test_vdec_bv_solve_logical_mask_aligned (p : BitVec 64)
    (h : ConditionHolds .EQ (logicalPState (p &&& 7#64)) = true) :
    p.toNat % 8 = 0 := by
  vdec_bv_solve_fast

theorem test_vdec_bv_solve_upper_ascii_range (b : BitVec 8)
    (h : ConditionHolds .CC (subPState ((b.zeroExtend 32 - 97#32).zeroExtend 64) 26#64) = true) :
    97 ≤ b.toNat ∧ b.toNat < 123 := by
  vdec_bv_solve_fast

theorem test_vdec_bv_solve_clamp_tag_bounds (tag : BitVec 64) :
    ((tag < 0x65#64) ↔ ¬ (100#64 < tag)) ∧ ((tag < 0xb#64) ↔ (tag ≤ 10#64)) := by
  constructor <;> vdec_bv_solve_fast

theorem test_vdec_bv_solve_pack_hi32_lo32 (hi lo : BitVec 32) :
    ((hi.zeroExtend 64 <<< 32) ||| lo.zeroExtend 64).toNat = hi.toNat * 2 ^ 32 + lo.toNat := by
  vdec_bv_solve_fast

theorem test_vdec_bv_solve_hackers_delight_and_or (x y : BitVec 64) :
    (x &&& y) + (x ||| y) = x + y := by
  vdec_bv_solve_fast

theorem test_vdec_bv_solve_hackers_delight_xor_carry (x y : BitVec 64) :
    (x ^^^ y) + ((x &&& y) <<< 1) = x + y := by
  vdec_bv_solve

theorem test_vdec_bv_solve_sub_cc_zext_mask (x : BitVec 64)
    (h : ConditionHolds .CC (subPState ((x.truncate 32 &&& 0xff#32).zeroExtend 64) 26#64) = true) :
    (x &&& 0xff#64).toNat < 26 := by
  vdec_bv_solve

/--
error: vdec_bv_solve_fast: all pure-Lean kernel tiers (0–4) failed to close the goal
sp : BitVec 64
⊢ sp + 144#64 ||| 4#64 = sp + 148#64
-/
#guard_msgs in
theorem neg_vdec_bv_solve_fast_missing_guard (sp : BitVec 64) :
    (sp + 0x90#64) ||| 4#64 = sp + 0x94#64 := by
  vdec_bv_solve_fast

end FuseTests

/-! ## 2. Real Compiled CodeAtoms (`clang --target=aarch64-linux-gnu -g -O2 -c`) -/

@[expose] def upper_asciiAtom : AtomSep.ObjLink.CodeAtom := {
  id := ⟨"upper_ascii", 1⟩
  debugName := "upper_ascii"
  align := 4
  bytes := [0x21#8, 0x01#8, 0x00#8, 0xb4#8, 0x08#8, 0x00#8, 0x40#8, 0x39#8, 0x09#8, 0x85#8, 0x01#8, 0x51#8, 0x0a#8, 0x81#8, 0x00#8, 0x51#8, 0x3f#8, 0x69#8, 0x00#8, 0x71#8, 0x48#8, 0x31#8, 0x88#8, 0x1a#8, 0x21#8, 0x04#8, 0x00#8, 0xf1#8, 0x08#8, 0x14#8, 0x00#8, 0x38#8, 0x21#8, 0xff#8, 0xff#8, 0x54#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}

@[expose] def widget_clamp_classifyAtom : AtomSep.ObjLink.CodeAtom := {
  id := ⟨"widget_clamp_classify", 2⟩
  debugName := "widget_clamp_classify"
  align := 4
  bytes := [0x1f#8, 0x00#8, 0x01#8, 0xeb#8, 0xcb#8, 0x01#8, 0x00#8, 0x54#8, 0x1f#8, 0x00#8, 0x02#8, 0xeb#8, 0xe1#8, 0x03#8, 0x02#8, 0xaa#8, 0x6a#8, 0x01#8, 0x00#8, 0x54#8, 0xa3#8, 0x00#8, 0x00#8, 0xb4#8, 0x7f#8, 0x94#8, 0x01#8, 0xf1#8, 0xa3#8, 0x00#8, 0x00#8, 0x54#8, 0x00#8, 0x04#8, 0x00#8, 0xd1#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x08#8, 0x28#8, 0x00#8, 0x91#8, 0x7f#8, 0x2c#8, 0x00#8, 0xf1#8, 0x01#8, 0x31#8, 0x80#8, 0x9a#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}

/-! ## 3. Decompiled `upper_ascii` (`--emit-pure --emit-high --dwarf`) -/

private def upper_ascii_blkBytes_0 : List (BitVec 8) :=
  [0x21#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def upper_ascii_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x24#64 } }

private def upper_ascii_blkBytes_1 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x40#8, 0x39#8, 0x09#8, 0x85#8, 0x01#8, 0x51#8, 0x0a#8, 0x81#8, 0x00#8, 0x51#8, 0x3f#8, 0x69#8, 0x00#8, 0x71#8, 0x48#8, 0x31#8, 0x88#8, 0x1a#8, 0x21#8, 0x04#8, 0x00#8, 0xf1#8, 0x08#8, 0x14#8, 0x00#8, 0x38#8, 0x21#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def upper_ascii_blk_1 : FnMachBlock :=
  { startOff := 4,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 8#5) 97#12 false },
      { inst := .addSubImm .W32 .SUB (.gpr 10#5) (.gpr 8#5) 32#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 26#12 false },
      { inst := .condSelect .W32 .CSEL (.gpr 8#5) (.gpr 10#5) (.gpr 8#5) .CC },
      { inst := .addSubImm .W64 .SUBS (.gpr 1#5) (.gpr 1#5) 1#12 false },
      { inst := .str .B8 (.gpr 8#5) (.PostIndex (.gpr 0#5) 0x1#64) }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe4#64 } }

private def upper_ascii_blkBytes_2 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def upper_ascii_blk_2 : FnMachBlock :=
  { startOff := 36,
    insts := [
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def upper_asciiMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [upper_ascii_blk_0, upper_ascii_blk_1, upper_ascii_blk_2] }

@[expose] def upper_asciiHints : FnHints :=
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

-- Block 0 (%0=x0, %1=x1)
@[expose] def upper_ascii_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 0) 2 [] 1 [1, 0] }

-- Block 1 (%0=x0, %1=x1)
@[expose] def upper_ascii_ir_1 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .load .B8 false false 1,  -- %2
      .pure (.const32 0x61#32) [],  -- %3
      .pure .sub32 [1, 0],  -- %4
      .pure (.const32 0x20#32) [],  -- %5
      .pure .sub32 [3, 0],  -- %6
      .pure (.const32 0x1a#32) [],  -- %7
      .pure .sub32 [3, 0],  -- %8
      .pure .subFlags32 [4, 1],  -- %9
      .pure (.csel32 .CC) [3, 7, 0],  -- %10
      .pure (.const64 0x1#64) [],  -- %11
      .pure .sub64 [10, 0],  -- %12
      .pure .subFlags64 [11, 1],  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .store .B8 15 5  -- effect
    ],
    term := .condBr (.flags .NE 2) 1 [0, 3] 2 [] }

-- Block 2 (no params)
@[expose] def upper_ascii_ir_2 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

@[expose] def upper_asciiIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [],
    allocas := [],
    blocks := [upper_ascii_ir_0, upper_ascii_ir_1, upper_ascii_ir_2] }

private def upper_asciiBlockOffs : List Nat := [0, 4, 36]

private def upper_asciiChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], upper_ascii_blkBytes_0), ([], upper_ascii_blkBytes_1), ([], upper_ascii_blkBytes_2)]

private def upper_asciiTail : List (BitVec 8) := []

private theorem upper_ascii_meta_ok :
    checkFnCertMeta upper_asciiAtom upper_asciiMachCFG upper_asciiHints upper_asciiIR upper_asciiChunks upper_asciiTail upper_asciiBlockOffs = true := by
  decide +kernel

private theorem upper_ascii_blk0_mach :
    checkFnMachBlockBytes upper_asciiAtom.relocs upper_ascii_blkBytes_0 upper_ascii_blk_0 = true := by
  decide +kernel
private theorem upper_ascii_blk0_lift :
    (liftFnBlockFast upper_asciiBlockOffs upper_asciiHints 0 upper_ascii_blk_0 == some upper_ascii_ir_0) = true := by
  decide +kernel
private theorem upper_ascii_blk1_mach :
    checkFnMachBlockBytes upper_asciiAtom.relocs upper_ascii_blkBytes_1 upper_ascii_blk_1 = true := by
  decide +kernel
private theorem upper_ascii_blk1_lift :
    (liftFnBlockFast upper_asciiBlockOffs upper_asciiHints 1 upper_ascii_blk_1 == some upper_ascii_ir_1) = true := by
  decide +kernel
private theorem upper_ascii_blk2_mach :
    checkFnMachBlockBytes upper_asciiAtom.relocs upper_ascii_blkBytes_2 upper_ascii_blk_2 = true := by
  decide +kernel
private theorem upper_ascii_blk2_lift :
    (liftFnBlockFast upper_asciiBlockOffs upper_asciiHints 2 upper_ascii_blk_2 == some upper_ascii_ir_2) = true := by
  decide +kernel

theorem upper_ascii_decompiled :
    checkFnDecompiled upper_asciiAtom upper_asciiMachCFG upper_asciiHints upper_asciiIR = true :=
  checkFnDecompiled_of_perBlock upper_asciiChunks upper_asciiTail upper_asciiBlockOffs upper_ascii_meta_ok
    (.cons upper_ascii_blk0_mach (.cons upper_ascii_blk1_mach (.cons upper_ascii_blk2_mach .nil)))
    (.cons upper_ascii_blk0_lift (.cons upper_ascii_blk1_lift (.cons upper_ascii_blk2_lift .nil)))

theorem upper_ascii_all64 : upper_asciiHints.allBlockIn64 = true := by
  decide +kernel

/-! ## Extracted Readable Fuel-Indexed Shallow View (`--emit-pure`, Per-SCC / Per-Block TV) -/

@[expose] def upper_asciiPureFuelBlk2 (_ro : List ReadRegion) : Nat → List RWRegion → Option (List RWRegion)
  | 0, _ => none
  | _ + 1, rw =>
      some rw

theorem upper_asciiPureFuelBlk2_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (rw : List RWRegion) :
    evalStateFuel upper_asciiIR symAddr ro fuel 2 [] rw =
      (upper_asciiPureFuelBlk2 ro fuel rw).map (fun rw' => ([], rw')) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalStateFuel_succ_blk (blk := upper_ascii_ir_2) rfl, upper_asciiPureFuelBlk2.eq_2]
    delta upper_ascii_ir_2
    ir_state_blk_ops
    ir_state_blk_ret

@[expose] def upper_asciiBlk1Step (ro : List ReadRegion) (kt : BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (kf : List RWRegion → Option (List RWRegion)) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) := do
  let bs2 ← readStateMem ro rw p0 .B8
  let v2 : BitVec 32 := (bs2.headD 0#8).zeroExtend 32
  let v3 : BitVec 32 := 0x61#32
  let v4 : BitVec 32 := v2 - v3
  let v5 : BitVec 32 := 0x20#32
  let v6 : BitVec 32 := v2 - v5
  let v7 : BitVec 32 := 0x1a#32
  let v9 : PState := subPState v4 v7
  let v10 : BitVec 32 := if Arm64.ConditionHolds .CC v9 then v6 else v2
  let v11 : BitVec 64 := 0x1#64
  let v12 : BitVec 64 := p1 - v11
  let v13 : PState := subPState p1 v11
  let v14 : BitVec 64 := 0x1#64
  let v15 : BitVec 64 := p0 + v14
  let rw ← writeRWRegions rw p0 [v10.truncate 8]
  if Arm64.ConditionHolds .NE v13 then
    kt v15 v12 rw
  else
    kf rw

private theorem upper_asciiBlk1Step_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (kt : BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)) (hkt : ∀ (q0 : BitVec 64) (q1 : BitVec 64) (rw : List RWRegion), evalStateFuel upper_asciiIR symAddr ro fuel 1 [.i64 q0, .i64 q1] rw = (kt q0 q1 rw).map (fun rw' => ([], rw'))) (kf : List RWRegion → Option (List RWRegion)) (hkf : ∀ (rw : List RWRegion), evalStateFuel upper_asciiIR symAddr ro fuel 2 [] rw = (kf rw).map (fun rw' => ([], rw'))) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel upper_asciiIR symAddr ro (fuel + 1) 1 [.i64 p0, .i64 p1] rw =
      (upper_asciiBlk1Step ro kt kf p0 p1 rw).map (fun rw' => ([], rw')) := by
  rw [evalStateFuel_succ_blk (blk := upper_ascii_ir_1) rfl]
  delta upper_ascii_ir_1 upper_asciiBlk1Step
  ir_state_blk_ops
  ir_state_blk_load
  ir_state_blk_store
  ir_state_blk_term
  refine ite_bool_congr_map _ _ _ _ ?_ ?_
  · exact hkt _ _ _
  · exact hkf _

mutual
@[expose] def upper_asciiPureFuelBlk1 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, rw => upper_asciiBlk1Step ro (upper_asciiPureFuelBlk1 ro fuel) (upper_asciiPureFuelBlk2 ro fuel) p0 p1 rw
end

private theorem upper_asciiPureFuelScc0_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (fuel : Nat) :
    (∀ (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion), evalStateFuel upper_asciiIR symAddr ro fuel 1 [.i64 p0, .i64 p1] rw = (upper_asciiPureFuelBlk1 ro fuel p0 p1 rw).map (fun rw' => ([], rw'))) := by
  induction fuel with
  | zero => exact fun _ _ _ => rfl
  | succ fuel ih1 =>
      intro p0 p1 rw
      rw [upper_asciiPureFuelBlk1.eq_2]; exact upper_asciiBlk1Step_eq symAddr ro fuel (upper_asciiPureFuelBlk1 ro fuel) ih1 (upper_asciiPureFuelBlk2 ro fuel) (upper_asciiPureFuelBlk2_eq symAddr ro fuel) p0 p1 rw

theorem upper_asciiPureFuelBlk1_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel upper_asciiIR symAddr ro fuel 1 [.i64 p0, .i64 p1] rw =
      (upper_asciiPureFuelBlk1 ro fuel p0 p1 rw).map (fun rw' => ([], rw')) :=
  upper_asciiPureFuelScc0_eq symAddr ro fuel p0 p1 rw

@[expose] def upper_asciiPureFuelBlk0 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, rw =>
      if p1 == 0#64 then
        upper_asciiPureFuelBlk2 ro fuel rw
      else
        upper_asciiPureFuelBlk1 ro fuel p0 p1 rw

theorem upper_asciiPureFuelBlk0_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel upper_asciiIR symAddr ro fuel 0 [.i64 p0, .i64 p1] rw =
      (upper_asciiPureFuelBlk0 ro fuel p0 p1 rw).map (fun rw' => ([], rw')) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalStateFuel_succ_blk (blk := upper_ascii_ir_0) rfl, upper_asciiPureFuelBlk0.eq_2]
    delta upper_ascii_ir_0
    ir_state_blk_ops
    ir_state_blk_term
    refine ite_bool_congr_map _ _ _ _ ?_ ?_
    · exact upper_asciiPureFuelBlk2_eq symAddr ro fuel _
    · exact upper_asciiPureFuelBlk1_eq symAddr ro fuel _ _ _

@[expose] def upper_asciiPureFuel (ro : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) :=
  upper_asciiPureFuelBlk0 ro fuel a0 a1 rw

theorem upper_ascii_noAllocas : upper_asciiIR.allocas = [] := rfl

theorem upper_asciiPureFuel_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) :
    evalStateFuel upper_asciiIR symAddr ro fuel upper_asciiIR.entry [.i64 a0, .i64 a1] rw =
      (upper_asciiPureFuel ro fuel a0 a1 rw).map (fun rw' => ([], rw')) :=
  upper_asciiPureFuelBlk0_eq symAddr ro fuel a0 a1 rw

theorem upper_asciiPureFuel_eq_some (symAddr : SymId → BitVec 64) (ro : List ReadRegion) (fuel : Nat) (a0 : BitVec 64) (a1 : BitVec 64) (rw : List RWRegion) {rw' : List RWRegion}
    (h : upper_asciiPureFuel ro fuel a0 a1 rw = some rw') :
    evalStateFuel upper_asciiIR symAddr ro fuel upper_asciiIR.entry [.i64 a0, .i64 a1] rw = some ([], rw') := by
  rw [upper_asciiPureFuel_eq, h]; rfl

/-! ## High-Level Fused View & Structured Loops (`--emit-high`) -/

/-- Structured `VDec.High.whileFuel` loop step for natural self-loop at block 1. -/
@[expose] def upper_asciiHighLoopStep (ro : List ReadRegion) : Bool × (BitVec 64 × BitVec 64 × List RWRegion) → Option (Bool × (BitVec 64 × BitVec 64 × List RWRegion))
  | (_, (s0, s1, rw)) => do
    let bs2 ← readStateMem ro rw s0 .B8
    let v2 : BitVec 32 := (bs2.headD 0#8).zeroExtend 32
    let v4 : BitVec 32 := v2 - 0x61#32
    let v6 : BitVec 32 := v2 - 0x20#32
    let v10 : BitVec 32 := if v4 < 0x1a#32 then v6 else v2
    let v12 : BitVec 64 := s1 - 0x1#64
    let v15 : BitVec 64 := s0 + 0x1#64
    let rw ← writeRWRegions rw s0 [v10.truncate 8]
    some (s1 != 0x1#64, (v15, v12, rw))

@[expose] def upper_asciiHighLoop (ro : List ReadRegion) (fuel : Nat) (init : BitVec 64 × BitVec 64 × List RWRegion) : Option (BitVec 64 × BitVec 64 × List RWRegion) :=
  (VDec.High.whileFuel (fun st => st.1) (upper_asciiHighLoopStep ro) fuel (true, init)).map Prod.snd

mutual
@[expose] def upper_asciiHighFuelBlk0 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _ => none
  | fuel + 1, buf, len, rw =>
      if len == 0#64 then
        upper_asciiHighFuelBlk2 ro fuel rw
      else
        upper_asciiHighFuelBlk1 ro fuel buf len rw

@[expose] def upper_asciiHighFuelBlk1 (ro : List ReadRegion) : Nat → BitVec 64 → BitVec 64 → List RWRegion → Option (List RWRegion)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, rw => do
      let bs2 ← readStateMem ro rw p0 .B8
      let v2 : BitVec 32 := (bs2.headD 0#8).zeroExtend 32
      let v4 : BitVec 32 := v2 - 0x61#32
      let v6 : BitVec 32 := v2 - 0x20#32
      let v10 : BitVec 32 := if v4 < 0x1a#32 then v6 else v2
      let v12 : BitVec 64 := p1 - 0x1#64
      let v15 : BitVec 64 := p0 + 0x1#64
      let rw ← writeRWRegions rw p0 [v10.truncate 8]
      if p1 != 0x1#64 then
        upper_asciiHighFuelBlk1 ro fuel v15 v12 rw
      else
        upper_asciiHighFuelBlk2 ro fuel rw

@[expose] def upper_asciiHighFuelBlk2 (_ro : List ReadRegion) : Nat → List RWRegion → Option (List RWRegion)
  | 0, _ => none
  | _ + 1, rw =>
      some rw
end

@[expose] def upper_asciiHighFuel (ro : List ReadRegion) (fuel : Nat) (buf : BitVec 64) (len : BitVec 64) (rw : List RWRegion) : Option (List RWRegion) :=
  upper_asciiHighFuelBlk0 ro fuel buf len rw

private theorem upper_asciiHighFuelBlks_eq_pure (ro : List ReadRegion) (fuel : Nat) :
    (∀ (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion), upper_asciiHighFuelBlk0 ro fuel p0 p1 rw = upper_asciiPureFuelBlk0 ro fuel p0 p1 rw) ∧
    (∀ (p0 : BitVec 64) (p1 : BitVec 64) (rw : List RWRegion), upper_asciiHighFuelBlk1 ro fuel p0 p1 rw = upper_asciiPureFuelBlk1 ro fuel p0 p1 rw) ∧
    (∀ (rw : List RWRegion), upper_asciiHighFuelBlk2 ro fuel rw = upper_asciiPureFuelBlk2 ro fuel rw) := by
  induction fuel with
  | zero => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  | succ fuel ih =>
      rcases ih with ⟨ih0, ih1, ih2⟩
      refine ⟨?_, ?_, ?_⟩
      · intro p0 p1 rw
        dsimp only [upper_asciiHighFuelBlk0, upper_asciiPureFuelBlk0]
        try vdec_fuse
        simp only [ih2, ih1]
        try rfl
      · intro p0 p1 rw
        dsimp only [upper_asciiHighFuelBlk1, upper_asciiPureFuelBlk1, upper_asciiBlk1Step]
        try vdec_fuse
        try simp only [decide_eq_true_eq]
        simp only [ih1, ih2]
        try rfl
      · intro rw
        dsimp only [upper_asciiHighFuelBlk2, upper_asciiPureFuelBlk2]
        try vdec_fuse
        try rfl

theorem upper_asciiHigh_eq_pure (ro : List ReadRegion) (fuel : Nat) (buf : BitVec 64) (len : BitVec 64) (rw : List RWRegion) :
    upper_asciiHighFuel ro fuel buf len rw = upper_asciiPureFuel ro fuel buf len rw :=
  (upper_asciiHighFuelBlks_eq_pure ro fuel).1 buf len rw

/-! ## 4. Decompiled `widget_clamp_classify` (`--emit-pure --emit-high --dwarf`) -/

private def widget_clamp_classify_blkBytes_0 : List (BitVec 8) :=
  [0x1f#8, 0x00#8, 0x01#8, 0xeb#8, 0xcb#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def widget_clamp_classify_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 0#5) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LT 0x38#64 } }

private def widget_clamp_classify_blkBytes_1 : List (BitVec 8) :=
  [0x1f#8, 0x00#8, 0x02#8, 0xeb#8, 0xe1#8, 0x03#8, 0x02#8, 0xaa#8, 0x6a#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def widget_clamp_classify_blk_1 : FnMachBlock :=
  { startOff := 8,
    insts := [
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 0#5) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .bCond .GE 0x2c#64 } }

private def widget_clamp_classify_blkBytes_2 : List (BitVec 8) :=
  [0xa3#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def widget_clamp_classify_blk_2 : FnMachBlock :=
  { startOff := 20,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 3#5) 0x14#64 } }

private def widget_clamp_classify_blkBytes_3 : List (BitVec 8) :=
  [0x7f#8, 0x94#8, 0x01#8, 0xf1#8, 0xa3#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def widget_clamp_classify_blk_3 : FnMachBlock :=
  { startOff := 24,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 3#5) 101#12 false }
    ],
    term := some { inst := .bCond .CC 0x14#64 } }

private def widget_clamp_classify_blkBytes_4 : List (BitVec 8) :=
  [0x00#8, 0x04#8, 0x00#8, 0xd1#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def widget_clamp_classify_blk_4 : FnMachBlock :=
  { startOff := 32,
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 0#5) 1#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def widget_clamp_classify_blkBytes_5 : List (BitVec 8) :=
  [0x00#8, 0x04#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def widget_clamp_classify_blk_5 : FnMachBlock :=
  { startOff := 40,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def widget_clamp_classify_blkBytes_6 : List (BitVec 8) :=
  [0x08#8, 0x28#8, 0x00#8, 0x91#8, 0x7f#8, 0x2c#8, 0x00#8, 0xf1#8, 0x01#8, 0x31#8, 0x80#8, 0x9a#8]

@[expose] def widget_clamp_classify_blk_6 : FnMachBlock :=
  { startOff := 48,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 0#5) 10#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 3#5) 11#12 false },
      { inst := .condSelect .W64 .CSEL (.gpr 1#5) (.gpr 8#5) (.gpr 0#5) .CC }
    ],
    term := none }

private def widget_clamp_classify_blkBytes_7 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def widget_clamp_classify_blk_7 : FnMachBlock :=
  { startOff := 60,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def widget_clamp_classifyMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [widget_clamp_classify_blk_0, widget_clamp_classify_blk_1, widget_clamp_classify_blk_2, widget_clamp_classify_blk_3, widget_clamp_classify_blk_4, widget_clamp_classify_blk_5, widget_clamp_classify_blk_6, widget_clamp_classify_blk_7] }

@[expose] def widget_clamp_classifyHints : FnHints :=
  { layout := {
      frameSize := 0,
      maxCalleeStack := 0,
      regions := [] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 3#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 1#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3)
@[expose] def widget_clamp_classify_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [3, 2],  -- %4
      .pure .subFlags64 [4, 3]  -- %5
    ],
    term := .condBr (.flags .LT 0) 7 [4] 1 [5, 3, 2] }

-- Block 1 (%0=x0, %1=x2, %2=x3)
@[expose] def widget_clamp_classify_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .sub64 [2, 1],  -- %3
      .pure .subFlags64 [3, 2],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 4]  -- %6
    ],
    term := .condBr (.flags .GE 2) 7 [0] 2 [4, 6] }

-- Block 2 (%0=x3, %1=x0)
@[expose] def widget_clamp_classify_ir_2 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 1) 5 [0] 3 [1, 0] }

-- Block 3 (%0=x3, %1=x0)
@[expose] def widget_clamp_classify_ir_3 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x65#64) [],  -- %2
      .pure .sub64 [2, 0],  -- %3
      .pure .subFlags64 [3, 1]  -- %4
    ],
    term := .condBr (.flags .CC 0) 6 [3, 4] 4 [3] }

-- Block 4 (%0=x0)
@[expose] def widget_clamp_classify_ir_4 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %1
      .pure .sub64 [1, 0]  -- %2
    ],
    term := .ret [0] }

-- Block 5 (%0=x0)
@[expose] def widget_clamp_classify_ir_5 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %1
      .pure .add64 [1, 0]  -- %2
    ],
    term := .ret [0] }

-- Block 6 (%0=x0, %1=x3)
@[expose] def widget_clamp_classify_ir_6 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0xa#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .pure (.const64 0xb#64) [],  -- %4
      .pure .sub64 [3, 0],  -- %5
      .pure .subFlags64 [4, 1],  -- %6
      .pure (.csel64 .CC) [3, 6, 0]  -- %7
    ],
    term := .jump 7 [0] }

-- Block 7 (%0=x1)
@[expose] def widget_clamp_classify_ir_7 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %1
      .pure .or64 [0, 1]  -- %2
    ],
    term := .ret [0] }

@[expose] def widget_clamp_classifyIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [widget_clamp_classify_ir_0, widget_clamp_classify_ir_1, widget_clamp_classify_ir_2, widget_clamp_classify_ir_3, widget_clamp_classify_ir_4, widget_clamp_classify_ir_5, widget_clamp_classify_ir_6, widget_clamp_classify_ir_7] }

private def widget_clamp_classifyBlockOffs : List Nat := [0, 8, 20, 24, 32, 40, 48, 60]

private def widget_clamp_classifyChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], widget_clamp_classify_blkBytes_0), ([], widget_clamp_classify_blkBytes_1), ([], widget_clamp_classify_blkBytes_2), ([], widget_clamp_classify_blkBytes_3), ([], widget_clamp_classify_blkBytes_4), ([], widget_clamp_classify_blkBytes_5), ([], widget_clamp_classify_blkBytes_6), ([], widget_clamp_classify_blkBytes_7)]

private def widget_clamp_classifyTail : List (BitVec 8) := []

private theorem widget_clamp_classify_meta_ok :
    checkFnCertMeta widget_clamp_classifyAtom widget_clamp_classifyMachCFG widget_clamp_classifyHints widget_clamp_classifyIR widget_clamp_classifyChunks widget_clamp_classifyTail widget_clamp_classifyBlockOffs = true := by
  decide +kernel

private theorem widget_clamp_classify_blk0_mach :
    checkFnMachBlockBytes widget_clamp_classifyAtom.relocs widget_clamp_classify_blkBytes_0 widget_clamp_classify_blk_0 = true := by
  decide +kernel
private theorem widget_clamp_classify_blk0_lift :
    (liftFnBlockFast widget_clamp_classifyBlockOffs widget_clamp_classifyHints 0 widget_clamp_classify_blk_0 == some widget_clamp_classify_ir_0) = true := by
  decide +kernel
private theorem widget_clamp_classify_blk1_mach :
    checkFnMachBlockBytes widget_clamp_classifyAtom.relocs widget_clamp_classify_blkBytes_1 widget_clamp_classify_blk_1 = true := by
  decide +kernel
private theorem widget_clamp_classify_blk1_lift :
    (liftFnBlockFast widget_clamp_classifyBlockOffs widget_clamp_classifyHints 1 widget_clamp_classify_blk_1 == some widget_clamp_classify_ir_1) = true := by
  decide +kernel
private theorem widget_clamp_classify_blk2_mach :
    checkFnMachBlockBytes widget_clamp_classifyAtom.relocs widget_clamp_classify_blkBytes_2 widget_clamp_classify_blk_2 = true := by
  decide +kernel
private theorem widget_clamp_classify_blk2_lift :
    (liftFnBlockFast widget_clamp_classifyBlockOffs widget_clamp_classifyHints 2 widget_clamp_classify_blk_2 == some widget_clamp_classify_ir_2) = true := by
  decide +kernel
private theorem widget_clamp_classify_blk3_mach :
    checkFnMachBlockBytes widget_clamp_classifyAtom.relocs widget_clamp_classify_blkBytes_3 widget_clamp_classify_blk_3 = true := by
  decide +kernel
private theorem widget_clamp_classify_blk3_lift :
    (liftFnBlockFast widget_clamp_classifyBlockOffs widget_clamp_classifyHints 3 widget_clamp_classify_blk_3 == some widget_clamp_classify_ir_3) = true := by
  decide +kernel
private theorem widget_clamp_classify_blk4_mach :
    checkFnMachBlockBytes widget_clamp_classifyAtom.relocs widget_clamp_classify_blkBytes_4 widget_clamp_classify_blk_4 = true := by
  decide +kernel
private theorem widget_clamp_classify_blk4_lift :
    (liftFnBlockFast widget_clamp_classifyBlockOffs widget_clamp_classifyHints 4 widget_clamp_classify_blk_4 == some widget_clamp_classify_ir_4) = true := by
  decide +kernel
private theorem widget_clamp_classify_blk5_mach :
    checkFnMachBlockBytes widget_clamp_classifyAtom.relocs widget_clamp_classify_blkBytes_5 widget_clamp_classify_blk_5 = true := by
  decide +kernel
private theorem widget_clamp_classify_blk5_lift :
    (liftFnBlockFast widget_clamp_classifyBlockOffs widget_clamp_classifyHints 5 widget_clamp_classify_blk_5 == some widget_clamp_classify_ir_5) = true := by
  decide +kernel
private theorem widget_clamp_classify_blk6_mach :
    checkFnMachBlockBytes widget_clamp_classifyAtom.relocs widget_clamp_classify_blkBytes_6 widget_clamp_classify_blk_6 = true := by
  decide +kernel
private theorem widget_clamp_classify_blk6_lift :
    (liftFnBlockFast widget_clamp_classifyBlockOffs widget_clamp_classifyHints 6 widget_clamp_classify_blk_6 == some widget_clamp_classify_ir_6) = true := by
  decide +kernel
private theorem widget_clamp_classify_blk7_mach :
    checkFnMachBlockBytes widget_clamp_classifyAtom.relocs widget_clamp_classify_blkBytes_7 widget_clamp_classify_blk_7 = true := by
  decide +kernel
private theorem widget_clamp_classify_blk7_lift :
    (liftFnBlockFast widget_clamp_classifyBlockOffs widget_clamp_classifyHints 7 widget_clamp_classify_blk_7 == some widget_clamp_classify_ir_7) = true := by
  decide +kernel

theorem widget_clamp_classify_decompiled :
    checkFnDecompiled widget_clamp_classifyAtom widget_clamp_classifyMachCFG widget_clamp_classifyHints widget_clamp_classifyIR = true :=
  checkFnDecompiled_of_perBlock widget_clamp_classifyChunks widget_clamp_classifyTail widget_clamp_classifyBlockOffs widget_clamp_classify_meta_ok
    (.cons widget_clamp_classify_blk0_mach (.cons widget_clamp_classify_blk1_mach (.cons widget_clamp_classify_blk2_mach (.cons widget_clamp_classify_blk3_mach (.cons widget_clamp_classify_blk4_mach (.cons widget_clamp_classify_blk5_mach (.cons widget_clamp_classify_blk6_mach (.cons widget_clamp_classify_blk7_mach .nil))))))))
    (.cons widget_clamp_classify_blk0_lift (.cons widget_clamp_classify_blk1_lift (.cons widget_clamp_classify_blk2_lift (.cons widget_clamp_classify_blk3_lift (.cons widget_clamp_classify_blk4_lift (.cons widget_clamp_classify_blk5_lift (.cons widget_clamp_classify_blk6_lift (.cons widget_clamp_classify_blk7_lift .nil))))))))

theorem widget_clamp_classify_all64 : widget_clamp_classifyHints.allBlockIn64 = true := by
  decide +kernel

/-! ## Extracted Readable Shallow View (`--emit-pure`) -/

@[expose] def widget_clamp_classifyPureBlk4 (p0 : BitVec 64) : BitVec 64 :=
  let v1 : BitVec 64 := 0x1#64
  let v2 : BitVec 64 := p0 - v1
  v2

@[expose] def widget_clamp_classifyPureBlk5 (p0 : BitVec 64) : BitVec 64 :=
  let v1 : BitVec 64 := 0x1#64
  let v2 : BitVec 64 := p0 + v1
  v2

@[expose] def widget_clamp_classifyPureBlk7 (p0 : BitVec 64) : BitVec 64 :=
  let v1 : BitVec 64 := 0x0#64
  let v2 : BitVec 64 := v1 ||| p0
  v2

@[expose] def widget_clamp_classifyPureBlk6 (p0 : BitVec 64) (p1 : BitVec 64) : BitVec 64 :=
  let v2 : BitVec 64 := 0xa#64
  let v3 : BitVec 64 := p0 + v2
  let v4 : BitVec 64 := 0xb#64
  let v6 : PState := subPState p1 v4
  let v7 : BitVec 64 := if Arm64.ConditionHolds .CC v6 then v3 else p0
  widget_clamp_classifyPureBlk7 v7

@[expose] def widget_clamp_classifyPureBlk3 (p0 : BitVec 64) (p1 : BitVec 64) : BitVec 64 :=
  let v2 : BitVec 64 := 0x65#64
  let v4 : PState := subPState p0 v2
  if Arm64.ConditionHolds .CC v4 then
    widget_clamp_classifyPureBlk6 p1 p0
  else
    widget_clamp_classifyPureBlk4 p1

@[expose] def widget_clamp_classifyPureBlk2 (p0 : BitVec 64) (p1 : BitVec 64) : BitVec 64 :=
  if p0 == 0#64 then
    widget_clamp_classifyPureBlk5 p1
  else
    widget_clamp_classifyPureBlk3 p0 p1

@[expose] def widget_clamp_classifyPureBlk1 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) : BitVec 64 :=
  let v4 : PState := subPState p0 p1
  let v5 : BitVec 64 := 0x0#64
  let v6 : BitVec 64 := v5 ||| p1
  if Arm64.ConditionHolds .GE v4 then
    widget_clamp_classifyPureBlk7 v6
  else
    widget_clamp_classifyPureBlk2 p2 p0

@[expose] def widget_clamp_classifyPureBlk0 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) : BitVec 64 :=
  let v5 : PState := subPState p0 p1
  if Arm64.ConditionHolds .LT v5 then
    widget_clamp_classifyPureBlk7 p1
  else
    widget_clamp_classifyPureBlk1 p0 p2 p3

@[expose] def widget_clamp_classifyPure (a0 : BitVec 64) (a1 : BitVec 64) (a2 : BitVec 64) (a3 : BitVec 64) : BitVec 64 :=
  widget_clamp_classifyPureBlk0 a0 a1 a2 a3

theorem widget_clamp_classify_extractPure :
    extractPure widget_clamp_classifyIR = some { fn := widget_clamp_classifyIR, maxFuel := 8 } := by
  decide +kernel

private theorem widget_clamp_classifyPureBlk4_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel widget_clamp_classifyIR symAddr mem (fuel + 1) 4 [.i64 p0] =
      some [.i64 (widget_clamp_classifyPureBlk4 p0)] := by
  rw [evalPureFuel_succ_blk (blk := widget_clamp_classify_ir_4) rfl]
  dsimp only [widget_clamp_classify_ir_4, widget_clamp_classifyPureBlk4]
  ir_pure_blk_ops
  ir_pure_blk_ret

private theorem widget_clamp_classifyPureBlk5_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel widget_clamp_classifyIR symAddr mem (fuel + 1) 5 [.i64 p0] =
      some [.i64 (widget_clamp_classifyPureBlk5 p0)] := by
  rw [evalPureFuel_succ_blk (blk := widget_clamp_classify_ir_5) rfl]
  dsimp only [widget_clamp_classify_ir_5, widget_clamp_classifyPureBlk5]
  ir_pure_blk_ops
  ir_pure_blk_ret

private theorem widget_clamp_classifyPureBlk7_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel widget_clamp_classifyIR symAddr mem (fuel + 1) 7 [.i64 p0] =
      some [.i64 (widget_clamp_classifyPureBlk7 p0)] := by
  rw [evalPureFuel_succ_blk (blk := widget_clamp_classify_ir_7) rfl]
  dsimp only [widget_clamp_classify_ir_7, widget_clamp_classifyPureBlk7]
  ir_pure_blk_ops
  ir_pure_blk_ret

private theorem widget_clamp_classifyPureBlk6_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalPureFuel widget_clamp_classifyIR symAddr mem (fuel + 2) 6 [.i64 p0, .i64 p1] =
      some [.i64 (widget_clamp_classifyPureBlk6 p0 p1)] := by
  rw [evalPureFuel_succ_blk (blk := widget_clamp_classify_ir_6) rfl]
  dsimp only [widget_clamp_classify_ir_6, widget_clamp_classifyPureBlk6]
  ir_pure_blk_ops
  ir_pure_blk_term
  exact widget_clamp_classifyPureBlk7_eq symAddr mem fuel _

private theorem widget_clamp_classifyPureBlk3_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalPureFuel widget_clamp_classifyIR symAddr mem (fuel + 3) 3 [.i64 p0, .i64 p1] =
      some [.i64 (widget_clamp_classifyPureBlk3 p0 p1)] := by
  rw [evalPureFuel_succ_blk (blk := widget_clamp_classify_ir_3) rfl]
  dsimp only [widget_clamp_classify_ir_3, widget_clamp_classifyPureBlk3]
  ir_pure_blk_ops
  ir_pure_blk_term
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_clamp_classifyPureBlk6_eq symAddr mem fuel _ _
  · exact widget_clamp_classifyPureBlk4_eq symAddr mem (fuel + 1) _

private theorem widget_clamp_classifyPureBlk2_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) :
    evalPureFuel widget_clamp_classifyIR symAddr mem (fuel + 4) 2 [.i64 p0, .i64 p1] =
      some [.i64 (widget_clamp_classifyPureBlk2 p0 p1)] := by
  rw [evalPureFuel_succ_blk (blk := widget_clamp_classify_ir_2) rfl]
  dsimp only [widget_clamp_classify_ir_2, widget_clamp_classifyPureBlk2]
  ir_pure_blk_ops
  ir_pure_blk_term
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_clamp_classifyPureBlk5_eq symAddr mem (fuel + 2) _
  · exact widget_clamp_classifyPureBlk3_eq symAddr mem fuel _ _

private theorem widget_clamp_classifyPureBlk1_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) :
    evalPureFuel widget_clamp_classifyIR symAddr mem (fuel + 5) 1 [.i64 p0, .i64 p1, .i64 p2] =
      some [.i64 (widget_clamp_classifyPureBlk1 p0 p1 p2)] := by
  rw [evalPureFuel_succ_blk (blk := widget_clamp_classify_ir_1) rfl]
  dsimp only [widget_clamp_classify_ir_1, widget_clamp_classifyPureBlk1]
  ir_pure_blk_ops
  ir_pure_blk_term
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_clamp_classifyPureBlk7_eq symAddr mem (fuel + 3) _
  · exact widget_clamp_classifyPureBlk2_eq symAddr mem fuel _ _

private theorem widget_clamp_classifyPureBlk0_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) :
    evalPureFuel widget_clamp_classifyIR symAddr mem (fuel + 6) 0 [.i64 p0, .i64 p1, .i64 p2, .i64 p3] =
      some [.i64 (widget_clamp_classifyPureBlk0 p0 p1 p2 p3)] := by
  rw [evalPureFuel_succ_blk (blk := widget_clamp_classify_ir_0) rfl]
  dsimp only [widget_clamp_classify_ir_0, widget_clamp_classifyPureBlk0]
  ir_pure_blk_ops
  ir_pure_blk_term
  refine ite_bool_congr_some_i64 _ _ _ ?_ ?_
  · exact widget_clamp_classifyPureBlk7_eq symAddr mem (fuel + 4) _
  · exact widget_clamp_classifyPureBlk1_eq symAddr mem fuel _ _ _

theorem widget_clamp_classifyPure_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (a0 : BitVec 64) (a1 : BitVec 64) (a2 : BitVec 64) (a3 : BitVec 64) :
    evalPure { fn := widget_clamp_classifyIR, maxFuel := 8 } symAddr mem [.i64 a0, .i64 a1, .i64 a2, .i64 a3] =
      some [.i64 (widget_clamp_classifyPure a0 a1 a2 a3)] :=
  widget_clamp_classifyPureBlk0_eq symAddr mem 2 a0 a1 a2 a3

/-! ## High-Level Fused View (`--emit-high`) -/

@[expose] def widget_clamp_classifyHighBlk4 (p0 : BitVec 64) : BitVec 64 :=
  let v2 : BitVec 64 := p0 - 0x1#64
  v2

@[expose] def widget_clamp_classifyHighBlk5 (p0 : BitVec 64) : BitVec 64 :=
  let v2 : BitVec 64 := p0 + 0x1#64
  v2

@[expose] def widget_clamp_classifyHighBlk7 (p0 : BitVec 64) : BitVec 64 :=
  p0

@[expose] def widget_clamp_classifyHighBlk6 (p0 : BitVec 64) (p1 : BitVec 64) : BitVec 64 :=
  let v3 : BitVec 64 := p0 + 0xa#64
  let v7 : BitVec 64 := if p1 < 0xb#64 then v3 else p0
  widget_clamp_classifyHighBlk7 v7

@[expose] def widget_clamp_classifyHighBlk3 (p0 : BitVec 64) (p1 : BitVec 64) : BitVec 64 :=
  if p0 < 0x65#64 then
    widget_clamp_classifyHighBlk6 p1 p0
  else
    widget_clamp_classifyHighBlk4 p1

@[expose] def widget_clamp_classifyHighBlk2 (p0 : BitVec 64) (p1 : BitVec 64) : BitVec 64 :=
  if p0 == 0#64 then
    widget_clamp_classifyHighBlk5 p1
  else
    widget_clamp_classifyHighBlk3 p0 p1

@[expose] def widget_clamp_classifyHighBlk1 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) : BitVec 64 :=
  if BitVec.sle p1 p0 then
    widget_clamp_classifyHighBlk7 p1
  else
    widget_clamp_classifyHighBlk2 p2 p0

@[expose] def widget_clamp_classifyHighBlk0 (val : BitVec 64) (lo : BitVec 64) (hi : BitVec 64) (tag : BitVec 64) : BitVec 64 :=
  if BitVec.slt val lo then
    widget_clamp_classifyHighBlk7 lo
  else
    widget_clamp_classifyHighBlk1 val hi tag

@[expose] def widget_clamp_classifyHigh (val : BitVec 64) (lo : BitVec 64) (hi : BitVec 64) (tag : BitVec 64) : BitVec 64 :=
  widget_clamp_classifyHighBlk0 val lo hi tag

private theorem widget_clamp_classifyHighBlk4_eq_pure (p0 : BitVec 64) :
    widget_clamp_classifyHighBlk4 p0 = widget_clamp_classifyPureBlk4 p0 := by
  dsimp only [widget_clamp_classifyHighBlk4, widget_clamp_classifyPureBlk4]
  try vdec_fuse
  try rfl

private theorem widget_clamp_classifyHighBlk5_eq_pure (p0 : BitVec 64) :
    widget_clamp_classifyHighBlk5 p0 = widget_clamp_classifyPureBlk5 p0 := by
  dsimp only [widget_clamp_classifyHighBlk5, widget_clamp_classifyPureBlk5]
  try vdec_fuse
  try rfl

private theorem widget_clamp_classifyHighBlk7_eq_pure (p0 : BitVec 64) :
    widget_clamp_classifyHighBlk7 p0 = widget_clamp_classifyPureBlk7 p0 := by
  dsimp only [widget_clamp_classifyHighBlk7, widget_clamp_classifyPureBlk7]
  try vdec_fuse
  try rfl

private theorem widget_clamp_classifyHighBlk6_eq_pure (p0 : BitVec 64) (p1 : BitVec 64) :
    widget_clamp_classifyHighBlk6 p0 p1 = widget_clamp_classifyPureBlk6 p0 p1 := by
  dsimp only [widget_clamp_classifyHighBlk6, widget_clamp_classifyPureBlk6]
  try vdec_fuse
  try simp only [decide_eq_true_eq]
  simp only [widget_clamp_classifyHighBlk7_eq_pure]
  try rfl

private theorem widget_clamp_classifyHighBlk3_eq_pure (p0 : BitVec 64) (p1 : BitVec 64) :
    widget_clamp_classifyHighBlk3 p0 p1 = widget_clamp_classifyPureBlk3 p0 p1 := by
  dsimp only [widget_clamp_classifyHighBlk3, widget_clamp_classifyPureBlk3]
  try vdec_fuse
  try simp only [decide_eq_true_eq]
  simp only [widget_clamp_classifyHighBlk6_eq_pure, widget_clamp_classifyHighBlk4_eq_pure]
  try rfl

private theorem widget_clamp_classifyHighBlk2_eq_pure (p0 : BitVec 64) (p1 : BitVec 64) :
    widget_clamp_classifyHighBlk2 p0 p1 = widget_clamp_classifyPureBlk2 p0 p1 := by
  dsimp only [widget_clamp_classifyHighBlk2, widget_clamp_classifyPureBlk2]
  try vdec_fuse
  simp only [widget_clamp_classifyHighBlk5_eq_pure, widget_clamp_classifyHighBlk3_eq_pure]
  try rfl

private theorem widget_clamp_classifyHighBlk1_eq_pure (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) :
    widget_clamp_classifyHighBlk1 p0 p1 p2 = widget_clamp_classifyPureBlk1 p0 p1 p2 := by
  dsimp only [widget_clamp_classifyHighBlk1, widget_clamp_classifyPureBlk1]
  try vdec_fuse
  simp only [widget_clamp_classifyHighBlk7_eq_pure, widget_clamp_classifyHighBlk2_eq_pure]
  try rfl

private theorem widget_clamp_classifyHighBlk0_eq_pure (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) :
    widget_clamp_classifyHighBlk0 p0 p1 p2 p3 = widget_clamp_classifyPureBlk0 p0 p1 p2 p3 := by
  dsimp only [widget_clamp_classifyHighBlk0, widget_clamp_classifyPureBlk0]
  try vdec_fuse
  simp only [widget_clamp_classifyHighBlk7_eq_pure, widget_clamp_classifyHighBlk1_eq_pure]
  try rfl

theorem widget_clamp_classifyHigh_eq_pure (val : BitVec 64) (lo : BitVec 64) (hi : BitVec 64) (tag : BitVec 64) :
    widget_clamp_classifyHigh val lo hi tag = widget_clamp_classifyPure val lo hi tag :=
  widget_clamp_classifyHighBlk0_eq_pure val lo hi tag

/-! ## 5. End-to-End Functional Correctness & `AbiCallOk` for `upper_ascii` -/

/-- Pure ASCII byte uppercase helper (`'a'..'z' ↦ 'A'..'Z'`). -/
@[expose] def asciiToUpper (b : BitVec 8) : BitVec 8 :=
  if 0x61#8 ≤ b && b ≤ 0x7a#8 then b - 0x20#8 else b

private theorem upper_ascii_byte_eq (b : BitVec 8) :
    (if b.zeroExtend 32 - 0x61#32 < 0x1a#32 then b.zeroExtend 32 - 0x20#32
     else b.zeroExtend 32).truncate 8 = asciiToUpper b := by
  unfold asciiToUpper
  have hcond : (b.zeroExtend 32 - 0x61#32 < 0x1a#32) ↔ (0x61#8 ≤ b ∧ b ≤ 0x7a#8) := by
    simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_sub, BitVec.zeroExtend,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hb : b.toNat < 256 := b.isLt
    omega
  by_cases h : 0x61#8 ≤ b ∧ b ≤ 0x7a#8
  · have hlt : b.zeroExtend 32 - 0x61#32 < 0x1a#32 := hcond.mpr h
    simp only [hlt, ↓reduceIte, h.1, h.2, decide_true, Bool.and_self]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    have hb : b.toNat < 256 := b.isLt
    have hge : 97 ≤ b.toNat := by simpa [BitVec.le_def] using h.1
    omega
  · have hnlt : ¬ (b.zeroExtend 32 - 0x61#32 < 0x1a#32) := fun hc => h (hcond.mp hc)
    have hbool : (decide (0x61#8 ≤ b) && decide (b ≤ 0x7a#8)) = false := by
      cases h1 : decide (0x61#8 ≤ b) <;> cases h2 : decide (b ≤ 0x7a#8)
      · rfl
      · rfl
      · rfl
      · exfalso; exact h ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
    simp only [hnlt, ↓reduceIte, hbool, Bool.false_eq_true]
    vdec_fuse

private theorem add_ofNat_sub_self_toNat_local (buf : BitVec 64) (i : Nat) (hi : i < 2 ^ 64) :
    (buf + BitVec.ofNat 64 i - buf).toNat = i := by
  have hsub : buf + BitVec.ofNat 64 i - buf = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hbuf : buf.toNat < 2 ^ 64 := buf.isLt
    omega
  rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

private theorem readStateMem_head_byte (ro : List ReadRegion) (buf : BitVec 64)
    (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) (hlen : bs.length < 2 ^ 64) :
    readStateMem ro [(buf, bs.map some)] (buf + BitVec.ofNat 64 i) .B8 = some [bs[i]] := by
  have hoff : (buf + BitVec.ofNat 64 i - buf).toNat = i :=
    add_ofNat_sub_self_toNat_local buf i (by omega)
  have hmem : readRWRegions [(buf, bs.map some)] (buf + BitVec.ofNat 64 i) .B8 = .hit [bs[i]] := by
    have hle : i + 1 ≤ bs.length := hi
    simp only [readRWRegions, hoff, List.length_map, Arm64.MemWidth.bytes, hle, decide_true,
      ↓reduceIte, readOptSlice, ← List.map_drop, ← List.map_take, readOptBytes_map_some]
    have hdrop : bs.drop i = bs[i] :: bs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [hdrop]
    rfl
  simp [readStateMem, hmem]

private theorem writeRWRegions_head_byte (buf : BitVec 64) (bs : List (BitVec 8))
    (i : Nat) (v : BitVec 8) (hi : i < bs.length) (hlen : bs.length < 2 ^ 64) :
    writeRWRegions [(buf, bs.map some)] (buf + BitVec.ofNat 64 i) [v] =
      some [(buf, (bs.set i v).map some)] := by
  have hoff : (buf + BitVec.ofNat 64 i - buf).toNat = i :=
    add_ofNat_sub_self_toNat_local buf i (by omega)
  have hle : i + 1 ≤ bs.length := hi
  simp only [writeRWRegions, hoff, List.length_map, List.length_singleton, hle, decide_true,
    ↓reduceIte, writeOptSlice]
  congr 2
  have hset : bs.set i v = bs.take i ++ [v] ++ bs.drop (i + 1) := by
    apply List.ext_getElem
    · simp only [List.length_set, List.length_append, List.length_take, List.length_singleton,
        List.length_drop]
      omega
    · intro k hk1 hk2
      by_cases hki : k < i
      · rw [List.getElem_set_ne (by omega)]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_take]
      · by_cases hkeq : k = i
        · subst hkeq
          rw [List.getElem_set_self]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp [Nat.min_eq_left (Nat.le_of_lt hi)]
        · rw [List.getElem_set_ne (by omega)]
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_take, List.length_singleton,
            Nat.min_eq_left (Nat.le_of_lt hi), List.getElem_drop]
          congr 1; omega
  rw [hset]
  simp [List.map_append, ← List.map_take, ← List.map_drop]

/-- Functional specification of `upper_ascii` expressed via `VDec.High.forRangePure`. -/
@[expose] def upperAsciiForRange (bs : List (BitVec 8)) : List (BitVec 8) :=
  VDec.High.forRangePure bs.length (fun i acc => acc.set i (asciiToUpper (acc.getD i 0#8))) bs

private theorem upperAsciiForRange_prefix (bs : List (BitVec 8)) :
    ∀ k ≤ bs.length,
      VDec.High.forRangePure k (fun i acc => acc.set i (asciiToUpper (acc.getD i 0#8))) bs =
        (bs.take k).map asciiToUpper ++ bs.drop k := by
  intro k hk
  induction k with
  | zero => simp [VDec.High.forRangePure]
  | succ k ih =>
    rw [VDec.High.forRangePure_succ, ih (Nat.le_of_succ_le hk)]
    let cur := (bs.take k).map asciiToUpper ++ bs.drop k
    have hcur_len : cur.length = bs.length := by
      simp [cur]; omega
    have hget : cur.getD k 0#8 = bs[k] := by
      have hk_cur : k < cur.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_cur]
      simp only [Option.getD_some, cur]
      rw [List.getElem_append_right (by simp; omega)]
      simp [Nat.min_eq_left (Nat.le_of_succ_le hk)]
    change cur.set k (asciiToUpper (cur.getD k 0#8)) = _
    rw [hget]
    apply List.ext_getElem
    · simp only [List.length_set, hcur_len, List.length_append, List.length_map,
        List.length_take, List.length_drop]
      omega
    · intro j hj1 hj2
      by_cases hjk : j < k
      · rw [List.getElem_set_ne (by omega)]
        simp only [cur]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp
      · by_cases hjeq : j = k
        · subst hjeq
          rw [List.getElem_set_self]
          rw [List.getElem_append_left (by simp; omega)]
          simp
        · rw [List.getElem_set_ne (by omega)]
          simp only [cur]
          rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_take,
            Nat.min_eq_left (Nat.le_of_succ_le hk), Nat.min_eq_left hk, List.getElem_drop]
          congr 1; omega

/-- `VDec.High.forRangePure` (and hence `VDec.High.forRange`) agrees with `bs.map asciiToUpper`. -/
theorem upperAsciiForRange_eq_map (bs : List (BitVec 8)) :
    upperAsciiForRange bs = bs.map asciiToUpper := by
  have h := upperAsciiForRange_prefix bs bs.length (Nat.le_refl _)
  simpa [upperAsciiForRange] using h

/-- Connect `upper_asciiHighFuelBlk1` directly to the generated `VDec.High.whileFuel` loop
    `upper_asciiHighLoop` via `VDec.High.whileFuel_eq_of_rec_k_some`. -/
private theorem upper_asciiHighFuelBlk1_of_whileFuel (ro : List ReadRegion)
    {iters fuel : Nat} {p rem : BitVec 64} {rw0 : List RWRegion}
    {st' : Bool × (BitVec 64 × BitVec 64 × List RWRegion)}
    (hrun : VDec.High.whileFuel (fun st => st.1) (upper_asciiHighLoopStep ro) iters
      (true, (p, rem, rw0)) = some st')
    (hfuel : iters + 1 ≤ fuel) :
    upper_asciiHighFuelBlk1 ro fuel p rem rw0 = some st'.2.2.2 := by
  let f : Nat → Bool × (BitVec 64 × BitVec 64 × List RWRegion) → Option (List RWRegion) :=
    fun n st =>
      if st.1 then upper_asciiHighFuelBlk1 ro n st.2.1 st.2.2.1 st.2.2.2
      else upper_asciiHighFuelBlk2 ro n st.2.2.2
  have hstep : ∀ n st, 1 ≤ n →
      f (n + 1) st =
        if st.1 then (upper_asciiHighLoopStep ro st).bind (f n) else some st.2.2.2 := by
    intro n st hn
    rcases st with ⟨cont, ⟨p', rem', rw'⟩⟩
    cases cont
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rfl
    · dsimp only [f, upper_asciiHighFuelBlk1, upper_asciiHighLoopStep, bind, Option.bind]
      simp only [↓reduceIte]
      cases hload : readStateMem ro rw' p' .B8 with
      | none => rfl
      | some bs =>
        dsimp only
        cases hstore : writeRWRegions rw' p'
            [(if (bs.headD 0#8).zeroExtend 32 - 0x61#32 < 0x1a#32
              then (bs.headD 0#8).zeroExtend 32 - 0x20#32
              else (bs.headD 0#8).zeroExtend 32).truncate 8] with
        | none => rfl
        | some rw'' => rfl
  have hres := VDec.High.whileFuel_eq_of_rec_k_some f (fun st => st.1)
    (upper_asciiHighLoopStep ro) (fun st => some st.2.2.2) 1 1 hstep
    (iters := iters) (fuel := fuel) hrun (by omega)
  simpa [f] using hres

/-- Invariant proof of `upper_asciiHighLoop` via `VDec.High.whileFuel_inv`, showing that
    every byte in `bs` is mapped by `asciiToUpper`. -/
private theorem upper_ascii_high_spec (ro : List ReadRegion) (buf : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length < 2 ^ 64) :
    upper_asciiHighFuel ro (bs.length + 3) buf (BitVec.ofNat 64 bs.length) [(buf, bs.map some)] =
      some [(buf, (bs.map asciiToUpper).map some)] := by
  by_cases h0 : bs.length = 0
  · cases bs with
    | nil =>
      dsimp only [upper_asciiHighFuel, upper_asciiHighFuelBlk0, upper_asciiHighFuelBlk2]
      rfl
    | cons _ _ => simp at h0
  · have hne0 : (BitVec.ofNat 64 bs.length == 0#64) = false := by
      apply beq_false_of_ne
      intro heq
      have hnat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen] at hnat
      omega
    dsimp only [upper_asciiHighFuel, upper_asciiHighFuelBlk0]
    rw [hne0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    let Inv : Bool × (BitVec 64 × BitVec 64 × List RWRegion) → Prop :=
      fun st =>
        ∃ k : Nat, k ≤ bs.length ∧
          st.2.1 = buf + BitVec.ofNat 64 k ∧
          st.2.2.1 = BitVec.ofNat 64 (bs.length - k) ∧
          st.2.2.2 = [(buf, ((bs.take k).map asciiToUpper ++ bs.drop k).map some)] ∧
          (st.1 = true ↔ k < bs.length)
    let measure : Bool × (BitVec 64 × BitVec 64 × List RWRegion) → Nat :=
      fun st => if st.1 then st.2.2.1.toNat else 0
    have hstep : ∀ st, Inv st → st.1 = true →
        ∃ st', upper_asciiHighLoopStep ro st = some st' ∧ Inv st' ∧ measure st' < measure st := by
      rintro ⟨cont, ⟨p, rem, rw⟩⟩ ⟨k, hk_le, rfl, rfl, rfl, hcont⟩ htrue
      dsimp only at htrue
      subst htrue
      have hk_lt : k < bs.length := hcont.mp rfl
      let cur := (bs.take k).map asciiToUpper ++ bs.drop k
      have hcur_len : cur.length = bs.length := by simp [cur]; omega
      have hcur_lt : k < cur.length := by omega
      have hcur_get : cur[k]'hcur_lt = bs[k]'hk_lt := by
        simp only [cur]
        rw [List.getElem_append_right (by simp; omega)]
        simp [Nat.min_eq_left (Nat.le_of_lt hk_lt)]
      have hload : readStateMem ro [(buf, cur.map some)] (buf + BitVec.ofNat 64 k) .B8 =
          some [bs[k]'hk_lt] := by
        rw [← hcur_get]
        exact readStateMem_head_byte ro buf cur k hcur_lt (by omega)
      have hstore := writeRWRegions_head_byte buf cur k (asciiToUpper (bs[k]'hk_lt))
        hcur_lt (by omega)
      have hnext_cur : cur.set k (asciiToUpper (bs[k]'hk_lt)) =
          (bs.take (k + 1)).map asciiToUpper ++ bs.drop (k + 1) := by
        have h1 := upperAsciiForRange_prefix bs k (Nat.le_of_lt hk_lt)
        have h2 := upperAsciiForRange_prefix bs (k + 1) hk_lt
        rw [VDec.High.forRangePure_succ, h1] at h2
        have hgetD : cur.getD k 0#8 = bs[k]'hk_lt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcur_lt, Option.getD_some]
          exact hcur_get
        change cur.set k (asciiToUpper (cur.getD k 0#8)) = _ at h2
        rw [hgetD] at h2
        exact h2
      have hp_next : (buf + BitVec.ofNat 64 k) + 0x1#64 = buf + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hrem_next : BitVec.ofNat 64 (bs.length - k) - 0x1#64 =
          BitVec.ofNat 64 (bs.length - (k + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : bs.length - k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : bs.length - (k + 1) < 2 ^ 64)]
        omega
      have hne_iff : (BitVec.ofNat 64 (bs.length - k) != 0x1#64) = true ↔ k + 1 < bs.length := by
        simp only [bne_iff_ne, ne_eq]
        constructor
        · intro hne
          cases Nat.lt_or_ge (k + 1) bs.length with
          | inl hlt => exact hlt
          | inr hge =>
            exfalso; apply hne
            have heq : bs.length - k = 1 := by omega
            rw [heq]
        · intro hlt heq
          have hnat := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : bs.length - k < 2 ^ 64)] at hnat
          omega
      refine ⟨(BitVec.ofNat 64 (bs.length - k) != 0x1#64,
        ((buf + BitVec.ofNat 64 k) + 0x1#64,
         BitVec.ofNat 64 (bs.length - k) - 0x1#64,
         [(buf, ((bs.take (k + 1)).map asciiToUpper ++ bs.drop (k + 1)).map some)])),
        ?_, ?_, ?_⟩
      · dsimp only [cur] at hload hstore hnext_cur
        simp only [upper_asciiHighLoopStep, bind, Option.bind, hload]
        rw [upper_ascii_byte_eq ([bs[k]'hk_lt].headD 0#8)]
        simp only [List.headD_cons, hstore, hnext_cur]
      · exact ⟨k + 1, hk_lt, hp_next, hrem_next, rfl, hne_iff⟩
      · simp only [measure, ↓reduceIte, hrem_next]
        cases hc : (BitVec.ofNat 64 (bs.length - k) != 0x1#64)
        · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : bs.length - k < 2 ^ 64)]
          omega
        · simp only [↓reduceIte, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : bs.length - (k + 1) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : bs.length - k < 2 ^ 64)]
          omega
    have hinit : Inv (true, (buf, BitVec.ofNat 64 bs.length, [(buf, bs.map some)])) :=
      ⟨0, Nat.zero_le _, by simp, by simp, by simp, by simp; omega⟩
    obtain ⟨st', hrun, ⟨k, hk_le, _, _, hrw', hcont'⟩, hfalse⟩ :=
      VDec.High.whileFuel_inv (fun st => st.1) (upper_asciiHighLoopStep ro) Inv measure hstep hinit
    have hm_init : measure (true, (buf, BitVec.ofNat 64 bs.length, [(buf, bs.map some)])) =
        bs.length := by
      simp [measure, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
    have hblk1 := upper_asciiHighFuelBlk1_of_whileFuel ro (fuel := bs.length + 2) hrun
      (by rw [hm_init]; omega)
    have hk_eq : k = bs.length := by
      have hnot : ¬ (k < bs.length) := fun hlt => by
        have := hcont'.mpr hlt
        rw [hfalse] at this; cases this
      omega
    subst hk_eq
    simpa [hrw'] using hblk1

/-- Separation-logic ABI specification for `upper_ascii(buf, len)`. -/
@[expose] def upperAsciiSpec (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x1 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64⌝ ∗ ptsTo rb.x0 .full bs
  post := fun rb _ => ptsTo rb.x0 .full (bs.map asciiToUpper)

/-- End-to-end `AtomSep.AbiCallOk` for the real compiled `upper_ascii` binary via
    `VDec.High.whileFuel_inv`, `upper_asciiHigh_eq_pure`, and `liftFnAtom_state_void_sound`. -/
theorem upper_ascii_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded upper_asciiAtom pl) :
    AbiCallOk onExit (pl.atomAddr upper_asciiAtom.id) ctx (upperAsciiSpec bs) := by
  refine abiCallOk_of_stateVoid_spec_conseq
    (preP := fun rb => rb.x1 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64)
    (roOf := fun _ => [])
    (rwIn := fun rb => [(rb.x0, bs.map some)])
    (rwOut := fun rb => [(rb.x0, (bs.map asciiToUpper).map some)])
    (Nat.le_refl 0)
    (fun rb => by
      dsimp only [upperAsciiSpec, rwRegionsOwn, regionsOwn]
      sep_rw [ptsTo_to_rwBytesOwn rb.x0 bs]
      sep_perm)
    (fun rb _ => by
      dsimp only [upperAsciiSpec, rwRegionsOwn, regionsOwn]
      sep_rw [rwBytesOwn_to_ptsTo rb.x0 (bs.map asciiToUpper)]
      sep_perm)
    ?_
  refine liftFnAtom_state_void_sound
    upper_asciiAtom upper_asciiMachCFG upper_asciiHints upper_asciiIR 2
    (fun rb => rb.x1 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64)
    (fun _ => [])
    (fun rb => [(rb.x0, bs.map some)])
    (fun rb => [(rb.x0, (bs.map asciiToUpper).map some)])
    (fun _ => bs.length + 3)
    hctx upper_ascii_decompiled upper_ascii_all64 rfl rfl rfl {}
    ?_
  intro rb ⟨hx1, hlen⟩
  have hspec := upper_ascii_high_spec (sepRegionsToMem []) rb.x0 bs hlen
  rw [← hx1, upper_asciiHigh_eq_pure] at hspec
  exact upper_asciiPureFuel_eq_some _ _ _ _ _ _ hspec

/-! ## 6. End-to-End Functional Correctness & `AbiCallOk` for `widget_clamp_classify` -/

/-- Pure functional model for `widget_clamp_classify(val, lo, hi, tag)`. -/
@[expose] def widgetClampClassifyModel (val lo hi tag : BitVec 64) : BitVec 64 :=
  if val.slt lo then lo
  else if hi.sle val then hi
  else if tag == 0#64 then val + 1#64
  else if 100#64 < tag then val - 1#64
  else if tag ≤ 10#64 then val + 10#64
  else val

private theorem widget_clamp_classify_high_eq_model (val lo hi tag : BitVec 64) :
    widget_clamp_classifyHigh val lo hi tag = widgetClampClassifyModel val lo hi tag := by
  dsimp only [widget_clamp_classifyHigh, widget_clamp_classifyHighBlk0,
    widget_clamp_classifyHighBlk1, widget_clamp_classifyHighBlk2,
    widget_clamp_classifyHighBlk3, widget_clamp_classifyHighBlk4,
    widget_clamp_classifyHighBlk5, widget_clamp_classifyHighBlk6,
    widget_clamp_classifyHighBlk7, widgetClampClassifyModel]
  have h100 : (tag < 0x65#64) ↔ ¬ (100#64 < tag) := by
    simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
  have h10 : (tag < 0xb#64) ↔ (tag ≤ 10#64) := by
    simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_ofNat]; omega
  cases val.slt lo
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hi.sle val
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (tag == 0#64)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hgt : 100#64 < tag
        · have hn : ¬ (tag < 0x65#64) := fun hc => h100.mp hc hgt
          simp [hgt, hn]
        · have hlt : tag < 0x65#64 := h100.mpr hgt
          simp only [hgt, hlt, ↓reduceIte]
          by_cases hle : tag ≤ 10#64
          · have hlt11 : tag < 0xb#64 := h10.mpr hle
            simp [hle, hlt11]
          · have hn11 : ¬ (tag < 0xb#64) := fun hc => hle (h10.mp hc)
            simp [hle, hn11]
      · simp
    · simp
  · simp

/-- Register-only ABI specification for `widget_clamp_classify(val, lo, hi, tag)`. -/
@[expose] def widgetClampClassifySpec : AbiSpec :=
  pureRegAbiSpec 0 (fun _ => True) (fun rb => widgetClampClassifyModel rb.x0 rb.x1 rb.x2 rb.x3)

/-- End-to-end `AtomSep.AbiCallOk` for the real compiled `widget_clamp_classify` binary via
    `widget_clamp_classifyHigh_eq_pure` and `liftFnAtom_extractPure_reg_sound`. -/
theorem widget_clamp_classify_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded widget_clamp_classifyAtom pl) :
    AbiCallOk onExit (pl.atomAddr widget_clamp_classifyAtom.id) ctx widgetClampClassifySpec :=
  liftFnAtom_extractPure_reg_sound
    widget_clamp_classifyAtom widget_clamp_classifyMachCFG widget_clamp_classifyHints
    widget_clamp_classifyIR { fn := widget_clamp_classifyIR, maxFuel := 8 } 4
    (fun _ => True) (fun rb => widgetClampClassifyModel rb.x0 rb.x1 rb.x2 rb.x3)
    hctx widget_clamp_classify_decompiled widget_clamp_classify_all64 rfl rfl rfl
    widget_clamp_classify_extractPure {}
    (fun rb _ => by
      have hspec := widget_clamp_classify_high_eq_model rb.x0 rb.x1 rb.x2 rb.x3
      rw [widget_clamp_classifyHigh_eq_pure] at hspec
      have heq := widget_clamp_classifyPure_eq
        (symAddrOfSigs pl widget_clamp_classifyMachCFG.symSigs) [] rb.x0 rb.x1 rb.x2 rb.x3
      rw [hspec] at heq
      exact heq)

/-! ## 7. `whileStepFuel` Multi-Block `if`/`break`/`continue` Loop & Flat `Nat.rec` SCC Dispatcher -/

section MultiExitWhileStepTests

/-- Pure reference model: sum bytes in `bs` until the first NUL (`0x00`), skipping ASCII
    spaces (`0x20`). -/
@[expose] def sumBytesSkipSpaceUntilNul : List (BitVec 8) → BitVec 64
  | [] => 0#64
  | b :: rest =>
    if b == 0#8 then 0#64
    else if b == 0x20#8 then sumBytesSkipSpaceUntilNul rest
    else b.zeroExtend 64 + sumBytesSkipSpaceUntilNul rest

/-- Exit block 5 returning the accumulated sum (consumes 1 CFG fuel step). -/
@[expose] def scanSumHighFuelBlk5 : Nat → BitVec 64 → Option (BitVec 64)
  | 0, _ => none
  | _ + 1, acc => some acc

/-- Block 1 (loop header): exits on `rem == 0` or early-`break`s on NUL byte `0x00`. -/
@[expose] def scanSumHighBlk1Step (ro : List ReadRegion) (rw : List RWRegion)
    (kDone : BitVec 64 → Option (BitVec 64))
    (kBody : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 8 → Option (BitVec 64))
    (p rem acc : BitVec 64) : Option (BitVec 64) :=
  if rem == 0#64 then
    kDone acc
  else do
    let bs ← readStateMem ro rw p .B8
    let b := bs.headD 0#8
    if b == 0#8 then
      kDone acc
    else
      kBody p rem acc b

/-- Block 2 (`if`/`continue` branch): skips space `0x20` straight to latch block 4. -/
@[expose] def scanSumHighBlk2Step
    (kCont : BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64))
    (kAdd : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 8 → Option (BitVec 64))
    (p rem acc : BitVec 64) (b : BitVec 8) : Option (BitVec 64) :=
  if b == 0x20#8 then
    kCont p rem acc
  else
    kAdd p rem acc b

/-- Block 3 (accumulate): adds `b.zeroExtend 64` to `acc`, then jumps to latch block 4. -/
@[expose] def scanSumHighBlk3Step
    (kLatch : BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64))
    (p rem acc : BitVec 64) (b : BitVec 8) : Option (BitVec 64) :=
  kLatch p rem (acc + b.zeroExtend 64)

/-- Block 4 (latch): advances `(p + 1, rem - 1)` and loops back to header block 1. -/
@[expose] def scanSumHighBlk4Step
    (kHdr : BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64))
    (p rem acc : BitVec 64) : Option (BitVec 64) :=
  kHdr (p + 1#64) (rem - 1#64) acc

/-- Flat record holding per-block functions for the 4-block cyclic SCC `{1, 2, 3, 4}`
    (matching the non-mutual `Nat.rec` SCC dispatcher emitted by `high_emit.rs`). -/
structure scanSumHighScc0Fns where
  f1 : BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  f2 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 8 → Option (BitVec 64)
  f3 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 8 → Option (BitVec 64)
  f4 : BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)

/-- Non-mutual `Nat.rec` SCC runner for `{1, 2, 3, 4}` (zero `mutual` blocks). -/
@[expose] def scanSumHighScc0Run (ro : List ReadRegion) (rw : List RWRegion) :
    Nat → scanSumHighScc0Fns
  | 0 => {
      f1 := fun _ _ _ => none
      f2 := fun _ _ _ _ => none
      f3 := fun _ _ _ _ => none
      f4 := fun _ _ _ => none
    }
  | fuel + 1 =>
      let prev := scanSumHighScc0Run ro rw fuel
      {
        f1 := scanSumHighBlk1Step ro rw (scanSumHighFuelBlk5 fuel) prev.f2
        f2 := scanSumHighBlk2Step prev.f4 prev.f3
        f3 := scanSumHighBlk3Step prev.f4
        f4 := scanSumHighBlk4Step prev.f1
      }

/-- Header entry projection of the flat `Nat.rec` SCC dispatcher. -/
@[expose] def scanSumHighFuelBlk1 (ro : List ReadRegion) (rw : List RWRegion)
    (fuel : Nat) (p rem acc : BitVec 64) : Option (BitVec 64) :=
  (scanSumHighScc0Run ro rw fuel).f1 p rem acc

/-- Structured `VDec.High.whileStepFuel` loop step for the multi-block `if`/`break`/`continue`
    SCC at header block 1. -/
@[expose] def scanSumHighLoopStep (ro : List ReadRegion) (rw : List RWRegion) :
    BitVec 64 × BitVec 64 × BitVec 64 →
      Option (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64) (BitVec 64))
  | (p, rem, acc) =>
    if rem == 0#64 then
      some (.done acc)
    else do
      let bs ← readStateMem ro rw p .B8
      let b := bs.headD 0#8
      if b == 0#8 then
        some (.done acc)
      else if b == 0x20#8 then
        some (.cont (p + 1#64, rem - 1#64, acc))
      else
        some (.cont (p + 1#64, rem - 1#64, acc + b.zeroExtend 64))

/-- Structured `VDec.High.whileStepFuel` view of `scanSumHighFuelBlk1`. -/
@[expose] def scanSumHighLoop (ro : List ReadRegion) (rw : List RWRegion) (fuel : Nat)
    (init : BitVec 64 × BitVec 64 × BitVec 64) : Option (BitVec 64) :=
  VDec.High.whileStepFuel (scanSumHighLoopStep ro rw) fuel init

/-- Bridge any terminating `scanSumHighLoop` run to the flat `Nat.rec` SCC dispatcher via
    `VDec.High.whileStepFuel_eq_of_rec_le_k` (`k = 4` max CFG blocks per iteration: `continue`
    consumes 3 fuel, normal accumulate consumes 4 fuel; exit consumes `exitFuel = 2`). -/
theorem scanSumHighFuelBlk1_of_whileStepFuel (ro : List ReadRegion) (rw : List RWRegion)
    {iters fuel : Nat} {p rem acc r : BitVec 64}
    (hloop : scanSumHighLoop ro rw iters (p, rem, acc) = some r)
    (hfuel : iters * 4 + 2 ≤ fuel) :
    scanSumHighFuelBlk1 ro rw fuel p rem acc = some r := by
  refine VDec.High.whileStepFuel_eq_of_rec_le_k
    (fun n st => scanSumHighFuelBlk1 ro rw n st.1 st.2.1 st.2.2)
    (scanSumHighLoopStep ro rw) 4 2 ?_ hloop hfuel
  intro f ⟨p', rem', acc'⟩ hf
  obtain ⟨m, rfl⟩ : ∃ m, f = m + 6 := ⟨f - 6, by omega⟩
  constructor
  · intro st' hstep
    dsimp only [scanSumHighLoopStep] at hstep
    cases hrem : (rem' == 0#64) with
    | true => simp [hrem] at hstep
    | false =>
      simp only [hrem, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hstep
      cases hload : readStateMem ro rw p' .B8 with
      | none => simp [hload] at hstep
      | some bs =>
        simp only [hload] at hstep
        cases hnul : (bs.headD 0#8 == 0#8) with
        | true => simp only [hnul, ↓reduceIte, Option.some.injEq, reduceCtorEq] at hstep
        | false =>
          simp only [hnul, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hsp : (bs.headD 0#8 == 0x20#8) with
          | true =>
            simp only [hsp, ↓reduceIte, Option.some.injEq, LoopStep.cont.injEq] at hstep
            subst hstep
            refine ⟨m + 3, by omega, ?_⟩
            simp only [scanSumHighFuelBlk1, scanSumHighScc0Run, scanSumHighBlk1Step,
              scanSumHighBlk2Step, scanSumHighBlk4Step, hrem, hload, hnul, hsp,
              Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
          | false =>
            simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
              LoopStep.cont.injEq] at hstep
            subst hstep
            refine ⟨m + 2, by omega, ?_⟩
            simp only [scanSumHighFuelBlk1, scanSumHighScc0Run, scanSumHighBlk1Step,
              scanSumHighBlk2Step, scanSumHighBlk3Step, scanSumHighBlk4Step, hrem, hload, hnul,
              hsp, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
  · intro r' hstep
    dsimp only [scanSumHighLoopStep] at hstep
    cases hrem : (rem' == 0#64) with
    | true =>
      simp only [hrem, ↓reduceIte, Option.some.injEq, LoopStep.done.injEq] at hstep
      subst hstep
      simp only [scanSumHighFuelBlk1, scanSumHighScc0Run, scanSumHighBlk1Step,
        scanSumHighFuelBlk5, hrem, ↓reduceIte]
    | false =>
      simp only [hrem, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hstep
      cases hload : readStateMem ro rw p' .B8 with
      | none => simp only [hload, reduceCtorEq] at hstep
      | some bs =>
        simp only [hload] at hstep
        cases hnul : (bs.headD 0#8 == 0#8) with
        | true =>
          simp only [hnul, ↓reduceIte, Option.some.injEq, LoopStep.done.injEq] at hstep
          subst hstep
          simp only [scanSumHighFuelBlk1, scanSumHighScc0Run, scanSumHighBlk1Step,
            scanSumHighFuelBlk5, hrem, hload, hnul, Bool.false_eq_true, ↓reduceIte,
            bind, Option.bind]
        | false =>
          simp only [hnul, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hsp : (bs.headD 0#8 == 0x20#8) <;>
            simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq] at hstep

/-- Invariant + measure correctness proof for `scanSumHighLoop` via `VDec.High.whileStepFuel_inv`,
    transferred to the flat non-mutual `Nat.rec` SCC dispatcher `scanSumHighFuelBlk1` via
    `scanSumHighFuelBlk1_of_whileStepFuel`. -/
theorem scanSumHighFuelBlk1_spec (ro : List ReadRegion) (buf : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length < 2 ^ 64) :
    scanSumHighFuelBlk1 ro [(buf, bs.map some)] ((bs.length + 1) * 4 + 2)
      buf (BitVec.ofNat 64 bs.length) 0#64 =
      some (sumBytesSkipSpaceUntilNul bs) := by
  let Inv : BitVec 64 × BitVec 64 × BitVec 64 → Prop := fun st =>
    ∃ k : Nat, k ≤ bs.length ∧
      st.1 = buf + BitVec.ofNat 64 k ∧
      st.2.1 = BitVec.ofNat 64 (bs.length - k) ∧
      st.2.2 + sumBytesSkipSpaceUntilNul (bs.drop k) = sumBytesSkipSpaceUntilNul bs
  let meas : BitVec 64 × BitVec 64 × BitVec 64 → Nat := fun st => st.2.1.toNat
  let Post : BitVec 64 → Prop := fun r => r = sumBytesSkipSpaceUntilNul bs
  have hstep : ∀ st, Inv st →
      (∃ st', scanSumHighLoopStep ro [(buf, bs.map some)] st = some (.cont st') ∧
        Inv st' ∧ meas st' < meas st) ∨
      (∃ r, scanSumHighLoopStep ro [(buf, bs.map some)] st = some (.done r) ∧ Post r) := by
    rintro ⟨p, rem, acc⟩ ⟨k, hk_le, rfl, rfl, hacc⟩
    by_cases hkeq : k = bs.length
    · subst hkeq
      right
      refine ⟨acc, ?_, ?_⟩
      · simp [scanSumHighLoopStep]
      · simp only [Post]
        rw [List.drop_eq_nil_of_le (Nat.le_refl _)] at hacc
        simpa [sumBytesSkipSpaceUntilNul] using hacc
    · have hk_lt : k < bs.length := by omega
      have hrem_ne : (BitVec.ofNat 64 (bs.length - k) == 0#64) = false := by
        apply beq_false_of_ne
        intro heq
        have hnat := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : bs.length - k < 2 ^ 64)] at hnat
        omega
      have hload := readStateMem_head_byte ro buf bs k hk_lt hlen
      have hdrop : bs.drop k = bs[k]'hk_lt :: bs.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
      cases hnul : (bs[k]'hk_lt == 0#8) with
      | true =>
        right
        refine ⟨acc, ?_, ?_⟩
        · simp only [scanSumHighLoopStep, hrem_ne, Bool.false_eq_true, ↓reduceIte, bind,
            Option.bind, hload, List.headD_cons, hnul]
        · simp only [Post]
          rw [hdrop, sumBytesSkipSpaceUntilNul, hnul] at hacc
          simpa using hacc
      | false =>
        left
        have hp_next : (buf + BitVec.ofNat 64 k) + 1#64 = buf + BitVec.ofNat 64 (k + 1) := by
          rw [BitVec.add_assoc]
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        have hrem_next : BitVec.ofNat 64 (bs.length - k) - 1#64 =
            BitVec.ofNat 64 (bs.length - (k + 1)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : bs.length - k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : bs.length - (k + 1) < 2 ^ 64)]
          omega
        have hmeas_lt : meas (buf + BitVec.ofNat 64 (k + 1),
            BitVec.ofNat 64 (bs.length - (k + 1)), acc) <
            meas (buf + BitVec.ofNat 64 k, BitVec.ofNat 64 (bs.length - k), acc) := by
          simp only [meas, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : bs.length - (k + 1) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : bs.length - k < 2 ^ 64)]
          omega
        cases hsp : (bs[k]'hk_lt == 0x20#8) with
        | true =>
          refine ⟨((buf + BitVec.ofNat 64 k) + 1#64, BitVec.ofNat 64 (bs.length - k) - 1#64, acc),
            ?_, ?_, ?_⟩
          · simp only [scanSumHighLoopStep, hrem_ne, Bool.false_eq_true, ↓reduceIte, bind,
              Option.bind, hload, List.headD_cons, hnul, hsp]
          · rw [hdrop, sumBytesSkipSpaceUntilNul, hnul, hsp] at hacc
            exact ⟨k + 1, hk_lt, hp_next, hrem_next, by simpa using hacc⟩
          · simpa [hp_next, hrem_next] using hmeas_lt
        | false =>
          refine ⟨((buf + BitVec.ofNat 64 k) + 1#64, BitVec.ofNat 64 (bs.length - k) - 1#64,
            acc + (bs[k]'hk_lt).zeroExtend 64), ?_, ?_, ?_⟩
          · simp only [scanSumHighLoopStep, hrem_ne, Bool.false_eq_true, ↓reduceIte, bind,
              Option.bind, hload, List.headD_cons, hnul, hsp]
          · rw [hdrop, sumBytesSkipSpaceUntilNul, hnul, hsp] at hacc
            simp only [Bool.false_eq_true, ↓reduceIte] at hacc
            refine ⟨k + 1, hk_lt, hp_next, hrem_next, ?_⟩
            rw [BitVec.add_assoc]
            exact hacc
          · simpa [meas, hrem_next] using hmeas_lt
  have hinit : Inv (buf, BitVec.ofNat 64 bs.length, 0#64) :=
    ⟨0, Nat.zero_le _, by simp, by simp, by simp⟩
  have hfuel_lt : meas (buf, BitVec.ofNat 64 bs.length, 0#64) < bs.length + 1 := by
    simp only [meas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
    omega
  obtain ⟨r, hrun, hr⟩ := VDec.High.whileStepFuel_inv
    (scanSumHighLoopStep ro [(buf, bs.map some)]) Inv meas Post hstep hinit hfuel_lt
  rw [hr] at hrun
  exact scanSumHighFuelBlk1_of_whileStepFuel ro [(buf, bs.map some)] hrun (Nat.le_refl _)

end MultiExitWhileStepTests

/-! ## 8. `whileStepM` + `readElemM`/`writeElemM` Monadic Structured Loop (`ArrayLens`) -/

section MonadicWhileStepArrayTests

/-- Pure reference model for an early-exit in-place XOR-and-sum scan over `n` `u32` elements
    starting at index `idx` (breaks on the first `0#32` element). -/
@[expose] def arrayXorSumRef (vals : Nat → BitVec 32) (mask : BitVec 32) :
    Nat → Nat → BitVec 32
  | _, 0 => 0#32
  | idx, rem + 1 =>
    let v := vals idx
    if v == 0#32 then 0#32
    else (v ^^^ mask) + arrayXorSumRef vals mask (idx + 1) rem

/-- Single structured iteration of an in-place `MProg` loop over an inline `ArrayLens (BitVec 32)`
    using `VDec.Transfer.readElemM` and `VDec.Transfer.writeElemM`. -/
@[expose] def arrayXorAccumStep (arr : ArrayLens (BitVec 32)) (base : BitVec 64)
    (mask : BitVec 32) :
    Nat × BitVec 32 → MProg (VDec.High.LoopStep (Nat × BitVec 32) (BitVec 32))
  | (idx, acc) =>
    if idx < arr.count then do
      let v ← VDec.Transfer.readElemM arr base idx
      if v == 0#32 then
        pure (.done acc)
      else do
        VDec.Transfer.writeElemM arr base idx (v ^^^ mask)
        pure (.cont (idx + 1, acc + (v ^^^ mask)))
    else
      pure (.done acc)

/-- Monadic structured loop over an inline `ArrayLens` using `VDec.Transfer.whileStepM`. -/
@[expose] def arrayXorAccumLoop (arr : ArrayLens (BitVec 32)) (base : BitVec 64)
    (mask : BitVec 32) (fuel : Nat) : MProg (BitVec 32) :=
  VDec.Transfer.whileStepM (arrayXorAccumStep arr base mask) fuel (0, 0#32)

/-- End-to-end `MProgOk` verification of `arrayXorAccumLoop` over a buffer containing a disjoint
    8-byte `u64` header at offset 0 followed by an inline `ArrayLens.u32 8 n` array, proved via
    `VDec.Transfer.whileStepM_ok`, `MProgOk.readElemM_head_bind`, `MProgOk.writeElemM_head_bind`,
    and `ArrayLens` disjoint-framing lemmas. -/
theorem arrayXorAccumLoop_ok {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp}
    (n fuel : Nat) (base : BitVec 64) (mask : BitVec 32)
    (obs0 : List (Option (BitVec 8))) (rest : List RWRegion)
    (hdr : BitVec 64) (vals : Nat → BitVec 32)
    (hlen : 8 + n * 4 ≤ obs0.length)
    (hlen64 : 8 + n * 4 < 2 ^ 64)
    (hhdr : readOptField (FieldLens.u64 0) obs0 = some hdr)
    (hvals : ∀ j, j < n → readOptElem (ArrayLens.u32 8 n) obs0 j = some (vals j))
    (hfuel : n < fuel) :
    MProgOk callees ro tailPost
      (arrayXorAccumLoop (ArrayLens.u32 8 n) base mask fuel)
      ((base, obs0) :: rest) emp
      (fun r rw' =>
        rwRegionsOwn rw' ∗ regionsOwn ro ∗
          ⌜r = arrayXorSumRef vals mask 0 n ∧
            ∃ obs' k, k ≤ n ∧
              rw' = (base, obs') :: rest ∧
              obs'.length = obs0.length ∧
              readOptField (FieldLens.u64 0) obs' = some hdr ∧
              (∀ j, j < k → readOptElem (ArrayLens.u32 8 n) obs' j = some (vals j ^^^ mask)) ∧
              (∀ j, k ≤ j → j < n → readOptElem (ArrayLens.u32 8 n) obs' j = some (vals j))⌝) := by
  let arr := ArrayLens.u32 8 n
  let hdrLens := FieldLens.u64 0
  have htotal_span : arr.totalSpan.off + arr.totalSpan.size = 8 + n * 4 := rfl
  have hdisj_hdr : arr.totalSpan.disjoint hdrLens.span = true := by
    simp [arr, hdrLens, ArrayLens.totalSpan, ArrayLens.u32, FieldLens.span, FieldLens.u64,
      Arm64.MemWidth.bytes, ByteSpan.disjoint]
  let Inv : (Nat × BitVec 32) → List RWRegion → SepProp := fun st rw =>
    ⌜st.1 ≤ n ∧
      st.2 + arrayXorSumRef vals mask st.1 (n - st.1) = arrayXorSumRef vals mask 0 n ∧
      ∃ obs, rw = (base, obs) :: rest ∧
        obs.length = obs0.length ∧
        readOptField hdrLens obs = some hdr ∧
        (∀ j, j < st.1 → readOptElem arr obs j = some (vals j ^^^ mask)) ∧
        (∀ j, st.1 ≤ j → j < n → readOptElem arr obs j = some (vals j))⌝ ∗ emp
  let meas : Nat × BitVec 32 → Nat := fun st => n - st.1
  let Post : BitVec 32 → List RWRegion → SepProp := fun r rw' =>
    ⌜r = arrayXorSumRef vals mask 0 n ∧
      ∃ obs' k, k ≤ n ∧
        rw' = (base, obs') :: rest ∧
        obs'.length = obs0.length ∧
        readOptField hdrLens obs' = some hdr ∧
        (∀ j, j < k → readOptElem arr obs' j = some (vals j ^^^ mask)) ∧
        (∀ j, k ≤ j → j < n → readOptElem arr obs' j = some (vals j))⌝
  refine MProgOk.conseq ?_ (fun _ _ => bupd_intro _) (fun _ => Entails.rfl)
    (VDec.Transfer.whileStepM_ok (callees := callees) (ro := ro) (tailPost := tailPost)
      (arrayXorAccumStep arr base mask) Inv meas Post ?_
      (fuel := fuel) (s := (0, 0#32)) (rw := (base, obs0) :: rest)
      (by simpa [meas] using hfuel))
  · rw [← emp_sepConj (P := emp)]
    refine sepConj_mono (pure_intro ⟨Nat.zero_le _, by simp, obs0, rfl, rfl, hhdr,
      fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ hj => hvals j hj⟩) Entails.rfl
  · rintro ⟨idx, acc⟩ rw
    apply MProgOk.pure_left
    rintro ⟨hidx_le, hacc, obs, rfl, hobs_len, hobs_hdr, hpre_vals, hpost_vals⟩
    dsimp only [arrayXorAccumStep]
    by_cases hlt : idx < arr.count
    · have hidx_lt : idx < n := hlt
      simp only [hlt, ↓reduceIte, bind, Bind.bind]
      have htotal : arr.totalSpan.off + arr.totalSpan.size ≤ obs.length := by
        rw [htotal_span, hobs_len]; exact hlen
      have htotal64 : arr.totalSpan.off + arr.totalSpan.size < 2 ^ 64 := by
        rw [htotal_span]; exact hlen64
      have hval_idx : readOptElem arr obs idx = some (vals idx) :=
        hpost_vals idx (Nat.le_refl _) hidx_lt
      refine VDec.Transfer.MProgOk.readElemM_head_bind htotal htotal64 hval_idx ?_
      have hrem_succ : n - idx = (n - (idx + 1)) + 1 := by omega
      cases hzero : (vals idx == 0#32) with
      | true =>
        simp only [↓reduceIte, Pure.pure]
        refine MProgOk.ret ?_
        rw [hrem_succ, arrayXorSumRef, hzero] at hacc
        simp only [↓reduceIte, BitVec.add_zero] at hacc
        refine Entails.trans ?_ (bupd_intro _)
        exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (pure_intro ⟨hacc, obs, idx, hidx_le, rfl, hobs_len, hobs_hdr,
            hpre_vals, hpost_vals⟩))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine VDec.Transfer.MProgOk.writeElemM_head_bind hlt htotal htotal64 ?_
        simp only [Pure.pure]
        refine MProgOk.ret ?_
        let obs' := writeOptField (arr.elemAt idx) obs (vals idx ^^^ mask)
        have helem_bnd : (arr.elemAt idx).off + (arr.elemAt idx).width.bytes ≤ obs.length :=
          Nat.le_trans (arr.elemAt_within_totalSpan hlt) htotal
        have hobs'_len : obs'.length = obs0.length := by
          rw [writeOptField_length _ _ _ helem_bnd, hobs_len]
        have hobs'_hdr : readOptField hdrLens obs' = some hdr := by
          have hd : (arr.elemAt idx).span.disjoint hdrLens.span = true :=
            arr.elemAt_disjoint_of_totalSpan_disjoint hlt hdisj_hdr
          rw [readOptField_writeOptField_disjoint _ _ _ _ helem_bnd hd]
          exact hobs_hdr
        have hobs'_pre : ∀ j, j < idx + 1 → readOptElem arr obs' j = some (vals j ^^^ mask) := by
          intro j hj
          have hj_lt : j < arr.count := by change j < n; omega
          by_cases hjeq : j = idx
          · subst hjeq
            simp only [readOptElem, hlt, ↓reduceIte, obs']
            exact readOptField_writeOptField_same _ _ _ helem_bnd
          · simp only [readOptElem, hj_lt, ↓reduceIte, obs']
            rw [readOptField_writeOptField_disjoint _ _ _ _ helem_bnd
              (arr.elemAt_disjoint (Ne.symm hjeq))]
            have := hpre_vals j (by omega)
            simpa [readOptElem, hj_lt] using this
        have hobs'_post : ∀ j, idx + 1 ≤ j → j < n → readOptElem arr obs' j = some (vals j) := by
          intro j hj1 hj2
          have hj_lt : j < arr.count := hj2
          simp only [readOptElem, hj_lt, ↓reduceIte, obs']
          rw [readOptField_writeOptField_disjoint _ _ _ _ helem_bnd
            (arr.elemAt_disjoint (by omega : idx ≠ j))]
          have := hpost_vals j (by omega) hj2
          simpa [readOptElem, hj_lt] using this
        have hacc' : (acc + (vals idx ^^^ mask)) +
            arrayXorSumRef vals mask (idx + 1) (n - (idx + 1)) = arrayXorSumRef vals mask 0 n := by
          rw [hrem_succ, arrayXorSumRef, hzero] at hacc
          simp only [Bool.false_eq_true, ↓reduceIte] at hacc
          rw [BitVec.add_assoc]
          exact hacc
        refine Entails.trans ?_ (bupd_intro _)
        change rwRegionsOwn ((base, obs') :: rest) ∗ regionsOwn ro ∗ emp ⊢
          rwRegionsOwn ((base, obs') :: rest) ∗ regionsOwn ro ∗
            (⌜n - (idx + 1) < n - idx⌝ ∗ (⌜_⌝ ∗ emp))
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)
        have hemp2 : (emp : SepProp) ⊢ emp ∗ emp := by rw [emp_sepConj]; exact Entails.rfl
        refine Entails.trans hemp2 (sepConj_mono (pure_intro (by omega)) ?_)
        exact Entails.trans hemp2 (sepConj_mono (pure_intro ⟨by omega, hacc', obs', rfl, hobs'_len,
          hobs'_hdr, hobs'_pre, hobs'_post⟩) Entails.rfl)
    · have hidx_eq : idx = n := by change ¬ (idx < n) at hlt; omega
      subst idx
      simp only [hlt, ↓reduceIte, Pure.pure]
      refine MProgOk.ret ?_
      simp only [Nat.sub_self, arrayXorSumRef, BitVec.add_zero] at hacc
      refine Entails.trans ?_ (bupd_intro _)
      exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (pure_intro ⟨hacc, obs, n, Nat.le_refl _, rfl, hobs_len, hobs_hdr, hpre_vals, hpost_vals⟩))

end MonadicWhileStepArrayTests

/-! ## 9. Strict 3-Axiom Pinning -/

/-- info: 'VDec.Testing.HighIR.upper_ascii_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms upper_ascii_abi_ok

/-- info: 'VDec.Testing.HighIR.widget_clamp_classify_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widget_clamp_classify_abi_ok

/-- info: 'VDec.Testing.HighIR.test_vdec_bv_solve_align8_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms test_vdec_bv_solve_align8_up

/-- info: 'VDec.Testing.HighIR.test_vdec_bv_solve_upper_ascii_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms test_vdec_bv_solve_upper_ascii_range

/-- info: 'VDec.Testing.HighIR.test_vdec_bv_solve_pack_hi32_lo32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms test_vdec_bv_solve_pack_hi32_lo32

/-- info: 'VDec.Testing.HighIR.scanSumHighFuelBlk1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scanSumHighFuelBlk1_spec

/-- info: 'VDec.Testing.HighIR.arrayXorAccumLoop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms arrayXorAccumLoop_ok

end VDec.Testing.HighIR
