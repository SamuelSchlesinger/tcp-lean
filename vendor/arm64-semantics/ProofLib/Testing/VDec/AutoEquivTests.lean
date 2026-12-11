/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Transfer.AutoEquiv
public import ProofLib.Testing.VDec.CrossOpt.ClassifyO1
public import ProofLib.Testing.VDec.CrossOpt.ClassifyO3
import ProofLib.VDec.Lift.FnCert
import ProofLib.Sep.Tactics

/-!
# Automated Cross-Opt & Source-to-Binary Equivalence Prover (`VDec.Transfer.AutoEquiv`) Tests

End-to-end regression suite exercising `VDec.Transfer.AutoEquiv` (`vdec_tv_pure`, `vdec_tv_mprog`,
`sim_whileStepM_lockstep_fuel`, `sim_licm_hoist_whileStepM_ro`, `sim_licm_hoist_forRangeM_ro`,
`sim_forRangeM_unroll_k_auto`, `sim_inline_callee_auto`, `sim_inline_callee_bind`, and
`liftFnAtom_autoEquiv_*`) on real compiled/assembled AArch64 `CodeAtom`s, ending in
`AtomSep.AbiCallOk` with strict `[propext, Classical.choice, Quot.sound]` axiom pins:

1. **Test 1 — Cross-Opt Acyclic Pure Transfer**:
   - Verbatim auto-generated equivalence certificate between Clang `-O1` (`widget_classify_o1Atom`)
     and Clang `-O3` (`widget_classify_o3Atom`), closed in 2 lines via `dsimp only [...]; vdec_tv_pure`
     and transferred onto `widget_classify_o3Atom` via `liftFnAtom_autoEquiv_pure_reg`.
   - Algebraic strength-reduction cross-opt equivalence (`widget_mix10_mulAtom` using `MOVZ #10 + MADD`
     vs `widget_mix10_saAtom` using `ADD lsl #2 + ADD lsl #1`), closed via `vdec_tv_pure` and
     transferred via `liftFnAtom_autoEquiv_pure_reg`.
2. **Test 2 — Lockstep & Read-Only LICM-Hoisted Loop Transfer**:
   - Exercises `sim_whileStepM_lockstep_fuel` (`fuelSrc < fuelBin`), `sim_licm_hoist_forRangeM_ro`
     (arbitrary `n : Nat`, including `n = 0`), and `sim_licm_hoist_whileStepM_ro` + `vdec_tv_mprog`
     wired end-to-end onto a real `-O2` LICM-hoisted binary (`widget_licm_mixAtom`, 8 insns) via
     `liftFnAtom_autoEquiv_monadic`.
3. **Test 3 — Arbitrary-Trip-Count `k`-Way Loop Unrolling Transfer**:
   - Exercises `sim_forRangeM_unroll_k_auto` (`k = 4`, arbitrary `n : Nat`) + `vdec_tv_mprog`,
     wired end-to-end onto a real `-O2` 4-way unrolled binary with remainder epilogue
     (`widget_unroll4_mixAtom`, 20 insns) via `liftFnAtom_autoEquiv_monadic`.
4. **Test 4 — Callee Inlining Transfer**:
   - Exercises `sim_inline_callee_auto` and `sim_inline_callee_bind` + `vdec_tv_mprog` from a
     source `MProg.doCall` + post-processing store to a real `-O2` 0-`BL` inlined binary
     (`widget_inline_postAtom`, 7 insns) via `liftFnAtom_autoEquiv_monadic`.
5. **Test 5 — Atomic/Straight-Line `vdec_tv_mprog` & Strict Axiom Pins**:
   - Single-line `vdec_tv_mprog` equivalence over `MProg.load`, `MProg.store`, `MProg.loadAtomic`,
     `MProg.storeAtomic`, `MProg.atomicRmw`, and a fused ARM64 flag branch.
   - Strict `#guard_msgs in #print axioms` pins on every top-level `AbiCallOk` theorem.
-/

public section

set_option autoImplicit false

namespace VDec.Testing.AutoEquiv

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract VDec.High
open VDec.Transfer VDec.Testing.CrossOpt

private abbrev autoEquivCalleeSymLocs : List (Loc × SymVal) :=
  [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
   (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
   (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
   (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
   (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
   (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]

private theorem condHolds_ne_subPState_zero (x : BitVec 64) :
    Arm64.ConditionHolds .NE (subPState x 1#64) = !(x == 1#64) := by
  simp [Arm64.ConditionHolds, subPState_z]

private theorem condHolds_cc_subPState (a b : BitVec 64) :
    Arm64.ConditionHolds .CC (subPState a b) = decide (a < b) := by
  simp only [Arm64.ConditionHolds, subPState_c]
  by_cases h : a < b
  · have hnot : ¬ (b ≤ a) := BitVec.not_le.mpr h
    simp [h, hnot]
  · have hle : b ≤ a := BitVec.not_lt.mp h
    simp [h, hle]

private theorem readMemRegions_single_u64 (addr val : BitVec 64) (dq : Dfrac) :
    readMemRegions (sepRegionsToMem [(addr, dq, Arm64.leBytes64 val)]) addr .X64 =
      some (Arm64.leBytes64 val) := by
  simp [sepRegionsToMem, readMemRegions, AtomSep.Pure.leBytes64_length]

private theorem writeRWRegions_single_u64 (addr oldVal newVal : BitVec 64) :
    writeRWRegions [RWRegion.init addr (Arm64.leBytes64 oldVal)] addr (Arm64.leBytes64 newVal) =
      some [RWRegion.init addr (Arm64.leBytes64 newVal)] := by
  simp only [RWRegion.init, writeRWRegions, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add,
    List.length_map, AtomSep.Pure.leBytes64_length, Nat.le_refl, decide_true, ↓reduceIte,
    writeOptSlice, List.take_zero, List.nil_append,
    List.drop_of_length_le (by simp [AtomSep.Pure.leBytes64_length] :
      (List.map some (Arm64.leBytes64 oldVal)).length ≤ 8), List.append_nil]

/-! ## Test 1: Verbatim Cross-Opt Acyclic Pure Transfer (`widget_classify` & `widget_mix10`) -/

section Test1

/-- Verbatim 2-line pure equivalence between Clang `-O1` (diamond merge) and Clang `-O3`
    (tail-duplicated backward-branch CFG) emitted by `arm64-decompile --prove-equiv --z3-check`. -/
theorem widget_classify_auto_pure_equiv (x0 x1 x2 : BitVec 64) :
    widget_classify_o1Pure x0 x1 x2 = widget_classify_o3Pure x0 x1 x2 := by
  dsimp only [widget_classify_o1Pure, widget_classify_o1PureBlk0, widget_classify_o1PureBlk1,
    widget_classify_o1PureBlk2, widget_classify_o1PureBlk3, widget_classify_o1PureBlk4,
    widget_classify_o1PureBlk5, widget_classify_o1PureBlk6, widget_classify_o1PureBlk7,
    widget_classify_o1PureBlk8, widget_classify_o1PureBlk9, widget_classify_o1PureBlk10,
    widget_classify_o1PureBlk11, widget_classify_o3Pure, widget_classify_o3PureBlk0,
    widget_classify_o3PureBlk1, widget_classify_o3PureBlk2, widget_classify_o3PureBlk6,
    widget_classify_o3PureBlk7, widget_classify_o3PureBlk8, widget_classify_o3PureBlk9,
    widget_classify_o3PureBlk10, widget_classify_o3PureBlk11, widget_classify_o3PureBlk3,
    widget_classify_o3PureBlk4, widget_classify_o3PureBlk5]
  vdec_tv_pure

/-- Verbatim `AtomSep.AbiCallOk` transfer onto Clang `-O3` `widget_classify_o3Atom` matching the
    certificate emitted by `arm64-decompile --prove-equiv`. -/
theorem widget_classify_auto_abiCallOk
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (preP : MachineRegs → Prop)
    (retFn : MachineRegs → BitVec 64)
    (hctx : ctx ⊢ CodeAtomLoaded widget_classify_o3Atom pl)
    (honly : OnlyArgsRets 3 1
      (pureRegAbiSpec
        (widget_classify_o3Hints.layout.frameSize + widget_classify_o3Hints.layout.maxCalleeStack)
        preP retFn))
    (hsrc : ∀ rb : MachineRegs, preP rb → widget_classify_o1Pure rb.x0 rb.x1 rb.x2 = retFn rb) :
    AbiCallOk onExit (pl.atomAddr widget_classify_o3Atom.id) ctx
      (pureRegAbiSpec
        (widget_classify_o3Hints.layout.frameSize + widget_classify_o3Hints.layout.maxCalleeStack)
        preP retFn) :=
  VDec.Transfer.liftFnAtom_autoEquiv_pure_reg
    widget_classify_o3Atom widget_classify_o3MachCFG widget_classify_o3Hints widget_classify_o3IR 3
    preP retFn (fun rb => widget_classify_o3Pure rb.x0 rb.x1 rb.x2) (fun _ => 12)
    hctx widget_classify_o3_decompiled widget_classify_o3_all64 rfl rfl rfl honly
    (fun rb _ =>
      widget_classify_o3Pure_eq (symAddrOfSigs pl widget_classify_o3MachCFG.symSigs) []
        rb.x0 rb.x1 rb.x2)
    (fun rb hpre => (hsrc rb hpre).symm.trans (widget_classify_auto_pure_equiv rb.x0 rb.x1 rb.x2))

/-- Compiled `zig cc -target aarch64-linux-musl -O2` binary for `a * 10 + (b & 7)` using
    `MOVZ w8, #10; AND x9, x1, #7; MADD x0, x0, x8, x9; RET`. -/
@[expose] def widget_mix10_mulAtom : CodeAtom := {
  id := ⟨"autoequiv", 1⟩
  debugName := "widget_mix10_mul"
  align := 4
  bytes := [0x48#8, 0x01#8, 0x80#8, 0x52#8, 0x29#8, 0x08#8, 0x40#8, 0x92#8,
            0x00#8, 0x24#8, 0x08#8, 0x9b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}

/-- Assembled `zig cc -target aarch64-linux-musl` strength-reduced shift-add variant for
    `(((a << 2) + a) << 1) + (b & 7)` using `ADD x8, x0, x0, lsl #2; AND x9, x1, #7; ADD x0, x9, x8, lsl #1; RET`. -/
@[expose] def widget_mix10_saAtom : CodeAtom := {
  id := ⟨"autoequiv", 2⟩
  debugName := "widget_mix10_sa"
  align := 4
  bytes := [0x08#8, 0x08#8, 0x00#8, 0x8b#8, 0x29#8, 0x08#8, 0x40#8, 0x92#8,
            0x20#8, 0x05#8, 0x08#8, 0x8b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}

private def mix10_mul_blkBytes_0 : List (BitVec 8) := widget_mix10_mulAtom.bytes
private def mix10_mul_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xa#16 0 },
      { inst := .logicalImm .W64 .AND (.gpr 9#5) (.gpr 1#5) 0x7#64 },
      { inst := .dataProc3 .W64 .MADD (.gpr 0#5) (.gpr 0#5) (.gpr 8#5) (.gpr 9#5) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def mix10_mulMachCFG : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [mix10_mul_blk_0] }

private def mix10_mulHints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0, symLocs := autoEquivCalleeSymLocs,
        ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

private def mix10_mul_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0xa#32) [],
      .pure (.const64 0x7#64) [],
      .pure .and64 [2, 0],
      .pure .zext32to64 [2],
      .pure .madd64 [5, 0, 1]
    ],
    term := .ret [0] }

private def mix10_mulIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64], retTys := [.i64], allocas := [],
    blocks := [mix10_mul_ir_0] }

private theorem mix10_mul_meta_ok :
    checkFnCertMeta widget_mix10_mulAtom mix10_mulMachCFG mix10_mulHints mix10_mulIR
      [([], mix10_mul_blkBytes_0)] [] [0] = true := by decide +kernel
private theorem mix10_mul_blk0_mach :
    checkFnMachBlockBytes widget_mix10_mulAtom.relocs mix10_mul_blkBytes_0 mix10_mul_blk_0 = true := by
  decide +kernel
private theorem mix10_mul_blk0_lift :
    (liftFnBlockFast [0] mix10_mulHints 0 mix10_mul_blk_0 == some mix10_mul_ir_0) = true := by
  decide +kernel

private theorem widget_mix10_mul_decompiled :
    checkFnDecompiled widget_mix10_mulAtom mix10_mulMachCFG mix10_mulHints mix10_mulIR = true :=
  checkFnDecompiled_of_perBlock [([], mix10_mul_blkBytes_0)] [] [0] mix10_mul_meta_ok
    (.cons mix10_mul_blk0_mach .nil) (.cons mix10_mul_blk0_lift .nil)

@[expose] def widget_mix10_mulPure (p0 p1 : BitVec 64) : BitVec 64 :=
  let v2 : BitVec 32 := 0xa#32
  let v3 : BitVec 64 := 0x7#64
  let v4 : BitVec 64 := p1 &&& v3
  let v5 : BitVec 64 := v2.zeroExtend 64
  v4 + p0 * v5

private def mix10_sa_blkBytes_0 : List (BitVec 8) := widget_mix10_saAtom.bytes
private def mix10_sa_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 0#5) .LSL 2 },
      { inst := .logicalImm .W64 .AND (.gpr 9#5) (.gpr 1#5) 0x7#64 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 9#5) (.gpr 8#5) .LSL 1 }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def mix10_saMachCFG : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [mix10_sa_blk_0] }

private def mix10_saHints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0, symLocs := autoEquivCalleeSymLocs,
        ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

private def mix10_sa_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.shl64Imm 2) [1],
      .pure .add64 [2, 0],
      .pure (.const64 0x7#64) [],
      .pure .and64 [3, 0],
      .pure (.shl64Imm 1) [2],
      .pure .add64 [1, 0]
    ],
    term := .ret [0] }

private def mix10_saIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64], retTys := [.i64], allocas := [],
    blocks := [mix10_sa_ir_0] }

private theorem mix10_sa_meta_ok :
    checkFnCertMeta widget_mix10_saAtom mix10_saMachCFG mix10_saHints mix10_saIR
      [([], mix10_sa_blkBytes_0)] [] [0] = true := by decide +kernel
private theorem mix10_sa_blk0_mach :
    checkFnMachBlockBytes widget_mix10_saAtom.relocs mix10_sa_blkBytes_0 mix10_sa_blk_0 = true := by
  decide +kernel
private theorem mix10_sa_blk0_lift :
    (liftFnBlockFast [0] mix10_saHints 0 mix10_sa_blk_0 == some mix10_sa_ir_0) = true := by
  decide +kernel

private theorem widget_mix10_sa_decompiled :
    checkFnDecompiled widget_mix10_saAtom mix10_saMachCFG mix10_saHints mix10_saIR = true :=
  checkFnDecompiled_of_perBlock [([], mix10_sa_blkBytes_0)] [] [0] mix10_sa_meta_ok
    (.cons mix10_sa_blk0_mach .nil) (.cons mix10_sa_blk0_lift .nil)

private theorem widget_mix10_sa_all64 : mix10_saHints.allBlockIn64 = true := by decide +kernel

@[expose] def widget_mix10_saPure (p0 p1 : BitVec 64) : BitVec 64 :=
  let v2 : BitVec 64 := p0 <<< 2
  let v3 : BitVec 64 := p0 + v2
  let v4 : BitVec 64 := 0x7#64
  let v5 : BitVec 64 := p1 &&& v4
  let v6 : BitVec 64 := v3 <<< 1
  v5 + v6

private theorem widget_mix10_saPure_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion)
    (a0 a1 : BitVec 64) :
    evalPureFuel mix10_saIR symAddr mem 1 0 [.i64 a0, .i64 a1] =
      some [.i64 (widget_mix10_saPure a0 a1)] := by
  rw [evalPureFuel_succ_blk (blk := mix10_sa_ir_0) rfl]
  dsimp only [mix10_sa_ir_0, widget_mix10_saPure]
  ir_pure_blk_ops
  ir_pure_blk_ret

/-- Automated algebraic strength-reduction equivalence (`a * 10 + (b & 7)` vs shift-add
    `(((a << 2) + a) << 1) + (b & 7)`) closed automatically by `vdec_tv_pure`. -/
theorem widget_mix10_auto_pure_equiv (a b : BitVec 64) :
    widget_mix10_mulPure a b = widget_mix10_saPure a b := by
  dsimp only [widget_mix10_mulPure, widget_mix10_saPure]
  vdec_tv_pure

/-- End-to-end `AtomSep.AbiCallOk` transfer onto the shift-add binary `widget_mix10_saAtom`
    from the multiply reference `widget_mix10_mulPure` via `liftFnAtom_autoEquiv_pure_reg`. -/
theorem widget_mix10_sa_auto_abiCallOk
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded widget_mix10_saAtom pl) :
    AbiCallOk onExit (pl.atomAddr widget_mix10_saAtom.id) ctx
      (pureRegAbiSpec 0 (fun _ => True) (fun rb => rb.x0 * 10#64 + (rb.x1 &&& 7#64))) :=
  VDec.Transfer.liftFnAtom_autoEquiv_pure_reg
    widget_mix10_saAtom mix10_saMachCFG mix10_saHints mix10_saIR 2
    (fun _ => True)
    (fun rb => rb.x0 * 10#64 + (rb.x1 &&& 7#64))
    (fun rb => widget_mix10_saPure rb.x0 rb.x1)
    (fun _ => 1)
    hctx widget_mix10_sa_decompiled widget_mix10_sa_all64 rfl rfl rfl {}
    (fun rb _ =>
      widget_mix10_saPure_eq (symAddrOfSigs pl mix10_saMachCFG.symSigs) [] rb.x0 rb.x1)
    (fun rb _ => by
      have hsrc : rb.x0 * 10#64 + (rb.x1 &&& 7#64) = widget_mix10_mulPure rb.x0 rb.x1 := by
        dsimp only [widget_mix10_mulPure]
        vdec_tv_pure
      exact hsrc.trans (widget_mix10_auto_pure_equiv rb.x0 rb.x1))

end Test1

/-! ## Test 2: Lockstep & Read-Only LICM-Hoisted Loop Transfer (`widget_licm_mix`) -/

section Test2

/-- Compiled `zig cc -target aarch64-linux-musl -O2 -fno-unroll-loops -fno-vectorize` binary for
    `widget_licm_mix(const uint64_t *cfg, uint64_t acc, uint64_t n)` (8 AArch64 instructions;
    hoists `ldr x8, [x0]` unconditionally before `cbz x2`). -/
@[expose] def widget_licm_mixAtom : CodeAtom := {
  id := ⟨"autoequiv", 3⟩
  debugName := "widget_licm_mix"
  align := 4
  bytes := [0x08#8, 0x00#8, 0x40#8, 0xf9#8, 0xa2#8, 0x00#8, 0x00#8, 0xb4#8,
            0x29#8, 0x04#8, 0x01#8, 0xca#8, 0x42#8, 0x04#8, 0x00#8, 0xf1#8,
            0x01#8, 0x01#8, 0x09#8, 0x8b#8, 0xa1#8, 0xff#8, 0xff#8, 0x54#8,
            0x00#8, 0x01#8, 0x01#8, 0xca#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}

private def licm_blkBytes_0 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x40#8, 0xf9#8, 0xa2#8, 0x00#8, 0x00#8, 0xb4#8]
private def licm_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [{ inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) }],
    term := some { inst := .cbz .W64 false (.gpr 2#5) 0x14#64 } }

private def licm_blkBytes_1 : List (BitVec 8) :=
  [0x29#8, 0x04#8, 0x01#8, 0xca#8, 0x42#8, 0x04#8, 0x00#8, 0xf1#8,
   0x01#8, 0x01#8, 0x09#8, 0x8b#8, 0xa1#8, 0xff#8, 0xff#8, 0x54#8]
private def licm_blk_1 : FnMachBlock :=
  { startOff := 8,
    insts := [
      { inst := .logicalShift .W64 .EOR (.gpr 9#5) (.gpr 1#5) (.gpr 1#5) .LSL 1 },
      { inst := .addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 1#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff4#64 } }

private def licm_blkBytes_2 : List (BitVec 8) :=
  [0x00#8, 0x01#8, 0x01#8, 0xca#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
private def licm_blk_2 : FnMachBlock :=
  { startOff := 24,
    insts := [{ inst := .logicalShift .W64 .EOR (.gpr 0#5) (.gpr 8#5) (.gpr 1#5) .LSL 0 }],
    term := some { inst := .ret (.gpr 30#5) } }

private def licmMachCFG : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [licm_blk_0, licm_blk_1, licm_blk_2] }

private def licmHints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0, symLocs := autoEquivCalleeSymLocs,
        ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := autoEquivCalleeSymLocs,
        ssaLocs := [(.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := autoEquivCalleeSymLocs,
        ssaLocs := [(.gpr 8#5, .i64), (.gpr 1#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

private def licm_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.load .X64 false true 2],
    term := .condBr (.eqZero64 1) 2 [0, 2] 1 [2, 1, 0] }

private def licm_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 1) [2],
      .pure .xor64 [3, 0],
      .pure (.const64 0x1#64) [],
      .pure .sub64 [4, 0],
      .pure .subFlags64 [5, 1],
      .pure .add64 [5, 3]
    ],
    term := .condBr (.flags .NE 1) 1 [0, 2, 6] 2 [6, 0] }

private def licm_ir_2 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [.pure .xor64 [1, 0]],
    term := .ret [0] }

private def licmIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64], retTys := [.i64], allocas := [],
    blocks := [licm_ir_0, licm_ir_1, licm_ir_2] }

private def licmBlockOffs : List Nat := [0, 8, 24]
private def licmChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], licm_blkBytes_0), ([], licm_blkBytes_1), ([], licm_blkBytes_2)]

private theorem licm_meta_ok :
    checkFnCertMeta widget_licm_mixAtom licmMachCFG licmHints licmIR licmChunks [] licmBlockOffs = true := by
  decide +kernel
private theorem licm_b0m : checkFnMachBlockBytes widget_licm_mixAtom.relocs licm_blkBytes_0 licm_blk_0 = true := by decide +kernel
private theorem licm_b0l : (liftFnBlockFast licmBlockOffs licmHints 0 licm_blk_0 == some licm_ir_0) = true := by decide +kernel
private theorem licm_b1m : checkFnMachBlockBytes widget_licm_mixAtom.relocs licm_blkBytes_1 licm_blk_1 = true := by decide +kernel
private theorem licm_b1l : (liftFnBlockFast licmBlockOffs licmHints 1 licm_blk_1 == some licm_ir_1) = true := by decide +kernel
private theorem licm_b2m : checkFnMachBlockBytes widget_licm_mixAtom.relocs licm_blkBytes_2 licm_blk_2 = true := by decide +kernel
private theorem licm_b2l : (liftFnBlockFast licmBlockOffs licmHints 2 licm_blk_2 == some licm_ir_2) = true := by decide +kernel

private theorem widget_licm_mix_decompiled :
    checkFnDecompiled widget_licm_mixAtom licmMachCFG licmHints licmIR = true :=
  checkFnDecompiled_of_perBlock licmChunks [] licmBlockOffs licm_meta_ok
    (.cons licm_b0m (.cons licm_b1m (.cons licm_b2m .nil)))
    (.cons licm_b0l (.cons licm_b1l (.cons licm_b2l .nil)))

private theorem widget_licm_mix_all64 : licmHints.allBlockIn64 = true := by decide +kernel

/-- Pure functional model of `widget_licm_mix`. -/
@[expose] def widgetLicmMixPure (c : BitVec 64) : Nat → BitVec 64 → BitVec 64
  | 0, acc => c ^^^ acc
  | n + 1, acc => widgetLicmMixPure c n (c + (acc ^^^ (acc <<< 1)))

/-- Unhoisted source `whileStepM` body: reloads `*cfg` from `ro` on EVERY iteration. -/
@[expose] def widgetLicmWhileStepSrc (cfg : BitVec 64) :
    (BitVec 64 × BitVec 64) → MProg (VDec.High.LoopStep (BitVec 64 × BitVec 64) (List Val))
  | (acc, rem) =>
    (MProg.load cfg .X64).bind fun bs =>
    let c := Arm64.word64OfBytesLE bs 0
    if rem == 0#64 then
      .ret (.done [.i64 (c ^^^ acc)])
    else
      .ret (.cont (c + (acc ^^^ (acc <<< 1)), rem - 1#64))

/-- Hoisted `-O2` `whileStepM` body: reuses `bs` loaded once before the loop. -/
@[expose] def widgetLicmWhileStepBin (bs : List (BitVec 8)) :
    (BitVec 64 × BitVec 64) → MProg (VDec.High.LoopStep (BitVec 64 × BitVec 64) (List Val))
  | (acc, rem) =>
    let c := Arm64.word64OfBytesLE bs 0
    if rem == 0#64 then
      .ret (.done [.i64 (c ^^^ acc)])
    else
      .ret (.cont (c + (acc ^^^ (acc <<< 1)), rem - 1#64))

/-- Alternate lockstep body using ARM64 subtraction flags (`ConditionHolds .NE (subPState rem 0#64)`). -/
@[expose] def widgetLicmWhileStepFlags (bs : List (BitVec 8)) :
    (BitVec 64 × BitVec 64) → MProg (VDec.High.LoopStep (BitVec 64 × BitVec 64) (List Val))
  | (acc, rem) =>
    let c := Arm64.word64OfBytesLE bs 0
    if Arm64.ConditionHolds .NE (subPState rem 0#64) then
      .ret (.cont ((acc ^^^ (acc <<< 1)) + c, rem - 1#64))
    else
      .ret (.done [.i64 (acc ^^^ c)])

/-- Lockstep + fuel-monotonicity (`fuelSrc < fuelBin`) equivalence closed via
    `sim_whileStepM_lockstep_fuel` + `vdec_tv_mprog`. -/
theorem widget_licm_lockstep_fuel_refines (callees : CalleeEnv) (ro : List SepRegion)
    (bs : List (BitVec 8)) (fuelSrc fuelBin : Nat) (hle : fuelSrc ≤ fuelBin)
    (acc n : BitVec 64) :
    MProgRefines callees ro
      (whileStepM (widgetLicmWhileStepBin bs) fuelSrc (acc, n))
      (whileStepM (widgetLicmWhileStepFlags bs) fuelBin (acc, n)) := by
  refine sim_whileStepM_lockstep_fuel callees ro
    (widgetLicmWhileStepBin bs) (widgetLicmWhileStepFlags bs) ?_ hle (acc, n)
  intro ⟨a, r⟩
  dsimp only [widgetLicmWhileStepBin, widgetLicmWhileStepFlags]
  vdec_tv_mprog

/-- Arbitrary-`n` (including `n = 0`) read-only LICM hoisting on `forRangeM` via
    `sim_licm_hoist_forRangeM_ro` + `sim_readMem_ro_elim` + `vdec_tv_mprog`. -/
theorem widget_licm_forRangeM_ro_refines (callees : CalleeEnv) (cfg c : BitVec 64)
    (dq : Dfrac) (n : Nat) (acc : BitVec 64) :
    let ro : List SepRegion := [(cfg, dq, Arm64.leBytes64 c)]
    MProgRefines callees ro
      (forRangeM n (fun (_ : Nat) (a : BitVec 64) =>
        (MProg.load cfg .X64).bind fun bs =>
          .ret (Arm64.word64OfBytesLE bs 0 + (a ^^^ (a <<< 1)))) acc)
      ((MProg.load cfg .X64).bind fun bs =>
        forRangeM n (fun (_ : Nat) (a : BitVec 64) =>
          .ret ((a ^^^ (a <<< 1)) + Arm64.word64OfBytesLE bs 0)) acc) := by
  intro ro
  have hro : readMemRegions (sepRegionsToMem ro) cfg .X64 = some (Arm64.leBytes64 c) :=
    readMemRegions_single_u64 cfg c dq
  refine sim_licm_hoist_forRangeM_ro callees ro cfg .X64 (Arm64.leBytes64 c) n _ _ hro ?_ acc
  intro _ a _
  refine MProgRefines.trans (sim_readMem_ro_elim callees ro cfg .X64 (Arm64.leBytes64 c) _ hro) ?_
  vdec_tv_mprog

/-- Unconditional read-only LICM hoisting on `whileStepM` via `sim_licm_hoist_whileStepM_ro` +
    `sim_readMem_ro_elim` + `vdec_tv_mprog`. -/
theorem widget_licm_whileStepM_ro_refines (callees : CalleeEnv) (cfg c : BitVec 64)
    (dq : Dfrac) (fuel : Nat) (acc n : BitVec 64) :
    let ro : List SepRegion := [(cfg, dq, Arm64.leBytes64 c)]
    MProgRefines callees ro
      (whileStepM (widgetLicmWhileStepSrc cfg) fuel (acc, n))
      ((MProg.load cfg .X64).bind fun bs =>
        whileStepM (widgetLicmWhileStepBin bs) fuel (acc, n)) := by
  intro ro
  have hro : readMemRegions (sepRegionsToMem ro) cfg .X64 = some (Arm64.leBytes64 c) :=
    readMemRegions_single_u64 cfg c dq
  refine sim_licm_hoist_whileStepM_ro callees ro cfg .X64 (Arm64.leBytes64 c)
    (widgetLicmWhileStepSrc cfg) widgetLicmWhileStepBin hro ?_ fuel (acc, n)
  intro ⟨a, r⟩
  dsimp only [widgetLicmWhileStepSrc, widgetLicmWhileStepBin]
  refine MProgRefines.trans (sim_readMem_ro_elim callees ro cfg .X64 (Arm64.leBytes64 c) _ hro) ?_
  vdec_tv_mprog

private theorem licm_blk2_eval (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (fuel : Nat) (c acc : BitVec 64) :
    evalMonadicFuel licmIR symAddr ab (fuel + 1) 2 [.i64 c, .i64 acc] =
      .ret [.i64 (c ^^^ acc)] := by
  rw [evalMonadicFuel_succ_blk (blk := licm_ir_2) rfl]
  simp only [licm_ir_2, evalMonadicOps_pure_step, evalMonadicOps_nil, evalPureOp, envGet,
    envGetList, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    MProg.ret_bind]

private theorem licm_blk1_eq_whileStepM (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (bs : List (BitVec 8)) :
    ∀ (m : Nat) (acc n : BitVec 64),
      n.toNat = m + 1 →
      evalMonadicFuel licmIR symAddr ab (m + 2) 1
        [.i64 acc, .i64 n, .i64 (Arm64.word64OfBytesLE bs 0)] =
      whileStepM (widgetLicmWhileStepBin bs) (m + 2) (acc, n) := by
  intro m
  induction m with
  | zero =>
    intro acc n hn
    have hn1 : n = 1#64 := BitVec.eq_of_toNat_eq (by simp [hn])
    subst hn1
    rw [evalMonadicFuel_succ_blk (blk := licm_ir_1) rfl]
    simp only [licm_ir_1, evalMonadicOps_pure_step, evalMonadicOps_nil, evalPureOp, envGet,
      envGetList, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      MProg.ret_bind, condHolds_ne_subPState_zero, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [licm_blk2_eval]
    simp only [whileStepM, widgetLicmWhileStepBin]
    rfl
  | succ k ih =>
    intro acc n hn
    have hne0 : (n == 0#64) = false := by
      apply beq_false_of_ne
      intro h0
      subst h0
      simp at hn
    have hne1 : (n == 1#64) = false := by
      apply beq_false_of_ne
      intro h1
      subst h1
      simp at hn
    have hsub : (n - 1#64).toNat = k + 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64).toNat ≤ n.toNat by simp; omega))]
      simp [hn]
    rw [evalMonadicFuel_succ_blk (blk := licm_ir_1) rfl]
    simp only [licm_ir_1, evalMonadicOps_pure_step, evalMonadicOps_nil, evalPureOp, envGet,
      envGetList, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      MProg.ret_bind, condHolds_ne_subPState_zero, hne1, Bool.not_false, ↓reduceIte]
    rw [show (1 : Nat) % 64 = 1 from rfl]
    rw [ih (Arm64.word64OfBytesLE bs 0 + (acc ^^^ (acc <<< 1))) (n - 1#64) hsub]
    simp only [whileStepM, widgetLicmWhileStepBin, hne0, Bool.false_eq_true, ↓reduceIte,
      MProg.ret_bind]

private theorem licm_eval_eq_hoisted (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (cfg acc n : BitVec 64) :
    ((MProg.load cfg .X64).bind fun bs =>
      whileStepM (widgetLicmWhileStepBin bs) (n.toNat + 1) (acc, n)) =
    evalMonadicFuel licmIR symAddr ab (n.toNat + 2) 0 [.i64 cfg, .i64 acc, .i64 n] := by
  symm
  rw [evalMonadicFuel_succ_blk (blk := licm_ir_0) rfl]
  simp only [licm_ir_0, evalMonadicOps_load_step, evalMonadicOps_nil, envGet, envGetList,
    Val.as64, decodeLoadVal, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, MProg.readMem_bind, MProg.load, MProg.ret_bind]
  refine congrArg (MProg.readMem cfg .X64) (funext fun bs => ?_)
  cases hm : n.toNat with
  | zero =>
    have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq (by simp [hm])
    subst hn0
    simp only [beq_self_eq_true, ↓reduceIte, licm_blk2_eval, whileStepM, widgetLicmWhileStepBin,
      MProg.ret_bind]
  | succ k =>
    have hne0 : (n == 0#64) = false := by
      apply beq_false_of_ne
      intro h0
      subst h0
      simp at hm
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    exact licm_blk1_eq_whileStepM symAddr ab bs k acc n hm

/-- Source `MProgOk` proof for the UNHOISTED `whileStepM` loop `widgetLicmWhileStepSrc`, proved
    ONCE against `widgetLicmMixPure`. -/
private theorem widgetLicmSrc_ok (callees : CalleeEnv) (tailPost : List Val → SepProp)
    (cfg c : BitVec 64) (dq : Dfrac) :
    ∀ (m : Nat) (acc n : BitVec 64),
      n.toNat = m →
      MProgOk callees [(cfg, dq, Arm64.leBytes64 c)] tailPost
        (whileStepM (widgetLicmWhileStepSrc cfg) (m + 1) (acc, n))
        [] emp
        (fun rv _ => ⌜rv = [.i64 (widgetLicmMixPure c m acc)]⌝ ∗ ptsTo cfg dq (Arm64.leBytes64 c)) := by
  intro m
  induction m with
  | zero =>
    intro acc n hn
    have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq (by simp [hn])
    subst hn0
    simp only [whileStepM, widgetLicmWhileStepSrc, MProg.load, MProg.readMem_bind,
      beq_self_eq_true, ↓reduceIte, MProg.ret_bind]
    have hread : readStateMem (sepRegionsToMem [(cfg, dq, Arm64.leBytes64 c)]) [] cfg .X64 =
        some (Arm64.leBytes64 c) := by
      simp only [readStateMem, readRWRegions, readMemRegions_single_u64]
    refine MProgOk.readMem hread ?_
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
    apply MProgOk.ret
    dsimp only [widgetLicmMixPure, rwRegionsOwn, regionsOwn]
    sep_frame
  | succ k ih =>
    intro acc n hn
    have hne0 : (n == 0#64) = false := by
      apply beq_false_of_ne
      intro h0
      subst h0
      simp at hn
    have hsub : (n - 1#64).toNat = k := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64).toNat ≤ n.toNat by simp; omega))]
      simp [hn]
    simp only [whileStepM, widgetLicmWhileStepSrc, MProg.load, MProg.readMem_bind, hne0,
      Bool.false_eq_true, ↓reduceIte, MProg.ret_bind]
    have hread : readStateMem (sepRegionsToMem [(cfg, dq, Arm64.leBytes64 c)]) [] cfg .X64 =
        some (Arm64.leBytes64 c) := by
      simp only [readStateMem, readRWRegions, readMemRegions_single_u64]
    refine MProgOk.readMem hread ?_
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
    exact ih (c + (acc ^^^ (acc <<< 1))) (n - 1#64) hsub

/-- Separation-logic ABI specification for `widget_licm_mix(cfg, acc, n)`. -/
@[expose] def widgetLicmMixSpec (c : BitVec 64) (dq : Dfrac) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsTo rb.x0 dq (Arm64.leBytes64 c)
  post := fun rb rb' =>
    ⌜rb'.x0 = widgetLicmMixPure c rb.x2.toNat rb.x1⌝ ∗
    ptsTo rb.x0 dq (Arm64.leBytes64 c)

/-- End-to-end `AtomSep.AbiCallOk` for the real `-O2` LICM-hoisted binary `widget_licm_mixAtom`
    transferred from the unhoisted source loop via `sim_licm_hoist_whileStepM_ro` +
    `liftFnAtom_autoEquiv_monadic`. -/
theorem widget_licm_mix_auto_abiCallOk
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (c : BitVec 64) (dq : Dfrac)
    (hctx : ctx ⊢ CodeAtomLoaded widget_licm_mixAtom pl) :
    AbiCallOk onExit (pl.atomAddr widget_licm_mixAtom.id) ctx (widgetLicmMixSpec c dq) := by
  let emptyCalleeEnv : CalleeEnv :=
    { hasCall := fun _ _ => False, hasCallAddr := fun _ _ => False, symAddr := fun _ => 0#64 }
  have hcallees : CalleeAbiEnv onExit widget_licm_mixAtom pl ctx 0 licmMachCFG.symSigs emptyCalleeEnv :=
    { call26_ok := fun _ _ _ _ _ _ _ _ _ h => by simp [licmMachCFG] at h,
      symAddr_ok := fun _ _ _ _ h => by simp [licmMachCFG] at h,
      selfCall_ok := fun _ _ _ _ _ _ h => by simp [licmMachCFG] at h }
  refine VDec.Transfer.liftFnAtom_autoEquiv_monadic
    widget_licm_mixAtom licmMachCFG licmHints licmIR
    emptyCalleeEnv (widgetLicmMixSpec c dq) 3 1
    (fun rb => [(rb.x0, dq, Arm64.leBytes64 c)])
    (fun _ => [])
    (fun _ => emp)
    (fun rb => rb.x2.toNat + 2)
    (fun rb => whileStepM (widgetLicmWhileStepSrc rb.x0) (rb.x2.toNat + 1) (rb.x1, rb.x2))
    (fun rb _ =>
      (MProg.load rb.x0 .X64).bind fun bs =>
        whileStepM (widgetLicmWhileStepBin bs) (rb.x2.toNat + 1) (rb.x1, rb.x2))
    hctx widget_licm_mix_decompiled widget_licm_mix_all64 rfl rfl rfl rfl {} hcallees
    (fun rb => by
      dsimp only [widgetLicmMixSpec, rwRegionsOwn, regionsOwn]
      sep_frame)
    (fun rb => by
      have hsrc := widgetLicmSrc_ok emptyCalleeEnv
        (fun rv => abiCallPost (widgetLicmMixSpec c dq) (readCallArgVals rb 3) 1 rv)
        rb.x0 c dq rb.x2.toNat rb.x1 rb.x2 rfl
      refine MProgOk.conseq Entails.rfl (fun rv _ => ?_) (fun _ => Entails.rfl) hsrc
      apply pure_sepConj_elim_left; intro hrv
      subst hrv
      have hargs : readCallArgVals rb 3 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] := rfl
      rw [hargs]
      have hrx0 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x0 = rb.x0 := rfl
      have hrx1 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x1 = rb.x1 := rfl
      have hrx2 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x2 = rb.x2 := rfl
      simp only [abiCallPost, widgetLicmMixSpec, hrx0, hrx1, hrx2]
      sep_frame)
    (fun rb _ =>
      widget_licm_whileStepM_ro_refines emptyCalleeEnv rb.x0 c dq (rb.x2.toNat + 1) rb.x1 rb.x2)
    (fun rb ab => licm_eval_eq_hoisted emptyCalleeEnv.symAddr ab rb.x0 rb.x1 rb.x2)

end Test2

/-! ## Test 3: Arbitrary-Trip-Count `k`-Way Unrolled Loop Transfer (`widget_unroll4_mix`) -/

section Test3

/-- Compiled `zig cc -target aarch64-linux-musl -O2 -fno-unroll-loops -fno-vectorize` binary for
    `widget_unroll4_mix(uint64_t acc, uint64_t k, uint64_t n)` (20 AArch64 instructions: 4-way
    unrolled main loop + 1-step remainder epilogue). -/
@[expose] def widget_unroll4_mixAtom : CodeAtom := {
  id := ⟨"autoequiv", 4⟩
  debugName := "widget_unroll4_mix"
  align := 4
  bytes := [0x5f#8, 0x10#8, 0x00#8, 0xf1#8, 0x48#8, 0x04#8, 0x40#8, 0x92#8,
            0x83#8, 0x01#8, 0x00#8, 0x54#8, 0x49#8, 0xfc#8, 0x42#8, 0xd3#8,
            0x0a#8, 0x00#8, 0x01#8, 0xca#8, 0x29#8, 0x05#8, 0x00#8, 0xf1#8,
            0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0x4a#8, 0x01#8, 0x01#8, 0xca#8,
            0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0x4a#8, 0x01#8, 0x01#8, 0xca#8,
            0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0x4a#8, 0x01#8, 0x01#8, 0xca#8,
            0x40#8, 0x05#8, 0x00#8, 0x91#8, 0xe1#8, 0xfe#8, 0xff#8, 0x54#8,
            0xa8#8, 0x00#8, 0x00#8, 0xb4#8, 0x09#8, 0x00#8, 0x01#8, 0xca#8,
            0x08#8, 0x05#8, 0x00#8, 0xf1#8, 0x20#8, 0x05#8, 0x00#8, 0x91#8,
            0xa1#8, 0xff#8, 0xff#8, 0x54#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}

private def u4_blkBytes_0 : List (BitVec 8) :=
  [0x5f#8, 0x10#8, 0x00#8, 0xf1#8, 0x48#8, 0x04#8, 0x40#8, 0x92#8, 0x83#8, 0x01#8, 0x00#8, 0x54#8]
private def u4_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 2#5) 4#12 false },
      { inst := .logicalImm .W64 .AND (.gpr 8#5) (.gpr 2#5) 0x3#64 }
    ],
    term := some { inst := .bCond .CC 0x30#64 } }

private def u4_blkBytes_1 : List (BitVec 8) := [0x49#8, 0xfc#8, 0x42#8, 0xd3#8]
private def u4_blk_1 : FnMachBlock :=
  { startOff := 12,
    insts := [{ inst := .bitfield .W64 .UBFM (.gpr 9#5) (.gpr 2#5) 2 63 }],
    term := none }

private def u4_blkBytes_2 : List (BitVec 8) :=
  [0x0a#8, 0x00#8, 0x01#8, 0xca#8, 0x29#8, 0x05#8, 0x00#8, 0xf1#8,
   0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0x4a#8, 0x01#8, 0x01#8, 0xca#8,
   0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0x4a#8, 0x01#8, 0x01#8, 0xca#8,
   0x4a#8, 0x05#8, 0x00#8, 0x91#8, 0x4a#8, 0x01#8, 0x01#8, 0xca#8,
   0x40#8, 0x05#8, 0x00#8, 0x91#8, 0xe1#8, 0xfe#8, 0xff#8, 0x54#8]
private def u4_blk_2 : FnMachBlock :=
  { startOff := 16,
    insts := [
      { inst := .logicalShift .W64 .EOR (.gpr 10#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUBS (.gpr 9#5) (.gpr 9#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .logicalShift .W64 .EOR (.gpr 10#5) (.gpr 10#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .logicalShift .W64 .EOR (.gpr 10#5) (.gpr 10#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 1#12 false },
      { inst := .logicalShift .W64 .EOR (.gpr 10#5) (.gpr 10#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 10#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffdc#64 } }

private def u4_blkBytes_3 : List (BitVec 8) := [0xa8#8, 0x00#8, 0x00#8, 0xb4#8]
private def u4_blk_3 : FnMachBlock :=
  { startOff := 56, insts := [], term := some { inst := .cbz .W64 false (.gpr 8#5) 0x14#64 } }

private def u4_blkBytes_4 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x01#8, 0xca#8, 0x08#8, 0x05#8, 0x00#8, 0xf1#8,
   0x20#8, 0x05#8, 0x00#8, 0x91#8, 0xa1#8, 0xff#8, 0xff#8, 0x54#8]
private def u4_blk_4 : FnMachBlock :=
  { startOff := 60,
    insts := [
      { inst := .logicalShift .W64 .EOR (.gpr 9#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUBS (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff4#64 } }

private def u4_blkBytes_5 : List (BitVec 8) := [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
private def u4_blk_5 : FnMachBlock :=
  { startOff := 76, insts := [], term := some { inst := .ret (.gpr 30#5) } }

private def u4MachCFG : FnMachCFG :=
  { entry := 0, symSigs := [],
    blocks := [u4_blk_0, u4_blk_1, u4_blk_2, u4_blk_3, u4_blk_4, u4_blk_5] }

private def u4Hints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0, symLocs := autoEquivCalleeSymLocs,
        ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := autoEquivCalleeSymLocs,
        ssaLocs := [(.gpr 2#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := autoEquivCalleeSymLocs,
        ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := autoEquivCalleeSymLocs,
        ssaLocs := [(.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := autoEquivCalleeSymLocs,
        ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := autoEquivCalleeSymLocs,
        ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

private def u4_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x4#64) [], .pure .sub64 [1, 0], .pure .subFlags64 [2, 1],
      .pure (.const64 0x3#64) [], .pure .and64 [4, 0]
    ],
    term := .condBr (.flags .CC 2) 3 [0, 7, 6] 1 [5, 7, 6, 0] }

private def u4_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [.pure (.lsr64Imm 2) [3]],
    term := .jump 2 [3, 2, 0, 1] }

private def u4_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .xor64 [3, 2], .pure (.const64 0x1#64) [], .pure .sub64 [3, 0],
      .pure .subFlags64 [4, 1], .pure (.const64 0x1#64) [], .pure .add64 [4, 0],
      .pure .xor64 [0, 8], .pure (.const64 0x1#64) [], .pure .add64 [1, 0],
      .pure .xor64 [0, 11], .pure (.const64 0x1#64) [], .pure .add64 [1, 0],
      .pure .xor64 [0, 14], .pure (.const64 0x1#64) [], .pure .add64 [1, 0]
    ],
    term := .condBr (.flags .NE 11) 2 [0, 17, 12, 15] 3 [15, 0, 17] }

private def u4_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [],
    term := .condBr (.eqZero64 2) 5 [1] 4 [1, 0, 2] }

private def u4_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .xor64 [2, 1], .pure (.const64 0x1#64) [], .pure .sub64 [2, 0],
      .pure .subFlags64 [3, 1], .pure (.const64 0x1#64) [], .pure .add64 [4, 0]
    ],
    term := .condBr (.flags .NE 2) 4 [0, 7, 3] 5 [0] }

private def u4_ir_5 : BasicBlock :=
  { params := [.i64], ops := [], term := .ret [0] }

private def u4IR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64], retTys := [.i64], allocas := [],
    blocks := [u4_ir_0, u4_ir_1, u4_ir_2, u4_ir_3, u4_ir_4, u4_ir_5] }

private def u4BlockOffs : List Nat := [0, 12, 16, 56, 60, 76]
private def u4Chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], u4_blkBytes_0), ([], u4_blkBytes_1), ([], u4_blkBytes_2),
   ([], u4_blkBytes_3), ([], u4_blkBytes_4), ([], u4_blkBytes_5)]

private theorem u4_meta_ok :
    checkFnCertMeta widget_unroll4_mixAtom u4MachCFG u4Hints u4IR u4Chunks [] u4BlockOffs = true := by
  decide +kernel
private theorem u4_b0m : checkFnMachBlockBytes widget_unroll4_mixAtom.relocs u4_blkBytes_0 u4_blk_0 = true := by decide +kernel
private theorem u4_b0l : (liftFnBlockFast u4BlockOffs u4Hints 0 u4_blk_0 == some u4_ir_0) = true := by decide +kernel
private theorem u4_b1m : checkFnMachBlockBytes widget_unroll4_mixAtom.relocs u4_blkBytes_1 u4_blk_1 = true := by decide +kernel
private theorem u4_b1l : (liftFnBlockFast u4BlockOffs u4Hints 1 u4_blk_1 == some u4_ir_1) = true := by decide +kernel
private theorem u4_b2m : checkFnMachBlockBytes widget_unroll4_mixAtom.relocs u4_blkBytes_2 u4_blk_2 = true := by decide +kernel
private theorem u4_b2l : (liftFnBlockFast u4BlockOffs u4Hints 2 u4_blk_2 == some u4_ir_2) = true := by decide +kernel
private theorem u4_b3m : checkFnMachBlockBytes widget_unroll4_mixAtom.relocs u4_blkBytes_3 u4_blk_3 = true := by decide +kernel
private theorem u4_b3l : (liftFnBlockFast u4BlockOffs u4Hints 3 u4_blk_3 == some u4_ir_3) = true := by decide +kernel
private theorem u4_b4m : checkFnMachBlockBytes widget_unroll4_mixAtom.relocs u4_blkBytes_4 u4_blk_4 = true := by decide +kernel
private theorem u4_b4l : (liftFnBlockFast u4BlockOffs u4Hints 4 u4_blk_4 == some u4_ir_4) = true := by decide +kernel
private theorem u4_b5m : checkFnMachBlockBytes widget_unroll4_mixAtom.relocs u4_blkBytes_5 u4_blk_5 = true := by decide +kernel
private theorem u4_b5l : (liftFnBlockFast u4BlockOffs u4Hints 5 u4_blk_5 == some u4_ir_5) = true := by decide +kernel

private theorem widget_unroll4_mix_decompiled :
    checkFnDecompiled widget_unroll4_mixAtom u4MachCFG u4Hints u4IR = true :=
  checkFnDecompiled_of_perBlock u4Chunks [] u4BlockOffs u4_meta_ok
    (.cons u4_b0m (.cons u4_b1m (.cons u4_b2m (.cons u4_b3m (.cons u4_b4m (.cons u4_b5m .nil))))))
    (.cons u4_b0l (.cons u4_b1l (.cons u4_b2l (.cons u4_b3l (.cons u4_b4l (.cons u4_b5l .nil))))))

private theorem widget_unroll4_mix_all64 : u4Hints.allBlockIn64 = true := by decide +kernel

/-- Pure 1-step-per-iteration functional model of `widget_unroll4_mix`. -/
@[expose] def widgetUnrollMixPure (k : BitVec 64) : Nat → BitVec 64 → BitVec 64
  | 0, acc => acc
  | n + 1, acc => widgetUnrollMixPure k n ((acc ^^^ k) + 1#64)

/-- Single-iteration monadic step for `forRangeM`. -/
@[expose] def widgetUnrollStep1 (k : BitVec 64) (_ : Nat) (acc : BitVec 64) : MProg (BitVec 64) :=
  .ret ((acc ^^^ k) + 1#64)

/-- 4-way unrolled monadic chunk step for `forRangeM`. -/
@[expose] def widgetUnrollStep4 (k : BitVec 64) (_ : Nat) (acc : BitVec 64) : MProg (BitVec 64) :=
  let a1 := (acc ^^^ k) + 1#64
  let a2 := (a1 ^^^ k) + 1#64
  let a3 := (a2 ^^^ k) + 1#64
  let a4 := (a3 ^^^ k) + 1#64
  .ret a4

/-- Arbitrary-trip-count (`∀ n : Nat`) 4-way unrolling refinement discharged via
    `sim_forRangeM_unroll_k_auto ... n 4 (by decide)` + `vdec_tv_mprog`. -/
theorem widget_unroll4_refines (callees : CalleeEnv) (ro : List SepRegion)
    (acc k : BitVec 64) (n : Nat) :
    MProgRefines callees ro
      (forRangeM n (widgetUnrollStep1 k) acc)
      ((forRangeM (n / 4) (widgetUnrollStep4 k) acc).bind
        (forRangeFromM ((n / 4) * 4) (n % 4) (widgetUnrollStep1 k))) := by
  refine sim_forRangeM_unroll_k_auto callees ro n 4 (by decide)
    (widgetUnrollStep1 k) (widgetUnrollStep4 k) (widgetUnrollStep1 k) ?_ ?_ acc
  · intro _ _ _
    dsimp only [forRangeFromM, widgetUnrollStep1, widgetUnrollStep4]
    vdec_tv_mprog
  · intro _ _ _ _
    vdec_tv_mprog

private theorem u4_blk5_eval (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (fuel : Nat) (acc : BitVec 64) :
    evalMonadicFuel u4IR symAddr ab (fuel + 1) 5 [.i64 acc] = .ret [.i64 acc] := by
  rw [evalMonadicFuel_succ_blk (blk := u4_ir_5) rfl]
  simp only [u4_ir_5, evalMonadicOps_nil, envGet, envGetList, List.reverse_cons, List.reverse_nil,
    List.nil_append, MProg.ret_bind]

private theorem u4_blk4_eval (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (k : BitVec 64) :
    ∀ (m : Nat) (extra start : Nat) (acc r : BitVec 64),
      r.toNat = m + 1 →
      evalMonadicFuel u4IR symAddr ab (extra + m + 2) 4 [.i64 acc, .i64 k, .i64 r] =
        (forRangeFromM start (m + 1) (widgetUnrollStep1 k) acc).bind (fun a => .ret [.i64 a]) := by
  intro m
  induction m with
  | zero =>
    intro extra start acc r hr
    have hr1 : r = 1#64 := BitVec.eq_of_toNat_eq (by simp [hr])
    subst hr1
    rw [show extra + 0 + 2 = (extra + 1) + 1 by omega]
    rw [evalMonadicFuel_succ_blk (blk := u4_ir_4) rfl]
    simp only [u4_ir_4, evalMonadicOps_pure_step, evalMonadicOps_nil, evalPureOp, envGet,
      envGetList, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      MProg.ret_bind, condHolds_ne_subPState_zero, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [u4_blk5_eval]
    simp only [forRangeFromM, widgetUnrollStep1, MProg.ret_bind]
  | succ m' ih =>
    intro extra start acc r hr
    have hne1 : (r == 1#64) = false := by
      apply beq_false_of_ne; intro h1; subst h1; simp at hr
    have hsub : (r - 1#64).toNat = m' + 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64).toNat ≤ r.toNat by simp; omega))]
      simp [hr]
    rw [show extra + (m' + 1) + 2 = (extra + m' + 2) + 1 by omega]
    rw [evalMonadicFuel_succ_blk (blk := u4_ir_4) rfl]
    simp only [u4_ir_4, evalMonadicOps_pure_step, evalMonadicOps_nil, evalPureOp, envGet,
      envGetList, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      MProg.ret_bind, condHolds_ne_subPState_zero, hne1, Bool.not_false, ↓reduceIte]
    rw [ih extra (start + 1) ((acc ^^^ k) + 1#64) (r - 1#64) hsub]
    simp only [forRangeFromM, widgetUnrollStep1, MProg.ret_bind]

private theorem u4_blk3_eval (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (k : BitVec 64) (extra start : Nat) (acc r : BitVec 64) :
    evalMonadicFuel u4IR symAddr ab (extra + r.toNat + 2) 3 [.i64 r, .i64 acc, .i64 k] =
      (forRangeFromM start r.toNat (widgetUnrollStep1 k) acc).bind (fun a => .ret [.i64 a]) := by
  rw [show extra + r.toNat + 2 = (extra + r.toNat + 1) + 1 by omega]
  rw [evalMonadicFuel_succ_blk (blk := u4_ir_3) rfl]
  simp only [u4_ir_3, evalMonadicOps_nil, envGet, envGetList, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, MProg.ret_bind]
  cases hm : r.toNat with
  | zero =>
    have hr0 : r = 0#64 := BitVec.eq_of_toNat_eq (by simp [hm])
    subst hr0
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [show extra + 0 + 1 = extra + 1 by omega, u4_blk5_eval]
    simp only [forRangeFromM, MProg.ret_bind]
  | succ m' =>
    have hne0 : (r == 0#64) = false := by
      apply beq_false_of_ne; intro h0; subst h0; simp at hm
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    rw [show extra + (m' + 1) + 1 = extra + m' + 2 by omega]
    exact u4_blk4_eval symAddr ab k m' extra start acc r hm

private theorem u4_blk2_eval (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (k r : BitVec 64) :
    ∀ (m : Nat) (extra startQ startR : Nat) (acc q : BitVec 64),
      q.toNat = m + 1 →
      evalMonadicFuel u4IR symAddr ab (extra + m + r.toNat + 3) 2 [.i64 acc, .i64 k, .i64 q, .i64 r] =
        ((forRangeFromM startQ (m + 1) (widgetUnrollStep4 k) acc).bind
          (forRangeFromM startR r.toNat (widgetUnrollStep1 k))).bind (fun a => .ret [.i64 a]) := by
  intro m
  induction m with
  | zero =>
    intro extra startQ startR acc q hq
    have hq1 : q = 1#64 := BitVec.eq_of_toNat_eq (by simp [hq])
    subst hq1
    rw [show extra + 0 + r.toNat + 3 = (extra + r.toNat + 2) + 1 by omega]
    rw [evalMonadicFuel_succ_blk (blk := u4_ir_2) rfl]
    simp only [u4_ir_2, evalMonadicOps_pure_step, evalMonadicOps_nil, evalPureOp, envGet,
      envGetList, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      MProg.ret_bind, condHolds_ne_subPState_zero, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [u4_blk3_eval symAddr ab k extra startR _ r]
    simp only [forRangeFromM, widgetUnrollStep4, MProg.ret_bind]
  | succ m' ih =>
    intro extra startQ startR acc q hq
    have hne1 : (q == 1#64) = false := by
      apply beq_false_of_ne; intro h1; subst h1; simp at hq
    have hsub : (q - 1#64).toNat = m' + 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64).toNat ≤ q.toNat by simp; omega))]
      simp [hq]
    rw [show extra + (m' + 1) + r.toNat + 3 = (extra + m' + r.toNat + 3) + 1 by omega]
    rw [evalMonadicFuel_succ_blk (blk := u4_ir_2) rfl]
    simp only [u4_ir_2, evalMonadicOps_pure_step, evalMonadicOps_nil, evalPureOp, envGet,
      envGetList, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      MProg.ret_bind, condHolds_ne_subPState_zero, hne1, Bool.not_false, ↓reduceIte]
    rw [ih extra (startQ + 1) startR _ (q - 1#64) hsub]
    simp only [forRangeFromM, widgetUnrollStep4, MProg.ret_bind]

private theorem bv64_and3_toNat (n : BitVec 64) : (n &&& 3#64).toNat = n.toNat % 4 := by
  have h := BitVec.toNat_and n 3#64
  rw [h]
  have hmod : n.toNat &&& (3#64).toNat = n.toNat % 4 := by
    have : (3#64).toNat = 2 ^ 2 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  exact hmod

private theorem bv64_ushiftRight2_toNat (n : BitVec 64) : (n >>> 2).toNat = n.toNat / 4 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem u4_eval_eq_unrolled (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (acc k n : BitVec 64) :
    (((forRangeM (n.toNat / 4) (widgetUnrollStep4 k) acc).bind
      (forRangeFromM ((n.toNat / 4) * 4) (n.toNat % 4) (widgetUnrollStep1 k))).bind
        (fun a => .ret [.i64 a])) =
    evalMonadicFuel u4IR symAddr ab (n.toNat / 4 + n.toNat % 4 + 4) 0 [.i64 acc, .i64 k, .i64 n] := by
  symm
  rw [show n.toNat / 4 + n.toNat % 4 + 4 = (n.toNat / 4 + n.toNat % 4 + 3) + 1 by omega]
  rw [evalMonadicFuel_succ_blk (blk := u4_ir_0) rfl]
  simp only [u4_ir_0, evalMonadicOps_pure_step, evalMonadicOps_nil, evalPureOp, envGet,
    envGetList, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    MProg.ret_bind, condHolds_cc_subPState]
  have hr : (n &&& 3#64).toNat = n.toNat % 4 := bv64_and3_toNat n
  by_cases hlt : n < 4#64
  · have hltNat : n.toNat < 4 := by simpa [BitVec.lt_def] using hlt
    have hq0 : n.toNat / 4 = 0 := by omega
    simp only [hlt, decide_true, ↓reduceIte]
    have hfuel : n.toNat / 4 + n.toNat % 4 + 3 = 1 + (n &&& 3#64).toNat + 2 := by omega
    rw [hfuel, u4_blk3_eval symAddr ab k 1 ((n.toNat / 4) * 4) acc (n &&& 3#64), hr, hq0]
    simp only [forRangeM, forRangeFromM, MProg.ret_bind]
  · have hgeNat : 4 ≤ n.toNat := by
      have : ¬ (n.toNat < 4) := by simpa [BitVec.lt_def] using hlt
      omega
    have hqpos : 1 ≤ n.toNat / 4 := by omega
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show n.toNat / 4 + n.toNat % 4 + 3 = (n.toNat / 4 + n.toNat % 4 + 2) + 1 by omega]
    rw [evalMonadicFuel_succ_blk (blk := u4_ir_1) rfl]
    simp only [u4_ir_1, evalMonadicOps_pure_step, evalMonadicOps_nil, evalPureOp, envGet,
      envGetList, Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      MProg.ret_bind]
    rw [show (2 : Nat) % 64 = 2 from rfl]
    have hqeq : (n >>> 2).toNat = (n.toNat / 4 - 1) + 1 := by
      rw [bv64_ushiftRight2_toNat]; omega
    have hfuel : n.toNat / 4 + n.toNat % 4 + 2 = 0 + (n.toNat / 4 - 1) + (n &&& 3#64).toNat + 3 := by
      omega
    rw [hfuel, u4_blk2_eval symAddr ab k (n &&& 3#64) (n.toNat / 4 - 1) 0 0 ((n.toNat / 4) * 4) acc
      (n >>> 2) hqeq, hr, show n.toNat / 4 - 1 + 1 = n.toNat / 4 by omega]
    rfl

private theorem widgetUnrollSrc_ok (callees : CalleeEnv) (tailPost : List Val → SepProp)
    (k : BitVec 64) :
    ∀ (n start : Nat) (acc : BitVec 64),
      MProgOk callees [] tailPost
        ((forRangeFromM start n (widgetUnrollStep1 k) acc).bind (fun a => .ret [Val.i64 a]))
        [] emp
        (fun rv _ => ⌜rv = [Val.i64 (widgetUnrollMixPure k n acc)]⌝) := by
  intro n
  induction n with
  | zero =>
    intro start acc
    simp only [forRangeFromM, MProg.ret_bind, widgetUnrollMixPure]
    apply MProgOk.ret
    dsimp only [rwRegionsOwn, regionsOwn]
    sep_frame
  | succ m ih =>
    intro start acc
    simp only [forRangeFromM, widgetUnrollStep1, MProg.ret_bind, widgetUnrollMixPure]
    exact ih (start + 1) ((acc ^^^ k) + 1#64)

/-- Separation-logic ABI specification for `widget_unroll4_mix(acc, k, n)`. -/
@[expose] def widgetUnroll4MixSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = widgetUnrollMixPure rb.x1 rb.x2.toNat rb.x0⌝

/-- End-to-end `AtomSep.AbiCallOk` for the real `-O2` 4-way unrolled binary
    `widget_unroll4_mixAtom` (20 AArch64 instructions) transferred from the 1-step `forRangeM`
    source loop via `sim_forRangeM_unroll_k_auto` + `liftFnAtom_autoEquiv_monadic`. -/
theorem widget_unroll4_mix_auto_abiCallOk
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded widget_unroll4_mixAtom pl) :
    AbiCallOk onExit (pl.atomAddr widget_unroll4_mixAtom.id) ctx widgetUnroll4MixSpec := by
  let emptyCalleeEnv : CalleeEnv :=
    { hasCall := fun _ _ => False, hasCallAddr := fun _ _ => False, symAddr := fun _ => 0#64 }
  have hcallees : CalleeAbiEnv onExit widget_unroll4_mixAtom pl ctx 0 u4MachCFG.symSigs emptyCalleeEnv :=
    { call26_ok := fun _ _ _ _ _ _ _ _ _ h => by simp [u4MachCFG] at h,
      symAddr_ok := fun _ _ _ _ h => by simp [u4MachCFG] at h,
      selfCall_ok := fun _ _ _ _ _ _ h => by simp [u4MachCFG] at h }
  refine VDec.Transfer.liftFnAtom_autoEquiv_monadic
    widget_unroll4_mixAtom u4MachCFG u4Hints u4IR
    emptyCalleeEnv widgetUnroll4MixSpec 3 1
    (fun _ => [])
    (fun _ => [])
    (fun _ => emp)
    (fun rb => rb.x2.toNat / 4 + rb.x2.toNat % 4 + 4)
    (fun rb => (forRangeM rb.x2.toNat (widgetUnrollStep1 rb.x1) rb.x0).bind (fun a => .ret [.i64 a]))
    (fun rb _ =>
      ((forRangeM (rb.x2.toNat / 4) (widgetUnrollStep4 rb.x1) rb.x0).bind
        (forRangeFromM ((rb.x2.toNat / 4) * 4) (rb.x2.toNat % 4) (widgetUnrollStep1 rb.x1))).bind
          (fun a => .ret [.i64 a]))
    hctx widget_unroll4_mix_decompiled widget_unroll4_mix_all64 rfl rfl rfl rfl {} hcallees
    (fun _ => by
      dsimp only [widgetUnroll4MixSpec, rwRegionsOwn, regionsOwn]
      sep_frame)
    (fun rb => by
      have hsrc := widgetUnrollSrc_ok emptyCalleeEnv
        (fun rv => abiCallPost widgetUnroll4MixSpec (readCallArgVals rb 3) 1 rv)
        rb.x1 rb.x2.toNat 0 rb.x0
      refine MProgOk.conseq Entails.rfl (fun rv _ => ?_) (fun _ => Entails.rfl) hsrc
      apply pure_elim; intro hrv
      subst hrv
      have hargs : readCallArgVals rb 3 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] := rfl
      rw [hargs]
      have hrx0 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x0 = rb.x0 := rfl
      have hrx1 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x1 = rb.x1 := rfl
      have hrx2 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x2 = rb.x2 := rfl
      simp only [abiCallPost, widgetUnroll4MixSpec, hrx0, hrx1, hrx2]
      sep_frame)
    (fun rb _ =>
      MProgRefines.bind (widget_unroll4_refines emptyCalleeEnv [] rb.x0 rb.x1 rb.x2.toNat)
        (fun _ => MProgRefines.refl _ _ _))
    (fun rb ab => u4_eval_eq_unrolled emptyCalleeEnv.symAddr ab rb.x0 rb.x1 rb.x2)

end Test3

/-! ## Test 4: Callee Inlining Transfer (`widget_inline_post`) -/

section Test4

/-- Compiled `zig cc -target aarch64-linux-musl -O2` binary for
    `widget_inline_post(uint64_t *slot, uint64_t a, uint64_t b)` (7 AArch64 instructions;
    `static inline widget_helper` is completely inlined with zero `BL` calls). -/
@[expose] def widget_inline_postAtom : CodeAtom := {
  id := ⟨"autoequiv", 5⟩
  debugName := "widget_inline_post"
  align := 4
  bytes := [0x48#8, 0x00#8, 0x01#8, 0xca#8, 0xe9#8, 0x03#8, 0x00#8, 0xaa#8,
            0x08#8, 0x05#8, 0x02#8, 0x8b#8, 0x08#8, 0x1d#8, 0x00#8, 0x91#8,
            0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0x28#8, 0x01#8, 0x00#8, 0xf9#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}

private def inl_blkBytes_0 : List (BitVec 8) := widget_inline_postAtom.bytes
private def inl_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .logicalShift .W64 .EOR (.gpr 8#5) (.gpr 2#5) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 2#5) .LSL 1 },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 7#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 9#5) 0x0#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def inlMachCFG : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [inl_blk_0] }

private def inlHints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0, symLocs := autoEquivCalleeSymLocs,
        ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

private def inl_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .xor64 [0, 1],
      .pure (.const64 0x0#64) [],
      .pure .or64 [0, 4],
      .pure (.shl64Imm 1) [3],
      .pure .add64 [3, 0],
      .pure (.const64 0x7#64) [],
      .pure .add64 [1, 0],
      .pure (.const64 0x0#64) [],
      .pure .or64 [0, 1],
      .store .X64 6 2
    ],
    term := .ret [0] }

private def inlIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64], retTys := [.i64], allocas := [],
    blocks := [inl_ir_0] }

private theorem inl_meta_ok :
    checkFnCertMeta widget_inline_postAtom inlMachCFG inlHints inlIR
      [([], inl_blkBytes_0)] [] [0] = true := by decide +kernel
private theorem inl_b0m :
    checkFnMachBlockBytes widget_inline_postAtom.relocs inl_blkBytes_0 inl_blk_0 = true := by
  decide +kernel
private theorem inl_b0l :
    (liftFnBlockFast [0] inlHints 0 inl_blk_0 == some inl_ir_0) = true := by decide +kernel

private theorem widget_inline_post_decompiled :
    checkFnDecompiled widget_inline_postAtom inlMachCFG inlHints inlIR = true :=
  checkFnDecompiled_of_perBlock [([], inl_blkBytes_0)] [] [0] inl_meta_ok
    (.cons inl_b0m .nil) (.cons inl_b0l .nil)

private theorem widget_inline_post_all64 : inlHints.allBlockIn64 = true := by decide +kernel

/-- Pure specification of the inlined helper `widget_helper(a, b) = (a ^ b) + (b << 1)`. -/
@[expose] def widgetHelperPure (a b : BitVec 64) : BitVec 64 :=
  (a ^^^ b) + (b <<< 1)

/-- `IRCallSpec` contract for external callee `widget_helper` (symbol `0`). -/
@[expose] def widgetHelperIRSpec : IRCallSpec where
  pre := fun _ => emp
  post := fun args rv =>
    match args, rv with
    | [.i64 a, .i64 b], [.i64 r] => ⌜r = widgetHelperPure a b⌝
    | _, _ => ⌜False⌝

/-- Source `CalleeEnv` registering `widget_helper` at symbol `0`. -/
@[expose] def widgetHelperCalleeEnv : CalleeEnv where
  hasCall := fun sym spec => sym = 0 ∧ spec = widgetHelperIRSpec
  hasCallAddr := fun _ _ => False
  symAddr := fun _ => 0#64

/-- Source `MProg` making an explicit `MProg.doCall` to `widget_helper` followed by `+ 7` and a
    store to `*slot`. -/
@[expose] def widgetInlinePostSrc (slot a b : BitVec 64) : MProg (List Val) :=
  (MProg.doCall 0 [.i64 a, .i64 b] 1).bind fun rv =>
  let out := (rv.headD (.i64 0#64)).as64 + 7#64
  (MProg.store slot (Arm64.leBytes64 out)).bind fun _ =>
  .ret [.i64 out]

/-- Extracted monadic view of the `-O2` inlined binary `widget_inline_postAtom` (0 `BL` calls). -/
@[expose] def widgetInlinePostBin (slot a b : BitVec 64) : MProg (List Val) :=
  let v3 : BitVec 64 := b ^^^ a
  let v5 : BitVec 64 := 0x0#64 ||| slot
  let v7 : BitVec 64 := v3 + (b <<< 1)
  let v9 : BitVec 64 := v7 + 0x7#64
  let v11 : BitVec 64 := 0x0#64 ||| v9
  (MProg.store v5 (Arm64.leBytes64 v9)).bind fun _ =>
  .ret [.i64 v11]

private theorem widget_inline_post_eval_eq (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (slot a b : BitVec 64) :
    widgetInlinePostBin slot a b =
      evalMonadicFuel inlIR symAddr ab 1 0 [.i64 slot, .i64 a, .i64 b] := by
  symm
  rw [evalMonadicFuel_succ_blk (blk := inl_ir_0) rfl]
  simp only [inl_ir_0, evalMonadicOps_pure_step, evalMonadicOps_store_step, evalMonadicOps_nil,
    evalPureOp, envGet, envGetList, Val.as64, encodeStoreVal, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, MProg.writeMem_bind, MProg.ret_bind, MProg.store,
    widgetInlinePostBin]

/-- Standalone callee-inlining refinement via `sim_inline_callee_auto`. -/
theorem widget_helper_inline_auto (ro : List SepRegion) (a b : BitVec 64) :
    MProgRefines widgetHelperCalleeEnv ro
      (MProg.doCall 0 [.i64 a, .i64 b] 1)
      (.ret [.i64 ((b ^^^ a) + (b <<< 1))]) := by
  refine sim_inline_callee_auto widgetHelperCalleeEnv ro 0 [.i64 a, .i64 b] 1 _ ?_
  intro spec rw P R hcall hpre
  obtain ⟨_, rfl⟩ := hcall
  apply MProgOk.ret
  refine Entails.trans hpre (bupd_mono ?_)
  dsimp only [widgetHelperIRSpec]
  have hretOk : ([Val.i64 ((b ^^^ a) + (b <<< 1))].length = 1 ∧
      ∀ v ∈ [Val.i64 ((b ^^^ a) + (b <<< 1))], ∃ x : BitVec 64, v = .i64 x) :=
    ⟨rfl, fun v hv => by simp at hv; exact ⟨_, hv⟩⟩
  have hcomm : (b ^^^ a) + (b <<< 1) = widgetHelperPure a b := by
    dsimp only [widgetHelperPure]
    vdec_tv_pure
  sep_frame

/-- Full continuation-aware callee-inlining transfer via `sim_inline_callee_bind` + `vdec_tv_mprog`. -/
theorem widget_inline_post_refines (ro : List SepRegion) (slot a b : BitVec 64) :
    MProgRefines widgetHelperCalleeEnv ro
      (widgetInlinePostSrc slot a b)
      (widgetInlinePostBin slot a b) := by
  dsimp only [widgetInlinePostSrc, widgetInlinePostBin]
  have hbinEq :
      ((MProg.ret [Val.i64 ((b ^^^ a) + (b <<< 1))]).bind fun rv =>
        let v9 := (rv.headD (Val.i64 0#64)).as64 + 0x7#64
        (MProg.store (0x0#64 ||| slot) (Arm64.leBytes64 v9)).bind fun _ =>
        .ret [Val.i64 (0x0#64 ||| v9)]) =
      ((MProg.store (0x0#64 ||| slot) (Arm64.leBytes64 ((b ^^^ a) + (b <<< 1) + 0x7#64))).bind fun _ =>
        .ret [Val.i64 (0x0#64 ||| ((b ^^^ a) + (b <<< 1) + 0x7#64))]) := by
    simp only [MProg.ret_bind, List.headD, Val.as64]
  refine MProgRefines.of_eq_right hbinEq ?_
  refine sim_inline_callee_bind widgetHelperCalleeEnv ro 0 [.i64 a, .i64 b] 1
    (.ret [.i64 ((b ^^^ a) + (b <<< 1))]) _ _ ?_ ?_
  · intro spec rw P R hcall hpre
    obtain ⟨_, rfl⟩ := hcall
    apply MProgOk.ret
    refine Entails.trans hpre (bupd_mono ?_)
    dsimp only [widgetHelperIRSpec]
    have hretOk : ([Val.i64 ((b ^^^ a) + (b <<< 1))].length = 1 ∧
        ∀ v ∈ [Val.i64 ((b ^^^ a) + (b <<< 1))], ∃ x : BitVec 64, v = .i64 x) :=
      ⟨rfl, fun v hv => by simp at hv; exact ⟨_, hv⟩⟩
    have hcomm : (b ^^^ a) + (b <<< 1) = widgetHelperPure a b := by
      dsimp only [widgetHelperPure]
      vdec_tv_pure
    sep_frame
  · intro rv
    dsimp only [MProg.store]
    vdec_tv_mprog

/-- Verify `widgetInlinePostSrc` ONCE via `MProgOk` calling external callee `widget_helper`. -/
private theorem widgetInlinePostSrc_ok (tailPost : List Val → SepProp)
    (slot a b oldVal : BitVec 64) :
    MProgOk widgetHelperCalleeEnv [] tailPost
      (widgetInlinePostSrc slot a b)
      [RWRegion.init slot (Arm64.leBytes64 oldVal)]
      emp
      (fun rv _ =>
        match rv with
        | [.i64 r] =>
            ⌜r = widgetHelperPure a b + 7#64⌝ ∗
            ptsTo slot .full (Arm64.leBytes64 r)
        | _ => ⌜False⌝) := by
  simp only [widgetInlinePostSrc, MProg.doCall, MProg.store, MProg.call_bind, MProg.writeMem_bind]
  refine MProgOk.conseq_pre (P' := emp ∗ emp) (by sep_frame) ?_
  refine MProgOk.call_frame_rw (callees := widgetHelperCalleeEnv)
    (sym := 0) (args := [.i64 a, .i64 b]) (rc := 1)
    (PSub := emp) (PKeep := emp)
    (spec := widgetHelperIRSpec) (RSub := emp)
    (PSubOut := fun rv =>
      match rv with
      | [.i64 r] => ⌜r = widgetHelperPure a b⌝
      | _ => ⌜False⌝)
    ⟨rfl, rfl⟩
    (by dsimp only [widgetHelperIRSpec]; sep_frame)
    (fun rv hlen _ => by
      dsimp only [widgetHelperIRSpec]
      rw [sepConj_emp]
      cases rv with
      | nil => simp at hlen
      | cons v rest =>
        cases rest with
        | nil => cases v <;> exact bupd_intro _
        | cons _ _ => simp at hlen)
    (fun rv hlen hall64 => ?_)
  cases rv with
  | nil => simp at hlen
  | cons v rest =>
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      obtain ⟨r, rfl⟩ := hall64 v (List.Mem.head _)
      simp only [List.headD, Val.as64]
      apply MProgOk.pure_left
      intro hr
      refine MProgOk.writeMem (writeRWRegions_single_u64 slot oldVal (r + 7#64)) ?_
      apply MProgOk.ret
      dsimp only [rwRegionsOwn, regionsOwn, RWRegion.init]
      subst hr
      refine Entails.trans (sepConj_mono (sepConj_mono (rwBytesOwn_to_ptsTo slot _) Entails.rfl) Entails.rfl) ?_
      sep_frame

/-- Separation-logic ABI specification for `widget_inline_post(slot, a, b)`. -/
@[expose] def widgetInlinePostSpec (oldVal : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsTo rb.x0 .full (Arm64.leBytes64 oldVal)
  post := fun rb rb' =>
    let out := widgetHelperPure rb.x1 rb.x2 + 7#64
    ⌜rb'.x0 = out⌝ ∗ ptsTo rb.x0 .full (Arm64.leBytes64 out)

/-- End-to-end `AtomSep.AbiCallOk` for the real `-O2` inlined binary `widget_inline_postAtom`
    (7 AArch64 instructions, 0 `BL` calls) transferred from `widgetInlinePostSrc_ok` via
    `sim_inline_callee_bind` + `vdec_tv_mprog` + `liftFnAtom_autoEquiv_monadic`. -/
theorem widget_inline_post_auto_abiCallOk
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (oldVal : BitVec 64)
    (hctx : ctx ⊢ CodeAtomLoaded widget_inline_postAtom pl) :
    AbiCallOk onExit (pl.atomAddr widget_inline_postAtom.id) ctx (widgetInlinePostSpec oldVal) := by
  have hcallees : CalleeAbiEnv onExit widget_inline_postAtom pl ctx 0
      inlMachCFG.symSigs widgetHelperCalleeEnv :=
    { call26_ok := fun _ _ _ _ _ _ _ _ _ h => by simp [inlMachCFG] at h,
      symAddr_ok := fun _ _ _ _ h => by simp [inlMachCFG] at h,
      selfCall_ok := fun _ _ _ _ _ _ h => by simp [inlMachCFG] at h }
  refine VDec.Transfer.liftFnAtom_autoEquiv_monadic
    widget_inline_postAtom inlMachCFG inlHints inlIR
    widgetHelperCalleeEnv (widgetInlinePostSpec oldVal) 3 1
    (fun _ => [])
    (fun rb => [RWRegion.init rb.x0 (Arm64.leBytes64 oldVal)])
    (fun _ => emp)
    (fun _ => 1)
    (fun rb => widgetInlinePostSrc rb.x0 rb.x1 rb.x2)
    (fun rb _ => widgetInlinePostBin rb.x0 rb.x1 rb.x2)
    hctx widget_inline_post_decompiled widget_inline_post_all64 rfl rfl rfl rfl {} hcallees
    (fun rb => by
      dsimp only [widgetInlinePostSpec, rwRegionsOwn, regionsOwn, RWRegion.init]
      refine Entails.trans (ptsTo_to_rwBytesOwn rb.x0 _) ?_
      sep_frame)
    (fun rb => by
      have hsrc := widgetInlinePostSrc_ok
        (fun rv => abiCallPost (widgetInlinePostSpec oldVal) (readCallArgVals rb 3) 1 rv)
        rb.x0 rb.x1 rb.x2 oldVal
      refine MProgOk.conseq Entails.rfl (fun rv _ => ?_) (fun _ => Entails.rfl) hsrc
      have hargs : readCallArgVals rb 3 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] := rfl
      rw [hargs]
      have hrx0 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x0 = rb.x0 := rfl
      have hrx1 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x1 = rb.x1 := rfl
      have hrx2 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x2 = rb.x2 := rfl
      cases rv with
      | nil => simp only; sep_frame
      | cons v rest =>
        cases rest with
        | cons _ _ => simp only; sep_frame
        | nil =>
          cases v with
          | i64 r =>
            simp only [abiCallPost, widgetInlinePostSpec, hrx0, hrx1, hrx2]
            apply pure_sepConj_elim_left; intro hr
            subst hr
            sep_frame
          | _ => simp only; sep_frame)
    (fun rb _ => widget_inline_post_refines [] rb.x0 rb.x1 rb.x2)
    (fun rb ab => widget_inline_post_eval_eq widgetHelperCalleeEnv.symAddr ab rb.x0 rb.x1 rb.x2)

end Test4

/-! ## Test 5: Atomic/Straight-Line `vdec_tv_mprog` Coverage & Strict Axiom Pins -/

section Test5

/-- Single-line `vdec_tv_mprog` equivalence over `MProg.load`, `MProg.store`, `MProg.loadAtomic`,
    `MProg.storeAtomic`, `MProg.atomicRmw`, and a fused ARM64 flag branch (`ConditionHolds .NE
    (subPState x y)` vs `!(x == y)`). -/
theorem atomic_straightline_vdec_tv_mprog (callees : CalleeEnv) (ro : List SepRegion)
    (base x y : BitVec 64) :
    MProgRefines callees ro
      (if !(x == y) then
        (MProg.load (base + 0#64) .X64).bind fun bs0 =>
        (MProg.store (base + 8#64) bs0).bind fun _ =>
        (MProg.atomicRmw .ADD .X64 (base + 16#64) (x + y)).bind fun bs2 =>
        .ret (bs2.headD 0#8, x + y)
      else
        (MProg.loadAtomic (base + 24#64) .X64).bind fun bs1 =>
        (MProg.storeAtomic (base + 32#64) .X64 bs1).bind fun _ =>
        .ret (bs1.headD 0#8, x + 0#64))
      (if Arm64.ConditionHolds .NE (subPState x y) then
        (MProg.load base .X64).bind fun bs0 =>
        (MProg.store (8#64 + base) bs0).bind fun _ =>
        (MProg.atomicRmw .ADD .X64 (16#64 + base) (y + x)).bind fun bs2 =>
        .ret (bs2.headD 0#8, y + x)
      else
        (MProg.loadAtomic (24#64 + base) .X64).bind fun bs1 =>
        (MProg.storeAtomic (32#64 + base) .X64 bs1).bind fun _ =>
        .ret (bs1.headD 0#8, x)) := by
  vdec_tv_mprog

/-! ### Strict 3-Axiom Pins (`[propext, Classical.choice, Quot.sound]`) -/

/-- info: 'VDec.Testing.AutoEquiv.widget_classify_auto_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widget_classify_auto_abiCallOk

/-- info: 'VDec.Testing.AutoEquiv.widget_mix10_sa_auto_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widget_mix10_sa_auto_abiCallOk

/-- info: 'VDec.Testing.AutoEquiv.widget_licm_mix_auto_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widget_licm_mix_auto_abiCallOk

/-- info: 'VDec.Testing.AutoEquiv.widget_unroll4_mix_auto_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widget_unroll4_mix_auto_abiCallOk

/-- info: 'VDec.Testing.AutoEquiv.widget_inline_post_auto_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widget_inline_post_auto_abiCallOk

end Test5

end VDec.Testing.AutoEquiv
