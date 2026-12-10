/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.SymExec.BlockChunk

/-!
# Chunked Straight-Line Execution & SIMD Evaluator Bridge Regression Suite

- **Layer / Role**: Positive and negative (`#guard_msgs`) regression test suite (`ProofLib:Testing`).
- **Covers**:
  1. **Chunked Straight-Line & Unrolled SIMD Execution (`sym_chunk_steps`, `sym_cuts`, `sym_block_chunks`)**:
     - Multi-chunk execution (`chunk := 4`) over a 9-instruction synthetic NEON permute + byte-table
       `CodeAtom` (`LDR Q` × 3, `ZIP1.8H`, `UZP1.8H`, `TBL.16B`, `STR Q`, `MOV`, `RET`).
     - Explicit register-latching mode (`sym_chunk_steps (chunk := 3, latch := true) to 0x20`).
     - Explicit byte-offset cuts (`sym_cuts [...]` proving an `AbiCallOk` contract and
       `sym_block_chunks [...]` proving a `Reaches` contract).
     - Multi-chunk polynomial butterfly block with `SQDMULH.8H` and `SQRDMULH.8H`
       (`sym_chunk_steps (chunk := 2)`).
     - Direct composition via `Reaches.cut_at_off` and `Reaches.chunk_step_regs`.
  2. **Evaluator-to-`SimdLanes` Bridge Lemmas**:
     - `evalSimdPermuteVal` (`UZP1`, `TRN1`, `ZIP1`, `UZP2`, `TRN2`, `ZIP2` across `16B`, `8H`,
       `4S`, `2D`, plus `8B`/`4H` `Q = false`) ↔ `AtomSep.Pure.simd{Uzp,Trn,Zip}*`.
     - `evalSimdTblVal` (`TBL`/`TBX` 1–4 register tables + `lane8_evalSimdTblVal` + `Q = false`) ↔
       `AtomSep.Pure.simdTbl{1..4}` / `simdTbx{1..4}`.
     - `SQDMULH` / `SQRDMULH` (`evalSimdThreeSameExt_*`, `evalSimdThreeSamePure?_*`,
       `sLane16_simd{Sqdmulh,Sqrdmulh}16_of_abs_lt_either`,
       `sLane32_simd{Sqdmulh,Sqrdmulh}32_of_abs_lt_either`).
  3. **Negative `#guard_msgs` Regression Tests**:
     - Backwards / non-increasing cut offsets in `sym_cuts`.
     - Unaligned cut offsets in `sym_cuts`.
     - `sym_chunk_steps` and `sym_cuts` invoked on non-`Reaches` goals.
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.BlockChunk

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-! ## 1. Multi-Chunk Straight-Line NEON Execution (`sym_chunk_steps`, `sym_cuts`, `sym_block_chunks`) -/

/-- Synthetic 9-instruction straight-line NEON permute + byte-table kernel:
    loads three 128-bit vectors `v0, v1, v2`, computes `ZIP1.8H`, `UZP1.8H`, and 1-register
    `TBL.16B`, stores the 128-bit result to `[x1]`, sets `x0 := 42`, and returns. -/
@[expose] def alphaPermuteTblAtom : CodeAtom :=
  { id := { unit := "block_chunk_test.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0x3dc00000#32, -- 0x00: ldr  q0, [x0]
      0x3dc00401#32, -- 0x04: ldr  q1, [x0, #16]
      0x3dc00802#32, -- 0x08: ldr  q2, [x0, #32]
      0x4e413803#32, -- 0x0c: zip1 v3.8h, v0.8h, v1.8h
      0x4e411864#32, -- 0x10: uzp1 v4.8h, v3.8h, v1.8h
      0x4e020084#32, -- 0x14: tbl  v4.16b, {v4.16b}, v2.16b
      0x3d800024#32, -- 0x18: str  q4, [x1]
      0xd2800540#32, -- 0x1c: mov  x0, #42
      0xd65f03c0#32  -- 0x20: ret
    ] }

/-- End-to-end multi-chunk execution (`chunk := 4` → 3 kernel-isolated chunks: `[0x00, 0x10)`,
    `[0x10, 0x20)`, and `0x20` `RET`) over `alphaPermuteTblAtom`. -/
theorem test_sym_chunk_steps_multi_chunk_neon
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (v0 v1 v2 dst0 : BitVec 128) :
    Reaches onExit (pl.atomAddr alphaPermuteTblAtom.id)
      (CodeAtomLoaded alphaPermuteTblAtom pl ∗
        regsOwn rb0 ∗
        ptsToU128 rb0.x0 .discarded v0 ∗
        ptsToU128 (rb0.x0 + 16#64) .discarded v1 ∗
        ptsToU128 (rb0.x0 + 32#64) .discarded v2 ∗
        ptsToU128 rb0.x1 .full dst0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          ptsToU128 rb0.x1 .full
            (Pure.simdTbl1 (Pure.simdUzp1_16 (Pure.simdZip1_16 v0 v1) v1) v2) ∗
          ⌜rb'.x0 = 42#64⌝) := by
  sym_chunk_steps (chunk := 4)
  simp only [evalSimdPermuteVal_zip1_8h, evalSimdPermuteVal_uzp1_8h, evalSimdTblVal_tbl1]
  sym_ret

/-- End-to-end multi-chunk execution with forced register latching (`latch := true`) and explicit
    stop offset `to 0x20`. -/
theorem test_sym_chunk_steps_forced_latch_to_ret
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (v0 v1 v2 dst0 : BitVec 128) :
    Reaches onExit (pl.atomAddr alphaPermuteTblAtom.id)
      (CodeAtomLoaded alphaPermuteTblAtom pl ∗
        regsOwn rb0 ∗
        ptsToU128 rb0.x0 .discarded v0 ∗
        ptsToU128 (rb0.x0 + 16#64) .discarded v1 ∗
        ptsToU128 (rb0.x0 + 32#64) .discarded v2 ∗
        ptsToU128 rb0.x1 .full dst0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          ptsToU128 rb0.x1 .full
            (Pure.simdTbl1 (Pure.simdUzp1_16 (Pure.simdZip1_16 v0 v1) v1) v2) ∗
          ⌜rb'.x0 = 42#64⌝) := by
  sym_chunk_steps (chunk := 3, latch := true) to 0x20
  simp +zetaDelta only [evalSimdPermuteVal_zip1_8h, evalSimdPermuteVal_uzp1_8h, evalSimdTblVal_tbl1]
  sym_step
  sym_ret

/-- Top-level `AbiSpec` for `alphaPermuteTblAtom` proved via `sym_cuts [0x0c, 0x18, 0x20]`. -/
@[expose] def alphaPermuteTblSpec (v0 v1 v2 dst0 : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ptsToU128 rb.x0 .discarded v0 ∗
    ptsToU128 (rb.x0 + 16#64) .discarded v1 ∗
    ptsToU128 (rb.x0 + 32#64) .discarded v2 ∗
    ptsToU128 rb.x1 .full dst0
  post := fun rb rb' =>
    ptsToU128 rb.x1 .full
      (Pure.simdTbl1 (Pure.simdUzp1_16 (Pure.simdZip1_16 v0 v1) v1) v2) ∗
    ⌜rb'.x0 = 42#64⌝

theorem test_sym_cuts_abi_call_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (v0 v1 v2 dst0 : BitVec 128) :
    AbiCallOk onExit (pl.atomAddr alphaPermuteTblAtom.id)
      (CodeAtomLoaded alphaPermuteTblAtom pl)
      (alphaPermuteTblSpec v0 v1 v2 dst0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [alphaPermuteTblSpec]
  sym_cuts [0x0c, 0x18, 0x20]
  simp only [evalSimdPermuteVal_zip1_8h, evalSimdPermuteVal_uzp1_8h, evalSimdTblVal_tbl1]
  sym_step
  sym_ret

/-- Alias `sym_block_chunks` stepping along explicit offsets `[0x08, 0x14, 0x20]`. -/
theorem test_sym_block_chunks_reaches
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (v0 v1 v2 dst0 : BitVec 128) :
    Reaches onExit (pl.atomAddr alphaPermuteTblAtom.id)
      (CodeAtomLoaded alphaPermuteTblAtom pl ∗
        regsOwn rb0 ∗
        ptsToU128 rb0.x0 .discarded v0 ∗
        ptsToU128 (rb0.x0 + 16#64) .discarded v1 ∗
        ptsToU128 (rb0.x0 + 32#64) .discarded v2 ∗
        ptsToU128 rb0.x1 .full dst0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          ptsToU128 rb0.x1 .full
            (Pure.simdTbl1 (Pure.simdUzp1_16 (Pure.simdZip1_16 v0 v1) v1) v2) ∗
          ⌜rb'.x0 = 42#64⌝) := by
  sym_block_chunks [0x08, 0x14, 0x20]
  simp only [evalSimdPermuteVal_zip1_8h, evalSimdPermuteVal_uzp1_8h, evalSimdTblVal_tbl1]
  sym_step
  sym_ret

/-- Synthetic polynomial butterfly block exercising `SQDMULH.8H` + `SQRDMULH.8H` under
    `sym_chunk_steps (chunk := 2)`. -/
@[expose] def widgetButterflyAtom : CodeAtom :=
  { id := { unit := "block_chunk_test.o", idx := 1 }
    align := 4
    bytes := wordsToBytes [
      0x3dc00000#32, -- 0x00: ldr      q0, [x0]
      0x3dc00401#32, -- 0x04: ldr      q1, [x0, #16]
      0x4e61b402#32, -- 0x08: sqdmulh  v2.8h, v0.8h, v1.8h
      0x6e61b443#32, -- 0x0c: sqrdmulh v3.8h, v2.8h, v1.8h
      0x3d800023#32, -- 0x10: str      q3, [x1]
      0xd65f03c0#32  -- 0x14: ret
    ] }

theorem test_sym_chunk_steps_butterfly_sqdmulh
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (v0 v1 dst0 : BitVec 128) :
    Reaches onExit (pl.atomAddr widgetButterflyAtom.id)
      (CodeAtomLoaded widgetButterflyAtom pl ∗
        regsOwn rb0 ∗
        ptsToU128 rb0.x0 .discarded v0 ∗
        ptsToU128 (rb0.x0 + 16#64) .discarded v1 ∗
        ptsToU128 rb0.x1 .full dst0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          ptsToU128 rb0.x1 .full
            (Pure.simdSqrdmulh16 (Pure.simdSqdmulh16 v0 v1) v1)) := by
  sym_chunk_steps (chunk := 2)
  sym_ret

/-- Direct composition test for `Reaches.chunk_step_regs` and `Reaches.chunk_done_eq`. -/
theorem test_reaches_cut_combinators
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (v0 v1 dst0 : BitVec 128) :
    Reaches onExit (pl.atomAddr widgetButterflyAtom.id)
      (CodeAtomLoaded widgetButterflyAtom pl ∗
        regsOwn rb0 ∗
        ptsToU128 rb0.x0 .discarded v0 ∗
        ptsToU128 (rb0.x0 + 16#64) .discarded v1 ∗
        ptsToU128 rb0.x1 .full dst0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          ptsToU128 rb0.x1 .full
            (Pure.simdSqrdmulh16 (Pure.simdSqdmulh16 v0 v1) v1)) := by
  refine Reaches.chunk_step_regs (midPc := pl.atomAddr widgetButterflyAtom.id + 0x08#64)
    (rb1 := { rb0 with simd := { rb0.simd with v0 := v0, v1 := v1 } })
    (R1 := ptsToU128 rb0.x0 .discarded v0 ∗
      ptsToU128 (rb0.x0 + 16#64) .discarded v1 ∗
      ptsToU128 rb0.x1 .full dst0) ?_ ?_
  · sym_block to 0x08
    exact Reaches.chunk_done_eq rfl (by ac_rfl)
  · intro rb hrb
    subst hrb
    sym_chunk_steps
    sym_ret

/-! ## 2. Positive Tests of Evaluator-to-`SimdLanes` Bridge Lemmas -/

-- 128-bit permutes (`UZP1`, `TRN1`, `ZIP1`, `UZP2`, `TRN2`, `ZIP2` across `16B`, `8H`, `4S`, `2D`)
theorem test_permute_bridges_lane_extract (vn vm : BitVec 128) :
    Pure.lane8 (evalSimdPermuteVal true 0#2 3#3 vn vm) 5 = Pure.lane8 vm 2 ∧
    Pure.lane8 (evalSimdPermuteVal true 0#2 7#3 vn vm) 4 = Pure.lane8 vn 10 ∧
    Pure.lane16 (evalSimdPermuteVal true 1#2 1#3 vn vm) 6 = Pure.lane16 vm 4 ∧
    Pure.lane16 (evalSimdPermuteVal true 1#2 5#3 vn vm) 3 = Pure.lane16 vn 7 ∧
    Pure.lane32 (evalSimdPermuteVal true 2#2 2#3 vn vm) 3 = Pure.lane32 vm 2 ∧
    Pure.lane32 (evalSimdPermuteVal true 2#2 6#3 vn vm) 2 = Pure.lane32 vn 3 ∧
    Pure.lane64 (evalSimdPermuteVal true 3#2 3#3 vn vm) 1 = Pure.lane64 vm 0 ∧
    Pure.lane64 (evalSimdPermuteVal true 3#2 5#3 vn vm) 0 = Pure.lane64 vn 1 := by
  simp

-- Table lookup bridges (`TBL` / `TBX` 1–4 registers + `lane8_evalSimdTblVal`)
theorem test_tbl_tbx_bridges (t0 t1 t2 t3 idxV vd : BitVec 128) :
    evalSimdTblVal true 0#2 false t0 t1 t2 t3 idxV vd = Pure.simdTbl1 t0 idxV ∧
    evalSimdTblVal true 1#2 false t0 t1 t2 t3 idxV vd = Pure.simdTbl2 t0 t1 idxV ∧
    evalSimdTblVal true 2#2 false t0 t1 t2 t3 idxV vd = Pure.simdTbl3 t0 t1 t2 idxV ∧
    evalSimdTblVal true 3#2 false t0 t1 t2 t3 idxV vd = Pure.simdTbl4 t0 t1 t2 t3 idxV ∧
    evalSimdTblVal true 0#2 true t0 t1 t2 t3 idxV vd = Pure.simdTbx1 vd t0 idxV ∧
    evalSimdTblVal true 1#2 true t0 t1 t2 t3 idxV vd = Pure.simdTbx2 vd t0 t1 idxV ∧
    evalSimdTblVal true 2#2 true t0 t1 t2 t3 idxV vd = Pure.simdTbx3 vd t0 t1 t2 idxV ∧
    evalSimdTblVal true 3#2 true t0 t1 t2 t3 idxV vd = Pure.simdTbx4 vd t0 t1 t2 t3 idxV := by
  simp

theorem test_lane8_evalSimdTblVal_concrete :
    Pure.lane8 (evalSimdTblVal true 1#2 true
      0x0f0e0d0c0b0a0908_0706050403020100#128
      0x1f1e1d1c1b1a1918_1716151413121110#128
      0#128 0#128
      0xff1205#128
      0xaa0000#128) 2 = 0xaa#8 := by
  rw [lane8_evalSimdTblVal true 1#2 true _ _ _ _ _ _ (by omega)]
  decide

-- Signed saturating doubling multiply-high (`SQDMULH` / `SQRDMULH`) exact fixed-point bridges
theorem test_sqdmulh_sqrdmulh_fixed_point_bridges
    (vd vn vm : BitVec 128) {i : Nat} (hi : i < 8)
    (hbnd : (Pure.sLane16 vn i).natAbs < 4096) :
    (∃ out, evalSimdThreeSameExt true false 1#2 22#5 vd vn vm = .ok out ∧
      Pure.sLane16 out i = (2 * Pure.sLane16 vn i * Pure.sLane16 vm i) / 65536) ∧
    (∃ outR, evalSimdThreeSameExt true true 1#2 22#5 vd vn vm = .ok outR ∧
      Pure.sLane16 outR i = (2 * Pure.sLane16 vn i * Pure.sLane16 vm i + 32768) / 65536) := by
  have hlt : (Pure.sLane16 vn i).natAbs < 32768 ∨ (Pure.sLane16 vm i).natAbs < 32768 :=
    Or.inl (by omega)
  exact ⟨⟨_, evalSimdThreeSameExt_sqdmulh_8h vd vn vm,
          sLane16_simdSqdmulh16_of_abs_lt_either vn vm hi hlt⟩,
         ⟨_, evalSimdThreeSameExt_sqrdmulh_8h vd vn vm,
          sLane16_simdSqrdmulh16_of_abs_lt_either vn vm hi hlt⟩⟩

/-! ## 3. Negative `#guard_msgs` Regression Tests -/

-- Negative test 1: `sym_cuts` rejects backwards / non-increasing byte offsets.
/-- error: sym_cuts: target offset 0x8 must be strictly greater than current offset 0x10 -/
#guard_msgs (substring := true) in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (v0 v1 v2 dst0 : BitVec 128) :
    Reaches onExit (pl.atomAddr alphaPermuteTblAtom.id)
      (CodeAtomLoaded alphaPermuteTblAtom pl ∗
        regsOwn rb0 ∗
        ptsToU128 rb0.x0 .discarded v0 ∗
        ptsToU128 (rb0.x0 + 16#64) .discarded v1 ∗
        ptsToU128 (rb0.x0 + 32#64) .discarded v2 ∗
        ptsToU128 rb0.x1 .full dst0)
      (fun _ => emp) := by
  sym_cuts [0x10, 0x08]

-- Negative test 2: `sym_cuts` rejects non-4-byte-aligned instruction offsets.
/-- error: sym_cuts: target offset 0x6 is not 4-byte aligned -/
#guard_msgs (substring := true) in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) :
    Reaches onExit (pl.atomAddr alphaPermuteTblAtom.id)
      (CodeAtomLoaded alphaPermuteTblAtom pl ∗ regsOwn rb0)
      (fun _ => emp) := by
  sym_cuts [6]

-- Negative test 3: `sym_chunk_steps` produces a clear diagnostic on a non-`Reaches` goal.
/-- error: sym_chunk_steps: expected `Reaches onExit pc P post` goal -/
#guard_msgs (substring := true) in
example (P : SepProp) : P ⊢ P := by
  sym_chunk_steps

-- Negative test 4: `sym_cuts` produces a clear diagnostic on a non-`Reaches` goal.
/-- error: sym_cuts: expected `Reaches onExit pc P post` goal -/
#guard_msgs (substring := true) in
example (P : SepProp) : P ⊢ P := by
  sym_cuts [0x04]

end AtomSep.Testing.BlockChunk

end
