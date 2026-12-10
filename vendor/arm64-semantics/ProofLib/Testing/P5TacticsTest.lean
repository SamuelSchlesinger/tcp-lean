/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# P5.2–P5.4 SymExec, Framing, & ABI Automation Regression Suite (`ProofLib.Testing.P5TacticsTest`)

- **Layer / Role**: Positive and negative (`#guard_msgs`) regression test suite (`ProofLib:Testing`).
- **Purpose**: Exercises the synthesized `ProofLib` tactic and combinator surface:
  1. **SIMD & BitVec (`ProofLib.BV.EvalPure`, `ProofLib.BV.Flags`, `ProofLib.Pure.Bytes`)**:
     `8B`/`16B` NEON two-register misc (`CMLT #0`, `CMGT #0`, `CMEQ #0`, `NEG`, `ABS`, `MVN`) and
     across-lanes (`UMAXV`, `UMINV`, `ADDV`, `SMAXV`) pure evaluators, `LDRSB` + `TBNZ` sign-bit
     canonicalization, and multi-field `readSlice`/`writeSlice` byte-spine lemmas.
  2. **Linear-Range `sym_block` & Stepper (`ProofLib.SymExec.Stepper`)**:
     `sym_block`, `sym_block to <off>`, `norm_regs`, intra-atom PC-relative branches, paired
     adjacent `ptsToU64` `LDP`/`STP` auto-merging, and early-stop hex-offset diagnostics.
  3. **Invariant, Zipper, Array, Stack, & Latch Tactics (`ProofLib.Sep.*`, `ProofLib.SymExec.InvFrame`)**:
     `ptsTo_focus` / `ptsTo_unfocus`, `reframe_wand_ac`, upward `PtsToU64Array` and downward
     `PtsToU64PairArrayBelow` (`ptsTo_array_focus` / `ptsTo_array_unfocus`), `CalleeSavedAt`,
     `stack_frame split` / `stack_frame join`, `sym_open_inv` / `sym_pack_post`,
     `sym_frame_keep`, `sym_latch_regs`, `sym_generalize_regs`, and `sym_bind_regs`.
  4. **AAPCS64 `sret`, `.rodata` `.abs64` Relocations, & `#derive_fn_specs` (`ProofLib.ABI.*`)**:
     `AbiSpec.sretBytes` + caller stack carving across `sym_call`, automatic `RODataAtomLoaded`
     `.abs64` pointer realization during `sym_block`, and `#derive_fn_specs` (`sym`, `alias`,
     `unit`) with negative rejection tests.
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.P5

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-! ## 1. AdvSIMD Two-Register Misc & Across-Lanes Pure Evaluators + End-to-End NEON Stepping -/

@[expose] def simdTestPc : BitVec 64 := 0x1000#64

@[expose] def regsWithV2 (val : BitVec 128) : MachineRegs :=
  ({} : MachineRegs).writeVReg128 2#5 val

@[expose] def sampleVec2Misc : BitVec 128 :=
  0x1122334455667788_80ff7f01fe02ff00#128

@[expose] def sampleVecAcross : BitVec 128 :=
  0x0000000000000000_807f1005fe03a002#128

local macro "eval_simd_decide" : tactic =>
  `(tactic| (
    try simp only [evalSimdTwoRegMiscPure?, evalSimdTwoRegMiscExt,
      evalSimdTwoRegMiscExtSatFlags, mapSimdLanes, zipSimdLanes,
      evalSimdAcrossLanesPure?, simdUmaxvVal,
      Std.Legacy.Range.forIn_eq_forIn_range']
    decide +kernel))

-- `CMLT V3.8B, V2.8B, #0`
example :
    evalSimdTwoRegMiscPure? simdTestPc false false 0b00#2 0b01010#5 2#5 3#5
      (regsWithV2 sampleVec2Misc) =
    some (simdTestPc + 4#64,
      (regsWithV2 sampleVec2Misc).writeVReg128 3#5 0x0000000000000000_ffff0000ff00ff00#128) := by
  eval_simd_decide

-- `CMGT V3.8B, V2.8B, #0`
example :
    evalSimdTwoRegMiscPure? simdTestPc false false 0b00#2 0b01000#5 2#5 3#5
      (regsWithV2 sampleVec2Misc) =
    some (simdTestPc + 4#64,
      (regsWithV2 sampleVec2Misc).writeVReg128 3#5 0x0000000000000000_0000ffff00ff0000#128) := by
  eval_simd_decide

-- `CMEQ V3.8B, V2.8B, #0`
example :
    evalSimdTwoRegMiscPure? simdTestPc false false 0b00#2 0b01001#5 2#5 3#5
      (regsWithV2 sampleVec2Misc) =
    some (simdTestPc + 4#64,
      (regsWithV2 sampleVec2Misc).writeVReg128 3#5 0x0000000000000000_00000000000000ff#128) := by
  eval_simd_decide

-- `NEG V3.8B, V2.8B` & `ABS V3.8B, V2.8B`
example :
    evalSimdTwoRegMiscPure? simdTestPc false true 0b00#2 0b01011#5 2#5 3#5
      (regsWithV2 sampleVec2Misc) =
    some (simdTestPc + 4#64,
      (regsWithV2 sampleVec2Misc).writeVReg128 3#5 0x0000000000000000_800181ff02fe0100#128) := by
  eval_simd_decide

example :
    evalSimdTwoRegMiscPure? simdTestPc false false 0b00#2 0b01011#5 2#5 3#5
      (regsWithV2 sampleVec2Misc) =
    some (simdTestPc + 4#64,
      (regsWithV2 sampleVec2Misc).writeVReg128 3#5 0x0000000000000000_80017f0102020100#128) := by
  eval_simd_decide

-- `MVN V3.8B, V2.8B` & `MVN V3.16B, V2.16B`
example :
    evalSimdTwoRegMiscPure? simdTestPc false true 0b00#2 0b00101#5 2#5 3#5
      (regsWithV2 sampleVec2Misc) =
    some (simdTestPc + 4#64,
      (regsWithV2 sampleVec2Misc).writeVReg128 3#5 0x0000000000000000_7f0080fe01fd00ff#128) := by
  decide +kernel

example :
    evalSimdTwoRegMiscPure? simdTestPc true true 0b00#2 0b00101#5 2#5 3#5
      (regsWithV2 sampleVec2Misc) =
    some (simdTestPc + 4#64,
      (regsWithV2 sampleVec2Misc).writeVReg128 3#5 0xeeddccbbaa998877_7f0080fe01fd00ff#128) := by
  decide +kernel

-- `UMAXV`, `UMINV`, `ADDV`, `SMAXV`
example :
    evalSimdAcrossLanesPure? simdTestPc false true 0b00#2 0b01010#5 2#5 3#5
      (regsWithV2 sampleVecAcross) =
    some (simdTestPc + 4#64, (regsWithV2 sampleVecAcross).writeVReg128 3#5 0xfe#128) := by
  eval_simd_decide

example :
    evalSimdAcrossLanesPure? simdTestPc false true 0b00#2 0b11010#5 2#5 3#5
      (regsWithV2 sampleVecAcross) =
    some (simdTestPc + 4#64, (regsWithV2 sampleVecAcross).writeVReg128 3#5 0x02#128) := by
  eval_simd_decide

example :
    evalSimdAcrossLanesPure? simdTestPc false false 0b00#2 0b11011#5 2#5 3#5
      (regsWithV2 sampleVecAcross) =
    some (simdTestPc + 4#64, (regsWithV2 sampleVecAcross).writeVReg128 3#5 0xb7#128) := by
  eval_simd_decide

example :
    evalSimdAcrossLanesPure? simdTestPc false false 0b00#2 0b01010#5 2#5 3#5
      (regsWithV2 sampleVecAcross) =
    some (simdTestPc + 4#64, (regsWithV2 sampleVecAcross).writeVReg128 3#5 0x7f#128) := by
  eval_simd_decide

-- Negative `#guard_msgs` rejection tests for unsupported SIMD opcodes
/--
error: Tactic `decide` proved that the proposition
  (evalSimdTwoRegMiscPure? simdTestPc false false (0#2) (31#5) (2#5) (3#5) (regsWithV2 sampleVec2Misc)).isSome = true
is false
-/
#guard_msgs in
example :
    (evalSimdTwoRegMiscPure? simdTestPc false false 0b00#2 0b11111#5 2#5 3#5
      (regsWithV2 sampleVec2Misc)).isSome = true := by
  decide +kernel

/--
error: Tactic `decide` proved that the proposition
  (evalSimdAcrossLanesPure? simdTestPc false true (0#2) (31#5) (2#5) (3#5) (regsWithV2 sampleVecAcross)).isSome = true
is false
-/
#guard_msgs in
example :
    (evalSimdAcrossLanesPure? simdTestPc false true 0b00#2 0b11111#5 2#5 3#5
      (regsWithV2 sampleVecAcross)).isSome = true := by
  decide +kernel

-- End-to-end `sym_block` over `8B` NEON probe sequence (`ldr d0`, `dup v1.8b`, `cmeq v0.8b`,
-- `cmlt v2.8b, #0`, `umaxv b3, v0.8b`, `fmov w8, s3`, `rbit x9, x8`, `clz x0, x9`, `ret`)
@[expose] def neonProbeAtom : CodeAtom :=
  { id := { unit := "p5_test.o", idx := 1 }
    align := 4
    bytes := wordsToBytes [
      0xfd400000#32, -- 0x00: ldr   d0, [x0]
      0x0e010c21#32, -- 0x04: dup   v1.8b, w1
      0x2e218c00#32, -- 0x08: cmeq  v0.8b, v0.8b, v1.8b
      0x0e20a802#32, -- 0x0c: cmlt  v2.8b, v0.8b, #0
      0x2e30a803#32, -- 0x10: umaxv b3, v0.8b
      0x1e260068#32, -- 0x14: fmov  w8, s3
      0xdac00109#32, -- 0x18: rbit  x9, x8
      0xdac01120#32, -- 0x1c: clz   x0, x9
      0xd65f03c0#32  -- 0x20: ret
    ] }

theorem test_p5_neon_probe_sym_block (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) :
    Reaches onExit (pl.atomAddr neonProbeAtom.id)
      (CodeAtomLoaded neonProbeAtom pl ∗
        regsOwn { rb0 with x1 := 0x2a#64 } ∗
        ptsToU64 rb0.x0 .discarded 0x0000002a_00000000#64)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved { rb0 with x1 := 0x2a#64 } rb'⌝ ∗
          regsOwn rb' ∗ ⌜rb'.x8 = 0xff#64⌝) := by
  sym_block
  sym_ret
  eval_simd_decide

/-! ## 2. `sym_block to`, `norm_regs`, Negative Immediates, `LDRSB`+`TBNZ`, & Paired `LDP`/`STP` -/

@[expose] def blockAndBranchAtom : CodeAtom :=
  { id := { unit := "p5_test.o", idx := 2 }
    align := 4
    bytes := wordsToBytes [
      0xa9400c02#32, -- 0x00: ldp   x2, x3, [x0]
      0x14000002#32, -- 0x04: b     0x0c
      0xd28013e2#32, -- 0x08: mov   x2, #159 (skipped)
      0xb4000061#32, -- 0x0c: cbz   x1, 0x18
      0xa9000803#32, -- 0x10: stp   x3, x2, [x0]
      0x8b030040#32, -- 0x14: add   x0, x2, x3
      0xd65f03c0#32  -- 0x18: ret
    ] }

theorem test_p5_sym_block_to_paired_ldp_stp_and_norm_regs
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (v0 v1 : BitVec 64) (hnz : ¬ ((rb0.x1 == 0#64) = true)) :
    Reaches onExit (pl.atomAddr blockAndBranchAtom.id)
      (CodeAtomLoaded blockAndBranchAtom pl ∗
        regsOwn { { rb0 with x4 := rb0.x4 + 0xffff_ffff_ffff_fff0#64 } with x5 := 7#64 } ∗
        ptsToU64 rb0.x0 .full v0 ∗ ptsToU64 (rb0.x0 + 8#64) .full v1)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          ptsToU64 rb0.x0 .full v1 ∗ ptsToU64 (rb0.x0 + 8#64) .full v0 ∗
          ⌜rb'.x0 = v0 + v1 ∧ rb'.x4 = rb0.x4 - 16#64 ∧ rb'.x5 = 7#64⌝) := by
  norm_regs
  sym_block to 0x0c
  sym_block
  sym_ret

-- Negative `#guard_msgs` test: `sym_block to 0x18` stops early at unresolved symbolic `cbz x1` at `0x0c`
/-- error: sym_block: stopped early at offset 0xc before reaching 0x18 -/
#guard_msgs (substring := true) in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (v0 v1 : BitVec 64) :
    Reaches onExit (pl.atomAddr blockAndBranchAtom.id)
      (CodeAtomLoaded blockAndBranchAtom pl ∗ regsOwn rb0 ∗
        ptsToU64 rb0.x0 .full v0 ∗ ptsToU64 (rb0.x0 + 8#64) .full v1)
      (fun _ => emp) := by
  sym_block to 0x18

@[expose] def ldrsbSignAtom : CodeAtom :=
  { id := { unit := "p5_test.o", idx := 3 }
    align := 4
    bytes := wordsToBytes [
      0x39c00008#32, -- 0x00: ldrsb w8, [x0]
      0x37f80068#32, -- 0x04: tbnz  w8, #31, 0x10
      0xd2800000#32, -- 0x08: mov   x0, #0
      0xd65f03c0#32, -- 0x0c: ret
      0xd2800020#32, -- 0x10: mov   x0, #1
      0xd65f03c0#32  -- 0x14: ret
    ] }

theorem test_p5_ldrsb_tbnz_sign_bit
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (b : BitVec 8) (tailBs : List (BitVec 8)) :
    Reaches onExit (pl.atomAddr ldrsbSignAtom.id)
      (CodeAtomLoaded ldrsbSignAtom pl ∗ regsOwn rb0 ∗ ptsTo rb0.x0 .discarded (b :: tailBs))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ ⌜rb'.x0 = if b.getLsbD 7 then 1#64 else 0#64⌝) := by
  sym_step
  sym_branch hsign
  · have _ : b.getLsbD 7 = true := hsign
    sym_block
    sym_ret
  · have _ : b.getLsbD 7 = false := hsign
    sym_block
    sym_ret

/-! ## 3. Struct Zipper, Upward/Downward Arrays, Stack Frames, & Invariant/Latch Framing -/

-- Positive test: `ptsTo_focus` / `reframe_wand_ac` / `ptsTo_unfocus` on a 24-byte 3-field struct
theorem test_p5_ptsTo_focus_unfocus_struct (base : BitVec 64)
    (w0 w1 w1' w2 : BitVec 64) (frame : SepProp) :
    (frame ∗ ptsTo base .full
      (Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ Arm64.leBytes64 w2))) ⊢
    ((ptsTo (base + 8#64) .full (Arm64.leBytes64 w1) -∗
      ptsTo (base + 8#64) .full (Arm64.leBytes64 w1')) -∗
     (ptsTo base .full
      (Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1' ++ Arm64.leBytes64 w2)) ∗ frame)) := by
  apply sepImp_intro
  ptsTo_focus (base + 8#64) 8
  reframe_wand_ac
  ptsTo_unfocus
  sep_perm

-- Negative `#guard_msgs` test: out-of-bounds `ptsTo_focus` leaves unsatisfiable `False` bound obligation
/-- error: unsolved goals -/
#guard_msgs (substring := true) in
example (base : BitVec 64) (w0 w1 : BitVec 64) :
    ptsTo base .full (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) ⊢ emp := by
  ptsTo_focus base 16 16

-- Positive test: downward-growing bucket array `PtsToU64PairArrayBelow` (`topPtr - 16 * (i + 1)`)
-- combined with paired `STP` store in `sym_block`!
@[expose] def downwardBucketWriteAtom : CodeAtom :=
  { id := { unit := "p5_test.o", idx := 4 }
    align := 4
    bytes := wordsToBytes [
      0x91000428#32, -- 0x00: add x8, x1, #1
      0xd37ced08#32, -- 0x04: lsl x8, x8, #4
      0xcb080009#32, -- 0x08: sub x9, x0, x8
      0xa9000d22#32, -- 0x0c: stp x2, x3, [x9]
      0xd65f03c0#32  -- 0x10: ret
    ] }

theorem test_p5_downward_array_focus_stp_unfocus
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (buckets : List (BitVec 64 × BitVec 64)) (i : Nat)
    (hi : i < buckets.length) (_hi_small : i < 1024)
    (hx1 : rb0.x1 = BitVec.ofNat 64 i) :
    Reaches onExit (pl.atomAddr downwardBucketWriteAtom.id)
      (CodeAtomLoaded downwardBucketWriteAtom pl ∗
        regsOwn rb0 ∗
        PtsToU64PairArrayBelow rb0.x0 .full buckets)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          PtsToU64PairArrayBelow rb0.x0 .full (buckets.set i (rb0.x2, rb0.x3))) := by
  norm_regs
  rw [hx1]
  ptsTo_array_focus i rb0.x0
  dsimp only [encodeU64Pair]
  have haddr :
      rb0.x0 - ((BitVec.ofNat 64 i + 1#64) <<< 4) =
        rb0.x0 - BitVec.ofNat 64 (16 * (i + 1)) := by
    refine congrArg (rb0.x0 - ·) ?_
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  sym_block to 0x0c
  rw [haddr]
  sym_block
  ptsTo_array_unfocus rb0.x0
  sym_ret

-- Negative `#guard_msgs` test: `ptsTo_array_focus` when no `PtsToArray` is present
/-- error: ptsTo_array_focus: no matching `PtsToArray` / `PtsToArrayBelow` / `PtsToArrayAt` found in spatial precondition -/
#guard_msgs (substring := true) in
example (p : BitVec 64) (v : BitVec 64) : ptsToU64 p .full v ⊢ emp := by
  ptsTo_array_focus 0 p

-- Positive test: `stack_frame split`, `CalleeSavedAt`, & `stack_frame join`
theorem test_p5_stack_frame_split_and_join (sp : BitVec 64) (x29 x30 vLocal : BitVec 64) :
    (ptsToUninit (sp - 32#64) 32 ∗
      ((ptsToUninit (sp - 32#64) 16 ∗ ptsToUninit ((sp - 32#64) + 16#64) 8) -∗
        (CalleeSavedAt (sp - 32#64) [x29, x30] ∗ ptsToU64 ((sp - 32#64) + 16#64) .full vLocal))) ⊢
      |==> ptsToUninit (sp - 32#64) 32 := by
  stack_frame split (sp - 32#64) [16, 8, 8]
  sep_apply (sepImp_mp
    (ptsToUninit (sp - 32#64) 16 ∗ ptsToUninit ((sp - 32#64) + 16#64) 8)
    (CalleeSavedAt (sp - 32#64) [x29, x30] ∗ ptsToU64 ((sp - 32#64) + 16#64) .full vLocal))
  stack_frame join
  sep_frame

-- Negative `#guard_msgs` test: `stack_frame split` exceeding `ptsToUninit` byte size
/-- error: unsolved goals -/
#guard_msgs (substring := true) in
example (sp : BitVec 64) : ptsToUninit sp 32 ⊢ emp := by
  stack_frame split sp [16, 24]

-- Positive test: `sym_open_inv`, `sym_bind_regs`, `sym_frame_keep`, `sym_latch_regs`, & `sym_pack_post`
def WidgetInv (hdrPtr : BitVec 64) (logicalLen : Nat) : SepProp :=
  ∃ₛ (dataPtr : BitVec 64) (cap : Nat) (headWord : BitVec 64),
    ⌜0 < cap ∧ logicalLen ≤ cap ∧ cap ≤ 4096⌝ ∗
    ptsToU64 hdrPtr .full dataPtr ∗
    ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 dataPtr .full headWord

@[expose] def widgetReadHeadAtom : CodeAtom :=
  { id := { unit := "p5_test.o", idx := 5 }
    align := 4
    bytes := wordsToBytes [
      0xf9400008#32, -- 0x00: ldr x8, [x0]
      0xf9400100#32, -- 0x04: ldr x0, [x8]
      0xd65f03c0#32  -- 0x08: ret
    ] }

@[expose] def widgetReadHeadSpec (n : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb => WidgetInv rb.x0 n
  post := fun rb _ => WidgetInv rb.x0 n ∗ ⌜n ≤ 4096⌝

theorem test_p5_open_inv_bind_regs_pack_post
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr widgetReadHeadAtom.id)
      (CodeAtomLoaded widgetReadHeadAtom pl)
      (widgetReadHeadSpec n) := by
  sym_open_inv WidgetInv as ⟨dataPtr, cap, headWord, hpos, hle, hmax⟩
  sym_block to 0x08
  sym_bind_regs rbAfterLoad
  sym_step
  sym_pack_post WidgetInv [dataPtr, cap, headWord]

-- Negative `#guard_msgs` tests for `sym_open_inv` and `sym_latch_regs`
/-- error: Unknown constant `NonExistentInv` -/
#guard_msgs (substring := true) in
example (P : SepProp) : P ⊢ P := by
  sym_open_inv NonExistentInv

/-- error: unknown register `x99` -/
#guard_msgs (substring := true) in
example (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (rb : MachineRegs) :
    Reaches onExit pc (regsOwn rb) (fun _ => emp) := by
  sym_latch_regs [x99]

/-! ## 4. AAPCS64 `x8` `sret` + `sym_call`, `.rodata` `.abs64` Vtable Auto-Load, & `#derive_fn_specs` -/

-- 4A. Callee writing 24-byte struct via `x8` (`AbiSpec.sretBytes`) + Caller carving stack `sret` slot
@[expose] def sretCalleeAtom : CodeAtom :=
  { id := { unit := "p5_test.o", idx := 6 }
    align := 4
    bytes := wordsToBytes [
      0xa9000500#32, -- 0x00: stp x0, x1, [x8]
      0xf9000902#32, -- 0x04: str x2, [x8, #16]
      0xd65f03c0#32  -- 0x08: ret
    ] }

@[expose] def sretTripleSpec : AbiSpec :=
  AbiSpec.sretBytes 0 24
    (fun _ => emp)
    (fun rb _ => (Arm64.leBytes64 rb.x0 ++ Arm64.leBytes64 rb.x1) ++ Arm64.leBytes64 rb.x2)

theorem test_p5_sret_callee_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr sretCalleeAtom.id)
      (CodeAtomLoaded sretCalleeAtom pl) sretTripleSpec := by
  apply AbiCallOk.of_sretBytes_exact_stack
  intro rb _hsp
  stack_frame split rb.x8 [16, 8]
  sym_block
  have hmerge :
      (ptsTo rb.x8 .full (Arm64.leBytes64 rb.x0 ++ Arm64.leBytes64 rb.x1) ∗
        ptsTo (rb.x8 + 16#64) .full (Arm64.leBytes64 rb.x2)) =
      ptsTo rb.x8 .full
        ((Arm64.leBytes64 rb.x0 ++ Arm64.leBytes64 rb.x1) ++ Arm64.leBytes64 rb.x2) := by
    have hlen : (Arm64.leBytes64 rb.x0 ++ Arm64.leBytes64 rb.x1).length = 16 := by simp
    have h2 : (Arm64.leBytes64 rb.x0 ++ Arm64.leBytes64 rb.x1).length +
        (Arm64.leBytes64 rb.x2).length ≤ 2 ^ 64 := by simp
    rw [ptsTo_append h2, hlen]
  sep_rw [hmerge]
  sym_ret

#derive_fn_specs sym "__test_p5_make_triple" from test_p5_sret_callee_atom_ok as test_p5_make_triple_sym_ok

@[expose] def sretCallerAtom : CodeAtom :=
  { id := { unit := "p5_test.o", idx := 7 }
    align := 4
    bytes := wordsToBytes [
      0xd100c3ff#32, -- 0x00: sub sp, sp, #48
      0xf90003fe#32, -- 0x04: str x30, [sp]
      0x910043e8#32, -- 0x08: add x8, sp, #16
      0x94000000#32, -- 0x0c: bl  __test_p5_make_triple
      0xf94013e0#32, -- 0x10: ldr x0, [sp, #32]  (3rd field `rb.x2` at `x8 + 16`!)
      0xf94003fe#32, -- 0x14: ldr x30, [sp]
      0x9100c3ff#32, -- 0x18: add sp, sp, #48
      0xd65f03c0#32  -- 0x1c: ret
    ]
    relocs := [
      { offset := 0x0c, kind := .call26, target := .sym "__test_p5_make_triple" false, addend := 0 }
    ] }

theorem test_p5_sret_caller_roundtrip
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym : pl.symAddr "__test_p5_make_triple" = pl.atomAddr sretCalleeAtom.id)
    (hven : pl.veneerAt sretCallerAtom.id 0x0c = none) :
    AbiCallOk onExit (pl.atomAddr sretCallerAtom.id)
      (CodeAtomLoaded sretCallerAtom pl ∗ CodeAtomLoaded sretCalleeAtom pl)
      { stackNeed := 64
        pre := fun _ => emp
        post := fun rb rb' => ⌜rb'.x0 = rb.x2⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only
  sym_stack_alloc 48
  stack_frame split (rb.sp - 48#64) [16, 24, 8]
  sym_block to 0x0c
  sym_call
  sym_block
  stack_frame join (rb.sp - 48#64)
  sym_stack_free
  sym_ret

-- 4B. Reflective `.rodata` `.abs64` Vtable Auto-Load inside `sym_block`
@[expose] def widgetVtableDataAtom : ObjDataAtom :=
  { id := { unit := "p5_test.o", idx := 8 }
    kind := .dataRelRo
    align := 8
    size := 24
    bytes := [0x18#8, 0x00#8, 0x00#8, 0x00#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8] ++
             List.replicate 16 0#8
    relocs := [
      { offset := 8,  kind := .abs64, target := .sym "__test_p5_drop_fn" false, addend := 0 },
      { offset := 16, kind := .abs64, target := .sym "__test_p5_clone_fn" false, addend := 0 }
    ] }

@[expose] def vtableLoadCodeAtom : CodeAtom :=
  { id := { unit := "p5_test.o", idx := 9 }
    align := 4
    bytes := wordsToBytes [
      0xf9400400#32, -- 0x00: ldr x0, [x0, #8]
      0xd65f03c0#32  -- 0x04: ret
    ] }

-- `sym_block` automatically resolves `ldr x0, [x0, #8]` from `RODataAtomLoaded widgetVtableDataAtom pl`!
theorem test_p5_vtable_auto_load_sym_block
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (hx0 : rb0.x0 = pl.atomAddr widgetVtableDataAtom.id) :
    Reaches onExit (pl.atomAddr vtableLoadCodeAtom.id)
      ((CodeAtomLoaded vtableLoadCodeAtom pl ∗ RODataAtomLoaded widgetVtableDataAtom pl) ∗
        regsOwn rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ ⌜rb'.x0 = pl.symAddr "__test_p5_drop_fn"⌝) := by
  norm_regs
  rw [hx0]
  sym_block
  sym_ret

-- Negative `#guard_msgs` test: overlapping `.abs64` relocations fail `checkRODataRelocs`
@[expose] def overlappingRelocsAtom : ObjDataAtom :=
  { id := { unit := "p5_test.o", idx := 10 }
    kind := .dataRelRo
    align := 8
    size := 16
    bytes := List.replicate 16 0#8
    relocs := [
      { offset := 0, kind := .abs64, target := .sym "__a" false, addend := 0 },
      { offset := 4, kind := .abs64, target := .sym "__b" false, addend := 0 }
    ] }

/--
error: Tactic `decide` proved that the proposition
  checkRODataRelocs overlappingRelocsAtom = true
is false
-/
#guard_msgs in
example : checkRODataRelocs overlappingRelocsAtom = true := by
  decide

-- 4C. `#derive_fn_specs alias` positive test + `#guard_msgs` negative rejection on 2-instruction atom
@[expose] def sretTrampolineAtom : CodeAtom :=
  { id := { unit := "p5_test.o", idx := 11 }
    align := 4
    bytes := wordsToBytes [0x14000000#32] -- b __test_p5_make_triple
    relocs := [
      { offset := 0, kind := .jump26, target := .sym "__test_p5_make_triple" false, addend := 0 }
    ] }

#derive_fn_specs alias "__test_p5_make_triple_alias" atom sretTrampolineAtom as test_p5_make_triple_alias

theorem test_p5_derived_alias_sym_ok_usable
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_alias : pl.symAddr "__test_p5_make_triple_alias" = pl.atomAddr sretTrampolineAtom.id)
    (hven : pl.veneerAt sretTrampolineAtom.id 0 = none)
    (hsym_impl : pl.symAddr "__test_p5_make_triple" = pl.atomAddr sretCalleeAtom.id) :
    AbiCallOk onExit (pl.symAddr "__test_p5_make_triple_alias")
      (CodeAtomLoaded sretTrampolineAtom pl ∗ CodeAtomLoaded sretCalleeAtom pl)
      sretTripleSpec :=
  test_p5_make_triple_alias_sym_ok hsym_alias hven hsym_impl

/-- error: `#derive_fn_specs alias`: atom `vtableLoadCodeAtom` has empty or unreduced `relocs` (expected single `.jump26` at offset 0) -/
#guard_msgs (substring := true) in
#derive_fn_specs alias "__test_p5_bad_alias" atom vtableLoadCodeAtom as test_p5_bad_alias

-- 4D. `VaGranularity` (`vaSlotsAt` / `vmaTokenAt`) `sep_cancel` positive + `#guard_msgs` negative test
theorem test_sep_cancel_vaSlotsAt_gib2 (P Q : SepProp) (addr : BitVec 64) (sz : Nat)
    (h : P ⊢ Q) :
    vaSlotsAt .gib2 4 ∗ P ∗ vmaTokenAt .gib2 addr sz ⊢
      vmaTokenAt .gib2 addr sz ∗ vaSlotsAt .gib2 4 ∗ Q := by
  sep_cancel
  exact h

/-- error: unsolved goals -/
#guard_msgs (substring := true) in
example : vaSlotsAt .gib2 2 ⊢ vaSlotsAt .gib64 2 := by
  sep_cancel

theorem test_sep_cancel_vaSlotsAt_mib64_mib256 (P Q : SepProp) (addr : BitVec 64) (sz : Nat)
    (h : P ⊢ Q) :
    vaSlotsAt .mib64 4 ∗ P ∗ vmaTokenAt .mib256 addr sz ⊢
      vmaTokenAt .mib256 addr sz ∗ vaSlotsAt .mib64 4 ∗ Q := by
  sep_cancel
  exact h

theorem test_vaSlotsAt_mib64_le_numSlots (k : Nat) :
    vaSlotsAt .mib64 k ⊢ ⌜k ≤ 4194300⌝ :=
  vaSlotsAt_le_numSlots .mib64 k

theorem test_vaSlotsAt_mib256_le_numSlots (k : Nat) :
    vaSlotsAt .mib256 k ⊢ ⌜k ≤ 1048572⌝ :=
  vaSlotsAt_le_numSlots .mib256 k

theorem test_vaSlotsAt_mib512_le_numSlots (k : Nat) :
    vaSlotsAt .mib512 k ⊢ ⌜k ≤ 524284⌝ :=
  vaSlotsAt_le_numSlots .mib512 k

theorem test_sep_cancel_vaSlotsAt_mib512 (P Q : SepProp) (addr : BitVec 64) (sz : Nat)
    (h : P ⊢ Q) :
    vaSlotsAt .mib512 4 ∗ P ∗ vmaTokenAt .mib512 addr sz ⊢
      vmaTokenAt .mib512 addr sz ∗ vaSlotsAt .mib512 4 ∗ Q := by
  sep_cancel
  exact h

theorem test_vaSlotsAt_mib512_mib256_disjoint :
    (vaSlotsAt .mib512 1 ∗ vaSlotsAt .mib256 2) ⊢ ⌜False⌝ :=
  vaSlotsAt_disjoint (by decide) (by decide) (by decide)

theorem test_vaSlotsAt_mib64_mib256_disjoint :
    (vaSlotsAt .mib64 1 ∗ vaSlotsAt .mib256 2) ⊢ ⌜False⌝ :=
  vaSlotsAt_disjoint (by decide) (by decide) (by decide)

/-- error: unsolved goals -/
#guard_msgs (substring := true) in
example : vaSlotsAt .mib64 2 ⊢ vaSlotsAt .mib256 2 := by
  sep_cancel

/-- error: unsolved goals -/
#guard_msgs (substring := true) in
example : vaSlotsAt .mib512 2 ⊢ vaSlotsAt .mib256 2 := by
  sep_cancel

theorem test_vaSlotsAt_gib1_le_numSlots (k : Nat) :
    vaSlotsAt .gib1 k ⊢ ⌜k ≤ 262140⌝ :=
  vaSlotsAt_le_numSlots .gib1 k

theorem test_sep_cancel_vaSlotsAt_gib1 (P Q : SepProp) (addr : BitVec 64) (sz : Nat)
    (h : P ⊢ Q) :
    vaSlotsAt .gib1 4 ∗ P ∗ vmaTokenAt .gib1 addr sz ⊢
      vmaTokenAt .gib1 addr sz ∗ vaSlotsAt .gib1 4 ∗ Q := by
  sep_cancel
  exact h

theorem test_vaSlotsAt_gib1_gib2_disjoint :
    (vaSlotsAt .gib1 1 ∗ vaSlotsAt .gib2 2) ⊢ ⌜False⌝ :=
  vaSlotsAt_disjoint (by decide) (by decide) (by decide)

/-- error: unsolved goals -/
#guard_msgs (substring := true) in
example : vaSlotsAt .gib1 2 ⊢ vaSlotsAt .gib2 2 := by
  sep_cancel

end AtomSep.Testing.P5

end
