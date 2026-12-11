/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.MonadicBridge
public import ProofLib.VDec.Transfer.Imperative
public import ProofLib.VDec.High.Lens
public import ProofLib.VDec.High.Control
import ProofLib.VDec.Lift.FnCert
import ProofLib.Sep.Tactics

/-!
# Kernel Verification of Synthesized Loop Invariants (`VDec.Testing.InvSynth`)

End-to-end Lean 4 kernel verification that synthesized Houdini loop invariants and decreasing
termination measures on 3 real compiled `-O2` mutating C loops are genuinely kernel-inductive,
discharge termination + memory safety + functional correctness via `VDec.High.whileFuel_inv` and
`VDec.Transfer.whileStepM_ok`, and compose with real compiled AArch64 `CodeAtom`s
(`checkFnDecompiled ... = true` by `decide +kernel`) to `AtomSep.AbiCallOk` under strictly
standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Loop 1 — In-Place Mutating Array Transform (`scale_inplace`)**:
   - Synthesized invariant:
     `k = k0 ∧ (dst - dst0) % 8#64 = 0#64 ∧ dst0 ≤ dst ∧ n ≤ n0 ∧ dst + 8#64 * n = dst0 + 8#64 * n0`
   - Synthesized measure: `n.toNat`.
   - Proves `scaleInplace_inv_init`, `scaleInplace_inv_step`, `scaleInplace_whileFuel_terminates`,
     `scaleInplace_whileStepM_ok`, and `scale_inplace_synthInv_abiCallOk`.
2. **Loop 2 — Two-Pointer Mutating Copy Loop (`copy_u64`)**:
   - Synthesized invariant:
     `(src - src0) % 8#64 = 0#64 ∧ (dst - dst0) % 8#64 = 0#64 ∧ src0 ≤ src ∧ n ≤ n0 ∧ dst0 ≤ dst ∧
      src + 8#64 * n = src0 + 8#64 * n0 ∧ src - src0 = dst - dst0 ∧ dst + 8#64 * n = dst0 + 8#64 * n0`
   - Synthesized measure: `n.toNat`.
   - Proves `copyU64_inv_init`, `copyU64_inv_step`, `copyU64_whileFuel_terminates`,
     `copyU64_whileStepM_ok`, and `copy_u64_synthInv_abiCallOk`.
3. **Loop 3 — Struct-Field-Preserving Mutating Loop (`accum_counter`)**:
   - `WidgetCounter` (`sum@0:u64`, `tag@8:u64`) via `StructSchema` + `FieldLens` + `StructCodec`.
   - Synthesized invariant:
     `ctr = ctr0 ∧ readFieldRW WidgetCounter.tagLens ro rw ctr =
      readFieldRW WidgetCounter.tagLens ro rw0 ctr0 ∧
      (arr - arr0) % 8#64 = 0#64 ∧ arr0 ≤ arr ∧ n ≤ n0 ∧ arr + 8#64 * n = arr0 + 8#64 * n0`
   - Synthesized measure: `n.toNat`.
   - Proves `accumCounter_inv_init`, `accumCounter_inv_step` (via
     `readFieldRW_writeFieldRW_of_schema_ne`), `accumCounter_whileFuel_terminates`,
     `accumCounter_whileStepM_ok`, and `accum_counter_synthInv_abiCallOk`.
-/

public section

set_option autoImplicit false

namespace VDec.Testing.InvSynth

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract VDec.High
open VDec.Transfer

/-! ## Shared Pure Arithmetic & Memory Helpers -/

private abbrev invSynthCalleeSymLocs : List (Loc × SymVal) :=
  [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
   (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
   (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
   (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
   (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
   (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]

private theorem condHolds_ne_subPState_one (x : BitVec 64) :
    Arm64.ConditionHolds .NE (subPState x 1#64) = !(x == 1#64) := by
  simp [Arm64.ConditionHolds, subPState_z]

/-- Read the `j`-th little-endian 64-bit word from a raw byte buffer. -/
@[expose] def u64At (bs : List (BitVec 8)) (j : Nat) : BitVec 64 :=
  Arm64.word64OfBytesLE (AtomSep.Pure.readSlice bs (8 * j) 8) 0

/-- Pure functional reference sum of `count` consecutive 64-bit little-endian words starting at
    word index `start`. -/
@[expose] def sumU64Slice (bs : List (BitVec 8)) : Nat → Nat → BitVec 64
  | _, 0 => 0#64
  | start, k + 1 => u64At bs start + sumU64Slice bs (start + 1) k

/-- Core no-wrap arithmetic projection for an 8-byte-strided pointer `cur` coupled to a countdown
    `n` via the affine invariant `cur + 8 * n = base0 + 8 * n0`. -/
private theorem affine_ptr_nat {base0 cur n0 n : BitVec 64}
    (hnoWrap : base0.toNat + 8 * n0.toNat < 2 ^ 64)
    (hle_ptr : base0 ≤ cur) (hle_n : n ≤ n0)
    (haff : cur + 8#64 * n = base0 + 8#64 * n0) :
    cur.toNat + 8 * n.toNat = base0.toNat + 8 * n0.toNat ∧
    (cur - base0).toNat = 8 * (n0.toNat - n.toNat) ∧
    cur = base0 + BitVec.ofNat 64 (8 * (n0.toNat - n.toNat)) := by
  have hcurLt : cur.toNat < 2 ^ 64 := cur.isLt
  have hle_ptrN : base0.toNat ≤ cur.toNat := BitVec.le_def.mp hle_ptr
  have hle_nN : n.toNat ≤ n0.toNat := BitVec.le_def.mp hle_n
  have htoNat := congrArg BitVec.toNat haff
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at htoNat
  have h8mod : 8 % 2 ^ 64 = 8 := by decide
  rw [h8mod] at htoNat
  have h8n : (8 * n.toNat) % 2 ^ 64 = 8 * n.toNat := Nat.mod_eq_of_lt (by omega)
  have h8n0 : (8 * n0.toNat) % 2 ^ 64 = 8 * n0.toNat := Nat.mod_eq_of_lt (by omega)
  have hrhs : (base0.toNat + 8 * n0.toNat) % 2 ^ 64 = base0.toNat + 8 * n0.toNat :=
    Nat.mod_eq_of_lt hnoWrap
  rw [h8n, h8n0, hrhs] at htoNat
  have hsum : cur.toNat + 8 * n.toNat = base0.toNat + 8 * n0.toNat := by
    by_cases hlt : cur.toNat + 8 * n.toNat < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hlt] at htoNat; exact htoNat
    · have hlt2 : cur.toNat + 8 * n.toNat - 2 ^ 64 < 2 ^ 64 := by omega
      have hmod : (cur.toNat + 8 * n.toNat) % 2 ^ 64 = cur.toNat + 8 * n.toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
      rw [hmod] at htoNat
      omega
  have hdiff : (cur - base0).toNat = 8 * (n0.toNat - n.toNat) := by
    rw [BitVec.toNat_sub_of_le hle_ptr]; omega
  have hcurEq : cur = base0 + BitVec.ofNat 64 (8 * (n0.toNat - n.toNat)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨hsum, hdiff, hcurEq⟩

/-- One-step inductive preservation for an 8-byte-strided pointer + countdown pair under
    `base0.toNat + 8 * n0.toNat < 2 ^ 64` and `n ≠ 0#64`. -/
private theorem affine_ptr_step {base0 cur n0 n : BitVec 64}
    (hnoWrap : base0.toNat + 8 * n0.toNat < 2 ^ 64)
    (hle_ptr : base0 ≤ cur) (hle_n : n ≤ n0)
    (haff : cur + 8#64 * n = base0 + 8#64 * n0)
    (hn : n ≠ 0#64) :
    ((cur + 8#64) - base0) % 8#64 = 0#64 ∧
    base0 ≤ cur + 8#64 ∧
    n - 1#64 ≤ n0 ∧
    (cur + 8#64) + 8#64 * (n - 1#64) = base0 + 8#64 * n0 ∧
    (n - 1#64).toNat < n.toNat ∧
    (n - 1#64).toNat = n.toNat - 1 := by
  have ⟨hsum, _, _⟩ := affine_ptr_nat hnoWrap hle_ptr hle_n haff
  have hle_ptrN : base0.toNat ≤ cur.toNat := BitVec.le_def.mp hle_ptr
  have hle_nN : n.toNat ≤ n0.toNat := BitVec.le_def.mp hle_n
  have hnPos : 0 < n.toNat :=
    Nat.pos_of_ne_zero fun h0 => hn (BitVec.eq_of_toNat_eq (by simp [h0]))
  have h1le : 1#64 ≤ n := BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat]; omega)
  have hsubNat : (n - 1#64).toNat = n.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le h1le]; rfl
  have hcur8Nat : (cur + 8#64).toNat = cur.toNat + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h8 : 8 % 2 ^ 64 = 8 := by decide
    rw [h8, Nat.mod_eq_of_lt (by omega)]
  have hle_ptr' : base0 ≤ cur + 8#64 := BitVec.le_def.mpr (by omega)
  have hmod' : ((cur + 8#64) - base0) % 8#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_sub_of_le hle_ptr', hcur8Nat]
    simp only [BitVec.toNat_ofNat]
    have h8 : 8 % 2 ^ 64 = 8 := by decide
    rw [h8]
    have hmul : cur.toNat + 8 - base0.toNat = 8 * (n0.toNat - n.toNat + 1) := by omega
    rw [hmul, Nat.mul_mod_right]
  have hle_n' : n - 1#64 ≤ n0 := BitVec.le_def.mpr (by omega)
  have haff' : (cur + 8#64) + 8#64 * (n - 1#64) = base0 + 8#64 * n0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, hcur8Nat, hsubNat, BitVec.toNat_ofNat]
    have h8 : 8 % 2 ^ 64 = 8 := by decide
    rw [h8]
    have h1 : (8 * (n.toNat - 1)) % 2 ^ 64 = 8 * (n.toNat - 1) := Nat.mod_eq_of_lt (by omega)
    have h2 : (8 * n0.toNat) % 2 ^ 64 = 8 * n0.toNat := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hnoWrap]
    omega
  exact ⟨hmod', hle_ptr', hle_n', haff', by omega, hsubNat⟩

private theorem readElem64_to_readStateMem (ro : List ReadRegion) (base : BitVec 64)
    (obs : List (Option (BitVec 8))) (rest : List RWRegion) (i : Nat) (v : BitVec 64)
    (hi : 8 * i + 8 ≤ obs.length) (hoff : 8 * i < 2 ^ 64)
    (hval : readElem64 obs i = some v) :
    ∃ bs, readStateMem ro ((base, obs) :: rest) (base + BitVec.ofNat 64 (8 * i)) .X64 = some bs ∧
      Arm64.word64OfBytesLE bs 0 = v := by
  have hsub : (base + BitVec.ofNat 64 (8 * i) - base).toNat = 8 * i := by
    rw [show base + BitVec.ofNat 64 (8 * i) - base = BitVec.ofNat 64 (8 * i) by bv_omega,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff]
  dsimp only [readElem64, readOptField, FieldLens.u64] at hval
  cases hbytes : readOptBytes (readOptSlice obs (8 * i) 8) with
  | none => simp [hbytes] at hval
  | some bs =>
    simp only [hbytes, Arm64.MemWidth.bytes, hi, decide_true, ↓reduceIte, Option.map_some] at hval
    injection hval with hval
    refine ⟨bs, ?_, hval⟩
    simp only [readStateMem, readRWRegions, hsub, Arm64.MemWidth.bytes, hi, decide_true,
      ↓reduceIte, hbytes]

private theorem readStateMem_ro_disjoint_rw
    (roBase rwBase : BitVec 64) (dq : Dfrac) (roBytes : List (BitVec 8))
    (obs : List (Option (BitVec 8))) (i : Nat)
    (hi : 8 * i + 8 ≤ roBytes.length)
    (hroWrap : roBase.toNat + roBytes.length < 2 ^ 64)
    (hrwWrap : rwBase.toNat + obs.length < 2 ^ 64)
    (hdisj : rwBase.toNat + obs.length ≤ roBase.toNat ∨ roBase.toNat + roBytes.length ≤ rwBase.toNat) :
    readStateMem (sepRegionsToMem [(roBase, dq, roBytes)]) [(rwBase, obs)]
      (roBase + BitVec.ofNat 64 (8 * i)) .X64 =
      some (AtomSep.Pure.readSlice roBytes (8 * i) 8) := by
  let addr := roBase + BitVec.ofNat 64 (8 * i)
  have haddrNat : addr.toNat = roBase.toNat + 8 * i := by
    dsimp only [addr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hmiss : ¬ ((addr - rwBase).toNat + 8 ≤ obs.length) := by
    by_cases hle : rwBase ≤ addr
    · have hleN : rwBase.toNat ≤ addr.toNat := BitVec.le_def.mp hle
      rw [BitVec.toNat_sub_of_le hle]
      rcases hdisj with h1 | h2 <;> omega
    · have hltN : addr.toNat < rwBase.toNat := BitVec.not_le.mp hle
      have hsub : (addr - rwBase).toNat = 2 ^ 64 + addr.toNat - rwBase.toNat := by
        rw [BitVec.toNat_sub]
        have hlt2 : 2 ^ 64 - rwBase.toNat + addr.toNat < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        omega
      omega
  have hoff : (addr - roBase).toNat = 8 * i := by
    have hsub : addr - roBase = BitVec.ofNat 64 (8 * i) := by dsimp only [addr]; bv_omega
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change readStateMem (sepRegionsToMem [(roBase, dq, roBytes)]) [(rwBase, obs)] addr .X64 =
      some (AtomSep.Pure.readSlice roBytes (8 * i) 8)
  simp only [readStateMem, readRWRegions, Arm64.MemWidth.bytes, hmiss, decide_false,
    Bool.false_eq_true, ↓reduceIte, sepRegionsToMem, List.map_cons, List.map_nil,
    readMemRegions, hoff, hi, decide_true]

/-! ## Loop 1: In-Place Mutating Array Transform (`scale_inplace`) -/

section Loop1

/-- Compiled `zig cc -target aarch64-linux-musl -O2 -fno-vectorize -fno-unroll-loops` binary for
    `void scale_inplace(uint64_t *dst, uint64_t n, uint64_t k)` (7 AArch64 instructions). -/
@[expose] def scale_inplaceAtom : CodeAtom := {
  id := ⟨"inv_synth", 1⟩
  debugName := "scale_inplace"
  align := 4
  bytes := [
    0xc1#8, 0x00#8, 0x00#8, 0xb4#8,
    0x08#8, 0x00#8, 0x40#8, 0xf9#8,
    0x21#8, 0x04#8, 0x00#8, 0xf1#8,
    0x08#8, 0x7d#8, 0x02#8, 0x9b#8,
    0x08#8, 0x84#8, 0x00#8, 0xf8#8,
    0x81#8, 0xff#8, 0xff#8, 0x54#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

private def scale_inplace_blkBytes_0 : List (BitVec 8) :=
  [0xc1#8, 0x00#8, 0x00#8, 0xb4#8]

private def scale_inplace_blk_0 : FnMachBlock :=
  { startOff := 0, insts := [],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x18#64 } }

private def scale_inplace_blkBytes_1 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x40#8, 0xf9#8, 0x21#8, 0x04#8, 0x00#8, 0xf1#8,
   0x08#8, 0x7d#8, 0x02#8, 0x9b#8, 0x08#8, 0x84#8, 0x00#8, 0xf8#8,
   0x81#8, 0xff#8, 0xff#8, 0x54#8]

private def scale_inplace_blk_1 : FnMachBlock :=
  { startOff := 4,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .addSubImm .W64 .SUBS (.gpr 1#5) (.gpr 1#5) 1#12 false },
      { inst := .dataProc3 .W64 .MADD (.gpr 8#5) (.gpr 8#5) (.gpr 2#5) (.xzr) },
      { inst := .str .X64 (.gpr 8#5) (.PostIndex (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff0#64 } }

private def scale_inplace_blkBytes_2 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def scale_inplace_blk_2 : FnMachBlock :=
  { startOff := 24, insts := [], term := some { inst := .ret (.gpr 30#5) } }

private def scale_inplaceMachCFG : FnMachCFG :=
  { entry := 0, symSigs := [],
    blocks := [scale_inplace_blk_0, scale_inplace_blk_1, scale_inplace_blk_2] }

private def scale_inplaceHints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0, symLocs := invSynthCalleeSymLocs,
        ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := invSynthCalleeSymLocs,
        ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := invSynthCalleeSymLocs, ssaLocs := [], hasFlags := false }
    ],
    retRegs := [] }

private def scale_inplace_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64], ops := [],
    term := .condBr (.eqZero64 1) 2 [] 1 [2, 1, 0] }

private def scale_inplace_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .load .X64 false true 2,
      .pure (.const64 0x1#64) [],
      .pure .sub64 [3, 0],
      .pure .subFlags64 [4, 1],
      .pure .mul64 [3, 4],
      .pure (.const64 0x8#64) [],
      .pure .add64 [8, 0],
      .store .X64 9 2
    ],
    term := .condBr (.flags .NE 3) 1 [0, 4, 7] 2 [] }

private def scale_inplace_ir_2 : BasicBlock :=
  { params := [], ops := [], term := .ret [] }

private def scale_inplaceIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64], retTys := [], allocas := [],
    blocks := [scale_inplace_ir_0, scale_inplace_ir_1, scale_inplace_ir_2] }

private def scale_inplaceBlockOffs : List Nat := [0, 4, 24]
private def scale_inplaceChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], scale_inplace_blkBytes_0), ([], scale_inplace_blkBytes_1), ([], scale_inplace_blkBytes_2)]

private theorem scale_inplace_meta_ok :
    checkFnCertMeta scale_inplaceAtom scale_inplaceMachCFG scale_inplaceHints scale_inplaceIR
      scale_inplaceChunks [] scale_inplaceBlockOffs = true := by decide +kernel
private theorem scale_inplace_b0m :
    checkFnMachBlockBytes scale_inplaceAtom.relocs scale_inplace_blkBytes_0 scale_inplace_blk_0 = true := by decide +kernel
private theorem scale_inplace_b0l :
    (liftFnBlockFast scale_inplaceBlockOffs scale_inplaceHints 0 scale_inplace_blk_0 == some scale_inplace_ir_0) = true := by decide +kernel
private theorem scale_inplace_b1m :
    checkFnMachBlockBytes scale_inplaceAtom.relocs scale_inplace_blkBytes_1 scale_inplace_blk_1 = true := by decide +kernel
private theorem scale_inplace_b1l :
    (liftFnBlockFast scale_inplaceBlockOffs scale_inplaceHints 1 scale_inplace_blk_1 == some scale_inplace_ir_1) = true := by decide +kernel
private theorem scale_inplace_b2m :
    checkFnMachBlockBytes scale_inplaceAtom.relocs scale_inplace_blkBytes_2 scale_inplace_blk_2 = true := by decide +kernel
private theorem scale_inplace_b2l :
    (liftFnBlockFast scale_inplaceBlockOffs scale_inplaceHints 2 scale_inplace_blk_2 == some scale_inplace_ir_2) = true := by decide +kernel

private theorem scale_inplace_decompiled :
    checkFnDecompiled scale_inplaceAtom scale_inplaceMachCFG scale_inplaceHints scale_inplaceIR = true :=
  checkFnDecompiled_of_perBlock scale_inplaceChunks [] scale_inplaceBlockOffs scale_inplace_meta_ok
    (.cons scale_inplace_b0m (.cons scale_inplace_b1m (.cons scale_inplace_b2m .nil)))
    (.cons scale_inplace_b0l (.cons scale_inplace_b1l (.cons scale_inplace_b2l .nil)))

private theorem scale_inplace_all64 : scale_inplaceHints.allBlockIn64 = true := by decide +kernel

/-- Verbatim synthesized Houdini invariant for `scale_inplace(dst, n, k)`. -/
@[expose] def scaleInplaceSynthInv (dst0 n0 k0 dst n k : BitVec 64) : Prop :=
  k = k0 ∧ (dst - dst0) % 8#64 = 0#64 ∧ dst0 ≤ dst ∧ n ≤ n0 ∧
    dst + 8#64 * n = dst0 + 8#64 * n0

/-- Synthesized decreasing termination measure for `scale_inplace`. -/
@[expose] def scaleInplaceMeas (st : BitVec 64 × BitVec 64 × BitVec 64) : Nat :=
  st.2.1.toNat

/-- Base-case initiation of the synthesized Houdini invariant for `scale_inplace`. -/
theorem scaleInplace_inv_init (dst0 n0 k0 : BitVec 64) :
    scaleInplaceSynthInv dst0 n0 k0 dst0 n0 k0 := by
  refine ⟨rfl, ?_, BitVec.le_refl _, BitVec.le_refl _, rfl⟩
  simp

/-- Inductive step and measure decrease of the synthesized Houdini invariant for `scale_inplace`. -/
theorem scaleInplace_inv_step {dst0 n0 k0 dst n k : BitVec 64}
    (hnoWrap : dst0.toNat + 8 * n0.toNat < 2 ^ 64)
    (hinv : scaleInplaceSynthInv dst0 n0 k0 dst n k)
    (hn : n ≠ 0#64) :
    scaleInplaceSynthInv dst0 n0 k0 (dst + 8#64) (n - 1#64) k ∧
    scaleInplaceMeas (dst + 8#64, n - 1#64, k) < scaleInplaceMeas (dst, n, k) := by
  rcases hinv with ⟨hk, _, hle_dst, hle_n, haff⟩
  have ⟨hmod', hle_dst', hle_n', haff', hlt, _⟩ :=
    affine_ptr_step hnoWrap hle_dst hle_n haff hn
  exact ⟨⟨hk, hmod', hle_dst', hle_n', haff'⟩, hlt⟩

/-- Pure `whileFuel` termination & postcondition proved directly via `VDec.High.whileFuel_inv`
    using the synthesized Houdini invariant and measure `n.toNat`. -/
theorem scaleInplace_whileFuel_terminates (dst0 n0 k0 : BitVec 64)
    (hnoWrap : dst0.toNat + 8 * n0.toNat < 2 ^ 64) :
    ∃ s',
      VDec.High.whileFuel
        (fun st : BitVec 64 × BitVec 64 × BitVec 64 => !(st.2.1 == 0#64))
        (fun st => some (st.1 + 8#64, st.2.1 - 1#64, st.2.2))
        (n0.toNat + 1) (dst0, n0, k0) = some s' ∧
      scaleInplaceSynthInv dst0 n0 k0 s'.1 s'.2.1 s'.2.2 ∧
      s'.2.1 = 0#64 := by
  obtain ⟨s', hrun, hinv', hcond⟩ :=
    VDec.High.whileFuel_inv
      (fun st : BitVec 64 × BitVec 64 × BitVec 64 => !(st.2.1 == 0#64))
      (fun st => some (st.1 + 8#64, st.2.1 - 1#64, st.2.2))
      (fun st => scaleInplaceSynthInv dst0 n0 k0 st.1 st.2.1 st.2.2)
      scaleInplaceMeas
      (fun ⟨dst, n, k⟩ hinv hc => by
        have hn : n ≠ 0#64 := by
          intro h0; subst h0; simp at hc
        have ⟨hinv', hlt⟩ := scaleInplace_inv_step hnoWrap hinv hn
        exact ⟨(dst + 8#64, n - 1#64, k), rfl, hinv', hlt⟩)
      (s := (dst0, n0, k0)) (scaleInplace_inv_init dst0 n0 k0)
  have hzero : s'.2.1 = 0#64 := by
    have hbeq : (s'.2.1 == 0#64) = true := by simpa using hcond
    exact beq_iff_eq.mp hbeq
  exact ⟨s', hrun, hinv', hzero⟩

/-- Structured monadic step matching the compiled `-O2` loop of `scale_inplace`. -/
@[expose] def scaleInplaceStep :
    (BitVec 64 × BitVec 64 × BitVec 64) →
      MProg (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64) (List Val))
  | (dst, n, k) =>
    if n == 0#64 then
      .ret (.done [])
    else
      (MProg.load dst .X64).bind fun bs =>
        let v := Arm64.word64OfBytesLE bs 0
        (MProg.store dst (Arm64.leBytes64 (v * k))).bind fun () =>
          .ret (.cont (dst + 8#64, n - 1#64, k))

private theorem scale_inplace_blk2_eval (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (fuel : Nat) :
    evalMonadicFuel scale_inplaceIR symAddr ab (fuel + 1) 2 [] = .ret [] := by
  rw [evalMonadicFuel_succ_blk (blk := scale_inplace_ir_2) rfl]
  rfl

private theorem scale_inplace_blk1_eq_whileStepM (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) :
    ∀ (m : Nat) (dst n k : BitVec 64),
      n.toNat = m + 1 →
      evalMonadicFuel scale_inplaceIR symAddr ab (m + 2) 1 [.i64 dst, .i64 n, .i64 k] =
        whileStepM scaleInplaceStep (m + 2) (dst, n, k) := by
  intro m
  induction m with
  | zero =>
    intro dst n k hn
    have hn1 : n = 1#64 := BitVec.eq_of_toNat_eq (by simp [hn])
    subst hn1
    rw [evalMonadicFuel_succ_blk (blk := scale_inplace_ir_1) rfl]
    simp only [scale_inplace_ir_1, evalMonadicOps_load_step, evalMonadicOps_pure_step,
      evalMonadicOps_store_step, evalMonadicOps_nil, evalPureOp, evalCond, envGet, envGetList,
      Val.as64, decodeLoadVal, encodeStoreVal, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, MProg.readMem_bind, MProg.writeMem_bind,
      MProg.ret_bind, condHolds_ne_subPState_one, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, scale_inplace_blk2_eval]
    simp only [whileStepM, scaleInplaceStep, MProg.load, MProg.store, MProg.readMem_bind,
      MProg.writeMem_bind, MProg.ret_bind]
    rfl
  | succ r ih =>
    intro dst n k hn
    have hne0 : (n == 0#64) = false := by
      apply beq_false_of_ne; intro h0; subst h0; simp at hn
    have hne1 : (n == 1#64) = false := by
      apply beq_false_of_ne; intro h1; subst h1; simp at hn
    have hsub : (n - 1#64).toNat = r + 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp [hn]
    rw [evalMonadicFuel_succ_blk (blk := scale_inplace_ir_1) rfl]
    simp only [scale_inplace_ir_1, evalMonadicOps_load_step, evalMonadicOps_pure_step,
      evalMonadicOps_store_step, evalMonadicOps_nil, evalPureOp, evalCond, envGet, envGetList,
      Val.as64, decodeLoadVal, encodeStoreVal, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, MProg.readMem_bind, MProg.writeMem_bind,
      MProg.ret_bind, condHolds_ne_subPState_one, hne1, Bool.not_false, ↓reduceIte]
    simp only [whileStepM, scaleInplaceStep, hne0, Bool.false_eq_true, ↓reduceIte,
      MProg.load, MProg.store, MProg.readMem_bind, MProg.writeMem_bind, MProg.ret_bind]
    refine congrArg (MProg.readMem dst .X64) (funext fun bs => ?_)
    refine congrArg (MProg.writeMem dst (Arm64.leBytes64 (Arm64.word64OfBytesLE bs 0 * k))) ?_
    exact ih (dst + 8#64) (n - 1#64) k hsub

private theorem scale_inplace_eval_eq_whileStepM (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (dst n k : BitVec 64) :
    evalMonadicFuel scale_inplaceIR symAddr ab (n.toNat + 2) 0 [.i64 dst, .i64 n, .i64 k] =
      whileStepM scaleInplaceStep (n.toNat + 1) (dst, n, k) := by
  rw [evalMonadicFuel_succ_blk (blk := scale_inplace_ir_0) rfl]
  simp only [scale_inplace_ir_0, evalMonadicOps_nil, MProg.ret_bind, evalCond, envGet, envGetList,
    Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  cases hm : n.toNat with
  | zero =>
    have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq (by simp [hm])
    subst hn0
    simp only [beq_self_eq_true, ↓reduceIte, scale_inplace_blk2_eval, whileStepM, scaleInplaceStep,
      MProg.ret_bind]
  | succ r =>
    have hne0 : (n == 0#64) = false := by
      apply beq_false_of_ne; intro h0; subst h0; simp at hm
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    exact scale_inplace_blk1_eq_whileStepM symAddr ab r dst n k hm

/-- Hoare verification of `scaleInplaceStep` via `VDec.Transfer.whileStepM_ok` using the verbatim
    synthesized Houdini invariant `scaleInplaceSynthInv` and measure `scaleInplaceMeas`. -/
theorem scaleInplace_whileStepM_ok {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp}
    (dst0 n0 k0 : BitVec 64) (obs0 : List (Option (BitVec 8))) (vals : Nat → BitVec 64)
    (hlen : obs0.length = 8 * n0.toNat)
    (hnoWrap : dst0.toNat + 8 * n0.toNat < 2 ^ 64)
    (hvals : ∀ j, j < n0.toNat → readElem64 obs0 j = some (vals j)) :
    MProgOk callees ro tailPost
      (whileStepM scaleInplaceStep (n0.toNat + 1) (dst0, n0, k0))
      [(dst0, obs0)] emp
      (fun rv rw' =>
        rwRegionsOwn rw' ∗ regionsOwn ro ∗
          ⌜rv = [] ∧ ∃ obs', rw' = [(dst0, obs')] ∧ obs'.length = 8 * n0.toNat ∧
            ∀ j, j < n0.toNat → readElem64 obs' j = some (vals j * k0)⌝) := by
  let Inv : (BitVec 64 × BitVec 64 × BitVec 64) → List RWRegion → SepProp :=
    fun st rw =>
      ⌜scaleInplaceSynthInv dst0 n0 k0 st.1 st.2.1 st.2.2 ∧
        ∃ obs, rw = [(dst0, obs)] ∧ obs.length = 8 * n0.toNat ∧
          (∀ j, j < n0.toNat - st.2.1.toNat → readElem64 obs j = some (vals j * k0)) ∧
          (∀ j, n0.toNat - st.2.1.toNat ≤ j → j < n0.toNat → readElem64 obs j = some (vals j))⌝ ∗ emp
  let Post : List Val → List RWRegion → SepProp :=
    fun rv rw' =>
      ⌜rv = [] ∧ ∃ obs', rw' = [(dst0, obs')] ∧ obs'.length = 8 * n0.toNat ∧
        ∀ j, j < n0.toNat → readElem64 obs' j = some (vals j * k0)⌝
  refine MProgOk.conseq ?_ (fun _ _ => bupd_intro _) (fun _ => Entails.rfl)
    (VDec.Transfer.whileStepM_ok (callees := callees) (ro := ro) (tailPost := tailPost)
      scaleInplaceStep Inv scaleInplaceMeas Post ?_
      (fuel := n0.toNat + 1) (s := (dst0, n0, k0)) (rw := [(dst0, obs0)])
      (by simp [scaleInplaceMeas]))
  · rw [← emp_sepConj (P := emp)]
    refine sepConj_mono (pure_intro ⟨scaleInplace_inv_init dst0 n0 k0, obs0, rfl, hlen,
      fun j hj => by dsimp only at hj; omega, fun j _ hj => hvals j hj⟩) Entails.rfl
  · rintro ⟨dst, n, k⟩ rw
    apply MProgOk.pure_left
    rintro ⟨hinv, obs, rfl, hobs_len, hdone, htodo⟩
    dsimp only at hinv hdone htodo
    dsimp only [scaleInplaceStep]
    by_cases hn0 : n = 0#64
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte]
      refine MProgOk.ret (Entails.trans ?_ (bupd_intro _))
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_intro ⟨rfl, obs, rfl, hobs_len, ?_⟩))
      intro j hj
      exact hdone j (by simpa using hj)
    · have hne0 : (n == 0#64) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, MProg.load, MProg.store,
        MProg.readMem_bind, MProg.writeMem_bind, MProg.ret_bind]
      rcases hinv with ⟨hk, hmod, hle_dst, hle_n, haff⟩
      have hinvFull : scaleInplaceSynthInv dst0 n0 k0 dst n k := ⟨hk, hmod, hle_dst, hle_n, haff⟩
      have ⟨hsum, _, hdstEq⟩ := affine_ptr_nat hnoWrap hle_dst hle_n haff
      have ⟨hinv', hlt⟩ := scaleInplace_inv_step hnoWrap hinvFull hn0
      have ⟨_, _, _, _, _, hsubNat⟩ := affine_ptr_step hnoWrap hle_dst hle_n haff hn0
      let idx := n0.toNat - n.toNat
      have hnPos : 0 < n.toNat :=
        Nat.pos_of_ne_zero fun h0 => hn0 (BitVec.eq_of_toNat_eq (by simp [h0]))
      have hle_nN : n.toNat ≤ n0.toNat := BitVec.le_def.mp hle_n
      have hidx_lt : idx < n0.toNat := by omega
      have hi : 8 * idx + 8 ≤ obs.length := by omega
      have hoff : 8 * idx < 2 ^ 64 := by omega
      have hcurVal : readElem64 obs idx = some (vals idx) := htodo idx (Nat.le_refl _) hidx_lt
      obtain ⟨bs, hread, hbs⟩ :=
        readElem64_to_readStateMem (sepRegionsToMem ro) dst0 obs [] idx (vals idx) hi hoff hcurVal
      rw [← hdstEq] at hread
      refine MProgOk.readMem hread ?_
      rw [hbs, hk]
      have hwrite : writeRWRegions [(dst0, obs)] dst (Arm64.leBytes64 (vals idx * k0)) =
          some [(dst0, writeElem64 obs idx (vals idx * k0))] := by
        rw [hdstEq]
        exact writeElem64RW_head dst0 obs [] idx (vals idx * k0) hi hoff
      refine MProgOk.writeMem hwrite ?_
      refine MProgOk.ret (Entails.trans ?_ (bupd_intro _))
      have hobs'_len : (writeElem64 obs idx (vals idx * k0)).length = 8 * n0.toNat := by
        rw [writeElem64_length obs idx (vals idx * k0) hi, hobs_len]
      have hnextIdx : n0.toNat - (n - 1#64).toNat = idx + 1 := by omega
      have hdone' : ∀ j, j < n0.toNat - (n - 1#64).toNat →
          readElem64 (writeElem64 obs idx (vals idx * k0)) j = some (vals j * k0) := by
        intro j hj
        rw [hnextIdx] at hj
        by_cases heq : j = idx
        · subst heq; exact readElem64_writeElem64_same obs idx (vals idx * k0) hi
        · rw [readElem64_writeElem64_ne obs idx j (vals idx * k0) hi (Ne.symm heq)]
          exact hdone j (by omega)
      have htodo' : ∀ j, n0.toNat - (n - 1#64).toNat ≤ j → j < n0.toNat →
          readElem64 (writeElem64 obs idx (vals idx * k0)) j = some (vals j) := by
        intro j hlo hhi
        rw [hnextIdx] at hlo
        rw [readElem64_writeElem64_ne obs idx j (vals idx * k0) hi (by omega)]
        exact htodo j (by omega) hhi
      rw [hk] at hinv' hlt
      dsimp only [Inv]
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)
      refine Entails.trans (pure_sepConj_intro_left hlt Entails.rfl) ?_
      refine sepConj_mono Entails.rfl ?_
      exact pure_sepConj_intro_left ⟨hinv', writeElem64 obs idx (vals idx * k0), rfl, hobs'_len,
        hdone', htodo'⟩ Entails.rfl

/-- Separation-logic ABI specification for `scale_inplace(dst, n, k)`. -/
@[expose] def scaleInplaceAbiSpec (obs0 : List (Option (BitVec 8)))
    (vals : Nat → BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜obs0.length = 8 * rb.x1.toNat ∧
     rb.x0.toNat + 8 * rb.x1.toNat < 2 ^ 64 ∧
     ∀ j, j < rb.x1.toNat → readElem64 obs0 j = some (vals j)⌝ ∗
    rwBytesOwn rb.x0 obs0
  post := fun rb _ =>
    ∃ₛ obs' : List (Option (BitVec 8)),
      ⌜obs'.length = 8 * rb.x1.toNat ∧
       ∀ j, j < rb.x1.toNat → readElem64 obs' j = some (vals j * rb.x2)⌝ ∗
      rwBytesOwn rb.x0 obs'

/-- End-to-end `AtomSep.AbiCallOk` for the real `-O2` binary `scale_inplaceAtom` proved via the
    synthesized Houdini invariant `scaleInplaceSynthInv` and `VDec.Transfer.whileStepM_ok`. -/
theorem scale_inplace_synthInv_abiCallOk
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (obs0 : List (Option (BitVec 8))) (vals : Nat → BitVec 64)
    (hctx : ctx ⊢ CodeAtomLoaded scale_inplaceAtom pl) :
    AbiCallOk onExit (pl.atomAddr scale_inplaceAtom.id) ctx (scaleInplaceAbiSpec obs0 vals) := by
  refine liftFnAtom_monadic_sound scale_inplaceAtom scale_inplaceMachCFG scale_inplaceHints
    scale_inplaceIR (calleeEnvEmpty pl []) (scaleInplaceAbiSpec obs0 vals) 3 0
    (fun _ => [])
    (fun rb => [(rb.x0, obs0)])
    (fun rb =>
      ⌜obs0.length = 8 * rb.x1.toNat ∧
       rb.x0.toNat + 8 * rb.x1.toNat < 2 ^ 64 ∧
       ∀ j, j < rb.x1.toNat → readElem64 obs0 j = some (vals j)⌝ ∗ emp)
    (fun rb => rb.x1.toNat + 2)
    hctx scale_inplace_decompiled scale_inplace_all64 rfl rfl rfl rfl {} calleeAbiEnv_empty ?_ ?_
  · intro rb
    dsimp only [scaleInplaceAbiSpec, rwRegionsOwn, regionsOwn]
    refine Entails.trans ?_ (bupd_intro _)
    sep_frame
  · intro rb ab
    rw [show readCallArgVals rb 3 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] from rfl,
      show scale_inplaceIR.entry = 0 from rfl,
      show scale_inplaceIR.allocas = [] from rfl,
      scale_inplace_eval_eq_whileStepM]
    simp only [allocasToRWRegions, List.nil_append]
    refine MProgOk.pure_left fun ⟨hlen, hnoWrap, hvals⟩ => ?_
    refine MProgOk.conseq Entails.rfl ?_ (fun _ => Entails.rfl)
      (scaleInplace_whileStepM_ok rb.x0 rb.x1 rb.x2 obs0 vals hlen hnoWrap hvals)
    intro rv rw'
    apply Entails.trans (by sep_perm :
      rwRegionsOwn rw' ∗ regionsOwn [] ∗
        ⌜rv = [] ∧ ∃ obs', rw' = [(rb.x0, obs')] ∧ obs'.length = 8 * rb.x1.toNat ∧
          ∀ j, j < rb.x1.toNat → readElem64 obs' j = some (vals j * rb.x2)⌝ ⊢
      ⌜rv = [] ∧ ∃ obs', rw' = [(rb.x0, obs')] ∧ obs'.length = 8 * rb.x1.toNat ∧
        ∀ j, j < rb.x1.toNat → readElem64 obs' j = some (vals j * rb.x2)⌝ ∗
        (rwRegionsOwn rw' ∗ regionsOwn []))
    refine pure_sepConj_elim_left fun ⟨hrv, obs', hrw', hlen', hvals'⟩ => ?_
    subst hrv; subst hrw'
    refine Entails.trans ?_ (bupd_intro _)
    have hrx0 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x0 = rb.x0 := rfl
    have hrx1 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x1 = rb.x1 := rfl
    have hrx2 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x2 = rb.x2 := rfl
    simp only [abiCallPost, scaleInplaceAbiSpec, allocasUninit, rwRegionsOwn, regionsOwn,
      hrx0, hrx1, hrx2, sepConj_emp]
    refine Entails.trans ?_ (sepExists_intro _ obs')
    exact pure_sepConj_intro_left ⟨hlen', hvals'⟩ Entails.rfl

end Loop1

/-! ## Loop 2: Two-Pointer Mutating Copy Loop (`copy_u64`) -/

section Loop2

/-- Compiled `zig cc -target aarch64-linux-musl -O2 -fno-vectorize -fno-unroll-loops` binary for
    `void copy_u64(uint64_t *dst, const uint64_t *src, uint64_t n)` (6 AArch64 instructions). -/
@[expose] def copy_u64Atom : CodeAtom := {
  id := ⟨"inv_synth", 2⟩
  debugName := "copy_u64"
  align := 4
  bytes := [
    0xa2#8, 0x00#8, 0x00#8, 0xb4#8,
    0x28#8, 0x84#8, 0x40#8, 0xf8#8,
    0x42#8, 0x04#8, 0x00#8, 0xf1#8,
    0x08#8, 0x84#8, 0x00#8, 0xf8#8,
    0xa1#8, 0xff#8, 0xff#8, 0x54#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

private def copy_u64_blkBytes_0 : List (BitVec 8) :=
  [0xa2#8, 0x00#8, 0x00#8, 0xb4#8]

private def copy_u64_blk_0 : FnMachBlock :=
  { startOff := 0, insts := [],
    term := some { inst := .cbz .W64 false (.gpr 2#5) 0x14#64 } }

private def copy_u64_blkBytes_1 : List (BitVec 8) :=
  [0x28#8, 0x84#8, 0x40#8, 0xf8#8, 0x42#8, 0x04#8, 0x00#8, 0xf1#8,
   0x08#8, 0x84#8, 0x00#8, 0xf8#8, 0xa1#8, 0xff#8, 0xff#8, 0x54#8]

private def copy_u64_blk_1 : FnMachBlock :=
  { startOff := 4,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.PostIndex (.gpr 1#5) 0x8#64) },
      { inst := .addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 1#12 false },
      { inst := .str .X64 (.gpr 8#5) (.PostIndex (.gpr 0#5) 0x8#64) }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff4#64 } }

private def copy_u64_blkBytes_2 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def copy_u64_blk_2 : FnMachBlock :=
  { startOff := 20, insts := [], term := some { inst := .ret (.gpr 30#5) } }

private def copy_u64MachCFG : FnMachCFG :=
  { entry := 0, symSigs := [],
    blocks := [copy_u64_blk_0, copy_u64_blk_1, copy_u64_blk_2] }

private def copy_u64Hints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0, symLocs := invSynthCalleeSymLocs,
        ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := invSynthCalleeSymLocs,
        ssaLocs := [(.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := invSynthCalleeSymLocs, ssaLocs := [], hasFlags := false }
    ],
    retRegs := [] }

private def copy_u64_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64], ops := [],
    term := .condBr (.eqZero64 0) 2 [] 1 [1, 0, 2] }

private def copy_u64_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],
      .pure .add64 [3, 0],
      .load .X64 false true 4,
      .pure (.const64 0x1#64) [],
      .pure .sub64 [5, 0],
      .pure .subFlags64 [6, 1],
      .pure (.const64 0x8#64) [],
      .pure .add64 [7, 0],
      .store .X64 8 5
    ],
    term := .condBr (.flags .NE 2) 1 [6, 3, 0] 2 [] }

private def copy_u64_ir_2 : BasicBlock :=
  { params := [], ops := [], term := .ret [] }

private def copy_u64IR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64], retTys := [], allocas := [],
    blocks := [copy_u64_ir_0, copy_u64_ir_1, copy_u64_ir_2] }

private def copy_u64BlockOffs : List Nat := [0, 4, 20]
private def copy_u64Chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], copy_u64_blkBytes_0), ([], copy_u64_blkBytes_1), ([], copy_u64_blkBytes_2)]

private theorem copy_u64_meta_ok :
    checkFnCertMeta copy_u64Atom copy_u64MachCFG copy_u64Hints copy_u64IR
      copy_u64Chunks [] copy_u64BlockOffs = true := by decide +kernel
private theorem copy_u64_b0m :
    checkFnMachBlockBytes copy_u64Atom.relocs copy_u64_blkBytes_0 copy_u64_blk_0 = true := by decide +kernel
private theorem copy_u64_b0l :
    (liftFnBlockFast copy_u64BlockOffs copy_u64Hints 0 copy_u64_blk_0 == some copy_u64_ir_0) = true := by decide +kernel
private theorem copy_u64_b1m :
    checkFnMachBlockBytes copy_u64Atom.relocs copy_u64_blkBytes_1 copy_u64_blk_1 = true := by decide +kernel
private theorem copy_u64_b1l :
    (liftFnBlockFast copy_u64BlockOffs copy_u64Hints 1 copy_u64_blk_1 == some copy_u64_ir_1) = true := by decide +kernel
private theorem copy_u64_b2m :
    checkFnMachBlockBytes copy_u64Atom.relocs copy_u64_blkBytes_2 copy_u64_blk_2 = true := by decide +kernel
private theorem copy_u64_b2l :
    (liftFnBlockFast copy_u64BlockOffs copy_u64Hints 2 copy_u64_blk_2 == some copy_u64_ir_2) = true := by decide +kernel

private theorem copy_u64_decompiled :
    checkFnDecompiled copy_u64Atom copy_u64MachCFG copy_u64Hints copy_u64IR = true :=
  checkFnDecompiled_of_perBlock copy_u64Chunks [] copy_u64BlockOffs copy_u64_meta_ok
    (.cons copy_u64_b0m (.cons copy_u64_b1m (.cons copy_u64_b2m .nil)))
    (.cons copy_u64_b0l (.cons copy_u64_b1l (.cons copy_u64_b2l .nil)))

private theorem copy_u64_all64 : copy_u64Hints.allBlockIn64 = true := by decide +kernel

/-- Verbatim synthesized Houdini invariant for `copy_u64(dst, src, n)`. -/
@[expose] def copyU64SynthInv (dst0 src0 n0 dst src n : BitVec 64) : Prop :=
  (src - src0) % 8#64 = 0#64 ∧
  (dst - dst0) % 8#64 = 0#64 ∧
  src0 ≤ src ∧
  n ≤ n0 ∧
  dst0 ≤ dst ∧
  src + 8#64 * n = src0 + 8#64 * n0 ∧
  src - src0 = dst - dst0 ∧
  dst + 8#64 * n = dst0 + 8#64 * n0

/-- Synthesized decreasing termination measure for `copy_u64`. -/
@[expose] def copyU64Meas (st : BitVec 64 × BitVec 64 × BitVec 64) : Nat :=
  st.2.2.toNat

/-- Base-case initiation of the synthesized Houdini invariant for `copy_u64`. -/
theorem copyU64_inv_init (dst0 src0 n0 : BitVec 64) :
    copyU64SynthInv dst0 src0 n0 dst0 src0 n0 := by
  refine ⟨by simp, by simp, BitVec.le_refl _, BitVec.le_refl _, BitVec.le_refl _, rfl,
    by simp, rfl⟩

/-- Inductive step and measure decrease of the synthesized Houdini invariant for `copy_u64`. -/
theorem copyU64_inv_step {dst0 src0 n0 dst src n : BitVec 64}
    (hdstWrap : dst0.toNat + 8 * n0.toNat < 2 ^ 64)
    (hsrcWrap : src0.toNat + 8 * n0.toNat < 2 ^ 64)
    (hinv : copyU64SynthInv dst0 src0 n0 dst src n)
    (hn : n ≠ 0#64) :
    copyU64SynthInv dst0 src0 n0 (dst + 8#64) (src + 8#64) (n - 1#64) ∧
    copyU64Meas (dst + 8#64, src + 8#64, n - 1#64) < copyU64Meas (dst, src, n) := by
  rcases hinv with ⟨_, _, hle_src, hle_n, hle_dst, haff_src, hlock, haff_dst⟩
  have ⟨hmod_src', hle_src', hle_n', haff_src', hlt, _⟩ :=
    affine_ptr_step hsrcWrap hle_src hle_n haff_src hn
  have ⟨hmod_dst', hle_dst', _, haff_dst', _, _⟩ :=
    affine_ptr_step hdstWrap hle_dst hle_n haff_dst hn
  have hlock' : (src + 8#64) - src0 = (dst + 8#64) - dst0 := by bv_omega
  exact ⟨⟨hmod_src', hmod_dst', hle_src', hle_n', hle_dst', haff_src', hlock', haff_dst'⟩, hlt⟩

/-- Pure `whileFuel` termination & postcondition proved directly via `VDec.High.whileFuel_inv`
    using the synthesized Houdini invariant and measure `n.toNat`. -/
theorem copyU64_whileFuel_terminates (dst0 src0 n0 : BitVec 64)
    (hdstWrap : dst0.toNat + 8 * n0.toNat < 2 ^ 64)
    (hsrcWrap : src0.toNat + 8 * n0.toNat < 2 ^ 64) :
    ∃ s',
      VDec.High.whileFuel
        (fun st : BitVec 64 × BitVec 64 × BitVec 64 => !(st.2.2 == 0#64))
        (fun st => some (st.1 + 8#64, st.2.1 + 8#64, st.2.2 - 1#64))
        (n0.toNat + 1) (dst0, src0, n0) = some s' ∧
      copyU64SynthInv dst0 src0 n0 s'.1 s'.2.1 s'.2.2 ∧
      s'.2.2 = 0#64 := by
  obtain ⟨s', hrun, hinv', hcond⟩ :=
    VDec.High.whileFuel_inv
      (fun st : BitVec 64 × BitVec 64 × BitVec 64 => !(st.2.2 == 0#64))
      (fun st => some (st.1 + 8#64, st.2.1 + 8#64, st.2.2 - 1#64))
      (fun st => copyU64SynthInv dst0 src0 n0 st.1 st.2.1 st.2.2)
      copyU64Meas
      (fun ⟨dst, src, n⟩ hinv hc => by
        have hn : n ≠ 0#64 := by
          intro h0; subst h0; simp at hc
        have ⟨hinv', hlt⟩ := copyU64_inv_step hdstWrap hsrcWrap hinv hn
        exact ⟨(dst + 8#64, src + 8#64, n - 1#64), rfl, hinv', hlt⟩)
      (s := (dst0, src0, n0)) (copyU64_inv_init dst0 src0 n0)
  have hzero : s'.2.2 = 0#64 := by
    have hbeq : (s'.2.2 == 0#64) = true := by simpa using hcond
    exact beq_iff_eq.mp hbeq
  exact ⟨s', hrun, hinv', hzero⟩

/-- Structured monadic step matching the compiled `-O2` loop of `copy_u64`. -/
@[expose] def copyU64Step :
    (BitVec 64 × BitVec 64 × BitVec 64) →
      MProg (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64) (List Val))
  | (dst, src, n) =>
    if n == 0#64 then
      .ret (.done [])
    else
      (MProg.load src .X64).bind fun bs =>
        let v := Arm64.word64OfBytesLE bs 0
        (MProg.store dst (Arm64.leBytes64 v)).bind fun () =>
          .ret (.cont (dst + 8#64, src + 8#64, n - 1#64))

private theorem copy_u64_blk2_eval (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (fuel : Nat) :
    evalMonadicFuel copy_u64IR symAddr ab (fuel + 1) 2 [] = .ret [] := by
  rw [evalMonadicFuel_succ_blk (blk := copy_u64_ir_2) rfl]
  rfl

private theorem copy_u64_blk1_eq_whileStepM (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) :
    ∀ (m : Nat) (dst src n : BitVec 64),
      n.toNat = m + 1 →
      evalMonadicFuel copy_u64IR symAddr ab (m + 2) 1 [.i64 src, .i64 n, .i64 dst] =
        whileStepM copyU64Step (m + 2) (dst, src, n) := by
  intro m
  induction m with
  | zero =>
    intro dst src n hn
    have hn1 : n = 1#64 := BitVec.eq_of_toNat_eq (by simp [hn])
    subst hn1
    rw [evalMonadicFuel_succ_blk (blk := copy_u64_ir_1) rfl]
    simp only [copy_u64_ir_1, evalMonadicOps_load_step, evalMonadicOps_pure_step,
      evalMonadicOps_store_step, evalMonadicOps_nil, evalPureOp, evalCond, envGet, envGetList,
      Val.as64, decodeLoadVal, encodeStoreVal, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, MProg.readMem_bind, MProg.writeMem_bind,
      MProg.ret_bind, condHolds_ne_subPState_one, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, copy_u64_blk2_eval]
    simp only [whileStepM, copyU64Step, MProg.load, MProg.store, MProg.readMem_bind,
      MProg.writeMem_bind, MProg.ret_bind]
    rfl
  | succ r ih =>
    intro dst src n hn
    have hne0 : (n == 0#64) = false := by
      apply beq_false_of_ne; intro h0; subst h0; simp at hn
    have hne1 : (n == 1#64) = false := by
      apply beq_false_of_ne; intro h1; subst h1; simp at hn
    have hsub : (n - 1#64).toNat = r + 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp [hn]
    rw [evalMonadicFuel_succ_blk (blk := copy_u64_ir_1) rfl]
    simp only [copy_u64_ir_1, evalMonadicOps_load_step, evalMonadicOps_pure_step,
      evalMonadicOps_store_step, evalMonadicOps_nil, evalPureOp, evalCond, envGet, envGetList,
      Val.as64, decodeLoadVal, encodeStoreVal, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, MProg.readMem_bind, MProg.writeMem_bind,
      MProg.ret_bind, condHolds_ne_subPState_one, hne1, Bool.not_false, ↓reduceIte]
    simp only [whileStepM, copyU64Step, hne0, Bool.false_eq_true, ↓reduceIte,
      MProg.load, MProg.store, MProg.readMem_bind, MProg.writeMem_bind, MProg.ret_bind]
    refine congrArg (MProg.readMem src .X64) (funext fun bs => ?_)
    refine congrArg (MProg.writeMem dst (Arm64.leBytes64 (Arm64.word64OfBytesLE bs 0))) ?_
    exact ih (dst + 8#64) (src + 8#64) (n - 1#64) hsub

private theorem copy_u64_eval_eq_whileStepM (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (dst src n : BitVec 64) :
    evalMonadicFuel copy_u64IR symAddr ab (n.toNat + 2) 0 [.i64 dst, .i64 src, .i64 n] =
      whileStepM copyU64Step (n.toNat + 1) (dst, src, n) := by
  rw [evalMonadicFuel_succ_blk (blk := copy_u64_ir_0) rfl]
  simp only [copy_u64_ir_0, evalMonadicOps_nil, MProg.ret_bind, evalCond, envGet, envGetList,
    Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  cases hm : n.toNat with
  | zero =>
    have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq (by simp [hm])
    subst hn0
    simp only [beq_self_eq_true, ↓reduceIte, copy_u64_blk2_eval, whileStepM, copyU64Step,
      MProg.ret_bind]
  | succ r =>
    have hne0 : (n == 0#64) = false := by
      apply beq_false_of_ne; intro h0; subst h0; simp at hm
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    exact copy_u64_blk1_eq_whileStepM symAddr ab r dst src n hm

/-- Hoare verification of `copyU64Step` via `VDec.Transfer.whileStepM_ok` over disjoint `ro`
    (`src0`) and `rw` (`dst0`) regions using the verbatim synthesized Houdini invariant
    `copyU64SynthInv` and measure `copyU64Meas`. -/
theorem copyU64_whileStepM_ok {callees : CalleeEnv} {tailPost : List Val → SepProp}
    (dst0 src0 n0 : BitVec 64) (dq : Dfrac)
    (srcBytes : List (BitVec 8)) (obs0 : List (Option (BitVec 8)))
    (hdstLen : obs0.length = 8 * n0.toNat)
    (hsrcLen : srcBytes.length = 8 * n0.toNat)
    (hdstWrap : dst0.toNat + 8 * n0.toNat < 2 ^ 64)
    (hsrcWrap : src0.toNat + 8 * n0.toNat < 2 ^ 64)
    (hdisj : dst0.toNat + 8 * n0.toNat ≤ src0.toNat ∨ src0.toNat + 8 * n0.toNat ≤ dst0.toNat) :
    MProgOk callees [(src0, dq, srcBytes)] tailPost
      (whileStepM copyU64Step (n0.toNat + 1) (dst0, src0, n0))
      [(dst0, obs0)] emp
      (fun rv rw' =>
        rwRegionsOwn rw' ∗ regionsOwn [(src0, dq, srcBytes)] ∗
          ⌜rv = [] ∧ ∃ obs', rw' = [(dst0, obs')] ∧ obs'.length = 8 * n0.toNat ∧
            ∀ j, j < n0.toNat → readElem64 obs' j = some (u64At srcBytes j)⌝) := by
  let Inv : (BitVec 64 × BitVec 64 × BitVec 64) → List RWRegion → SepProp :=
    fun st rw =>
      ⌜copyU64SynthInv dst0 src0 n0 st.1 st.2.1 st.2.2 ∧
        ∃ obs, rw = [(dst0, obs)] ∧ obs.length = 8 * n0.toNat ∧
          ∀ j, j < n0.toNat - st.2.2.toNat → readElem64 obs j = some (u64At srcBytes j)⌝ ∗ emp
  let Post : List Val → List RWRegion → SepProp :=
    fun rv rw' =>
      ⌜rv = [] ∧ ∃ obs', rw' = [(dst0, obs')] ∧ obs'.length = 8 * n0.toNat ∧
        ∀ j, j < n0.toNat → readElem64 obs' j = some (u64At srcBytes j)⌝
  refine MProgOk.conseq ?_ (fun _ _ => bupd_intro _) (fun _ => Entails.rfl)
    (VDec.Transfer.whileStepM_ok (callees := callees) (ro := [(src0, dq, srcBytes)])
      (tailPost := tailPost) copyU64Step Inv copyU64Meas Post ?_
      (fuel := n0.toNat + 1) (s := (dst0, src0, n0)) (rw := [(dst0, obs0)])
      (by simp [copyU64Meas]))
  · rw [← emp_sepConj (P := emp)]
    refine sepConj_mono (pure_intro ⟨copyU64_inv_init dst0 src0 n0, obs0, rfl, hdstLen,
      fun j hj => by dsimp only at hj; omega⟩) Entails.rfl
  · rintro ⟨dst, src, n⟩ rw
    apply MProgOk.pure_left
    rintro ⟨hinv, obs, rfl, hobs_len, hdone⟩
    dsimp only at hinv hdone
    dsimp only [copyU64Step]
    by_cases hn0 : n = 0#64
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte]
      refine MProgOk.ret (Entails.trans ?_ (bupd_intro _))
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_intro ⟨rfl, obs, rfl, hobs_len, ?_⟩))
      intro j hj
      exact hdone j (by simpa using hj)
    · have hne0 : (n == 0#64) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, MProg.load, MProg.store,
        MProg.readMem_bind, MProg.writeMem_bind, MProg.ret_bind]
      rcases hinv with ⟨hmod_src, hmod_dst, hle_src, hle_n, hle_dst, haff_src, hlock, haff_dst⟩
      have hinvFull : copyU64SynthInv dst0 src0 n0 dst src n :=
        ⟨hmod_src, hmod_dst, hle_src, hle_n, hle_dst, haff_src, hlock, haff_dst⟩
      have ⟨_, _, hsrcEq⟩ := affine_ptr_nat hsrcWrap hle_src hle_n haff_src
      have ⟨_, _, hdstEq⟩ := affine_ptr_nat hdstWrap hle_dst hle_n haff_dst
      have ⟨hinv', hlt⟩ := copyU64_inv_step hdstWrap hsrcWrap hinvFull hn0
      have ⟨_, _, _, _, _, hsubNat⟩ := affine_ptr_step hdstWrap hle_dst hle_n haff_dst hn0
      let idx := n0.toNat - n.toNat
      have hnPos : 0 < n.toNat :=
        Nat.pos_of_ne_zero fun h0 => hn0 (BitVec.eq_of_toNat_eq (by simp [h0]))
      have hle_nN : n.toNat ≤ n0.toNat := BitVec.le_def.mp hle_n
      have hi_src : 8 * idx + 8 ≤ srcBytes.length := by omega
      have hi_dst : 8 * idx + 8 ≤ obs.length := by omega
      have hoff : 8 * idx < 2 ^ 64 := by omega
      have hread : readStateMem (sepRegionsToMem [(src0, dq, srcBytes)]) [(dst0, obs)] src .X64 =
          some (AtomSep.Pure.readSlice srcBytes (8 * idx) 8) := by
        rw [hsrcEq]
        exact readStateMem_ro_disjoint_rw src0 dst0 dq srcBytes obs idx hi_src
          (by omega) (by omega) (by omega)
      refine MProgOk.readMem hread ?_
      have hwrite : writeRWRegions [(dst0, obs)] dst (Arm64.leBytes64 (u64At srcBytes idx)) =
          some [(dst0, writeElem64 obs idx (u64At srcBytes idx))] := by
        rw [hdstEq]
        exact writeElem64RW_head dst0 obs [] idx (u64At srcBytes idx) hi_dst hoff
      refine MProgOk.writeMem hwrite ?_
      refine MProgOk.ret (Entails.trans ?_ (bupd_intro _))
      have hobs'_len : (writeElem64 obs idx (u64At srcBytes idx)).length = 8 * n0.toNat := by
        rw [writeElem64_length obs idx (u64At srcBytes idx) hi_dst, hobs_len]
      have hnextIdx : n0.toNat - (n - 1#64).toNat = idx + 1 := by omega
      have hdone' : ∀ j, j < n0.toNat - (n - 1#64).toNat →
          readElem64 (writeElem64 obs idx (u64At srcBytes idx)) j = some (u64At srcBytes j) := by
        intro j hj
        rw [hnextIdx] at hj
        by_cases heq : j = idx
        · subst heq; exact readElem64_writeElem64_same obs idx (u64At srcBytes idx) hi_dst
        · rw [readElem64_writeElem64_ne obs idx j (u64At srcBytes idx) hi_dst (Ne.symm heq)]
          exact hdone j (by omega)
      dsimp only [Inv]
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)
      refine Entails.trans (pure_sepConj_intro_left hlt Entails.rfl) ?_
      refine sepConj_mono Entails.rfl ?_
      exact pure_sepConj_intro_left ⟨hinv', writeElem64 obs idx (u64At srcBytes idx), rfl,
        hobs'_len, hdone'⟩ Entails.rfl

/-- Separation-logic ABI specification for `copy_u64(dst, src, n)`. -/
@[expose] def copyU64AbiSpec (dq : Dfrac) (srcBytes : List (BitVec 8))
    (obs0 : List (Option (BitVec 8))) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜obs0.length = 8 * rb.x2.toNat ∧
     srcBytes.length = 8 * rb.x2.toNat ∧
     rb.x0.toNat + 8 * rb.x2.toNat < 2 ^ 64 ∧
     rb.x1.toNat + 8 * rb.x2.toNat < 2 ^ 64 ∧
     (rb.x0.toNat + 8 * rb.x2.toNat ≤ rb.x1.toNat ∨
      rb.x1.toNat + 8 * rb.x2.toNat ≤ rb.x0.toNat)⌝ ∗
    rwBytesOwn rb.x0 obs0 ∗
    ptsTo rb.x1 dq srcBytes
  post := fun rb _ =>
    (∃ₛ obs' : List (Option (BitVec 8)),
      ⌜obs'.length = 8 * rb.x2.toNat ∧
       ∀ j, j < rb.x2.toNat → readElem64 obs' j = some (u64At srcBytes j)⌝ ∗
      rwBytesOwn rb.x0 obs') ∗
    ptsTo rb.x1 dq srcBytes

/-- End-to-end `AtomSep.AbiCallOk` for the real `-O2` binary `copy_u64Atom` proved via the
    synthesized Houdini invariant `copyU64SynthInv` and `VDec.Transfer.whileStepM_ok`. -/
theorem copy_u64_synthInv_abiCallOk
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (srcBytes : List (BitVec 8)) (obs0 : List (Option (BitVec 8)))
    (hctx : ctx ⊢ CodeAtomLoaded copy_u64Atom pl) :
    AbiCallOk onExit (pl.atomAddr copy_u64Atom.id) ctx (copyU64AbiSpec dq srcBytes obs0) := by
  refine liftFnAtom_monadic_sound copy_u64Atom copy_u64MachCFG copy_u64Hints copy_u64IR
    (calleeEnvEmpty pl []) (copyU64AbiSpec dq srcBytes obs0) 3 0
    (fun rb => [(rb.x1, dq, srcBytes)])
    (fun rb => [(rb.x0, obs0)])
    (fun rb =>
      ⌜obs0.length = 8 * rb.x2.toNat ∧
       srcBytes.length = 8 * rb.x2.toNat ∧
       rb.x0.toNat + 8 * rb.x2.toNat < 2 ^ 64 ∧
       rb.x1.toNat + 8 * rb.x2.toNat < 2 ^ 64 ∧
       (rb.x0.toNat + 8 * rb.x2.toNat ≤ rb.x1.toNat ∨
        rb.x1.toNat + 8 * rb.x2.toNat ≤ rb.x0.toNat)⌝ ∗ emp)
    (fun rb => rb.x2.toNat + 2)
    hctx copy_u64_decompiled copy_u64_all64 rfl rfl rfl rfl {} calleeAbiEnv_empty ?_ ?_
  · intro rb
    dsimp only [copyU64AbiSpec, rwRegionsOwn, regionsOwn]
    refine Entails.trans ?_ (bupd_intro _)
    sep_frame
  · intro rb ab
    rw [show readCallArgVals rb 3 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] from rfl,
      show copy_u64IR.entry = 0 from rfl,
      show copy_u64IR.allocas = [] from rfl,
      copy_u64_eval_eq_whileStepM]
    simp only [allocasToRWRegions, List.nil_append]
    refine MProgOk.pure_left fun ⟨hdstLen, hsrcLen, hdstWrap, hsrcWrap, hdisj⟩ => ?_
    refine MProgOk.conseq Entails.rfl ?_ (fun _ => Entails.rfl)
      (copyU64_whileStepM_ok rb.x0 rb.x1 rb.x2 dq srcBytes obs0
        hdstLen hsrcLen hdstWrap hsrcWrap hdisj)
    intro rv rw'
    apply Entails.trans (by sep_perm :
      rwRegionsOwn rw' ∗ regionsOwn [(rb.x1, dq, srcBytes)] ∗
        ⌜rv = [] ∧ ∃ obs', rw' = [(rb.x0, obs')] ∧ obs'.length = 8 * rb.x2.toNat ∧
          ∀ j, j < rb.x2.toNat → readElem64 obs' j = some (u64At srcBytes j)⌝ ⊢
      ⌜rv = [] ∧ ∃ obs', rw' = [(rb.x0, obs')] ∧ obs'.length = 8 * rb.x2.toNat ∧
        ∀ j, j < rb.x2.toNat → readElem64 obs' j = some (u64At srcBytes j)⌝ ∗
        (rwRegionsOwn rw' ∗ regionsOwn [(rb.x1, dq, srcBytes)]))
    refine pure_sepConj_elim_left fun ⟨hrv, obs', hrw', hlen', hvals'⟩ => ?_
    subst hrv; subst hrw'
    refine Entails.trans ?_ (bupd_intro _)
    have hrx0 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x0 = rb.x0 := rfl
    have hrx1 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x1 = rb.x1 := rfl
    have hrx2 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x2 = rb.x2 := rfl
    simp only [abiCallPost, copyU64AbiSpec, allocasUninit, rwRegionsOwn, regionsOwn,
      hrx0, hrx1, hrx2, sepConj_emp]
    refine sepConj_mono ?_ Entails.rfl
    refine Entails.trans ?_ (sepExists_intro _ obs')
    exact pure_sepConj_intro_left ⟨hlen', hvals'⟩ Entails.rfl

end Loop2

/-! ## Loop 3: Struct-Field-Preserving Mutating Loop (`accum_counter`) -/

section Loop3

/-- Two-field C struct (`sum@0:u64`, `tag@8:u64`) whose `sum` field is mutated inside the loop
    while `tag` is preserved across arbitrary iterations. -/
structure WidgetCounter where
  sum : BitVec 64
  tag : BitVec 64
  deriving DecidableEq, Repr

namespace WidgetCounter

@[expose] def sumLens : FieldLens (BitVec 64) := FieldLens.u64 0
@[expose] def tagLens : FieldLens (BitVec 64) := FieldLens.u64 8

@[expose] def schema : StructSchema where
  spans := [sumLens.span, tagLens.span]
  size := 16

theorem schema_valid : schema.isSortedNonOverlapping = true := by decide +kernel

@[expose] def codec : StructCodec WidgetCounter :=
  StructCodec.ofBytes 16
    (fun bs =>
      if bs.length == 16 then
        some { sum := Arm64.word64OfBytesLE (bs.take 8) 0,
               tag := Arm64.word64OfBytesLE (bs.drop 8) 0 }
      else none)
    (fun c => Arm64.leBytes64 c.sum ++ Arm64.leBytes64 c.tag)
    (fun c => by simp [AtomSep.Pure.leBytes64_length])
    (fun c => by
      have hlen : (Arm64.leBytes64 c.sum ++ Arm64.leBytes64 c.tag).length = 16 := by
        simp [AtomSep.Pure.leBytes64_length]
      have htake : (Arm64.leBytes64 c.sum ++ Arm64.leBytes64 c.tag).take 8 =
          Arm64.leBytes64 c.sum := by
        rw [List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length])]
        exact List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
      have hdrop : (Arm64.leBytes64 c.sum ++ Arm64.leBytes64 c.tag).drop 8 =
          Arm64.leBytes64 c.tag := by
        rw [List.drop_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length])]
        simp [AtomSep.Pure.leBytes64_length]
      simp [hlen, htake, hdrop, AtomSep.Pure.word64OfBytesLE_leBytes64])

theorem encode_length (c : WidgetCounter) : (codec.encode c).length = 16 :=
  codec.encode_len c

theorem readOptField_sumLens (c : WidgetCounter) :
    readOptField sumLens (codec.encode c) = some c.sum := by
  have htake : ((Arm64.leBytes64 c.sum ++ Arm64.leBytes64 c.tag).map some).take 8 =
      (Arm64.leBytes64 c.sum).map some := by
    rw [List.map_append, List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length])]
    exact List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
  simp only [readOptField, sumLens, FieldLens.u64, Arm64.MemWidth.bytes, codec, StructCodec.ofBytes,
    readOptSlice, List.drop_zero, htake, readOptBytes_map_some, Option.map_some,
    AtomSep.Pure.word64OfBytesLE_leBytes64, List.length_map, List.length_append,
    AtomSep.Pure.leBytes64_length]
  rfl

theorem readOptField_tagLens (c : WidgetCounter) :
    readOptField tagLens (codec.encode c) = some c.tag := by
  have hdrop : ((Arm64.leBytes64 c.sum ++ Arm64.leBytes64 c.tag).map some).drop 8 =
      (Arm64.leBytes64 c.tag).map some := by
    rw [List.map_append, List.drop_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length])]
    simp [AtomSep.Pure.leBytes64_length]
  have htake : ((Arm64.leBytes64 c.tag).map some).take 8 = (Arm64.leBytes64 c.tag).map some :=
    List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
  simp only [readOptField, tagLens, FieldLens.u64, Arm64.MemWidth.bytes, codec, StructCodec.ofBytes,
    readOptSlice, hdrop, htake, readOptBytes_map_some, Option.map_some,
    AtomSep.Pure.word64OfBytesLE_leBytes64, List.length_map, List.length_append,
    AtomSep.Pure.leBytes64_length]
  rfl

theorem writeOptField_sumLens (c : WidgetCounter) (newSum : BitVec 64) :
    writeOptField sumLens (codec.encode c) newSum = codec.encode { c with sum := newSum } := by
  have hdrop : ((Arm64.leBytes64 c.sum ++ Arm64.leBytes64 c.tag).map some).drop 8 =
      (Arm64.leBytes64 c.tag).map some := by
    rw [List.map_append, List.drop_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length])]
    simp [AtomSep.Pure.leBytes64_length]
  simp only [writeOptField, sumLens, FieldLens.u64, codec, StructCodec.ofBytes,
    writeOptSlice, List.take_zero, List.nil_append, List.length_map, AtomSep.Pure.leBytes64_length,
    Nat.zero_add]
  rw [hdrop, List.map_append]

end WidgetCounter

/-- Compiled `zig cc -target aarch64-linux-musl -O2 -fno-vectorize -fno-unroll-loops` binary for
    `void accum_counter(struct Counter *ctr, const uint64_t *arr, uint64_t n)` (8 instructions). -/
@[expose] def accum_counterAtom : CodeAtom := {
  id := ⟨"inv_synth", 3⟩
  debugName := "accum_counter"
  align := 4
  bytes := [
    0xe2#8, 0x00#8, 0x00#8, 0xb4#8,
    0x08#8, 0x00#8, 0x40#8, 0xf9#8,
    0x29#8, 0x84#8, 0x40#8, 0xf8#8,
    0x42#8, 0x04#8, 0x00#8, 0xf1#8,
    0x08#8, 0x01#8, 0x09#8, 0x8b#8,
    0x08#8, 0x00#8, 0x00#8, 0xf9#8,
    0x81#8, 0xff#8, 0xff#8, 0x54#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

private def accum_counter_blkBytes_0 : List (BitVec 8) :=
  [0xe2#8, 0x00#8, 0x00#8, 0xb4#8]

private def accum_counter_blk_0 : FnMachBlock :=
  { startOff := 0, insts := [],
    term := some { inst := .cbz .W64 false (.gpr 2#5) 0x1c#64 } }

private def accum_counter_blkBytes_1 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x40#8, 0xf9#8]

private def accum_counter_blk_1 : FnMachBlock :=
  { startOff := 4,
    insts := [{ inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) }],
    term := none }

private def accum_counter_blkBytes_2 : List (BitVec 8) :=
  [0x29#8, 0x84#8, 0x40#8, 0xf8#8, 0x42#8, 0x04#8, 0x00#8, 0xf1#8,
   0x08#8, 0x01#8, 0x09#8, 0x8b#8, 0x08#8, 0x00#8, 0x00#8, 0xf9#8,
   0x81#8, 0xff#8, 0xff#8, 0x54#8]

private def accum_counter_blk_2 : FnMachBlock :=
  { startOff := 8,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.PostIndex (.gpr 1#5) 0x8#64) },
      { inst := .addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 1#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LSL 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff0#64 } }

private def accum_counter_blkBytes_3 : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def accum_counter_blk_3 : FnMachBlock :=
  { startOff := 28, insts := [], term := some { inst := .ret (.gpr 30#5) } }

private def accum_counterMachCFG : FnMachCFG :=
  { entry := 0, symSigs := [],
    blocks := [accum_counter_blk_0, accum_counter_blk_1, accum_counter_blk_2, accum_counter_blk_3] }

private def accum_counterHints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] },
    blockIns := [
      { spOff := 0, symLocs := invSynthCalleeSymLocs,
        ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := invSynthCalleeSymLocs,
        ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := 0, symLocs := invSynthCalleeSymLocs,
        ssaLocs := [(.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64)],
        hasFlags := false },
      { spOff := 0, symLocs := invSynthCalleeSymLocs, ssaLocs := [], hasFlags := false }
    ],
    retRegs := [] }

private def accum_counter_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64], ops := [],
    term := .condBr (.eqZero64 0) 3 [] 1 [2, 1, 0] }

private def accum_counter_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [.load .X64 false true 2],
    term := .jump 2 [2, 1, 0, 3] }

private def accum_counter_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],
      .pure .add64 [4, 0],
      .load .X64 false true 5,
      .pure (.const64 0x1#64) [],
      .pure .sub64 [6, 0],
      .pure .subFlags64 [7, 1],
      .pure .add64 [7, 3],
      .store .X64 7 0
    ],
    term := .condBr (.flags .NE 1) 2 [5, 2, 0, 7] 3 [] }

private def accum_counter_ir_3 : BasicBlock :=
  { params := [], ops := [], term := .ret [] }

private def accum_counterIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64], retTys := [], allocas := [],
    blocks := [accum_counter_ir_0, accum_counter_ir_1, accum_counter_ir_2, accum_counter_ir_3] }

private def accum_counterBlockOffs : List Nat := [0, 4, 8, 28]
private def accum_counterChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], accum_counter_blkBytes_0), ([], accum_counter_blkBytes_1),
   ([], accum_counter_blkBytes_2), ([], accum_counter_blkBytes_3)]

private theorem accum_counter_meta_ok :
    checkFnCertMeta accum_counterAtom accum_counterMachCFG accum_counterHints accum_counterIR
      accum_counterChunks [] accum_counterBlockOffs = true := by decide +kernel
private theorem accum_counter_b0m :
    checkFnMachBlockBytes accum_counterAtom.relocs accum_counter_blkBytes_0 accum_counter_blk_0 = true := by decide +kernel
private theorem accum_counter_b0l :
    (liftFnBlockFast accum_counterBlockOffs accum_counterHints 0 accum_counter_blk_0 == some accum_counter_ir_0) = true := by decide +kernel
private theorem accum_counter_b1m :
    checkFnMachBlockBytes accum_counterAtom.relocs accum_counter_blkBytes_1 accum_counter_blk_1 = true := by decide +kernel
private theorem accum_counter_b1l :
    (liftFnBlockFast accum_counterBlockOffs accum_counterHints 1 accum_counter_blk_1 == some accum_counter_ir_1) = true := by decide +kernel
private theorem accum_counter_b2m :
    checkFnMachBlockBytes accum_counterAtom.relocs accum_counter_blkBytes_2 accum_counter_blk_2 = true := by decide +kernel
private theorem accum_counter_b2l :
    (liftFnBlockFast accum_counterBlockOffs accum_counterHints 2 accum_counter_blk_2 == some accum_counter_ir_2) = true := by decide +kernel
private theorem accum_counter_b3m :
    checkFnMachBlockBytes accum_counterAtom.relocs accum_counter_blkBytes_3 accum_counter_blk_3 = true := by decide +kernel
private theorem accum_counter_b3l :
    (liftFnBlockFast accum_counterBlockOffs accum_counterHints 3 accum_counter_blk_3 == some accum_counter_ir_3) = true := by decide +kernel

private theorem accum_counter_decompiled :
    checkFnDecompiled accum_counterAtom accum_counterMachCFG accum_counterHints accum_counterIR = true :=
  checkFnDecompiled_of_perBlock accum_counterChunks [] accum_counterBlockOffs accum_counter_meta_ok
    (.cons accum_counter_b0m (.cons accum_counter_b1m (.cons accum_counter_b2m (.cons accum_counter_b3m .nil))))
    (.cons accum_counter_b0l (.cons accum_counter_b1l (.cons accum_counter_b2l (.cons accum_counter_b3l .nil))))

private theorem accum_counter_all64 : accum_counterHints.allBlockIn64 = true := by decide +kernel

/-- Verbatim synthesized Houdini invariant for `accum_counter(ctr, arr, n)` asserting unchanged
    `ctr`, preserved `WidgetCounter.tagLens` across mutating writes to `WidgetCounter.sumLens`,
    and the stride-8 affine pointer/counter relation on `arr` and `n`. -/
@[expose] def accumCounterSynthInv (ro : List ReadRegion) (rw0 : List RWRegion)
    (ctr0 arr0 n0 ctr arr n : BitVec 64) (rw : List RWRegion) : Prop :=
  ctr = ctr0 ∧
  VDec.High.readFieldRW WidgetCounter.tagLens ro rw ctr =
    VDec.High.readFieldRW WidgetCounter.tagLens ro rw0 ctr0 ∧
  (arr - arr0) % 8#64 = 0#64 ∧
  arr0 ≤ arr ∧
  n ≤ n0 ∧
  arr + 8#64 * n = arr0 + 8#64 * n0

/-- Synthesized decreasing termination measure for `accum_counter`. -/
@[expose] def accumCounterMeas (st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) : Nat :=
  st.2.2.1.toNat

/-- Base-case initiation of the synthesized Houdini invariant for `accum_counter`. -/
theorem accumCounter_inv_init (ro : List ReadRegion) (rw0 : List RWRegion)
    (ctr0 arr0 n0 : BitVec 64) :
    accumCounterSynthInv ro rw0 ctr0 arr0 n0 ctr0 arr0 n0 rw0 := by
  refine ⟨rfl, rfl, by simp, BitVec.le_refl _, BitVec.le_refl _, rfl⟩

/-- Inductive step and measure decrease of the synthesized Houdini invariant for `accum_counter`,
    discharging `WidgetCounter.tagLens` preservation directly via
    `VDec.High.readFieldRW_writeFieldRW_of_schema_ne`. -/
theorem accumCounter_inv_step {ro : List ReadRegion} {rw0 rest rw' : List RWRegion}
    {ctr0 arr0 n0 ctr arr n curSum newSum : BitVec 64}
    {obs : List (Option (BitVec 8))}
    (hnoWrap : arr0.toNat + 8 * n0.toNat < 2 ^ 64)
    (hsize : WidgetCounter.schema.size ≤ obs.length)
    (hinv : accumCounterSynthInv ro rw0 ctr0 arr0 n0 ctr arr n ((ctr0, obs) :: rest))
    (hn : n ≠ 0#64)
    (hwrite : writeFieldRW WidgetCounter.sumLens ((ctr0, obs) :: rest) ctr newSum = some rw') :
    accumCounterSynthInv ro rw0 ctr0 arr0 n0 ctr (arr + 8#64) (n - 1#64) rw' ∧
    accumCounterMeas (ctr, arr + 8#64, n - 1#64, newSum) <
      accumCounterMeas (ctr, arr, n, curSum) := by
  rcases hinv with ⟨hctr, htag, _, hle_arr, hle_n, haff⟩
  subst hctr
  have hframe := readFieldRW_writeFieldRW_of_schema_ne
    WidgetCounter.schema WidgetCounter.schema_valid
    WidgetCounter.tagLens WidgetCounter.sumLens
    (i := 1) (j := 0) (by decide) (by decide) rfl rfl (by decide)
    ro ctr obs rest newSum hsize (by decide)
  rw [hwrite, Option.bind_some] at hframe
  have htag' : readFieldRW WidgetCounter.tagLens ro rw' ctr =
      readFieldRW WidgetCounter.tagLens ro rw0 ctr := hframe.trans htag
  have ⟨hmod', hle_arr', hle_n', haff', hlt, _⟩ :=
    affine_ptr_step hnoWrap hle_arr hle_n haff hn
  exact ⟨⟨rfl, htag', hmod', hle_arr', hle_n', haff'⟩, hlt⟩

/-- Pure `whileFuel` termination & `WidgetCounter.tag` preservation proved via
    `VDec.High.whileFuel_inv` over the explicit mutable `RWRegion` state. -/
theorem accumCounter_whileFuel_terminates (ro : List ReadRegion)
    (ctr0 arr0 n0 : BitVec 64) (c0 : WidgetCounter) (arrVals : BitVec 64 → BitVec 64)
    (hnoWrap : arr0.toNat + 8 * n0.toNat < 2 ^ 64) :
    let rw0 : List RWRegion := [(ctr0, WidgetCounter.codec.encode c0)]
    ∃ s',
      VDec.High.whileFuel
        (fun st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List RWRegion =>
          !(st.2.2.1 == 0#64))
        (fun st =>
          let (ctr, arr, n, curSum, rw) := st
          let nextSum := curSum + arrVals arr
          (writeFieldRW WidgetCounter.sumLens rw ctr nextSum).map fun rw' =>
            (ctr, arr + 8#64, n - 1#64, nextSum, rw'))
        (n0.toNat + 1) (ctr0, arr0, n0, c0.sum, rw0) = some s' ∧
      accumCounterSynthInv ro rw0 ctr0 arr0 n0 s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.2 ∧
      s'.2.2.1 = 0#64 := by
  intro rw0
  let Inv : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List RWRegion) → Prop :=
    fun st =>
      accumCounterSynthInv ro rw0 ctr0 arr0 n0 st.1 st.2.1 st.2.2.1 st.2.2.2.2 ∧
      ∃ obs, st.2.2.2.2 = [(ctr0, obs)] ∧ WidgetCounter.schema.size ≤ obs.length
  obtain ⟨s', hrun, ⟨hinv', _⟩, hcond⟩ :=
    VDec.High.whileFuel_inv
      (fun st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List RWRegion =>
        !(st.2.2.1 == 0#64))
      (fun st =>
        let (ctr, arr, n, curSum, rw) := st
        let nextSum := curSum + arrVals arr
        (writeFieldRW WidgetCounter.sumLens rw ctr nextSum).map fun rw' =>
          (ctr, arr + 8#64, n - 1#64, nextSum, rw'))
      Inv
      (fun st => st.2.2.1.toNat)
      (fun ⟨ctr, arr, n, curSum, rw⟩ ⟨hinv, obs, hrw, hsize⟩ hc => by
        subst hrw
        have hn : n ≠ 0#64 := by intro h0; subst h0; simp at hc
        have hctr : ctr = ctr0 := hinv.1
        subst hctr
        have hwrite : writeFieldRW WidgetCounter.sumLens [(ctr, obs)] ctr (curSum + arrVals arr) =
            some [(ctr, writeOptField WidgetCounter.sumLens obs (curSum + arrVals arr))] :=
          writeFieldRW_head WidgetCounter.sumLens ctr obs [] (curSum + arrVals arr)
            (by dsimp [WidgetCounter.sumLens, FieldLens.u64, WidgetCounter.schema,
              Arm64.MemWidth.bytes] at hsize ⊢; omega) (by decide)
        have ⟨hinv', hlt⟩ := accumCounter_inv_step (curSum := curSum) hnoWrap hsize hinv hn hwrite
        have hsize' : WidgetCounter.schema.size ≤
            (writeOptField WidgetCounter.sumLens obs (curSum + arrVals arr)).length := by
          rw [writeOptField_length WidgetCounter.sumLens obs (curSum + arrVals arr)
            (by dsimp [WidgetCounter.sumLens, FieldLens.u64, WidgetCounter.schema,
              Arm64.MemWidth.bytes] at hsize ⊢; omega)]
          exact hsize
        refine ⟨(ctr, arr + 8#64, n - 1#64, curSum + arrVals arr,
          [(ctr, writeOptField WidgetCounter.sumLens obs (curSum + arrVals arr))]), ?_,
          ⟨hinv', _, rfl, hsize'⟩, hlt⟩
        simp [hwrite])
      (s := (ctr0, arr0, n0, c0.sum, rw0))
      ⟨accumCounter_inv_init ro rw0 ctr0 arr0 n0, WidgetCounter.codec.encode c0, rfl,
        by rw [WidgetCounter.encode_length]; exact Nat.le_refl _⟩
  have hzero : s'.2.2.1 = 0#64 := by
    have hbeq : (s'.2.2.1 == 0#64) = true := by simpa using hcond
    exact beq_iff_eq.mp hbeq
  exact ⟨s', hrun, hinv', hzero⟩

/-- Structured monadic step matching the compiled `-O2` loop (Block 2) of `accum_counter`. -/
@[expose] def accumCounterStep :
    (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) →
      MProg (VDec.High.LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (List Val))
  | (ctr, arr, n, curSum) =>
    if n == 0#64 then
      .ret (.done [])
    else
      (MProg.load arr .X64).bind fun bs =>
        let nextSum := curSum + Arm64.word64OfBytesLE bs 0
        (MProg.store ctr (Arm64.leBytes64 nextSum)).bind fun () =>
          .ret (.cont (ctr, arr + 8#64, n - 1#64, nextSum))

private theorem accum_counter_blk3_eval (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (fuel : Nat) :
    evalMonadicFuel accum_counterIR symAddr ab (fuel + 1) 3 [] = .ret [] := by
  rw [evalMonadicFuel_succ_blk (blk := accum_counter_ir_3) rfl]
  rfl

private theorem accum_counter_blk2_eq_whileStepM (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) :
    ∀ (m : Nat) (ctr arr n curSum : BitVec 64),
      n.toNat = m + 1 →
      evalMonadicFuel accum_counterIR symAddr ab (m + 2) 2
        [.i64 arr, .i64 n, .i64 curSum, .i64 ctr] =
        whileStepM accumCounterStep (m + 2) (ctr, arr, n, curSum) := by
  intro m
  induction m with
  | zero =>
    intro ctr arr n curSum hn
    have hn1 : n = 1#64 := BitVec.eq_of_toNat_eq (by simp [hn])
    subst hn1
    rw [evalMonadicFuel_succ_blk (blk := accum_counter_ir_2) rfl]
    simp only [accum_counter_ir_2, evalMonadicOps_load_step, evalMonadicOps_pure_step,
      evalMonadicOps_store_step, evalMonadicOps_nil, evalPureOp, evalCond, envGet, envGetList,
      Val.as64, decodeLoadVal, encodeStoreVal, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, MProg.readMem_bind, MProg.writeMem_bind,
      MProg.ret_bind, condHolds_ne_subPState_one, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, accum_counter_blk3_eval]
    simp only [whileStepM, accumCounterStep, MProg.load, MProg.store, MProg.readMem_bind,
      MProg.writeMem_bind, MProg.ret_bind]
    rfl
  | succ r ih =>
    intro ctr arr n curSum hn
    have hne0 : (n == 0#64) = false := by
      apply beq_false_of_ne; intro h0; subst h0; simp at hn
    have hne1 : (n == 1#64) = false := by
      apply beq_false_of_ne; intro h1; subst h1; simp at hn
    have hsub : (n - 1#64).toNat = r + 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp [hn]
    rw [evalMonadicFuel_succ_blk (blk := accum_counter_ir_2) rfl]
    simp only [accum_counter_ir_2, evalMonadicOps_load_step, evalMonadicOps_pure_step,
      evalMonadicOps_store_step, evalMonadicOps_nil, evalPureOp, evalCond, envGet, envGetList,
      Val.as64, decodeLoadVal, encodeStoreVal, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, MProg.readMem_bind, MProg.writeMem_bind,
      MProg.ret_bind, condHolds_ne_subPState_one, hne1, Bool.not_false, ↓reduceIte]
    simp only [whileStepM, accumCounterStep, hne0, Bool.false_eq_true, ↓reduceIte,
      MProg.load, MProg.store, MProg.readMem_bind, MProg.writeMem_bind, MProg.ret_bind]
    refine congrArg (MProg.readMem arr .X64) (funext fun bs => ?_)
    refine congrArg (MProg.writeMem ctr (Arm64.leBytes64 (curSum + Arm64.word64OfBytesLE bs 0))) ?_
    exact ih ctr (arr + 8#64) (n - 1#64) (curSum + Arm64.word64OfBytesLE bs 0) hsub

private theorem accum_counter_eval_eq_whileStepM (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (ctr arr n : BitVec 64) :
    evalMonadicFuel accum_counterIR symAddr ab (n.toNat + 3) 0 [.i64 ctr, .i64 arr, .i64 n] =
      if n == 0#64 then
        .ret []
      else
        (MProg.load ctr .X64).bind fun bs =>
          whileStepM accumCounterStep (n.toNat + 1) (ctr, arr, n, Arm64.word64OfBytesLE bs 0) := by
  rw [evalMonadicFuel_succ_blk (blk := accum_counter_ir_0) rfl]
  simp only [accum_counter_ir_0, evalMonadicOps_nil, MProg.ret_bind, evalCond, envGet, envGetList,
    Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  cases hm : n.toNat with
  | zero =>
    have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq (by simp [hm])
    subst hn0
    simp only [beq_self_eq_true, ↓reduceIte, accum_counter_blk3_eval]
  | succ r =>
    have hne0 : (n == 0#64) = false := by
      apply beq_false_of_ne; intro h0; subst h0; simp at hm
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    rw [evalMonadicFuel_succ_blk (blk := accum_counter_ir_1) rfl]
    simp only [accum_counter_ir_1, evalMonadicOps_load_step, evalMonadicOps_nil, envGet,
      envGetList, Val.as64, decodeLoadVal, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, MProg.load, MProg.readMem_bind, MProg.ret_bind]
    refine congrArg (MProg.readMem ctr .X64) (funext fun bs => ?_)
    exact accum_counter_blk2_eq_whileStepM symAddr ab r ctr arr n (Arm64.word64OfBytesLE bs 0) hm

/-- Hoare verification of `accumCounterStep` via `VDec.Transfer.whileStepM_ok` using the verbatim
    synthesized Houdini invariant `accumCounterSynthInv` (and `accumCounter_inv_step` /
    `readFieldRW_writeFieldRW_of_schema_ne`), proving both `WidgetCounter.tag` preservation and
    exact `WidgetCounter.sum` accumulation across arbitrary `n` mutating iterations. -/
theorem accumCounter_whileStepM_ok {callees : CalleeEnv} {tailPost : List Val → SepProp}
    (ctr0 arr0 n0 : BitVec 64) (c0 : WidgetCounter) (dq : Dfrac) (arrBytes : List (BitVec 8))
    (harrLen : arrBytes.length = 8 * n0.toNat)
    (hctrWrap : ctr0.toNat + 16 < 2 ^ 64)
    (harrWrap : arr0.toNat + 8 * n0.toNat < 2 ^ 64)
    (hdisj : ctr0.toNat + 16 ≤ arr0.toNat ∨ arr0.toNat + 8 * n0.toNat ≤ ctr0.toNat) :
    let ro : List SepRegion := [(arr0, dq, arrBytes)]
    let rw0 : List RWRegion := [(ctr0, WidgetCounter.codec.encode c0)]
    MProgOk callees ro tailPost
      (whileStepM accumCounterStep (n0.toNat + 1) (ctr0, arr0, n0, c0.sum))
      rw0 emp
      (fun rv rw' =>
        rwRegionsOwn rw' ∗ regionsOwn ro ∗
          ⌜rv = [] ∧
            rw' = [(ctr0, WidgetCounter.codec.encode
              { sum := c0.sum + sumU64Slice arrBytes 0 n0.toNat, tag := c0.tag })] ∧
            VDec.High.readFieldRW WidgetCounter.tagLens (sepRegionsToMem ro) rw' ctr0 =
              some c0.tag⌝) := by
  intro ro rw0
  have htagInit :
      VDec.High.readFieldRW WidgetCounter.tagLens (sepRegionsToMem ro) rw0 ctr0 = some c0.tag := by
    rw [readFieldRW_head WidgetCounter.tagLens (sepRegionsToMem ro) ctr0
      (WidgetCounter.codec.encode c0) []
      (by rw [WidgetCounter.encode_length]; decide) (by decide)]
    exact WidgetCounter.readOptField_tagLens c0
  let Inv : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) → List RWRegion → SepProp :=
    fun st rw =>
      ⌜accumCounterSynthInv (sepRegionsToMem ro) rw0 ctr0 arr0 n0 st.1 st.2.1 st.2.2.1 rw ∧
        rw = [(ctr0, WidgetCounter.codec.encode { sum := st.2.2.2, tag := c0.tag })] ∧
        st.2.2.2 + sumU64Slice arrBytes (n0.toNat - st.2.2.1.toNat) st.2.2.1.toNat =
          c0.sum + sumU64Slice arrBytes 0 n0.toNat⌝ ∗ emp
  let Post : List Val → List RWRegion → SepProp :=
    fun rv rw' =>
      ⌜rv = [] ∧
        rw' = [(ctr0, WidgetCounter.codec.encode
          { sum := c0.sum + sumU64Slice arrBytes 0 n0.toNat, tag := c0.tag })] ∧
        VDec.High.readFieldRW WidgetCounter.tagLens (sepRegionsToMem ro) rw' ctr0 =
          some c0.tag⌝
  refine MProgOk.conseq ?_ (fun _ _ => bupd_intro _) (fun _ => Entails.rfl)
    (VDec.Transfer.whileStepM_ok (callees := callees) (ro := ro) (tailPost := tailPost)
      accumCounterStep Inv accumCounterMeas Post ?_
      (fuel := n0.toNat + 1) (s := (ctr0, arr0, n0, c0.sum)) (rw := rw0)
      (by simp [accumCounterMeas]))
  · rw [← emp_sepConj (P := emp)]
    refine sepConj_mono (pure_intro ⟨accumCounter_inv_init (sepRegionsToMem ro) rw0 ctr0 arr0 n0,
      rfl, by simp⟩) Entails.rfl
  · rintro ⟨ctr, arr, n, curSum⟩ rw
    apply MProgOk.pure_left
    rintro ⟨hinv, rfl, hsumAcc⟩
    dsimp only at hinv hsumAcc
    dsimp only [accumCounterStep]
    by_cases hn0 : n = 0#64
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hctr : ctr = ctr0 := hinv.1
      have htag : readFieldRW WidgetCounter.tagLens (sepRegionsToMem ro)
          [(ctr0, WidgetCounter.codec.encode { sum := curSum, tag := c0.tag })] ctr0 =
          some c0.tag := by
        have ht := hinv.2.1
        rw [hctr] at ht
        exact ht.trans htagInit
      have hcurEq : curSum = c0.sum + sumU64Slice arrBytes 0 n0.toNat := by
        simpa [sumU64Slice] using hsumAcc
      refine MProgOk.ret (Entails.trans ?_ (bupd_intro _))
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (pure_intro ⟨rfl, by rw [hcurEq], htag⟩))
    · have hne0 : (n == 0#64) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, MProg.load, MProg.store,
        MProg.readMem_bind, MProg.writeMem_bind, MProg.ret_bind]
      have hctr : ctr = ctr0 := hinv.1
      subst hctr
      have ⟨_, _, harrEq⟩ := affine_ptr_nat harrWrap hinv.2.2.2.1 hinv.2.2.2.2.1 hinv.2.2.2.2.2
      have ⟨_, _, _, _, _, hsubNat⟩ :=
        affine_ptr_step harrWrap hinv.2.2.2.1 hinv.2.2.2.2.1 hinv.2.2.2.2.2 hn0
      let idx := n0.toNat - n.toNat
      have hnPos : 0 < n.toNat :=
        Nat.pos_of_ne_zero fun h0 => hn0 (BitVec.eq_of_toNat_eq (by simp [h0]))
      have hle_nN : n.toNat ≤ n0.toNat := BitVec.le_def.mp hinv.2.2.2.2.1
      have hi_arr : 8 * idx + 8 ≤ arrBytes.length := by omega
      have hobsLen : (WidgetCounter.codec.encode { sum := curSum, tag := c0.tag }).length = 16 :=
        WidgetCounter.encode_length _
      have hread : readStateMem (sepRegionsToMem ro)
          [(ctr, WidgetCounter.codec.encode { sum := curSum, tag := c0.tag })] arr .X64 =
          some (AtomSep.Pure.readSlice arrBytes (8 * idx) 8) := by
        rw [harrEq]
        exact readStateMem_ro_disjoint_rw arr0 ctr dq arrBytes
          (WidgetCounter.codec.encode { sum := curSum, tag := c0.tag }) idx hi_arr
          (by omega) (by omega) (by omega)
      refine MProgOk.readMem hread ?_
      let nextSum := curSum + u64At arrBytes idx
      have hwriteField : writeFieldRW WidgetCounter.sumLens
          [(ctr, WidgetCounter.codec.encode { sum := curSum, tag := c0.tag })] ctr nextSum =
          some [(ctr, WidgetCounter.codec.encode { sum := nextSum, tag := c0.tag })] := by
        rw [writeFieldRW_head WidgetCounter.sumLens ctr _ [] nextSum
          (by rw [hobsLen]; decide) (by decide),
          WidgetCounter.writeOptField_sumLens]
      have hwrite : writeRWRegions
          [(ctr, WidgetCounter.codec.encode { sum := curSum, tag := c0.tag })]
          ctr (Arm64.leBytes64 nextSum) =
          some [(ctr, WidgetCounter.codec.encode { sum := nextSum, tag := c0.tag })] := by
        simpa [writeFieldRW, WidgetCounter.sumLens, FieldLens.u64] using hwriteField
      refine MProgOk.writeMem hwrite ?_
      refine MProgOk.ret (Entails.trans ?_ (bupd_intro _))
      have ⟨hinv', hlt⟩ := accumCounter_inv_step (curSum := curSum) harrWrap
        (by rw [hobsLen]; exact Nat.le_refl _) hinv hn0 hwriteField
      have hsumAcc' :
          nextSum + sumU64Slice arrBytes (n0.toNat - (n - 1#64).toNat) (n - 1#64).toNat =
            c0.sum + sumU64Slice arrBytes 0 n0.toNat := by
        have hstepSum : sumU64Slice arrBytes idx n.toNat =
            u64At arrBytes idx + sumU64Slice arrBytes (idx + 1) (n - 1#64).toNat :=
          congrArg (sumU64Slice arrBytes idx) (show n.toNat = (n - 1#64).toNat + 1 by omega)
        have hidxNext : n0.toNat - (n - 1#64).toNat = idx + 1 := by omega
        rw [hidxNext]
        dsimp only [nextSum]
        rw [BitVec.add_assoc, ← hstepSum]
        exact hsumAcc
      dsimp only [Inv]
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)
      refine Entails.trans (pure_sepConj_intro_left hlt Entails.rfl) ?_
      refine sepConj_mono Entails.rfl ?_
      exact pure_sepConj_intro_left ⟨hinv', rfl, hsumAcc'⟩ Entails.rfl

/-- Separation-logic ABI specification for `accum_counter(ctr, arr, n)` over `structOwn`. -/
@[expose] def accumCounterAbiSpec (c0 : WidgetCounter) (dq : Dfrac)
    (arrBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜arrBytes.length = 8 * rb.x2.toNat ∧
     rb.x0.toNat + 16 < 2 ^ 64 ∧
     rb.x1.toNat + 8 * rb.x2.toNat < 2 ^ 64 ∧
     (rb.x0.toNat + 16 ≤ rb.x1.toNat ∨
      rb.x1.toNat + 8 * rb.x2.toNat ≤ rb.x0.toNat)⌝ ∗
    structOwn WidgetCounter.codec rb.x0 c0 ∗
    ptsTo rb.x1 dq arrBytes
  post := fun rb _ =>
    structOwn WidgetCounter.codec rb.x0
      { sum := c0.sum + sumU64Slice arrBytes 0 rb.x2.toNat, tag := c0.tag } ∗
    ptsTo rb.x1 dq arrBytes

/-- End-to-end `AtomSep.AbiCallOk` for the real `-O2` binary `accum_counterAtom` proved via the
    synthesized Houdini invariant `accumCounterSynthInv`, `readFieldRW_writeFieldRW_of_schema_ne`,
    and `VDec.Transfer.whileStepM_ok`. -/
theorem accum_counter_synthInv_abiCallOk
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (c0 : WidgetCounter) (dq : Dfrac) (arrBytes : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded accum_counterAtom pl) :
    AbiCallOk onExit (pl.atomAddr accum_counterAtom.id) ctx
      (accumCounterAbiSpec c0 dq arrBytes) := by
  refine liftFnAtom_monadic_sound accum_counterAtom accum_counterMachCFG accum_counterHints
    accum_counterIR (calleeEnvEmpty pl []) (accumCounterAbiSpec c0 dq arrBytes) 3 0
    (fun rb => [(rb.x1, dq, arrBytes)])
    (fun rb => [(rb.x0, WidgetCounter.codec.encode c0)])
    (fun rb =>
      ⌜arrBytes.length = 8 * rb.x2.toNat ∧
       rb.x0.toNat + 16 < 2 ^ 64 ∧
       rb.x1.toNat + 8 * rb.x2.toNat < 2 ^ 64 ∧
       (rb.x0.toNat + 16 ≤ rb.x1.toNat ∨
        rb.x1.toNat + 8 * rb.x2.toNat ≤ rb.x0.toNat)⌝ ∗ emp)
    (fun rb => rb.x2.toNat + 3)
    hctx accum_counter_decompiled accum_counter_all64 rfl rfl rfl rfl {} calleeAbiEnv_empty ?_ ?_
  · intro rb
    dsimp only [accumCounterAbiSpec, structOwn, rwRegionsOwn, regionsOwn]
    refine Entails.trans ?_ (bupd_intro _)
    sep_frame
  · intro rb ab
    rw [show readCallArgVals rb 3 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] from rfl,
      show accum_counterIR.entry = 0 from rfl,
      show accum_counterIR.allocas = [] from rfl,
      accum_counter_eval_eq_whileStepM]
    simp only [allocasToRWRegions, List.nil_append]
    refine MProgOk.pure_left fun ⟨harrLen, hctrWrap, harrWrap, hdisj⟩ => ?_
    have hrx0 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x0 = rb.x0 := rfl
    have hrx1 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x1 = rb.x1 := rfl
    have hrx2 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x2 = rb.x2 := rfl
    by_cases hn0 : rb.x2 = 0#64
    · simp only [hn0, beq_self_eq_true, ↓reduceIte]
      refine MProgOk.ret (Entails.trans ?_ (bupd_intro _))
      have hrx0z : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 0#64]).x0 = rb.x0 := rfl
      have hrx1z : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 0#64]).x1 = rb.x1 := rfl
      have hrx2z : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 0#64]).x2 = 0#64 := rfl
      simp only [abiCallPost, accumCounterAbiSpec, allocasUninit, structOwn, rwRegionsOwn,
        regionsOwn, hrx0z, hrx1z, hrx2z, BitVec.toNat_ofNat, Nat.zero_mod, sumU64Slice,
        BitVec.add_zero, sepConj_emp]
      exact Entails.rfl
    · have hne0 : (rb.x2 == 0#64) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, MProg.load, MProg.readMem_bind, MProg.ret_bind]
      have hreadSum :
          ∃ bs, readStateMem (sepRegionsToMem [(rb.x1, dq, arrBytes)])
            [(rb.x0, WidgetCounter.codec.encode c0)] rb.x0 .X64 = some bs ∧
            Arm64.word64OfBytesLE bs 0 = c0.sum := by
        have h := readElem64_to_readStateMem (sepRegionsToMem [(rb.x1, dq, arrBytes)])
          rb.x0 (WidgetCounter.codec.encode c0) [] 0 c0.sum
          (by rw [WidgetCounter.encode_length]; decide) (by decide)
          (WidgetCounter.readOptField_sumLens c0)
        simpa using h
      obtain ⟨bs, hread, hbs⟩ := hreadSum
      refine MProgOk.readMem hread ?_
      rw [hbs]
      refine MProgOk.conseq Entails.rfl ?_ (fun _ => Entails.rfl)
        (accumCounter_whileStepM_ok rb.x0 rb.x1 rb.x2 c0 dq arrBytes
          harrLen hctrWrap harrWrap hdisj)
      intro rv rw'
      apply Entails.trans (by sep_perm :
        rwRegionsOwn rw' ∗ regionsOwn [(rb.x1, dq, arrBytes)] ∗
          ⌜rv = [] ∧
            rw' = [(rb.x0, WidgetCounter.codec.encode
              { sum := c0.sum + sumU64Slice arrBytes 0 rb.x2.toNat, tag := c0.tag })] ∧
            VDec.High.readFieldRW WidgetCounter.tagLens
              (sepRegionsToMem [(rb.x1, dq, arrBytes)]) rw' rb.x0 = some c0.tag⌝ ⊢
        ⌜rv = [] ∧
          rw' = [(rb.x0, WidgetCounter.codec.encode
            { sum := c0.sum + sumU64Slice arrBytes 0 rb.x2.toNat, tag := c0.tag })] ∧
          VDec.High.readFieldRW WidgetCounter.tagLens
            (sepRegionsToMem [(rb.x1, dq, arrBytes)]) rw' rb.x0 = some c0.tag⌝ ∗
          (rwRegionsOwn rw' ∗ regionsOwn [(rb.x1, dq, arrBytes)]))
      refine pure_sepConj_elim_left fun ⟨hrv, hrw', _⟩ => ?_
      subst hrv; subst hrw'
      refine Entails.trans ?_ (bupd_intro _)
      simp only [abiCallPost, accumCounterAbiSpec, allocasUninit, structOwn, rwRegionsOwn,
        regionsOwn, hrx0, hrx1, hrx2, sepConj_emp]
      exact Entails.rfl

end Loop3

/-! ## Strict Axiom Audit Pins -/

/-- info: 'VDec.Testing.InvSynth.scale_inplace_synthInv_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Testing.InvSynth.scale_inplace_synthInv_abiCallOk

/-- info: 'VDec.Testing.InvSynth.copy_u64_synthInv_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Testing.InvSynth.copy_u64_synthInv_abiCallOk

/-- info: 'VDec.Testing.InvSynth.accum_counter_synthInv_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Testing.InvSynth.accum_counter_synthInv_abiCallOk

end VDec.Testing.InvSynth
