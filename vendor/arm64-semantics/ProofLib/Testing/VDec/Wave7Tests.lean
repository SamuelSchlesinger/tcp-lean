/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.Bridge
public import ProofLib.VDec.Extract.StateBridge
public import ProofLib.VDec.Extract.MonadicBridge
import ProofLib.VDec.Transfer.CallLoop
import ProofLib.VDec.Lift.FnCert
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics

/-!
# VDec Wave 7.3 ISA Coverage End-to-End Tests (`ProofLib.Testing.VDec.Wave7Tests`)

End-to-end verification tests covering Wave 7.3 AArch64 ISA additions directly from encoded
`CodeAtom` bytes through `checkFnDecompiled_of_perBlock` to closed `AtomSep.AbiCallOk` theorems
with strict `[propext, Classical.choice, Quot.sound]` axiom pins:
1. **`BFM` (`BFI`) + `BICS` + `PRFM` (`bfiBicsPrfmAtom`)**:
   `prfm pldl1keep, [x0]; bfi x0, x1, #8, #8; bics x2, x0, x1; csel x0, x2, x0, eq; ret`.
2. **Non-SP `PostIndex` `LDPSW` + `PreIndex` `STP` (`ldpswStpWbAtom`)**:
   `ldpsw x8, x9, [x0], #8; stp x8, x9, [x1, #16]!; add x0, x0, x1; ret`.
3. **`LDP Q128` + `STP Q128` 32-byte SIMD pair copy (`memcpy32Atom`)**:
   `ldp q0, q1, [x1]; stp q0, q1, [x0]; ret` via `MProg` (`MProg.load32` + `MProg.writeMem`).
-/

set_option autoImplicit false

namespace VDec.Testing.Wave7

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

private def emptyLay : FrameLayout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
private def entryBin2 : FnBlockInHint :=
  { spOff := 0
    symLocs := CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)
    ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)]
    hasFlags := false }

/-! ## 1. `BFM` (`BFI`) + `BICS` + `PRFM` End-to-End `AtomSep.AbiCallOk` -/

/-- Encoded AArch64 `bfi_bics_prfm(x0, x1)`:
    `prfm pldl1keep, [x0]; bfi x0, x1, #8, #8; bics x2, x0, x1; csel x0, x2, x0, eq; ret`. -/
@[expose] public def bfiBicsPrfmAtom : CodeAtom :=
  { id := ⟨"bfi_bics_prfm", 1⟩, debugName := ".text.bfi_bics_prfm", align := 4, relocs := []
    bytes := [0x00#8, 0x00#8, 0x80#8, 0xf9#8, 0x20#8, 0x1c#8, 0x78#8, 0xb3#8, 0x02#8, 0x00#8,
      0x21#8, 0xea#8, 0x40#8, 0x00#8, 0x80#8, 0x9a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8] }

/-- Functional spec of `bfi_bics_prfm(a, b)`: insert low byte of `b` into bits `[15:8]` of `a`,
    test `y &&& ~~~b == 0` via `BICS`, and select `0` when zero else `y`. -/
@[expose] public def bfiBicsPrfmSpec (a b : BitVec 64) : BitVec 64 :=
  let y := Arm64.evalBitfield .W64 .BFM a b 56 7
  if (y &&& ~~~b) == 0#64 then 0#64 else y

private def bfiBicsPrfmMach : FnMachCFG :=
  { entry := 0, symSigs := []
    blocks := [{
      startOff := 0
      insts := [
        { inst := .prfm 0#5 (.Offset (.gpr 0#5) 0#64), reloc := .none },
        { inst := .bitfield .W64 .BFM (.gpr 0#5) (.gpr 1#5) 56 7, reloc := .none },
        { inst := .logicalShift .W64 .BICS (.gpr 2#5) (.gpr 0#5) (.gpr 1#5) .LSL 0, reloc := .none },
        { inst := .condSelect .W64 .CSEL (.gpr 0#5) (.gpr 2#5) (.gpr 0#5) .EQ, reloc := .none }]
      term := some { inst := .ret (.gpr 30#5), reloc := .none } }] }

private def bfiBicsPrfmHints : FnHints :=
  { layout := emptyLay, blockIns := [entryBin2], retRegs := [(.gpr 0#5, .i64)] }
private def bfiBicsPrfmIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64], retTys := [.i64], allocas := []
    blocks := [{
      params := [.i64, .i64]
      ops := [.pure (.bfm64 56 7) [1, 0], .pure .bic64 [0, 1], .pure .not64 [2],
        .pure .andFlags64 [2, 0], .pure (.csel64 .EQ) [2, 3, 0]]
      term := .ret [0] }] }
private theorem bfiBicsPrfm_decompiled :
    checkFnDecompiled bfiBicsPrfmAtom bfiBicsPrfmMach bfiBicsPrfmHints bfiBicsPrfmIR = true :=
  checkFnDecompiled_of_perBlock [([], bfiBicsPrfmAtom.bytes)] [] [0]
    (by decide +kernel) (.cons (by decide +kernel) .nil) (.cons (by decide +kernel) .nil)
private def bfiBicsPrfmProg : PureProg := { fn := bfiBicsPrfmIR, maxFuel := 1 }
private theorem bfiBicsPrfm_extractPure :
    extractPure bfiBicsPrfmIR = some bfiBicsPrfmProg := by decide +kernel

public theorem bfiBicsPrfm_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded bfiBicsPrfmAtom pl) :
    AbiCallOk onExit (pl.atomAddr bfiBicsPrfmAtom.id) ctx
      (pureAbiSpec 0 (fun _ => True) (fun _ => []) (fun rb => bfiBicsPrfmSpec rb.x0 rb.x1)) :=
  liftFnAtom_extractPure_sound bfiBicsPrfmAtom bfiBicsPrfmMach bfiBicsPrfmHints
    bfiBicsPrfmIR bfiBicsPrfmProg 2 (fun _ => True) (fun _ => [])
    (fun rb => bfiBicsPrfmSpec rb.x0 rb.x1)
    hctx bfiBicsPrfm_decompiled (by decide +kernel) rfl rfl rfl bfiBicsPrfm_extractPure {}
    (fun rb _ => by
      rw [show readCallArgVals rb 2 = [.i64 rb.x0, .i64 rb.x1] from rfl]
      dsimp only [bfiBicsPrfmProg, bfiBicsPrfmIR, bfiBicsPrfmSpec]
      simp only [evalPure, evalPureFuel, evalPureOps, evalPureOp, envGet, envGetList,
        Val.as64, Val.asFlags, Arm64.ConditionHolds, logicalPState, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, List.getElem?_cons_zero, bind,
        Option.bind]
      by_cases h : (Arm64.evalBitfield .W64 .BFM rb.x0 rb.x1 56 7 &&& ~~~rb.x1) == 0#64
      · simp [beq_iff_eq.mp h]
      · simp [h])

/-! ## 2. Non-SP `PostIndex` `LDPSW` + `PreIndex` `STP` End-to-End `AtomSep.AbiCallOk` -/

/-- Encoded AArch64 `ldpsw_stp_wb(x0 = src, x1 = dst)`:
    `ldpsw x8, x9, [x0], #8; stp x8, x9, [x1, #16]!; add x0, x0, x1; ret`. -/
@[expose] public def ldpswStpWbAtom : CodeAtom :=
  { id := ⟨"ldpsw_stp_wb", 1⟩, debugName := ".text.ldpsw_stp_wb", align := 4, relocs := []
    bytes := [0x08#8, 0x24#8, 0xc1#8, 0x68#8, 0x28#8, 0x24#8, 0x81#8, 0xa9#8, 0x00#8, 0x00#8,
      0x01#8, 0x8b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8] }

private def ldpswStpWbMach : FnMachCFG :=
  { entry := 0, symSigs := []
    blocks := [{
      startOff := 0
      insts := [
        { inst := .ldp .W64 true (.gpr 8#5) (.gpr 9#5) (.PostIndex (.gpr 0#5) 8#64), reloc := .none },
        { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.PreIndex (.gpr 1#5) 16#64), reloc := .none },
        { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0, reloc := .none }]
      term := some { inst := .ret (.gpr 30#5), reloc := .none } }] }

private def ldpswStpWbHints : FnHints :=
  { layout := emptyLay, blockIns := [entryBin2], retRegs := [(.gpr 0#5, .i64)] }
private def ldpswStpWbIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64], retTys := [.i64], allocas := []
    blocks := [{
      params := [.i64, .i64]
      ops := [.pure (.const64 8#64) [], .pure .add64 [2, 0], .load .X64 false true 3,
        .pure .trunc64to32 [0], .pure .sext32to64 [0], .pure (.lsr64Imm 32) [2],
        .pure .trunc64to32 [0], .pure .sext32to64 [0], .pure (.const64 16#64) [],
        .pure .add64 [9, 0], .storePair64 0 5 2, .pure .add64 [8, 0]]
      term := .ret [0] }] }
private theorem ldpswStpWb_decompiled :
    checkFnDecompiled ldpswStpWbAtom ldpswStpWbMach ldpswStpWbHints ldpswStpWbIR = true :=
  checkFnDecompiled_of_perBlock [([], ldpswStpWbAtom.bytes)] [] [0]
    (by decide +kernel) (.cons (by decide +kernel) .nil) (.cons (by decide +kernel) .nil)
private def ldpswStpWbProg : StateProg := { fn := ldpswStpWbIR, maxFuel := 1 }
private theorem ldpswStpWb_extractState :
    extractState ldpswStpWbIR = some ldpswStpWbProg := by decide +kernel

private def pack32 (w0 w1 : BitVec 32) : BitVec 64 :=
  BitVec.ofNat 64 (2 ^ 32 * w1.toNat + w0.toNat)
private theorem pack32_toNat (w0 w1 : BitVec 32) :
    (pack32 w0 w1).toNat = 2 ^ 32 * w1.toNat + w0.toNat := by
  have hlt : 2 ^ 32 * w1.toNat + w0.toNat < 2 ^ 64 := by
    calc 2 ^ 32 * w1.toNat + w0.toNat < 2 ^ 32 * w1.toNat + 2 ^ 32 := Nat.add_lt_add_left w0.isLt _
      _ = 2 ^ 32 * (w1.toNat + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_left _ w1.isLt
      _ = 2 ^ 64 := by decide
  simp only [pack32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
private theorem extract_pack32_lo (w0 w1 : BitVec 32) (s : Nat) (hs : s ≤ 24) :
    (pack32 w0 w1).extractLsb' s 8 = w0.extractLsb' s 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, pack32_toNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ 32 = 2 ^ s * (2 ^ 8 * 2 ^ (24 - s)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [hpow, Nat.mul_assoc, Nat.mul_add_div (Nat.two_pow_pos s), Nat.mul_assoc, Nat.mul_add_mod]
private theorem extract_pack32_hi (w0 w1 : BitVec 32) (s : Nat) :
    (pack32 w0 w1).extractLsb' (32 + s) 8 = w1.extractLsb' s 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, pack32_toNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    Nat.mul_add_div (Nat.two_pow_pos 32), Nat.div_eq_of_lt w0.isLt, Nat.add_zero]
private theorem leBytes64_pack32 (w0 w1 : BitVec 32) :
    Arm64.leBytes64 (pack32 w0 w1) = Arm64.leBytes32 w0 ++ Arm64.leBytes32 w1 := by
  simp only [Arm64.leBytes64, Arm64.leBytes32, List.cons_append, List.nil_append,
    extract_pack32_lo w0 w1 0 (by omega), extract_pack32_lo w0 w1 8 (by omega),
    extract_pack32_lo w0 w1 16 (by omega), extract_pack32_lo w0 w1 24 (by omega),
    extract_pack32_hi w0 w1 0, extract_pack32_hi w0 w1 8,
    extract_pack32_hi w0 w1 16, extract_pack32_hi w0 w1 24]
private theorem pack32_truncate_lo (w0 w1 : BitVec 32) : (pack32 w0 w1).truncate 32 = w0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate, BitVec.toNat_setWidth, pack32_toNat, Nat.mul_add_mod, Nat.mod_eq_of_lt w0.isLt]
private theorem pack32_lsr32_truncate (w0 w1 : BitVec 32) :
    ((pack32 w0 w1) >>> 32).truncate 32 = w1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, pack32_toNat,
    Nat.shiftRight_eq_div_pow, Nat.mul_add_div (Nat.two_pow_pos 32), Nat.div_eq_of_lt w0.isLt,
    Nat.add_zero, Nat.mod_eq_of_lt w1.isLt]
private theorem readOptBytes_map_some : ∀ bs : List (BitVec 8), readOptBytes (bs.map some) = some bs
  | [] => rfl
  | _ :: rest => by simp [readOptBytes, readOptBytes_map_some rest]

/-- ABI contract for `ldpsw_stp_wb(x0 = src, x1 = dst)`: loads two signed 32-bit words from `x0`
    (post-incrementing `x0` by 8), stores both sign-extended 64-bit words at `x1 + 16`
    (pre-incrementing `x1` by 16), and returns `(x0 + 8) + (x1 + 16)`. -/
@[expose] public def ldpswStpWbSpec (w0 w1 : BitVec 32) : AbiSpec :=
  stateAbiSpec 0 (fun _ => True) (fun _ => [])
    (fun rb => [RWRegion.init rb.x0 (Arm64.leBytes32 w0 ++ Arm64.leBytes32 w1),
      RWRegion.uninit (rb.x1 + 16#64) 16])
    (fun rb => (rb.x0 + 8#64) + (rb.x1 + 16#64))
    (fun rb => [RWRegion.init rb.x0 (Arm64.leBytes32 w0 ++ Arm64.leBytes32 w1),
      RWRegion.init (rb.x1 + 16#64)
        (Arm64.leBytes64 (w0.signExtend 64) ++ Arm64.leBytes64 (w1.signExtend 64))])

public theorem ldpswStpWb_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded ldpswStpWbAtom pl)
    (w0 w1 : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr ldpswStpWbAtom.id) ctx (ldpswStpWbSpec w0 w1) :=
  liftFnAtom_extractState_sound ldpswStpWbAtom ldpswStpWbMach ldpswStpWbHints
    ldpswStpWbIR ldpswStpWbProg 2 (fun _ => True) (fun _ => []) _ _ _
    hctx ldpswStpWb_decompiled (by decide +kernel) rfl rfl rfl ldpswStpWb_extractState {}
    (fun rb _ => by
      have hsrc : Arm64.leBytes32 w0 ++ Arm64.leBytes32 w1 = Arm64.leBytes64 (pack32 w0 w1) :=
        (leBytes64_pack32 w0 w1).symm
      have hlenSrc : (Arm64.leBytes32 w0 ++ Arm64.leBytes32 w1).length = 8 := by
        rw [hsrc]; exact AtomSep.Pure.leBytes64_length _
      have hlenDst : (Arm64.leBytes64 (w0.signExtend 64) ++ Arm64.leBytes64 (w1.signExtend 64)).length = 16 := by
        simp [AtomSep.Pure.leBytes64_length]
      have htake8 : (Arm64.leBytes64 (pack32 w0 w1)).take 8 = Arm64.leBytes64 (pack32 w0 w1) :=
        List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
      have hread : readStateMem [] [RWRegion.init rb.x0 (Arm64.leBytes32 w0 ++ Arm64.leBytes32 w1),
            RWRegion.uninit (rb.x1 + 16#64) 16] rb.x0 .X64 = some (Arm64.leBytes64 (pack32 w0 w1)) := by
        simp only [readStateMem, readRWRegions, RWRegion.init, List.length_map, hsrc,
          AtomSep.Pure.leBytes64_length, BitVec.sub_self, BitVec.toNat_zero, MemWidth.bytes,
          Nat.zero_add, Nat.le_refl, decide_true, ↓reduceIte, readOptSlice, List.drop_zero,
          ← List.map_take, htake8, readOptBytes_map_some]
      have hwrite : writeRWRegions [RWRegion.init rb.x0 (Arm64.leBytes32 w0 ++ Arm64.leBytes32 w1),
            RWRegion.uninit (rb.x1 + 16#64) 16] (rb.x1 + 16#64)
            (Arm64.leBytes64 (w0.signExtend 64) ++ Arm64.leBytes64 (w1.signExtend 64)) =
          some [RWRegion.init rb.x0 (Arm64.leBytes32 w0 ++ Arm64.leBytes32 w1),
            RWRegion.init (rb.x1 + 16#64)
              (Arm64.leBytes64 (w0.signExtend 64) ++ Arm64.leBytes64 (w1.signExtend 64))] := by
        have hnot : ¬ ((rb.x1 + 16#64 - rb.x0).toNat + 16 ≤ 8) := by omega
        simp only [writeRWRegions, RWRegion.init, RWRegion.uninit, List.length_map, hlenSrc,
          hlenDst, hnot, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.sub_self,
          BitVec.toNat_zero, List.length_replicate, Nat.zero_add, Nat.le_refl, decide_true,
          writeOptSlice, List.take_zero, List.nil_append, List.drop_replicate, Nat.sub_self,
          List.replicate_zero, List.append_nil, Option.map]
      rw [show readCallArgVals rb 2 = [.i64 rb.x0, .i64 rb.x1] from rfl]
      dsimp only [ldpswStpWbProg, ldpswStpWbIR]
      simp only [evalState, evalStateFuel, evalStateOps, evalPureOp, envGet, envGetList,
        Val.as64, Val.as32, decodeLoadVal, sepRegionsToMem, List.map_nil, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, List.getElem?_cons_zero, bind,
        Option.bind, hread, show 32 % 64 = 32 from rfl, AtomSep.Pure.word64OfBytesLE_leBytes64,
        pack32_truncate_lo, pack32_lsr32_truncate, hwrite])

/-! ## 3. `LDP Q128` + `STP Q128` (`memcpy32`) via `MProg` (`MProg.load32` + `MProg.writeMem`) -/

/-- Encoded AArch64 `memcpy32(x0 = dst, x1 = src)` (12 bytes):
    `ldp q0, q1, [x1]; stp q0, q1, [x0]; ret`. -/
@[expose] public def memcpy32Atom : CodeAtom :=
  { id := ⟨"memcpy32", 1⟩, debugName := ".text.memcpy32", align := 4, relocs := []
    bytes := [0x20#8, 0x04#8, 0x40#8, 0xad#8, 0x00#8, 0x04#8, 0x00#8, 0xad#8, 0xc0#8, 0x03#8,
      0x5f#8, 0xd6#8] }

/-- Separation-logic ABI contract for `memcpy32(x0 = dst, x1 = src)`: copies 32 bytes from
    fractional read-only `ptsTo x1 dq bs` into `ptsToUninit x0 32`. -/
@[expose] public def memcpy32AbiSpec (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜bs.length = 32⌝ ∗ ptsToUninit rb.x0 32 ∗ ptsTo rb.x1 dq bs
  post rb _ := ptsTo rb.x0 .full bs ∗ ptsTo rb.x1 dq bs

private def memcpy32Mach : FnMachCFG :=
  { entry := 0, symSigs := []
    blocks := [{
      startOff := 0
      insts := [
        { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 1#5) 0#64), reloc := .none },
        { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 0#5) 0#64), reloc := .none }]
      term := some { inst := .ret (.gpr 30#5), reloc := .none } }] }

private def memcpy32Hints : FnHints :=
  { layout := emptyLay, blockIns := [entryBin2], retRegs := [] }
private def memcpy32IR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64], retTys := [], allocas := []
    blocks := [{ params := [.i64, .i64], ops := [.loadPairQ 0, .storePairQ 3 1 0], term := .ret [] }] }
private theorem memcpy32_decompiled :
    checkFnDecompiled memcpy32Atom memcpy32Mach memcpy32Hints memcpy32IR = true :=
  checkFnDecompiled_of_perBlock [([], memcpy32Atom.bytes)] [] [0]
    (by decide +kernel) (.cons (by decide +kernel) .nil) (.cons (by decide +kernel) .nil)
private theorem memcpy32_monadic_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (dst src : BitVec 64) :
    evalMonadicFuel memcpy32IR symAddr ab 1 0 [.i64 dst, .i64 src] =
      (MProg.load32 src).bind fun bs =>
        .writeMem dst (Arm64.leBytes128 (Arm64.word128OfBytesLE (bs.take 16) 0) ++
           Arm64.leBytes128 (Arm64.word128OfBytesLE (bs.drop 16) 0)) (.ret []) := rfl
private theorem leBytes128_pair_roundtrip (bs : List (BitVec 8)) (hlen : bs.length = 32) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE (bs.take 16) 0) ++
      Arm64.leBytes128 (Arm64.word128OfBytesLE (bs.drop 16) 0) = bs := by
  have h1 : 0 + 16 ≤ (bs.take 16).length := by simp [hlen]
  have h2 : 0 + 16 ≤ (bs.drop 16).length := by simp [hlen]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE h1, AtomSep.Pure.leBytes128_word128OfBytesLE h2]
  simp only [List.drop_zero, List.take_take, Nat.min_self]
  have htake : (bs.drop 16).take 16 = bs.drop 16 := List.take_of_length_le (by simp [hlen])
  rw [htake, List.take_append_drop]
private theorem ptsToUninit_ptsTo_ne {dst src : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlen : bs.length = 32) (heq : dst = src) : ptsToUninit dst 32 ∗ ptsTo src dq bs ⊢ ⌜False⌝ := by
  subst heq; exact Entails.trans ptsToUninit_disjoint_ptsTo (pure_elim fun h => by omega)

public theorem memcpy32_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded memcpy32Atom pl)
    (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcpy32Atom.id) ctx (memcpy32AbiSpec dq bs) := by
  refine liftFnAtom_monadic_sound memcpy32Atom memcpy32Mach memcpy32Hints memcpy32IR
    (calleeEnvEmpty pl []) (memcpy32AbiSpec dq bs) 2 0
    (fun rb => [⟨rb.x1, dq, bs⟩]) (fun rb => [RWRegion.uninit rb.x0 32])
    (fun rb => ⌜bs.length = 32 ∧ rb.x0 ≠ rb.x1⌝ ∗ emp) (fun _ => 1)
    hctx memcpy32_decompiled (by decide +kernel) rfl rfl rfl rfl {} calleeAbiEnv_empty ?_ ?_
  · intro rb; dsimp only [memcpy32AbiSpec]
    refine pure_sepConj_elim_left fun hlen => ?_
    by_cases heq : rb.x0 = rb.x1
    · exact Entails.trans (ptsToUninit_ptsTo_ne hlen heq) (pure_elim False.elim)
    · have hpair : bs.length = 32 ∧ rb.x0 ≠ rb.x1 := ⟨hlen, heq⟩
      refine Entails.trans ?_ (bupd_intro _)
      simp only [rwRegionsOwn, regionsOwn, RWRegion.uninit, sepConj_emp]
      exact Entails.trans (sepConj_mono (ptsToUninit_to_rwBytesOwn rb.x0 32) Entails.rfl)
        (Entails.trans (pure_sepConj_intro_left hpair Entails.rfl) (by sep_perm))
  · intro rb ab
    rw [show readCallArgVals rb 2 = [.i64 rb.x0, .i64 rb.x1] from rfl,
      show memcpy32IR.entry = 0 from rfl, memcpy32_monadic_eq, show memcpy32IR.allocas = [] from rfl]
    simp only [allocasToRWRegions, List.nil_append, MProg.load32, MProg.readMem32_bind, MProg.ret_bind]
    refine .pure_left fun ⟨hlen, hne⟩ => ?_
    have hneOff : (rb.x1 - rb.x0).toNat ≠ 0 := fun hz => by
      have h0 : rb.x1 - rb.x0 = 0#64 := BitVec.eq_of_toNat_eq hz; exact hne (by bv_omega)
    have hread : readStateMem32 (sepRegionsToMem [⟨rb.x1, dq, bs⟩]) [RWRegion.uninit rb.x0 32]
        rb.x1 = some bs := by
      have hnot : ¬ ((rb.x1 - rb.x0).toNat + 32 ≤ 32) := by omega
      have htake32 : bs.take 32 = bs := List.take_of_length_le (by omega)
      simp only [readStateMem32, readRWRegions32, RWRegion.uninit, List.length_replicate, hnot,
        decide_false, Bool.false_eq_true, ↓reduceIte, sepRegionsToMem, List.map_cons, List.map_nil,
        readMemRegions32, BitVec.sub_self, BitVec.toNat_zero, hlen, Nat.zero_add, Nat.le_refl,
        decide_true, AtomSep.Pure.readSlice, List.drop_zero, htake32]
    refine .readMem32 hread ?_; rw [leBytes128_pair_roundtrip bs hlen]
    have hwrite : writeRWRegions [RWRegion.uninit rb.x0 32] rb.x0 bs = some [RWRegion.init rb.x0 bs] := by
      simp only [writeRWRegions, RWRegion.uninit, RWRegion.init, BitVec.sub_self, BitVec.toNat_zero,
        hlen, List.length_replicate, Nat.zero_add, Nat.le_refl, decide_true, ↓reduceIte,
        writeOptSlice, List.take_zero, List.nil_append, List.length_map, List.drop_replicate,
        Nat.sub_self, List.replicate_zero, List.append_nil]
    refine .writeMem hwrite (.ret ?_)
    simp only [rwRegionsOwn, regionsOwn, RWRegion.init, abiCallPost, memcpy32AbiSpec,
      allocasUninit, sepConj_emp]
    rw [show regsOfArgs [.i64 rb.x0, .i64 rb.x1] = { x0 := rb.x0, x1 := rb.x1 } from rfl]
    exact Entails.trans (sepConj_mono (rwBytesOwn_to_ptsTo rb.x0 bs) Entails.rfl) (bupd_intro _)

/-! ## 4. Strict 3-Axiom Pinning (`[propext, Classical.choice, Quot.sound]`) -/

/-- info: 'VDec.Testing.Wave7.bfiBicsPrfm_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bfiBicsPrfm_abiCallOk

/-- info: 'VDec.Testing.Wave7.ldpswStpWb_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ldpswStpWb_abiCallOk

/-- info: 'VDec.Testing.Wave7.memcpy32_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memcpy32_abiCallOk

/-! ## 5. Monadic Combinators, `sret` Ergonomics, & `tailReclaim` Unit Tests -/

section MonadicCombinatorsAndSretTests

open VDec.High VDec.Transfer

/-- `whileStepMCtx_ok` and `MProgOk.whileStepMCtx_inv` work with non-`none` `tailReclaim`. -/
theorem whileStepMCtx_nonNone_tailReclaim_test
    (callees : CalleeEnv) (ab : AllocaId → BitVec 64) (stepVal : BitVec 64) (n : Nat) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (whileStepMCtx stepVal
        (fun c (st : Nat × BitVec 64) =>
          if st.1 = 0 then .ret (.done st.2) else .ret (.cont (st.1 - 1, st.2 + c)))
        (n + 1) (n, 0#64))
      [] emp
      (fun r rw' => rwRegionsOwn rw' ∗ regionsOwn [] ∗ ⌜r = BitVec.ofNat 64 n * stepVal⌝)
      (allocaTailReclaim ab [16]) := by
  have h := whileStepMCtx_ok
    (callees := callees) (ro := []) (tailPost := fun _ => ⌜False⌝)
    (tailReclaim := allocaTailReclaim ab [16])
    stepVal
    (fun c (st : Nat × BitVec 64) =>
      if st.1 = 0 then .ret (.done st.2) else .ret (.cont (st.1 - 1, st.2 + c)))
    (fun (st : Nat × BitVec 64) _ =>
      ⌜st.2 + BitVec.ofNat 64 st.1 * stepVal = BitVec.ofNat 64 n * stepVal⌝ ∗ emp)
    (fun st => st.1)
    (fun r _ => ⌜r = BitVec.ofNat 64 n * stepVal⌝)
    (fun ⟨k, acc⟩ rw' => by
      refine .pure_left fun hinv => ?_
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte]
        refine .ret (Entails.trans ?_ (bupd_intro _))
        have hacc : acc = BitVec.ofNat 64 n * stepVal := by
          simpa using hinv
        exact sepConj_mono_right _ (sepConj_mono_right _ (pure_intro hacc))
      · simp only [hk, ↓reduceIte]
        refine .ret (Entails.trans ?_ (bupd_intro _))
        have hlt : k - 1 < k := by omega
        have hinv' : (acc + stepVal) + BitVec.ofNat 64 (k - 1) * stepVal = BitVec.ofNat 64 n * stepVal := by
          have hk1 : BitVec.ofNat 64 k = BitVec.ofNat 64 (k - 1) + 1#64 := by
            rw [show k = (k - 1) + 1 by omega, BitVec.ofNat_add]; rfl
          rw [hk1, BitVec.add_mul, BitVec.one_mul] at hinv
          rw [BitVec.add_assoc, BitVec.add_comm stepVal]
          exact hinv
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
        exact pure_sepConj_intro_left hlt (pure_sepConj_intro_left hinv' Entails.rfl))
    (fuel := n + 1) (s := (n, 0#64)) (rw := []) (by omega)
  exact h.conseq_pre (pure_sepConj_intro_left (by simp) Entails.rfl)

/-- Transient single-region `rw = []` load/store combinators compose cleanly with `do` notation. -/
theorem transient_ptsTo_load_store_test
    (callees : CalleeEnv) (a4 a16 a2 a8 dst4 dst8 : BitVec 64)
    (bs4 bs16 : List (BitVec 8)) (v16 : BitVec 16) (old64 new64 : BitVec 64)
    (tr : SepProp) (h4 : bs4.length = 4) (h16 : bs16.length = 16) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        let r4 ← MProg.load a4 .W32
        let r16 ← MProg.load16 a16
        let r2 ← MProg.load a2 .H16
        let r8 ← MProg.load a8 .X64
        MProg.store dst4 r4
        MProg.store a8 (Arm64.leBytes64 new64)
        MProg.store dst8 (Arm64.leBytes64 (Arm64.word64OfBytesLE r8 0))
        MProg.ret (r4, r16, r2, r8))
      []
      (ptsTo a4 .full bs4 ∗ ptsTo a16 .full bs16 ∗ ptsToU16 a2 .full v16 ∗
        ptsToU64 a8 .full old64 ∗ ptsToUninit dst4 4 ∗ ptsToUninit dst8 8)
      (fun res _ =>
        ⌜res = (bs4, bs16, Arm64.leBytes16 v16, Arm64.leBytes64 old64)⌝ ∗
        ptsTo a4 .full bs4 ∗ ptsTo a16 .full bs16 ∗ ptsToU16 a2 .full v16 ∗
        ptsToU64 a8 .full new64 ∗ ptsTo dst4 .full bs4 ∗ ptsToU64 dst8 .full old64)
      (some tr) := by
  refine mprog_load_ptsTo h4 (by sep_perm) ?_
  refine mprog_load16_ptsTo h16 (by sep_perm) ?_
  refine mprog_load_u16 (v := v16) (by sep_perm) ?_
  refine mprog_load_u64 (v := old64) (by sep_perm) ?_
  refine mprog_store_ptsToUninit h4 (by sep_perm) ?_
  refine mprog_store_u64 (oldV := old64) (by sep_perm) ?_
  dsimp only [MProg.bind]
  rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
  refine mprog_store_u64_uninit (by sep_perm) ?_
  refine MProgOk.ret (Entails.trans ?_ (bupd_intro _))
  simp only [rwRegionsOwn, regionsOwn, emp_sepConj]
  exact pure_sepConj_intro_left trivial (by sep_perm)

/-- `mprog_call0_bind` and `mprog_call1_bind` compose with `rw = []` and non-`none` `tailReclaim`. -/
theorem mprog_call0_call1_bind_test
    (callees : CalleeEnv) (sym0 sym1 : SymId) (spec0 spec1 : IRCallSpec)
    (P0 P1 Q1 : SepProp) (tr : SepProp)
    (hcall0 : callees.hasCall sym0 spec0)
    (hcall1 : callees.hasCall sym1 spec1)
    (hpre0 : P0 ⊢ spec0.pre [])
    (hpost0 : spec0.post [] [] ⊢ P1)
    (hpre1 : P1 ⊢ spec1.pre [.i64 7#64])
    (hpost1 : ∀ r0 : BitVec 64, spec1.post [.i64 7#64] [.i64 r0] ⊢ Q1) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        let _ ← MProg.doCall sym0 [] 0
        let rv ← MProg.doCall sym1 [.i64 7#64] 1
        MProg.ret rv)
      [] P0 (fun _ _ => Q1) (some tr) := by
  refine mprog_call0_bind hcall0 (R := emp)
    (Entails.trans (Entails.trans hpre0 (by sep_perm)) (bupd_intro _))
    (Entails.trans (Entails.trans (by sep_perm) hpost0) (bupd_intro _)) ?_
  refine mprog_call1_bind hcall1 (R := emp)
    (Entails.trans (Entails.trans hpre1 (by sep_perm)) (bupd_intro _))
    (fun r0 => Entails.trans (Entails.trans (by sep_perm) (hpost1 r0)) (bupd_intro _)) ?_
  intro r0
  refine MProgOk.ret (Entails.trans ?_ (bupd_intro _))
  simp only [rwRegionsOwn, regionsOwn, emp_sepConj]
  exact Entails.rfl

/-- `evalMProgPure_load_do` and `evalMProgPure_store_do` unfold `do`-bound `MProg.load`/`store`. -/
private theorem evalMProgPure_load_store_do_test (addr : BitVec 64) (v w : BitVec 64) :
    evalMProgPure []
      (do
        let bs ← MProg.load addr .X64
        MProg.store addr (Arm64.leBytes64 w)
        MProg.ret bs)
      [RWRegion.init addr (Arm64.leBytes64 v)] =
      some (Arm64.leBytes64 v, [RWRegion.init addr (Arm64.leBytes64 w)]) := by
  rw [evalMProgPure_load_do]
  have hr : readStateMem [] [RWRegion.init addr (Arm64.leBytes64 v)] addr .X64 =
      some (Arm64.leBytes64 v) := by
    simp [readStateMem, readRWRegions, RWRegion.init, readOptSlice, readOptBytes, Arm64.leBytes64]
  rw [hr]
  dsimp only
  rw [evalMProgPure_store_do]
  have hw : writeRWRegions [RWRegion.init addr (Arm64.leBytes64 v)] addr (Arm64.leBytes64 w) =
      some [RWRegion.init addr (Arm64.leBytes64 w)] := by
    simp [writeRWRegions, RWRegion.init, writeOptSlice, Arm64.leBytes64]
  rw [hw]
  rfl

/-- `FrameLayout.allAllocasNonNull_withMaxCalleeStack` works on symbolic `mcs`. -/
private theorem allAllocasNonNull_symbolic_mcs_test (lay : FrameLayout) (mcs : Nat)
    (hpos : 0 < mcs) :
    ({ lay with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
  FrameLayout.allAllocasNonNull_withMaxCalleeStack lay hpos

private theorem allAllocasNonNull_symbolic_mcs_le_test (lay : FrameLayout) (mcs : Nat)
    (h : lay.allAllocasNonNull = true) (hle : lay.maxCalleeStack ≤ mcs) :
    ({ lay with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
  FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le lay h hle

/-- 4-arg `sret` `OnlyArgsRetsSret` proves instantaneously with `{}` (zero `writeGpr` unfolding),
    and `abiCallPost_0..2` / `abiCallPostSret_0..2` simplify via `ir_abi_simp`. -/
private def widgetSret4Spec : AbiSpec where
  stackNeed := 16384
  pre rb := ptsToUninit rb.x8 16 ∗ ptsToU64 rb.x0 .full rb.x1 ∗ ptsToU64 rb.x2 .full rb.x3
  post rb rb' := ptsToU64 rb.x8 .full rb'.x0 ∗ ptsToU64 rb.x0 .full rb.x1 ∗ ptsToU64 rb.x2 .full rb.x3

private theorem widgetSret4_only : OnlyArgsRetsSret 4 1 widgetSret4Spec := {}

private theorem abiCallPost_ir_abi_simp_test (s : AbiSpec) (sret a0 a1 r0 r1 : BitVec 64) :
    abiCallPost s [.i64 a0] 0 [] = s.post { x0 := a0 } {} ∧
    abiCallPost s [.i64 a0] 1 [.i64 r0] = s.post { x0 := a0 } { x0 := r0 } ∧
    abiCallPost s [.i64 a0, .i64 a1] 2 [.i64 r0, .i64 r1] = s.post { x0 := a0, x1 := a1 } { x0 := r0, x1 := r1 } ∧
    abiCallPostSret s [.i64 sret, .i64 a0] 0 [] = s.post { x8 := sret, x0 := a0 } {} ∧
    abiCallPostSret s [.i64 sret, .i64 a0] 1 [.i64 r0] = s.post { x8 := sret, x0 := a0 } { x0 := r0 } ∧
    abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] 2 [.i64 r0, .i64 r1] =
      s.post { x8 := sret, x0 := a0, x1 := a1 } { x0 := r0, x1 := r1 } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ir_abi_simp)

/-- Large stack sum `16384 = 112 + 16272` in `hstack` discharges via default tactic with no deep recursion. -/
private def largeStackHints : FnHints :=
  { layout := { frameSize := 112, maxCalleeStack := 16272, regions := [] }
    retRegs := abiRetRegs 1
    blockIns := [] }

private def sret4EntryBin : FnBlockInHint :=
  { spOff := 0
    symLocs := []
    ssaLocs := abiEntryLocsSret 4
    hasFlags := false }

private theorem large_stack_hstack_default_test (flavor : AbiFlavor) :
    FnAbiBridge largeStackHints sret4EntryBin
      (abiCallSpecSret 4 1 widgetSret4Spec) widgetSret4Spec flavor :=
  fnAbiBridge_of_only_sret (hlocs := rfl) (hrets := rfl) (honly := widgetSret4_only)

/-- `calleeEntryOk_abi_atTarget` and `calleeEntryOk_abi_sret_atTarget` accept a free `pl : LinkPlacement`
    using the default `hndef` tactic. -/
private theorem calleeEntryOk_free_pl_default_hndef_test
    (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (mcs : Nat) (calleeId : AtomId)
    (P : IRCallSpec → Prop)
    (hok : ∀ off irSpec,
      (∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
        r.addend = 0 ∧ r.target = .atom calleeId 0) →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpec 1 1 abiSpec ∧ OnlyArgsRets 1 1 abiSpec ∧
        abiSpec.stackNeed ≤ mcs ∧ AbiCallOk onExit (pl.callTarget atom.id off (.atom calleeId 0)) ctx abiSpec)
    (hself : ∀ off irSpec, TargetRef.atom calleeId 0 = .atom atom.id 0 → relocSiteAt atom.relocs off = none →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpec 1 1 abiSpec ∧ OnlyArgsRets 1 1 abiSpec ∧
        abiSpec.stackNeed ≤ mcs ∧ AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec) :
    CalleeEntryOk onExit atom pl ctx mcs [(.atom calleeId 0, 1, 1)] 0 P [] :=
  calleeEntryOk_abi_atTarget (symSigs := [(.atom calleeId 0, 1, 1)]) (sretSyms := [])
    (hsig := rfl) hok hself

private theorem calleeEntryOk_sret_free_pl_default_hndef_test
    (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (mcs : Nat) (calleeId : AtomId)
    (P : IRCallSpec → Prop)
    (hok : ∀ off irSpec,
      (∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
        r.addend = 0 ∧ r.target = .atom calleeId 0) →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpecSret 1 0 abiSpec ∧ OnlyArgsRetsSret 1 0 abiSpec ∧
        abiSpec.stackNeed ≤ mcs ∧ AbiCallOk onExit (pl.callTarget atom.id off (.atom calleeId 0)) ctx abiSpec)
    (hself : ∀ off irSpec, TargetRef.atom calleeId 0 = .atom atom.id 0 → relocSiteAt atom.relocs off = none →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpecSret 1 0 abiSpec ∧ OnlyArgsRetsSret 1 0 abiSpec ∧
        abiSpec.stackNeed ≤ mcs ∧ AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec) :
    CalleeEntryOk onExit atom pl ctx mcs [(.atom calleeId 0, 1, 0)] 0 P [0] :=
  calleeEntryOk_abi_sret_atTarget (symSigs := [(.atom calleeId 0, 1, 0)]) (sretSyms := [0])
    (hsig := rfl) hok hself

-- Strict 3-axiom check on the new unit tests.
/--
info: '_private.ProofLib.Testing.VDec.Wave7Tests.0.VDec.Testing.Wave7.whileStepMCtx_nonNone_tailReclaim_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms whileStepMCtx_nonNone_tailReclaim_test

/--
info: '_private.ProofLib.Testing.VDec.Wave7Tests.0.VDec.Testing.Wave7.transient_ptsTo_load_store_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms transient_ptsTo_load_store_test

/--
info: '_private.ProofLib.Testing.VDec.Wave7Tests.0.VDec.Testing.Wave7.mprog_call0_call1_bind_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms mprog_call0_call1_bind_test

end MonadicCombinatorsAndSretTests

end VDec.Testing.Wave7
