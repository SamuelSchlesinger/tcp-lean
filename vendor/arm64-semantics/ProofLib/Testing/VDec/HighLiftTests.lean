/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Extract.Bridge
import ProofLib.VDec.Extract.StateBridge
import ProofLib.VDec.High.Fuse
import ProofLib.VDec.High.Norm
import ProofLib.VDec.High.Control
import ProofLib.VDec.High.Lens
import ProofLib.VDec.High.Rodata
import ProofLib.VDec.High.NatLoops
import ProofLib.VDec.High.Functional
import ProofLib.VDec.High.StoreCoalesce
import ProofLib.VDec.High.EnumLens
import ProofLib.Sep.Tactics

/-!
# VDec High-Level Lifting & Abstraction Regression Tests (`ProofLib.Testing.VDec.HighLiftTests`)

Real-binary (`clang --target=aarch64-linux-musl -O2`) and unit regression suite covering:
1. **`Norm` (`vdec_norm`)**: Real `-O2` `ascii_digit_class` (`InstCombine` unsigned range-shift +
   `cmn` + 32↔64 cast collapse) lifted verbatim via `arm64-decompile --emit-high` → `AtomSep.AbiCallOk`.
2. **`Rodata` (`vdec_rodata`, `CrateRodata`)**: Real `-O2 -fno-pic` `rodata_lookup` with `.rodata`
   scalar constant + indexed `u8` table (`ObjDataAtom` + `CrateRodata` + `RodataTablesOk` +
   `roTableLookup8` + `crateRodata_to_sepRegions` + `abiCallOk_pure_with_crateRodata` +
   `prel32_roundtrip`).
3. **`NatLoops`**: Real `-O2` counted loop `counted_mix` (`whileFuel` → `forRange` → `valForLoop` →
   `AtomSep.AbiCallOk`), plus `whileFuel_eq_forRange_affine` (`AffineIvNoWrap`), `valFind` /
   `whileStepFuel_eq_valFind_nat`, and `MProgOk.forRangeM_nat_inv` / `MProgOk.forRangeM_frame_ro`.
4. **`Functional`**: Aliased `&T` read-only borrow `RO R P` (`RO.dup` / `RO.dup_sep`), `ValidPtr`,
   `StrRef`, `PartialInit`, `OutSliceRepr`, `AbiRepr` / `LawfulAbiRepr`, and value-passing
   `functionalMutAbiSpec` / `functionalSretAbiSpec` (`StructA → StructB`) `AbiCallOk` bridges.
5. **`StoreCoalesce` (`vdec_coalesce`)**: Real `-O2` `write_pair_asc` coalesced via
   `SingleRegionRw` / `vdec_coalesce` → `WordLayout` / `AtomSep.AbiCallOk`, plus out-of-order
   scalar + SIMD `u128`/`u256` (`stp q,q`) initialization via `tabulateOptWords`,
   `writeOptSlice_words_u256`, and `rwBytesOwn_wordsToOptBytes_entails_wordLayout`.
6. **`EnumLens`**: All 5 DWARF5 enum codecs (`CEnumCodec`, `FlagEnumCodec`,
   `SingleWordNicheCodec`, `Packed2NicheCodec`, `TaggedEnumCodec`), `AtomSep` `RustRepr` bridges
   (`to_nicheOptionOwn`, `to_nicheResultAt_ok`), non-power-of-2 stride `ArrayFieldLens` /
   `StructArrayLens` (`read_write_same`, `read_write_ne`), and `FixedArrayRepr`.
7. **Negative `#guard_msgs` soundness tests** and **strict 3-axiom pinning** via `#print axioms`.
-/

set_option autoImplicit false

namespace VDec.Testing.HighLift

open Arm64 Arm64.Process Arm64.Obj AtomSep AtomSep.ObjLink AtomSep.ABI.Rust
open VDec.IR VDec.Lift VDec.Extract VDec.Transfer VDec.High

private def calleeSavedSymLocs : List (Loc × SymVal) :=
  [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
   (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
   (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
   (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
   (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
   (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]

/-! ## 1. `Norm` (`vdec_norm`) & Real `-O2` Range-Shift + `cmn` (`ascii_digit_class`) -/

section NormTests

/-- Compiled from `uint64_t ascii_digit_class(uint32_t c)` (`clang --target=aarch64-linux-musl -O2`):
    `sub w9,w0,#0x30; mov w10,w0; mov w8,#2; sub x10,x10,#0x26; cmp w9,#9; csel x9,xzr,x10,hi;
     cmn w0,#5; csel x0,x8,x9,eq; ret`. -/
private def ascii_digit_classAtom : CodeAtom := {
  id := ⟨"highlift", 1⟩, debugName := "ascii_digit_class", align := 4, relocs := []
  bytes := [0x09#8, 0xc0#8, 0x00#8, 0x51#8, 0xea#8, 0x03#8, 0x00#8, 0x2a#8,
            0x48#8, 0x00#8, 0x80#8, 0x52#8, 0x4a#8, 0x99#8, 0x00#8, 0xd1#8,
            0x3f#8, 0x25#8, 0x00#8, 0x71#8, 0xe9#8, 0x83#8, 0x8a#8, 0x9a#8,
            0x1f#8, 0x14#8, 0x00#8, 0x31#8, 0x00#8, 0x01#8, 0x89#8, 0x9a#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
}

private def ascii_digit_class_blk_0 : FnMachBlock := {
  startOff := 0
  insts := [
    { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 0#5) 48#12 false },
    { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 0#5) .LSL 0 },
    { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2#16 0 },
    { inst := .addSubImm .W64 .SUB (.gpr 10#5) (.gpr 10#5) 38#12 false },
    { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 9#12 false },
    { inst := .condSelect .W64 .CSEL (.gpr 9#5) (.xzr) (.gpr 10#5) .HI },
    { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 0#5) 5#12 false },
    { inst := .condSelect .W64 .CSEL (.gpr 0#5) (.gpr 8#5) (.gpr 9#5) .EQ }
  ]
  term := some { inst := .ret (.gpr 30#5) }
}

private def ascii_digit_classMachCFG : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [ascii_digit_class_blk_0] }

private def ascii_digit_classHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs 1 }]
  retRegs := abiRetRegs 1
}

private def ascii_digit_class_ir_0 : BasicBlock := {
  params := [.i64], term := .ret [0]
  ops := [
    .pure .trunc64to32 [0], .pure (.const32 0x30#32) [], .pure .sub32 [1, 0],
    .pure (.const32 0x0#32) [], .pure .trunc64to32 [4], .pure .or32 [1, 0],
    .pure (.const32 0x2#32) [], .pure .zext32to64 [1], .pure (.const64 0x26#64) [],
    .pure .sub64 [1, 0], .pure (.const32 0x9#32) [], .pure .sub32 [8, 0],
    .pure .subFlags32 [9, 1], .pure (.const64 0x0#64) [], .pure (.csel64 .HI) [0, 4, 1],
    .pure .trunc64to32 [15], .pure (.const32 0x5#32) [], .pure .add32 [1, 0],
    .pure .addFlags32 [2, 1], .pure .zext32to64 [12], .pure (.csel64 .EQ) [0, 5, 1]
  ]
}

private def ascii_digit_classIR : IRFn :=
  { name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := [],
    blocks := [ascii_digit_class_ir_0] }

private theorem ascii_digit_class_decompiled :
    checkFnDecompiled ascii_digit_classAtom ascii_digit_classMachCFG
      ascii_digit_classHints ascii_digit_classIR = true := by decide +kernel

private theorem ascii_digit_class_all64 : ascii_digit_classHints.allBlockIn64 = true := by
  decide +kernel

private def ascii_digit_classPure (p0 : BitVec 64) : BitVec 64 :=
  let v3 : BitVec 32 := p0.truncate 32 - 0x30#32
  let v6 : BitVec 32 := 0x0#32 ||| p0.truncate 32
  let v10 : BitVec 64 := v6.zeroExtend 64 - 0x26#64
  let v15 : BitVec 64 := if ConditionHolds .HI (subPState v3 0x9#32) then 0x0#64 else v10
  if ConditionHolds .EQ (addPState (p0.truncate 32) 0x5#32) then (0x2#32).zeroExtend 64 else v15

private theorem ascii_digit_classPure_eq (symAddr : SymId → BitVec 64)
    (mem : List ReadRegion) (a0 : BitVec 64) :
    evalPureFuel ascii_digit_classIR symAddr mem 1 ascii_digit_classIR.entry [.i64 a0] =
      some [.i64 (ascii_digit_classPure a0)] := by
  rw [evalPureFuel_succ_blk (blk := ascii_digit_class_ir_0) rfl]
  dsimp only [ascii_digit_class_ir_0, ascii_digit_classPure]
  ir_pure_blk_ops; ir_pure_blk_ret

/-- Verbatim `arm64-decompile --emit-high` output for `ascii_digit_class`. -/
private def ascii_digit_classHigh (c : BitVec 64) : BitVec 64 :=
  let v1 : BitVec 32 := c.truncate 32
  let v10 : BitVec 64 := v1.zeroExtend 64 - 0x26#64
  let v15 : BitVec 64 := if (v1 < 0x30#32 ∨ 0x39#32 < v1) then 0x0#64 else v10
  if v1 == 0xfffffffb#32 then 0x2#64 else v15

private theorem ascii_digit_classHigh_eq_pure (c : BitVec 64) :
    ascii_digit_classHigh c = ascii_digit_classPure c := by
  dsimp only [ascii_digit_classHigh, ascii_digit_classPure]
  vdec_fuse; vdec_norm; simp only [decide_eq_true_eq]; rfl

private def asciiDigitClassSpec (c : BitVec 32) : BitVec 64 :=
  if c = 0xfffffffb#32 then 2#64
  else if 0x30#32 ≤ c ∧ c ≤ 0x39#32 then (c - 0x30#32).zeroExtend 64 + 10#64
  else 0#64

private theorem ascii_digit_classHigh_eq_spec (a0 : BitVec 64) :
    ascii_digit_classHigh a0 = asciiDigitClassSpec (a0.truncate 32) := by
  dsimp only [ascii_digit_classHigh, asciiDigitClassSpec]
  by_cases h5 : a0.truncate 32 = 0xfffffffb#32
  · simp [h5]
  · have h5b : (a0.truncate 32 == 0xfffffffb#32) = false := beq_false_of_ne h5
    simp only [h5, ↓reduceIte, h5b, Bool.false_eq_true]
    by_cases hr : 0x30#32 ≤ a0.truncate 32 ∧ a0.truncate 32 ≤ 0x39#32
    · have hnot : ¬ (a0.truncate 32 < 0x30#32 ∨ 0x39#32 < a0.truncate 32) := by
        simp only [BitVec.le_def, BitVec.lt_def] at hr ⊢; omega
      simp only [hr, hnot, ↓reduceIte, and_self]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.le_def, BitVec.toNat_setWidth] at hr
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_setWidth]
      have h30 : (0x30#32 : BitVec 32).toNat = 48 := rfl
      have h39 : (0x39#32 : BitVec 32).toNat = 57 := rfl
      have h26 : (0x26#64 : BitVec 64).toNat = 38 := rfl
      have h10 : (10#64 : BitVec 64).toNat = 10 := rfl
      rw [h30, h39] at hr; rw [h30, h26, h10]; omega
    · have hout : a0.truncate 32 < 0x30#32 ∨ 0x39#32 < a0.truncate 32 := by
        simp only [BitVec.le_def, BitVec.lt_def] at hr ⊢; omega
      simp [hr, hout]

private theorem ascii_digit_class_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded ascii_digit_classAtom pl) :
    AbiCallOk onExit (pl.atomAddr ascii_digit_classAtom.id) ctx
      (pureAbiSpec 0 (fun _ => True) (fun _ => [])
        (fun rb => asciiDigitClassSpec (rb.x0.truncate 32))) := by
  refine liftFnAtom_pure_sound ascii_digit_classAtom ascii_digit_classMachCFG
    ascii_digit_classHints ascii_digit_classIR 1
    (fun _ => True) (fun _ => []) (fun rb => asciiDigitClassSpec (rb.x0.truncate 32)) (fun _ => 1)
    hctx ascii_digit_class_decompiled ascii_digit_class_all64 rfl rfl rfl ?_ ?_
  · exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  · intro rb _
    rw [readCallArgVals_1, ascii_digit_classPure_eq, ← ascii_digit_classHigh_eq_pure,
      ascii_digit_classHigh_eq_spec]

/-- Unit check of `vdec_norm` on cast-tower collapse, unsigned range-shift, and `cmn`. -/
private theorem test_vdec_norm_cast_tower_cmn (x : BitVec 32) (y : BitVec 64) :
    (((x.zeroExtend 64 &&& 0xffffffff#64).truncate 32) = x) ∧
    (ConditionHolds .CC (subPState (x - 0x30#32) 0xa#32) = decide (0x30#32 ≤ x ∧ x < 0x3a#32)) ∧
    (ConditionHolds .EQ (addPState y 0x5#64) = (y == -5#64)) :=
  ⟨by vdec_norm, by vdec_fuse; vdec_norm; rfl, by vdec_fuse; vdec_norm⟩

end NormTests

/-! ## 2. `Rodata` (`CrateRodata`, `RodataTablesOk`, `roTableLookup8`, `prel32_roundtrip`) -/

section RodataTests

private def kBiasAtomId : AtomId := ⟨"highlift", 10⟩
private def kLutAtomId : AtomId := ⟨"highlift", 11⟩

private def kBiasAtom : ObjDataAtom :=
  { id := kBiasAtomId, debugName := "kBias", kind := .rodata, align := 4, size := 4,
    bytes := [0x00#8, 0x10#8, 0x00#8, 0x00#8], relocs := [] }

private def kLutAtom : ObjDataAtom :=
  { id := kLutAtomId, debugName := "kLut", kind := .rodata, align := 1, size := 4,
    bytes := [0x0b#8, 0x16#8, 0x21#8, 0x2c#8], relocs := [] }

/-- Compiled from `uint64_t rodata_lookup(uint64_t idx)` (`kBias + kLut[idx & 3]`) with
    `clang --target=aarch64-linux-musl -fno-pic -O2`. -/
private def rodata_lookupAtom : CodeAtom := {
  id := ⟨"highlift", 2⟩, debugName := "rodata_lookup", align := 4
  bytes := [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x09#8, 0x04#8, 0x40#8, 0x92#8,
            0x0a#8, 0x00#8, 0x00#8, 0x90#8, 0x4a#8, 0x01#8, 0x00#8, 0x91#8,
            0x08#8, 0x01#8, 0x40#8, 0xb9#8, 0x49#8, 0x69#8, 0x69#8, 0x38#8,
            0x20#8, 0x01#8, 0x08#8, 0x8b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := [
    { offset := 0, kind := .adrpHi21, target := .atom kBiasAtomId 0, addend := 0 },
    { offset := 8, kind := .adrpHi21, target := .atom kLutAtomId 0, addend := 0 },
    { offset := 12, kind := .addLo12, target := .atom kLutAtomId 0, addend := 0 },
    { offset := 16, kind := .ldst32Lo12, target := .atom kBiasAtomId 0, addend := 0 }
  ]
}

private def rodata_lookup_blk_0 : FnMachBlock := {
  startOff := 0
  insts := [
    { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 0 (.atom kBiasAtomId 0) 0 (.gpr 8#5) },
    { inst := .logicalImm .W64 .AND (.gpr 9#5) (.gpr 0#5) 0x3#64 },
    { inst := .nop, reloc := .adrpAdd 1 (.atom kLutAtomId 0) 0 (.gpr 10#5) },
    { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 8#5) 0x0#64),
      reloc := .ldstLo12 0 (.atom kBiasAtomId 0) 0 .ldst32Lo12 },
    { inst := .ldr .W32 .B8 false (.gpr 9#5) (.RegOffset (.gpr 10#5) (.gpr 9#5) .UXTX 0) },
    { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 9#5) (.gpr 8#5) .LSL 0 }
  ]
  term := some { inst := .ret (.gpr 30#5) }
}

private def rodata_lookupMachCFG : FnMachCFG :=
  { entry := 0, symSigs := [(.atom kBiasAtomId 0, 0, 0), (.atom kLutAtomId 0, 0, 0)],
    blocks := [rodata_lookup_blk_0] }

private def rodata_lookupHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs 1 }]
  retRegs := abiRetRegs 1
}

private def rodata_lookup_ir_0 : BasicBlock := {
  params := [.i64], term := .ret [0]
  ops := [
    .pure (.const64 0x3#64) [], .pure .and64 [1, 0],
    .pure (.symAddr 1 0) [], .pure (.symAddr 0 0) [],
    .load .W32 false false 0, .pure .add64 [2, 3],
    .load .B8 false false 0, .pure .zext32to64 [0],
    .pure .zext32to64 [3], .pure .add64 [1, 0]
  ]
}

private def rodata_lookupIR : IRFn :=
  { name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := [],
    blocks := [rodata_lookup_ir_0] }

private theorem rodata_lookup_decompiled :
    checkFnDecompiled rodata_lookupAtom rodata_lookupMachCFG
      rodata_lookupHints rodata_lookupIR = true := by decide +kernel

private theorem rodata_lookup_all64 : rodata_lookupHints.allBlockIn64 = true := by decide +kernel

private def rodata_lookupPure (symAddr : SymId → BitVec 64)
    (mem : List ReadRegion) (p0 : BitVec 64) : Option (BitVec 64) := do
  let bs5 ← readMemRegions mem (symAddr 0 + BitVec.ofInt 64 0) .W32
  let v5 : BitVec 32 := Arm64.word32OfBytesLE bs5 0
  let bs7 ← readMemRegions mem (symAddr 1 + BitVec.ofInt 64 0 + (p0 &&& 0x3#64)) .B8
  some (((bs7.headD 0#8).zeroExtend 32).zeroExtend 64 + v5.zeroExtend 64)

private theorem rodata_lookupPure_eq (symAddr : SymId → BitVec 64)
    (mem : List ReadRegion) (a0 : BitVec 64) :
    evalPureFuel rodata_lookupIR symAddr mem 1 rodata_lookupIR.entry [.i64 a0] =
      (rodata_lookupPure symAddr mem a0).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := rodata_lookup_ir_0) rfl]
  dsimp (config := { zeta := false }) only [rodata_lookup_ir_0, rodata_lookupPure]
  ir_pure_blk_ops; ir_pure_blk_load; ir_pure_blk_load; ir_pure_blk_ret

/-- Verbatim `arm64-decompile --emit-high` table and function for `rodata_lookup`. -/
private def rodata_lookupRodataTable_0 : List (BitVec 8) := [0x0b#8, 0x16#8, 0x21#8, 0x2c#8]

private def rodata_lookupHigh (_symAddr : SymId → BitVec 64)
    (_mem : List ReadRegion) (idx : BitVec 64) : Option (BitVec 64) := do
  let v7 ← (roTableLookup8 rodata_lookupRodataTable_0 (idx &&& 0x3#64)).map (·.zeroExtend 32)
  some (v7.zeroExtend 64 + 0x1000#64)

private theorem rodata_lookupHigh_eq_pure (symAddr : SymId → BitVec 64)
    (mem : List ReadRegion) (idx : BitVec 64)
    (hro : RodataTablesOk symAddr mem
      [{ symId := 0, byteOffset := 0, bytes := [0x00#8, 0x10#8, 0x00#8, 0x00#8] },
       { symId := 1, byteOffset := 0, bytes := [0x0b#8, 0x16#8, 0x21#8, 0x2c#8] }]) :
    rodata_lookupHigh symAddr mem idx = rodata_lookupPure symAddr mem idx := by
  dsimp only [rodata_lookupHigh, rodata_lookupPure]
  have hro_r0 := rodataTablesOk_readScalar_at hro 0 .W32
  have hro_r1 := rodataTablesOk_readTable8_at hro 1 rodata_lookupRodataTable_0
    (idx &&& 0x3#64) (hlt := rodata_idx_and_lt (by decide))
  have hro_l1 := roTableLookup8_eq_some (tbl := rodata_lookupRodataTable_0)
    (idx := idx &&& 0x3#64) (rodata_idx_and_lt (by decide))
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, List.take_succ_cons,
    List.take_zero, Arm64.MemWidth.bytes] at hro_r0 hro_r1
  simp only [hro_r0, hro_r1, hro_l1, bind, Option.bind_some, Option.map_some]
  vdec_rodata; rfl

private def rodataLookupSpec (idx : BitVec 64) : BitVec 64 :=
  ((rodata_lookupRodataTable_0[(idx &&& 0x3#64).toNat]'(rodata_idx_and_lt (by decide))).zeroExtend 64) +
    0x1000#64

private theorem rodata_atoms_norel : ∀ a ∈ [kBiasAtom, kLutAtom], a.relocs = [] := by
  intro a ha; rcases List.mem_cons.mp ha with rfl | ha
  · rfl
  · rcases List.mem_cons.mp ha with rfl | h; exact rfl; exact nomatch h

private theorem rodata_atoms_len : ∀ a ∈ [kBiasAtom, kLutAtom], a.bytes.length = a.size := by
  intro a ha; rcases List.mem_cons.mp ha with rfl | ha
  · rfl
  · rcases List.mem_cons.mp ha with rfl | h; exact rfl; exact nomatch h

private theorem test_crateRodata_to_sepRegions (pl : LinkPlacement) :
    CrateRodata pl [kBiasAtom, kLutAtom] ⊢
      regionsOwn ([kBiasAtom, kLutAtom].map fun a => (pl.atomAddr a.id, .discarded, a.bytes)) :=
  crateRodata_to_sepRegions pl [kBiasAtom, kLutAtom] rodata_atoms_norel rodata_atoms_len

private theorem rodata_lookup_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded rodata_lookupAtom pl)
    (hroCtx : ctx ⊢ CrateRodata pl [kBiasAtom, kLutAtom])
    (hdisj : ReadRegionsDisjoint ([kBiasAtom, kLutAtom].map fun a => (pl.atomAddr a.id, a.bytes))) :
    AbiCallOk onExit (pl.atomAddr rodata_lookupAtom.id) ctx
      { stackNeed := 0
        pre := fun _ => emp
        post := fun rb rb' => ⌜rb'.x0 = rodataLookupSpec rb.x0⌝ } := by
  refine abiCallOk_pure_with_crateRodata (atoms := [kBiasAtom, kLutAtom])
    (preP := fun _ => True) (extraRo := fun _ => []) (retFn := fun rb => rodataLookupSpec rb.x0)
    hroCtx rodata_atoms_norel rodata_atoms_len (Nat.le_refl 0)
    (fun _ => by simp only [regionsOwn, sepConj_emp]; exact pure_intro trivial)
    (fun _ _ => by simp only [regionsOwn, sepConj_emp]; exact Entails.refl _) ?_
  simp only [List.append_nil]
  refine liftFnAtom_pure_sound rodata_lookupAtom rodata_lookupMachCFG
    rodata_lookupHints rodata_lookupIR 1
    (fun _ => True)
    (fun _ => [kBiasAtom, kLutAtom].map fun a => (pl.atomAddr a.id, .discarded, a.bytes))
    (fun rb => rodataLookupSpec rb.x0) (fun _ => 1)
    hcode rodata_lookup_decompiled rodata_lookup_all64 rfl rfl rfl ?_ ?_
  · exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  · intro rb _
    rw [readCallArgVals_1, rodata_lookupPure_eq]
    have hmem : sepRegionsToMem ([kBiasAtom, kLutAtom].map fun a => (pl.atomAddr a.id, .discarded, a.bytes)) =
        [kBiasAtom, kLutAtom].map fun a => (pl.atomAddr a.id, a.bytes) := rfl
    rw [hmem]
    have htables : RodataTablesOk (symAddrOfSigs pl rodata_lookupMachCFG.symSigs)
        ([kBiasAtom, kLutAtom].map fun a => (pl.atomAddr a.id, a.bytes))
        [{ symId := 0, byteOffset := 0, bytes := [0x00#8, 0x10#8, 0x00#8, 0x00#8] },
         { symId := 1, byteOffset := 0, bytes := [0x0b#8, 0x16#8, 0x21#8, 0x2c#8] }] := by
      refine rodataTablesOk_of_readRegions pl [kBiasAtom, kLutAtom] hdisj ?_
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨kBiasAtom, List.mem_cons_self, 0,
          by simp [symAddrOfSigs, rodata_lookupMachCFG]; rfl, by decide, by decide⟩
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨kLutAtom, List.mem_cons_of_mem _ List.mem_cons_self, 0,
            by simp [symAddrOfSigs, rodata_lookupMachCFG]; rfl, by decide, by decide⟩
        · nomatch hs
    rw [← rodata_lookupHigh_eq_pure _ _ rb.x0 htables]
    have hlt : (rb.x0 &&& 0x3#64).toNat < rodata_lookupRodataTable_0.length :=
      rodata_idx_and_lt (by decide)
    have hlu := roTableLookup8_eq_some (tbl := rodata_lookupRodataTable_0) (idx := rb.x0 &&& 0x3#64) hlt
    simp only [rodata_lookupHigh, hlu, bind, Option.bind_some, Option.map_some, rodataLookupSpec]
    congr 2; vdec_norm

private theorem test_prel32_roundtrip :
    (0x401000#64 : BitVec 64) + (((0x402400#64 - 0x401000#64).truncate 32).signExtend 64) = 0x402400#64 ∧
    (0x402400#64 : BitVec 64) + (((0x401000#64 - 0x402400#64).truncate 32).signExtend 64) = 0x401000#64 :=
  ⟨prel32_roundtrip_of_bv (by decide), prel32_roundtrip_of_bv (by decide)⟩

end RodataTests

/-! ## 3. `NatLoops` & Real `-O2` Counted Loop (`counted_mix`) -/

section NatLoopTests

/-- Compiled from `for (uint64_t i = 0; i < n; i++) acc = (acc ^ i) + 3;` with
    `clang --target=aarch64-linux-musl -O2 -fno-unroll-loops`. -/
private def counted_mixAtom : CodeAtom := {
  id := ⟨"highlift", 3⟩, debugName := "counted_mix", align := 4, relocs := []
  bytes := [0xe0#8, 0x00#8, 0x00#8, 0xb4#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8,
            0x09#8, 0x01#8, 0x01#8, 0xca#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
            0x1f#8, 0x00#8, 0x08#8, 0xeb#8, 0x21#8, 0x0d#8, 0x00#8, 0x91#8,
            0x81#8, 0xff#8, 0xff#8, 0x54#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
}

private def counted_mixMachCFG : FnMachCFG := {
  entry := 0, symSigs := []
  blocks := [
    { startOff := 0, insts := [], term := some { inst := .cbz .W64 false (.gpr 0#5) 0x1c#64 } },
    { startOff := 4, insts := [{ inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.xzr) .LSL 0 }], term := none },
    { startOff := 8
      insts := [
        { inst := .logicalShift .W64 .EOR (.gpr 9#5) (.gpr 8#5) (.gpr 1#5) .LSL 0 },
        { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
        { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 0#5) (.gpr 8#5) .LSL 0 },
        { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 9#5) 3#12 false }
      ]
      term := some { inst := .bCond .NE 0xfffffffffffffff0#64 } },
    { startOff := 28, insts := [{ inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 1#5) .LSL 0 }],
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def counted_mixHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [
    { spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs 2 },
    { spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := [(.gpr 1#5, .i64), (.gpr 0#5, .i64)] },
    { spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := [(.gpr 8#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64)] },
    { spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := [(.gpr 1#5, .i64)] }
  ]
  retRegs := abiRetRegs 1
}

private def counted_mix_ir_0 : BasicBlock :=
  { params := [.i64, .i64], ops := [], term := .condBr (.eqZero64 1) 3 [0] 1 [0, 1] }
private def counted_mix_ir_1 : BasicBlock :=
  { params := [.i64, .i64], ops := [.pure (.const64 0x0#64) [], .pure (.const64 0x0#64) [], .pure .or64 [1, 0]],
    term := .jump 2 [0, 4, 3] }
private def counted_mix_ir_2 : BasicBlock := {
  params := [.i64, .i64, .i64], term := .condBr (.flags .NE 2) 2 [4, 0, 7] 3 [0]
  ops := [.pure .xor64 [2, 1], .pure (.const64 0x1#64) [], .pure .add64 [4, 0],
          .pure .sub64 [3, 0], .pure .subFlags64 [4, 1], .pure (.const64 0x3#64) [], .pure .add64 [5, 0]]
}
private def counted_mix_ir_3 : BasicBlock :=
  { params := [.i64], ops := [.pure (.const64 0x0#64) [], .pure .or64 [0, 1]], term := .ret [0] }

private def counted_mixIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64], retTys := [.i64], allocas := [],
    blocks := [counted_mix_ir_0, counted_mix_ir_1, counted_mix_ir_2, counted_mix_ir_3] }

private theorem counted_mix_decompiled :
    checkFnDecompiled counted_mixAtom counted_mixMachCFG counted_mixHints counted_mixIR = true := by
  decide +kernel

private theorem counted_mix_all64 : counted_mixHints.allBlockIn64 = true := by decide +kernel

private def counted_mixPureFuelBlk3 : Nat → BitVec 64 → Option (BitVec 64)
  | 0, _ => none
  | _ + 1, p0 => some (0x0#64 ||| p0)

private def counted_mixPureFuelBlk2 : Nat → BitVec 64 → BitVec 64 → BitVec 64 → Option (BitVec 64)
  | 0, _, _, _ => none
  | fuel + 1, p0, p1, p2 =>
      let v5 := p0 + 0x1#64
      let v9 := (p0 ^^^ p1) + 0x3#64
      if ConditionHolds .NE (subPState p2 v5) then counted_mixPureFuelBlk2 fuel v5 v9 p2
      else counted_mixPureFuelBlk3 fuel v9

private def counted_mixPureFuelBlk1 : Nat → BitVec 64 → BitVec 64 → Option (BitVec 64)
  | 0, _, _ => none
  | fuel + 1, p0, p1 => counted_mixPureFuelBlk2 fuel (0x0#64 ||| 0x0#64) p0 p1

private def counted_mixPureFuel : Nat → BitVec 64 → BitVec 64 → Option (BitVec 64)
  | 0, _, _ => none
  | fuel + 1, p0, p1 =>
      if p0 == 0#64 then counted_mixPureFuelBlk3 fuel p1 else counted_mixPureFuelBlk1 fuel p1 p0

private theorem counted_mixPureFuelBlk3_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion)
    (fuel : Nat) (p0 : BitVec 64) :
    evalPureFuel counted_mixIR symAddr mem fuel 3 [.i64 p0] =
      (counted_mixPureFuelBlk3 fuel p0).map (fun r => [.i64 r]) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalPureFuel_succ_blk (blk := counted_mix_ir_3) rfl, counted_mixPureFuelBlk3]
    delta counted_mix_ir_3; ir_pure_blk_ops; ir_pure_blk_ret

private theorem counted_mixPureFuelBlk2_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion)
    (fuel : Nat) :
    ∀ p0 p1 p2, evalPureFuel counted_mixIR symAddr mem fuel 2 [.i64 p0, .i64 p1, .i64 p2] =
      (counted_mixPureFuelBlk2 fuel p0 p1 p2).map (fun r => [.i64 r]) := by
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
    intro p0 p1 p2
    rw [evalPureFuel_succ_blk (blk := counted_mix_ir_2) rfl, counted_mixPureFuelBlk2]
    delta counted_mix_ir_2; ir_pure_blk_ops; ir_pure_blk_term
    exact ite_bool_congr_map _ _ _ _ (ih _ _ _) (counted_mixPureFuelBlk3_eq symAddr mem fuel _)

private theorem counted_mixPureFuel_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion)
    (fuel : Nat) (n seed : BitVec 64) :
    evalPureFuel counted_mixIR symAddr mem fuel counted_mixIR.entry [.i64 n, .i64 seed] =
      (counted_mixPureFuel fuel n seed).map (fun r => [.i64 r]) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [evalPureFuel_succ_blk (blk := counted_mix_ir_0) rfl, counted_mixPureFuel]
    delta counted_mix_ir_0; ir_pure_blk_ops; ir_pure_blk_term
    refine ite_bool_congr_map _ _ _ _ (counted_mixPureFuelBlk3_eq symAddr mem fuel _) ?_
    cases fuel with
    | zero => rfl
    | succ fuel =>
      rw [evalPureFuel_succ_blk (blk := counted_mix_ir_1) rfl, counted_mixPureFuelBlk1]
      delta counted_mix_ir_1; ir_pure_blk_ops; ir_pure_blk_term
      exact counted_mixPureFuelBlk2_eq symAddr mem fuel _ _ _

private def counted_mixHighLoopStep :
    Bool × (BitVec 64 × BitVec 64 × BitVec 64) → Option (Bool × (BitVec 64 × BitVec 64 × BitVec 64))
  | (_, (s0, s1, s2)) =>
      let v5 := s0 + 0x1#64
      some (s2 != v5, (v5, (s0 ^^^ s1) + 0x3#64, s2))

private def counted_mixHighLoop (fuel : Nat) (init : BitVec 64 × BitVec 64 × BitVec 64) :
    Option (BitVec 64 × BitVec 64 × BitVec 64) :=
  (whileFuel Prod.fst counted_mixHighLoopStep fuel (true, init)).map Prod.snd

private def countedMixSpec (n : Nat) (seed : BitVec 64) : BitVec 64 :=
  valForLoop n seed (fun i _ acc => (BitVec.ofNat 64 i ^^^ acc) + 0x3#64)

private theorem counted_mixHighLoop_eq_spec (s2 seed : BitVec 64) (hpos : 0 < s2.toNat)
    {fuel : Nat} (hfuel : s2.toNat + 1 ≤ fuel) :
    counted_mixHighLoop fuel (0#64, seed, s2) =
      some (s2, countedMixSpec s2.toNat seed, s2) := by
  have hbridge := whileFuel_post_eq_forRange_nat
    (body := counted_mixHighLoopStep)
    (mkState := fun i a => (BitVec.ofNat 64 i, a, s2))
    (step := fun i a => some ((BitVec.ofNat 64 i ^^^ a) + 0x3#64))
    (n := s2.toNat) (init := seed) (fuel := fuel) s2.isLt hpos ?_ hfuel
  · unfold counted_mixHighLoop countedMixSpec
    rw [hbridge, forRangePure_eq_forRange, ← valForLoop_eq_forRangePure]
    simp [BitVec.ofNat_toNat]
  · intro i a hi
    simp only [counted_mixHighLoopStep, Option.map_some, ← BitVec.ofNat_add]
    have hlt64 : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hi s2.isLt
    have hneq : (s2 != BitVec.ofNat 64 (i + 1)) = decide (i + 1 < s2.toNat) := by
      by_cases h : i + 1 < s2.toNat
      · have hne : s2 ≠ BitVec.ofNat 64 (i + 1) := by
          intro heq
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at this; omega
        simp [h, hne]
      · have heq : s2 = BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
        rw [decide_eq_false h, heq]; simp
    rw [hneq]

private theorem counted_mixPureFuelBlk2_of_whileFuel (fuel : Nat)
    (st res : BitVec 64 × BitVec 64 × BitVec 64)
    (h : whileFuel Prod.fst counted_mixHighLoopStep fuel (true, st) = some (false, res)) :
    counted_mixPureFuelBlk2 (fuel + 1) st.1 st.2.1 st.2.2 = some res.2.1 := by
  induction fuel generalizing st with
  | zero => simp [whileFuel] at h
  | succ fuel ih =>
    rcases st with ⟨s0, s1, s2⟩
    simp only [whileFuel, counted_mixHighLoopStep, bind, Option.bind_some] at h
    rw [counted_mixPureFuelBlk2]
    have hne : ConditionHolds .NE (subPState s2 (s0 + 1#64)) = (s2 != s0 + 1#64) := by vdec_fuse
    rw [hne]
    cases hcond : (s2 != s0 + 1#64)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases fuel with
      | zero => simp [whileFuel] at h
      | succ fuel =>
        simp only [whileFuel, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        have hres : res = (s0 + 1#64, (s0 ^^^ s1) + 3#64, s2) := (Prod.mk.inj h).2.symm
        rw [hres]; simp [counted_mixPureFuelBlk3]
    · simp only [hcond, ↓reduceIte] at h ⊢
      exact ih (s0 + 1#64, (s0 ^^^ s1) + 3#64, s2) h

private theorem counted_mix_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded counted_mixAtom pl) :
    AbiCallOk onExit (pl.atomAddr counted_mixAtom.id) ctx
      (pureAbiSpec 0 (fun _ => True) (fun _ => [])
        (fun rb => countedMixSpec rb.x0.toNat rb.x1)) := by
  refine liftFnAtom_pure_sound counted_mixAtom counted_mixMachCFG
    counted_mixHints counted_mixIR 2
    (fun _ => True) (fun _ => []) (fun rb => countedMixSpec rb.x0.toNat rb.x1)
    (fun rb => rb.x0.toNat + 4)
    hctx counted_mix_decompiled counted_mix_all64 rfl rfl rfl ?_ ?_
  · exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  · intro rb _
    rw [readCallArgVals_2, counted_mixPureFuel_eq]
    by_cases h0 : rb.x0 = 0#64
    · simp [counted_mixPureFuel, h0, counted_mixPureFuelBlk3, countedMixSpec, valForLoop]
    · have hpos : 0 < rb.x0.toNat := by
        rcases Nat.eq_zero_or_pos rb.x0.toNat with hz | hp
        · exact absurd (BitVec.eq_of_toNat_eq hz) h0
        · exact hp
      have hloop := counted_mixHighLoop_eq_spec rb.x0 rb.x1 hpos (fuel := rb.x0.toNat + 1) (Nat.le_refl _)
      unfold counted_mixHighLoop at hloop
      obtain ⟨⟨b, res⟩, hwf, hres⟩ := Option.map_eq_some_iff.mp hloop
      have hbf : b = false :=
        (whileFuel_inv_post Prod.fst counted_mixHighLoopStep (fun _ => True)
          (fun _ _ _ _ _ => trivial) trivial hwf).2
      subst hbf; subst hres
      have hblk2 := counted_mixPureFuelBlk2_of_whileFuel (rb.x0.toNat + 1) (0#64, rb.x1, rb.x0) _ hwf
      have hbne : (rb.x0 == 0#64) = false := beq_false_of_ne h0
      simp only [counted_mixPureFuel, hbne, Bool.false_eq_true, ↓reduceIte, counted_mixPureFuelBlk1]
      have hor : (0#64 ||| 0#64 : BitVec 64) = 0#64 := rfl
      rw [hor, hblk2]; rfl

/-- Unit test for `whileFuel_eq_forRange_affine` under `AffineIvNoWrap` (stride-8 pointer loop). -/
private theorem test_whileFuel_eq_forRange_affine (base : BitVec 64) (n : Nat) (init : BitVec 64)
    (hwrap : AffineIvNoWrap base 8 n) {fuel : Nat} (hfuel : n + 1 ≤ fuel) :
    whileFuel (fun st : BitVec 64 × BitVec 64 => st.1 != base + BitVec.ofNat 64 (8 * n))
      (fun st => some (st.1 + 8#64, st.2 + st.1)) fuel (base, init) =
      (forRange n (fun i acc => some (acc + (base + BitVec.ofNat 64 (8 * i)))) init).map
        (fun a => (base + BitVec.ofNat 64 (8 * n), a)) := by
  have h := whileFuel_eq_forRange_affine (base := base) (stride := 8) (n := n)
    (cond := fun st : BitVec 64 × BitVec 64 => st.1 != base + BitVec.ofNat 64 (8 * n))
    (body := fun st => some (st.1 + 8#64, st.2 + st.1))
    (mkState := fun i a => (base + BitVec.ofNat 64 (8 * i), a))
    (step := fun i a => some (a + (base + BitVec.ofNat 64 (8 * i))))
    (init := init) hwrap (by decide) ?_ ?_ ?_ hfuel
  · simpa using h
  · intro i a hi; simp [hwrap.ptr_ne_end_iff (by decide) (Nat.le_of_lt hi), hi]
  · intro a; simp
  · intro i a hi
    have hstep := AffineIvNoWrap.ptr_step base 8 i
    simp only [Option.map_some, hstep]

/-- Unit test for `valFind` and `whileStepFuel_eq_valFind_nat` (bounded search loop). -/
private theorem test_whileStepFuel_eq_valFind_nat (n : Nat) (hn : n < 2 ^ 64)
    (pred : Nat → Bool) {fuel : Nat} (hfuel : n + 1 ≤ fuel) :
    whileStepFuel
      (fun i : BitVec 64 =>
        if i < BitVec.ofNat 64 n then
          if pred i.toNat then some (.done i.toNat) else some (.cont (i + 1#64))
        else some (.done n))
      fuel 0#64 =
      some ((valFind n (fun i _ => if pred i then some i else none)).getD n) := by
  refine whileStepFuel_eq_valFind_nat (mkState := fun i => BitVec.ofNat 64 i)
    (n := n) (check := fun i _ => if pred i then some i else none) (defaultRet := n)
    hn ?_ ?_ hfuel
  · intro i hi
    have hlt64 : i < 2 ^ 64 := Nat.lt_trans hi hn
    have hlt : BitVec.ofNat 64 i < BitVec.ofNat 64 n := by
      simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hn]; exact hi
    have htoNat : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    simp only [hlt, ↓reduceIte, htoNat, ← BitVec.ofNat_add]
    cases pred i <;> rfl
  · simp

/-- Unit tests for `MProgOk.forRangeM_nat_inv` and `MProgOk.forRangeM_frame_ro`. -/
private theorem test_mprog_forRangeM_nat_and_frame_ro
    {callees : CalleeEnv} {ro : List SepRegion} {tailPost : List Val → SepProp}
    (n : Nat) (F_ro : SepProp) (rw : List RWRegion) :
    MProgOk callees ro (fun rv => tailPost rv ∗ F_ro)
      (forRangeM n (fun i (acc : BitVec 64) => MProg.ret (acc + BitVec.ofNat 64 i)) 0#64) rw
      (⌜(0#64 : BitVec 64) = valForLoop 0 0#64 (fun k _ a => a + BitVec.ofNat 64 k)⌝ ∗ F_ro)
      (fun s' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗
        ⌜s' = valForLoop n 0#64 (fun k _ a => a + BitVec.ofNat 64 k)⌝ ∗ F_ro) := by
  refine MProgOk.forRangeM_frame_ro n
    (fun i (acc : BitVec 64) => MProg.ret (acc + BitVec.ofNat 64 i)) F_ro
    (Inv := fun i acc _ => ⌜acc = valForLoop i 0#64 (fun k _ a => a + BitVec.ofNat 64 k)⌝)
    (fun i s rw hi => ?_)
  rw [← sepConj_emp ⌜s = valForLoop i 0#64 (fun k _ a => a + BitVec.ofNat 64 k)⌝]
  refine MProgOk.pure_left fun hs => ?_
  subst hs
  refine MProgOk.ret ?_
  have hval : valForLoop (i + 1) 0#64 (fun k _ a => a + BitVec.ofNat 64 k) =
      valForLoop i 0#64 (fun k _ a => a + BitVec.ofNat 64 k) + BitVec.ofNat 64 i := by
    rw [valForLoop_succ]
  refine Entails.trans (Entails.of_eq (by rw [sepConj_emp])) ?_
  refine Entails.trans (sepConj_mono_right _ (pure_sepConj_intro_left hval.symm (Entails.refl _))) ?_
  exact Entails.trans (Entails.of_eq (by sep_perm)) (bupd_intro _)

private theorem test_mprog_forRangeM_nat_inv
    {callees : CalleeEnv} {ro : List SepRegion} {tailPost : List Val → SepProp}
    (n : Nat) (hn : n < 2 ^ 64) (rw : List RWRegion) :
    MProgOk callees ro tailPost
      (forRangeM n (fun i (acc : BitVec 64) => MProg.ret (acc + BitVec.ofNat 64 i)) 0#64) rw
      ⌜(0#64 : BitVec 64) = valForLoop 0 0#64 (fun k _ a => a + BitVec.ofNat 64 k)⌝
      (fun s' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗
        ⌜s' = valForLoop n 0#64 (fun k _ a => a + BitVec.ofNat 64 k)⌝) := by
  refine MProgOk.forRangeM_nat_inv n hn
    (fun i (acc : BitVec 64) => MProg.ret (acc + BitVec.ofNat 64 i))
    (fun i acc _ => ⌜acc = valForLoop i 0#64 (fun k _ a => a + BitVec.ofNat 64 k)⌝)
    (fun i s rw hi _ _ _ => ?_)
  rw [← sepConj_emp ⌜s = valForLoop i 0#64 (fun k _ a => a + BitVec.ofNat 64 k)⌝]
  refine MProgOk.pure_left fun hs => ?_
  subst hs
  refine MProgOk.ret ?_
  have hval : valForLoop (i + 1) 0#64 (fun k _ a => a + BitVec.ofNat 64 k) =
      valForLoop i 0#64 (fun k _ a => a + BitVec.ofNat 64 k) + BitVec.ofNat 64 i := by
    rw [valForLoop_succ]
  refine Entails.trans (Entails.of_eq (by rw [sepConj_emp])) ?_
  refine Entails.trans (sepConj_mono_right _ (pure_sepConj_intro_left hval.symm (Entails.refl _))) ?_
  exact Entails.trans (Entails.of_eq (by sep_perm)) (bupd_intro _)

end NatLoopTests

/-! ## 4. `Functional`: Aliased `RO`, `ValidPtr`, `StrRef`, `PartialInit`, `OutSliceRepr`, `AbiSpec` -/

section FunctionalTests

private structure PairA where
  lo : BitVec 64
  hi : BitVec 64
  deriving DecidableEq, Repr, Inhabited

private def PairA.codec : StructCodec PairA :=
  StructCodec.ofBytes 16
    (fun bs => some ⟨Arm64.word64OfBytesLE (bs.take 8) 0, Arm64.word64OfBytesLE (bs.drop 8) 0⟩)
    (fun p => Arm64.leBytes64 p.lo ++ Arm64.leBytes64 p.hi)
    (fun p => by simp [AtomSep.Pure.leBytes64_length])
    (fun ⟨lo, hi⟩ => by
      have hlen : (Arm64.leBytes64 lo).length = 8 := AtomSep.Pure.leBytes64_length lo
      rw [List.take_append_of_le_length (Nat.le_of_eq hlen.symm),
        List.drop_append_of_le_length (Nat.le_of_eq hlen.symm),
        List.take_of_length_le (Nat.le_of_eq hlen),
        List.drop_of_length_le (Nat.le_of_eq hlen),
        List.nil_append, AtomSep.Pure.word64OfBytesLE_leBytes64,
        AtomSep.Pure.word64OfBytesLE_leBytes64])

@[instance_reducible]
private def PairA.lawfulAbiRepr : LawfulAbiRepr PairA :=
  StructCodec.toLawfulAbiRepr_ofBytes 16
    (fun bs => some ⟨Arm64.word64OfBytesLE (bs.take 8) 0, Arm64.word64OfBytesLE (bs.drop 8) 0⟩)
    (fun p => Arm64.leBytes64 p.lo ++ Arm64.leBytes64 p.hi)
    (fun p => by simp [AtomSep.Pure.leBytes64_length])
    (fun ⟨lo, hi⟩ => by
      have hlen : (Arm64.leBytes64 lo).length = 8 := AtomSep.Pure.leBytes64_length lo
      rw [List.take_append_of_le_length (Nat.le_of_eq hlen.symm),
        List.drop_append_of_le_length (Nat.le_of_eq hlen.symm),
        List.take_of_length_le (Nat.le_of_eq hlen),
        List.drop_of_length_le (Nat.le_of_eq hlen),
        List.nil_append, AtomSep.Pure.word64OfBytesLE_leBytes64,
        AtomSep.Pure.word64OfBytesLE_leBytes64])

/-- Aliased `&T` read-only borrow (`x.eq(&x)`) via `RO.dup` & `RO.dup_sep` with zero `Dfrac` splitting. -/
private theorem test_ro_aliased_eq_self (R : SepProp) (p : BitVec 64) (a : PairA)
    (h : RO R (structOwnRO PairA.codec .discarded p a)) :
    (RO R (structOwnRO PairA.codec .discarded p a) ∧ RO R (structOwnRO PairA.codec .discarded p a)) ∧
    RO R (structOwnRO PairA.codec .discarded p a ∗ structOwnRO PairA.codec .discarded p a) :=
  ⟨h.dup, h.dup_sep⟩

/-- `ValidPtr`, `StrRef`, `PartialInit`, and `OutSliceRepr` core laws. -/
private theorem test_validPtr_strRef_partialInit_outSlice (p : BitVec 64) (r : StrRef)
    (bs : List (BitVec 8)) (xs : List (BitVec 64)) (cap : Nat)
    (hvp : ValidPtr p 32) (hfull : xs.length = cap) :
    (p ≠ 0#64 ∧ p.toNat + 32 < 2 ^ 64 ∧ ValidPtr (p + 8#64) 16) ∧
    (StrRef.own .discarded r bs = (⌜StrRef.valid r bs⌝ ∗ ptsTo r.addr .discarded bs)) ∧
    (PartialInit.own (R := PairA.lawfulAbiRepr.toAbiRepr) p (.full ⟨1#64, 2#64⟩) =
      structOwn PairA.codec p ⟨1#64, 2#64⟩) ∧
    (ptsToUninit p (8 * cap) ⊢ OutSliceRepr 8 Arm64.leBytes64 p cap []) ∧
    (OutSliceRepr 8 Arm64.leBytes64 p cap xs ⊢ PtsToArray p .full 8 Arm64.leBytes64 xs) :=
  ⟨⟨hvp.ne_zero, hvp.no_wrap, hvp.subslice (off := 8) (m := 16) (by omega)⟩,
   StrRef.own_eq_valid_ptsTo .discarded r bs,
   PartialInit.collapse_full (R := PairA.lawfulAbiRepr.toAbiRepr) rfl,
   OutSliceRepr.empty 8 Arm64.leBytes64 p cap,
   OutSliceRepr.full 8 Arm64.leBytes64 p cap xs hfull⟩

/-- Value-passing `&mut StructA` (`functionalMutAbiSpec`) and `&StructA → sret StructB`
    (`functionalSretAbiSpec`) `AbiCallOk` bridges. -/
private theorem test_functional_mut_and_sret_bridges
    {onExit : ProcessOutcome → Prop} {eMut eSret : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
    (a : PairA) (fMut fSret : PairA → PairA)
    (hMut : AbiCallOk onExit eMut ctx
      (stateVoidAbiSpec 16 (fun _ => True) (fun _ => [])
        (fun rb => [(rb.x0, PairA.codec.encode a)])
        (fun rb => [(rb.x0, PairA.codec.encode (fMut a))])))
    (hSret : AbiCallOk onExit eSret ctx
      (stateVoidAbiSpec 16 (fun _ => True)
        (fun rb => [(rb.x0, .discarded, Arm64.leBytes64 a.lo ++ Arm64.leBytes64 a.hi)])
        (fun rb => [(rb.x8, List.replicate PairA.codec.size none)])
        (fun rb => [(rb.x8, PairA.codec.encode (fSret a))]))) :
    AbiCallOk onExit eMut ctx (functionalMutAbiSpec PairA.codec 16 (·.x0) a (fun _ => True) R fMut) ∧
    AbiCallOk onExit eSret ctx
      (functionalSretAbiSpec PairA.codec PairA.codec 16 (·.x0) (·.x8) .discarded a (fun _ => True) R fSret) := by
  refine ⟨?_, ?_⟩
  · exact abiCallOk_functionalMut (roOf := fun _ => []) (Nat.le_refl 16) (fun _ _ => trivial)
      (fun _ _ => sepPersistent_regionsOwn_discarded (fun _ h => nomatch h))
      (fun _ _ => RO.emp_right _) hMut
  · exact abiCallOk_functionalSret (extraRo := fun _ => []) (Nat.le_refl 16) rfl (fun _ _ => trivial)
      (fun _ _ => sepPersistent_regionsOwn_discarded (fun _ h => nomatch h))
      (fun _ _ => RO.emp_right _) hSret

end FunctionalTests

/-! ## 5. `StoreCoalesce` (`vdec_coalesce`, `WordLayout`, SIMD `u256`) & Real `-O2` `write_pair_asc` -/

section StoreCoalesceTests

/-- Compiled from `dst[0]=a; dst[1]=b; dst[2]=c; dst[3]=d;` (`clang --target=aarch64-linux-musl -O2`):
    `stp x1, x2, [x0]; stp x3, x4, [x0, #0x10]; ret`. -/
private def write_pair_ascAtom : CodeAtom := {
  id := ⟨"highlift", 4⟩, debugName := "write_pair_asc", align := 4, relocs := []
  bytes := [0x01#8, 0x08#8, 0x00#8, 0xa9#8, 0x03#8, 0x10#8, 0x01#8, 0xa9#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
}

private def write_pair_asc_blk_0 : FnMachBlock := {
  startOff := 0
  insts := [
    { inst := .stp .W64 (.gpr 1#5) (.gpr 2#5) (.Offset (.gpr 0#5) 0x0#64) },
    { inst := .stp .W64 (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 0#5) 0x10#64) }
  ]
  term := some { inst := .ret (.gpr 30#5) }
}

private def write_pair_ascMachCFG : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [write_pair_asc_blk_0] }

private def write_pair_ascHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs 5 }]
  retRegs := abiRetRegs 0
}

private def write_pair_asc_ir_0 : BasicBlock := {
  params := [.i64, .i64, .i64, .i64, .i64], term := .ret []
  ops := [.storePair64 4 3 2, .pure (.const64 0x10#64) [], .pure .add64 [5, 0], .storePair64 0 3 2]
}

private def write_pair_ascIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64, .i64, .i64], retTys := [],
    allocas := [], blocks := [write_pair_asc_ir_0] }

private def write_pair_ascStateProg : StateProg := { fn := write_pair_ascIR, maxFuel := 1 }

private theorem write_pair_asc_decompiled :
    checkFnDecompiled write_pair_ascAtom write_pair_ascMachCFG
      write_pair_ascHints write_pair_ascIR = true := by decide +kernel

private theorem write_pair_asc_all64 : write_pair_ascHints.allBlockIn64 = true := by decide +kernel

private theorem write_pair_asc_extractState :
    extractState write_pair_ascIR = some write_pair_ascStateProg := by decide +kernel

private def write_pair_ascPure (p0 p1 p2 p3 p4 : BitVec 64) (rw : List RWRegion) :
    Option (List RWRegion) := do
  let rw ← writeRWRegions rw p0 (Arm64.leBytes64 p1 ++ Arm64.leBytes64 p2)
  let rw ← writeRWRegions rw (p0 + 0x10#64) (Arm64.leBytes64 p3 ++ Arm64.leBytes64 p4)
  some rw

private theorem write_pair_ascPure_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (p0 p1 p2 p3 p4 : BitVec 64) (rw : List RWRegion) :
    evalState write_pair_ascStateProg symAddr ro [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4] rw =
      (write_pair_ascPure p0 p1 p2 p3 p4 rw).map (fun rw' => ([], rw')) := by
  dsimp only [evalState, write_pair_ascStateProg]
  rw [evalStateFuel_succ_blk (blk := write_pair_asc_ir_0) rfl]
  dsimp (config := { zeta := false }) only [write_pair_asc_ir_0, write_pair_ascPure]
  ir_state_blk_ops; ir_state_blk_storePair64; ir_state_blk_storePair64; ir_state_blk_ret

/-- Verbatim `arm64-decompile --emit-high` coalesced 32-byte store for `write_pair_asc`. -/
private def write_pair_ascHigh (dst a b c d : BitVec 64) (rw : List RWRegion) :
    Option (List RWRegion) := do
  let rw ← writeRWRegions rw dst
    (Arm64.leBytes64 a ++ Arm64.leBytes64 b ++ Arm64.leBytes64 c ++ Arm64.leBytes64 d)
  some rw

private theorem write_pair_ascHigh_eq_pure (dst a b c d : BitVec 64) (rw : List RWRegion)
    (hcoal : SingleRegionRw rw) :
    write_pair_ascHigh dst a b c d rw = write_pair_ascPure dst a b c d rw := by
  dsimp only [write_pair_ascHigh, write_pair_ascPure]
  vdec_coalesce

private structure QuadWords where
  w0 : BitVec 64
  w1 : BitVec 64
  w2 : BitVec 64
  w3 : BitVec 64
  deriving DecidableEq, Repr, Inhabited

private def QuadWords.wordLayout : WordLayout QuadWords :=
  WordLayout.ofEncode 4
    (fun base q => PtsToU64Array base .full [q.w0, q.w1, q.w2, q.w3])
    (fun q => [q.w0, q.w1, q.w2, q.w3]) (fun _ => rfl) (fun _ _ => Entails.refl _)

private theorem write_pair_asc_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded write_pair_ascAtom pl) :
    AbiCallOk onExit (pl.atomAddr write_pair_ascAtom.id) ctx
      { stackNeed := 0
        pre := fun rb => ptsToUninit rb.x0 32
        post := fun rb _ => QuadWords.wordLayout.own rb.x0 ⟨rb.x1, rb.x2, rb.x3, rb.x4⟩ } := by
  have hst : AbiCallOk onExit (pl.atomAddr write_pair_ascAtom.id) ctx
      (stateVoidAbiSpec 0 (fun _ => True) (fun _ => [])
        (fun rb => [(rb.x0, List.replicate 32 none)])
        (fun rb => [(rb.x0, wordsToOptBytes ([rb.x1, rb.x2, rb.x3, rb.x4].map some))])) := by
    refine liftFnAtom_extractState_void_sound write_pair_ascAtom write_pair_ascMachCFG
      write_pair_ascHints write_pair_ascIR write_pair_ascStateProg 5
      (fun _ => True) (fun _ => [])
      (fun rb => [(rb.x0, List.replicate 32 none)])
      (fun rb => [(rb.x0, wordsToOptBytes ([rb.x1, rb.x2, rb.x3, rb.x4].map some))])
      hctx write_pair_asc_decompiled write_pair_asc_all64 rfl rfl rfl
      write_pair_asc_extractState ?_ ?_
    · exact ⟨fun _ => rfl, fun _ _ => rfl⟩
    · intro rb _
      rw [readCallArgVals_5, write_pair_ascPure_eq]
      have hsingle : SingleRegionRw [(rb.x0, List.replicate 32 none)] :=
        ⟨(rb.x0, List.replicate 32 none), rfl, by simp⟩
      rw [← write_pair_ascHigh_eq_pure _ _ _ _ _ _ hsingle]
      simp only [write_pair_ascHigh, writeRWRegions, BitVec.sub_self, BitVec.toNat_zero,
        Nat.zero_add, List.length_append, AtomSep.Pure.leBytes64_length, List.length_replicate,
        Nat.le_refl, decide_true, ↓reduceIte, bind, Option.bind_some, Option.map_some,
        writeOptSlice, List.take_zero, List.nil_append, List.length_map, List.drop_replicate,
        Nat.sub_self, List.replicate_zero, List.append_nil, List.map_cons, List.map_nil,
        wordsToOptBytes, List.map_append, List.flatMap_cons, List.flatMap_nil, List.append_assoc]
  refine AbiCallOk.conseq (Nat.le_refl 0) (fun rb => ?_) (fun rb _ => ?_) hst
  · simp only [stateVoidAbiSpec, rwRegionsOwn, regionsOwn, sepConj_emp]
    exact pure_sepConj_intro_left trivial (ptsToUninit_to_rwBytesOwn rb.x0 32)
  · simp only [stateVoidAbiSpec, rwRegionsOwn, regionsOwn, sepConj_emp]
    exact rwBytesOwn_wordsToOptBytes_entails_wordLayout QuadWords.wordLayout rb.x0
      ⟨rb.x1, rb.x2, rb.x3, rb.x4⟩ [rb.x1, rb.x2, rb.x3, rb.x4] rfl rfl

/-- SIMD `u256` (`stp q, q`) struct initialization via `tabulateOptWords`, `writeOptSlice_words_u256`,
    and `rwBytesOwn_wordsToOptBytes_entails_wordLayout`. -/
private theorem test_u256_simd_and_wordLayout (base : BitVec 64) (v1 v2 : BitVec 128) :
    let q : QuadWords :=
      ⟨v1.extractLsb' 0 64, v1.extractLsb' 64 64, v2.extractLsb' 0 64, v2.extractLsb' 64 64⟩
    rwBytesOwn base
      (writeOptSlice (wordsToOptBytes (tabulateOptWords 4 (fun _ => none))) 0
        ((Arm64.leBytes128 v1 ++ Arm64.leBytes128 v2).map some)) ⊢
      QuadWords.wordLayout.own base q := by
  intro q
  have hstep := writeOptSlice_words_u256 (tabulateOptWords 4 (fun _ => none)) 0 v1 v2 (by decide)
  simp only [Nat.mul_zero] at hstep
  rw [hstep]
  have hlist :
      ((((tabulateOptWords 4 (fun _ => none)).set 0 (some (v1.extractLsb' 0 64))).set
        1 (some (v1.extractLsb' 64 64))).set
        2 (some (v2.extractLsb' 0 64))).set
        3 (some (v2.extractLsb' 64 64)) =
      ([q.w0, q.w1, q.w2, q.w3] : List (BitVec 64)).map some := rfl
  rw [hlist]
  exact rwBytesOwn_wordsToOptBytes_entails_wordLayout QuadWords.wordLayout base q
    [q.w0, q.w1, q.w2, q.w3] rfl rfl

end StoreCoalesceTests

/-! ## 6. `EnumLens`: 5 DWARF5 Enum Codecs, `RustRepr` Bridges, Non-Pow2 Array/Struct Lenses -/

section EnumLensTests

private inductive Color where | red | green | blue deriving DecidableEq, Repr, Inhabited

private def Color.codec : CEnumCodec Color 8 where
  size := 1
  tagOffset := 0
  tagSize := 1
  decode := fun r => if r == 0#8 then some .red else if r == 1#8 then some .green else if r == 2#8 then some .blue else none
  encode | .red => 0#8 | .green => 1#8 | .blue => 2#8
  valid := fun r => r == 0#8 || r == 1#8 || r == 2#8
  decode_encode := fun v => by cases v <;> decide

private inductive Toggle where | off | on deriving DecidableEq, Repr, Inhabited

private def Toggle.codec : FlagEnumCodec Toggle 8 where
  size := 1
  tagOffset := 0
  tagSize := 1
  decode := fun r => if r == 0#8 then some .off else if r == 1#8 then some .on else none
  encode | .off => 0#8 | .on => 1#8
  valid := fun r => r == 0#8 || r == 1#8
  decode_encode := fun v => by cases v <;> decide

private def optNz64Codec : SingleWordNicheCodec (Option (BitVec 64)) 64 where
  size := 8
  tagOffset := 0
  tagSize := 8
  nicheValue := 0#64
  decode := fun r => if r == 0#64 then none else some r
  encode | none => 0#64 | some w => w
  valid | none => true | some w => w != 0#64
  decode_encode := fun v hv => by cases v with | none => simp | some w => simp_all

private inductive OptPair where | none | some (w0 w1 : BitVec 64) deriving DecidableEq, Repr, Inhabited

private def OptPair.codec : Packed2NicheCodec OptPair where
  size := 16
  tagOffset := 0
  tagSize := 8
  nicheValue := 0#64
  decode := fun (w0, w1) => if w0 == 0#64 then .none else .some w0 w1
  encode | .none => (0#64, 0#64) | .some w0 w1 => (w0, w1)
  valid | .none => true | .some w0 _ => w0 != 0#64
  decode_encode := fun v hv => by cases v with | none => decide | some _ _ => simp_all

private def resExceptCodec : TaggedEnumCodec (Except Unit (BitVec 64)) 64 where
  size := 16
  tagOffset := 0
  tagSize := 8
  decode := fun obs => do
    let tag ← readOptField (FieldLens.u64 0) obs
    if tag == 0#64 then some (.ok (← readOptField (FieldLens.u64 8) obs))
    else if tag == 1#64 then some (.error ())
    else none
  encode
    | .ok v => writeOptPatches (List.replicate 16 none)
        [FieldPatch.ofLens (FieldLens.u64 0) 0#64, FieldPatch.ofLens (FieldLens.u64 8) v]
    | .error () => writeOptPatches (List.replicate 16 none)
        [FieldPatch.ofLens (FieldLens.u64 0) 1#64]
  valid := fun tag => tag == 0#64 || tag == 1#64
  decode_encode := fun v => by
    cases v with
    | ok x =>
      have hs : (⟨[⟨0, 8⟩, ⟨8, 8⟩], 16⟩ : StructSchema).isSortedNonOverlapping = true := by decide
      have h0 := readOptField_writeOptPatches_at (List.replicate 16 none)
        [FieldPatch.ofLens (FieldLens.u64 0) 0#64, FieldPatch.ofLens (FieldLens.u64 8) x]
        ⟨[⟨0, 8⟩, ⟨8, 8⟩], 16⟩ hs rfl (by simp) (FieldLens.u64 0) 0#64 0 (by simp) rfl
      have h1 := readOptField_writeOptPatches_at (List.replicate 16 none)
        [FieldPatch.ofLens (FieldLens.u64 0) 0#64, FieldPatch.ofLens (FieldLens.u64 8) x]
        ⟨[⟨0, 8⟩, ⟨8, 8⟩], 16⟩ hs rfl (by simp) (FieldLens.u64 8) x 1 (by simp) rfl
      dsimp only
      simp only [h0, h1, bind, Option.bind_some, beq_self_eq_true, ↓reduceIte]
    | error u =>
      cases u
      have hs : (⟨[⟨0, 8⟩], 16⟩ : StructSchema).isSortedNonOverlapping = true := by decide
      have h0 := readOptField_writeOptPatches_at (List.replicate 16 none)
        [FieldPatch.ofLens (FieldLens.u64 0) 1#64]
        ⟨[⟨0, 8⟩], 16⟩ hs rfl (by simp) (FieldLens.u64 0) 1#64 0 (by simp) rfl
      have hne : ((1#64 == 0#64) : Bool) = false := by decide
      dsimp only
      simp only [h0, bind, Option.bind_some, hne, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]

/-- `AtomSep` `RustRepr` bridges: `SingleWordNicheCodec.to_nicheOptionOwn` and
    `TaggedEnumCodec.to_nicheResultAt_ok`. -/
private theorem test_enum_rustRepr_bridges {α : Type} (someRep : BitVec 64 → α → SepProp)
    (opt : Option α) (w slotAddr v : BitVec 64)
    (hw : ∀ x, opt = some x → 0 < w.toNat ∧ w.toNat < 2 ^ 63) :
    ((match opt with | none => emp | some x => someRep w x) ⊢
      NicheOptionOwn (optNz64Codec.encode (opt.map fun _ => w)) someRep opt) ∧
    (resExceptCodec.own slotAddr (.ok v) ⊢
      NicheResultAt 16 0 (fun a x => resExceptCodec.own a (.ok x))
        [nicheErrUnit 16 0 () 1#64] slotAddr (.ok v)) := by
  refine ⟨optNz64Codec.to_nicheOptionOwn rfl (fun _ => rfl) someRep opt w hw, ?_⟩
  refine resExceptCodec.to_nicheResultAt_ok [nicheErrUnit 16 0 () 1#64] slotAddr 0#64 v
    (by decide) (by simp [resExceptCodec, writeOptPatches, writeOptSlice, FieldPatch.ofLens, FieldLens.u64, AtomSep.Pure.leBytes64_length])
    (by simp [nicheErrUnit]) ?_ (by simp [nicheErrUnit])
  simp only [resExceptCodec, writeOptPatches, FieldPatch.ofLens, FieldLens.u64,
    readOptSlice, writeOptSlice]
  have hv : (Arm64.leBytes64 v).length = 8 := AtomSep.Pure.leBytes64_length v
  simp [hv]

/-- Non-power-of-2 stride `ArrayFieldLens` (stride 103), `StructArrayLens` (stride 24,
    `read_write_same` / `read_write_ne`), and `FixedArrayRepr`. -/
private def stride103Lens : ArrayFieldLens :=
  { baseOff := 12, stride := 103, count := 5, elemWidth := some .W32 }

private def stride24StructArr : StructArrayLens PairA :=
  { baseOff := 8, stride := 24, count := 4, codec := PairA.codec }

private theorem test_non_pow2_lenses_and_fixedArrayRepr
    (base : BitVec 64) (obs : List (Option (BitVec 8))) (rest : List RWRegion)
    (a : PairA) (xs : List (BitVec 64)) (hobs : 8 + 4 * 24 ≤ obs.length) (hxs : xs.length = 4) :
    ((stride103Lens.elemFieldLens 1 rfl).span.disjoint (stride103Lens.elemFieldLens 3 rfl).span = true) ∧
    ((stride24StructArr.writeStructElemRW ((base, obs) :: rest) base 2 a).bind
      (stride24StructArr.readStructElemRW · base 2) = some a) ∧
    ((stride24StructArr.writeStructElemRW ((base, obs) :: rest) base 1 a).bind
      (stride24StructArr.readStructElemRW · base 3) =
      stride24StructArr.readStructElemRW ((base, obs) :: rest) base 3) ∧
    (ptsTo base .full (xs.flatMap Arm64.leBytes64) ⊢
      FixedArrayRepr 4 8 (fun a dq v => ptsToU64 a dq v) base .full xs) :=
  ⟨stride103Lens.elemFieldLens_disjoint rfl (by decide) (by decide),
   stride24StructArr.read_write_same base obs rest a (by decide) (by decide) hobs (by decide),
   stride24StructArr.read_write_ne base obs rest a (by decide) (by decide) (by decide)
     (by decide) hobs (by decide),
   FixedArrayRepr_of_bytes 4 8 (fun a dq v => ptsToU64 a dq v) base .full Arm64.leBytes64 xs
     hxs (fun x _ => AtomSep.Pure.leBytes64_length x) (fun _ _ _ => Entails.refl _)⟩

end EnumLensTests

/-! ## 7. Negative `#guard_msgs` Soundness Regression Tests -/

section NegativeTests

/--
error: Tactic `decide` proved that the proposition
  (4294967294#32).toNat + (10#32).toNat < 2 ^ 32
is false
-/
#guard_msgs in
private theorem neg_sub_ult_wrapping_bounds (x : BitVec 32) :
    (x - 0xfffffffe#32 < 10#32) ↔ (0xfffffffe#32 ≤ x ∧ x < 0xfffffffe#32 + 10#32) :=
  sub_ult_iff_range x 0xfffffffe#32 10#32 (by decide)

/--
error: unsolved goals
x : BitVec 32
⊢ x - 4294967294#32 < 10#32 ↔ 4294967294#32 ≤ x ∧ x < 8#32
-/
#guard_msgs in
private theorem neg_vdec_norm_wrapping_range_shift (x : BitVec 32) :
    (x - 0xfffffffe#32 < 10#32) ↔ (0xfffffffe#32 ≤ x ∧ x < 8#32) := by
  vdec_norm

/--
error: unsolved goals
x : BitVec 64
⊢ (x == -5#64) = (x == 5#64)
-/
#guard_msgs in
private theorem neg_vdec_norm_wrong_cmn_sign (x : BitVec 64) :
    ConditionHolds .EQ (addPState x 5#64) = (x == 5#64) := by
  vdec_fuse; vdec_norm

/--
error: Tactic `decide` proved that the proposition
  MemWidth.W32.bytes ≤ { baseOff := 0, stride := 2, count := 4, elemWidth := some MemWidth.W32 }.stride
is false
-/
#guard_msgs in
private theorem neg_arrayFieldLens_overlapping_stride :
    let afl : ArrayFieldLens := { baseOff := 0, stride := 2, count := 4, elemWidth := some .W32 }
    (afl.elemFieldLens 0 rfl).span.disjoint (afl.elemFieldLens 1 rfl).span = true :=
  ArrayFieldLens.elemFieldLens_disjoint
    { baseOff := 0, stride := 2, count := 4, elemWidth := some .W32 } rfl (by decide) (by decide)

end NegativeTests

/-! ## 8. Strict 3-Axiom Pinning (`propext`, `Classical.choice`, `Quot.sound`) -/

/--
info: '_private.ProofLib.Testing.VDec.HighLiftTests.0.VDec.Testing.HighLift.ascii_digit_class_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ascii_digit_class_abi_ok

/--
info: '_private.ProofLib.Testing.VDec.HighLiftTests.0.VDec.Testing.HighLift.rodata_lookup_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rodata_lookup_abi_ok

/--
info: '_private.ProofLib.Testing.VDec.HighLiftTests.0.VDec.Testing.HighLift.counted_mix_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms counted_mix_abi_ok

/--
info: '_private.ProofLib.Testing.VDec.HighLiftTests.0.VDec.Testing.HighLift.write_pair_asc_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms write_pair_asc_abi_ok

/--
info: '_private.ProofLib.Testing.VDec.HighLiftTests.0.VDec.Testing.HighLift.test_functional_mut_and_sret_bridges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_functional_mut_and_sret_bridges

end VDec.Testing.HighLift
