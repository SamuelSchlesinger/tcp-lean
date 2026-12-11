/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Object.ReifyAtom
public meta import ProofLib.Object.ReifyAtom
import ProofLib.Object.PlacementTransport
public import ProofLib.Object.Types
meta import Lean
meta import ProofLib.Testing.ReifyAtomFixture

/-!
# Cross-ELF Placement Transport & Atom Reification Tests (`ProofLib.Testing.PlacementTransportTests`)

- **Layer / Role**: Untrusted regression test suite (`ProofLib.Testing`).
- **Purpose & Coverage**:
  1. `reify_gen_atom%` positive `rfl`-equality tests (unfolding `*AtomId` constants on `CodeAtom`
     and `ObjDataAtom`) and negative `#guard_msgs` tests for missing / non-definition targets.
  2. `CodeAtomLoaded.retag`, `retag0`, `pull_unchanged`, and `pull0_unchanged` with `.call26`,
     `.adrpHi21` + `.addLo12`, and `.adrGotPage` + `.ld64GotLo12Nc` relocations under combined
     `idMap`, `symMap`, and non-zero `addrShift`.
  3. `CodeAtomRangeLoaded.retag_shift` with both positive (`+16 : Int`) and negative (`-16 : Int`)
     `delta`, plus `retag_shift_to_full`, `zero_to_full`, and `retag_prefix`.
  4. `RODataAtomLoaded.retag`, `retag0`, `extract_subslice_retag`, `to_ptsTo_slice`,
     `RWDataAtomInit.retag`, `BssDataAtomInit.retag`, `GotSlotFrozen.pull`, `GotSlotFrozen.pull0`,
     `VeneerLoaded.transport`, and `CodeAtomLoaded.pullOff` / `RODataAtomLoaded.pullOff_noRelocs`
     with `.call26` `secOff + addend` folding.
-/

set_option autoImplicit false

namespace AtomSep.Testing.PlacementTransport

open Arm64 Arm64.Obj AtomSep AtomSep.ObjLink

/-! ## 1. `reify_gen_atom%` Positive & Negative Tests -/

namespace FixtureGen

public section

@[expose] def alphaAtomId : AtomId := ⟨"fixture_alpha.o", 1⟩
@[expose] def helperAtomId : AtomId := ⟨"fixture_alpha.o", 2⟩
@[expose] def tableAtomId : AtomId := ⟨"fixture_alpha.o", 3⟩

@[expose] def alphaAtom : CodeAtom :=
  { id := alphaAtomId
    debugName := "alpha_fn"
    align := 4
    bytes := Arm64.leBytes32 0x94000000#32 ++ Arm64.leBytes32 0xd65f03c0#32
    relocs := [{ offset := 0, kind := .call26, target := .atom helperAtomId 0, addend := 0 }] }

@[expose] def tableAtom : ObjDataAtom :=
  { id := tableAtomId
    debugName := "alpha_table"
    kind := .rodata
    align := 8
    size := 8
    bytes := [1#8, 2#8, 3#8, 4#8, 5#8, 6#8, 7#8, 8#8]
    relocs := [] }

end

end FixtureGen

def reifiedAlphaAtom : CodeAtom :=
  reify_gen_atom% "AtomSep.Testing.PlacementTransport.FixtureGen.alphaAtom"

def reifiedTableAtom : ObjDataAtom :=
  reify_gen_atom% "AtomSep.Testing.PlacementTransport.FixtureGen.tableAtom"

theorem test_reify_codeAtom_rfl : reifiedAlphaAtom = FixtureGen.alphaAtom := rfl

theorem test_reify_dataAtom_rfl : reifiedTableAtom = FixtureGen.tableAtom := rfl

/-- Cross-module `meta import`-only reification (without `public import`) with chained `*AtomId`
    aliases (`chainedCodeAtomId := baseCodeAtomId`). -/
def reifiedExtCodeAtom : CodeAtom :=
  reify_gen_atom% "AtomSep.Testing.ReifyAtomFixture.extCodeAtom"

def reifiedExtTableAtom : ObjDataAtom :=
  reify_gen_atom% "AtomSep.Testing.ReifyAtomFixture.extTableAtom"

def reifiedExtLargeCodeAtom : CodeAtom :=
  reify_gen_atom% "AtomSep.Testing.ReifyAtomFixture.extLargeCodeAtom"

theorem test_reify_ext_codeAtom_id :
    reifiedExtCodeAtom.id = ⟨"ext_fixture.o", 10⟩ := rfl

theorem test_reify_ext_codeAtom_relocs :
    reifiedExtCodeAtom.relocs =
      [{ offset := 0, kind := .call26, target := .atom ⟨"ext_fixture.o", 11⟩ 0, addend := 0 }] := rfl

theorem test_reify_ext_tableAtom_id :
    reifiedExtTableAtom.id = ⟨"ext_fixture.o", 12⟩ := rfl

theorem test_reify_ext_largeCodeAtom_bytes :
    reifiedExtLargeCodeAtom.bytes = Arm64.leBytes32 0xd65f03c0#32 := rfl

/--
error: reify_gen_atom%: declaration 'AtomSep.Testing.PlacementTransport.FixtureGen.missingAtom' not found in environment (ensure its module is imported via `meta import`)
-/
#guard_msgs in
def badMissingAtom : CodeAtom :=
  reify_gen_atom% "AtomSep.Testing.PlacementTransport.FixtureGen.missingAtom"

/--
error: reify_gen_atom%: declaration 'AtomSep.ObjLink.TargetRef' is not a definition
-/
#guard_msgs in
def badNonDefnAtom : CodeAtom :=
  reify_gen_atom% "AtomSep.ObjLink.TargetRef"

section LegacyLocalElabCoexistence
open Lean Elab Term in
local elab "reify_gen_atom% " s:str : term => do
  let env := (← getEnv).setExporting false
  let nm := (s.getString.splitOn ".").foldl Name.str Name.anonymous
  let some (.defnInfo info) := env.find? nm
    | throwError "expected definition: {nm}"
  return unfoldAtomIds env info.value

/-- Downstream modules defining a legacy `local elab "reify_gen_atom% "` elaborate without
    ambiguity against the `(priority := low)` global elaborator in `ProofLib.Object.ReifyAtom`. -/
def reifiedAlphaWithLocalElab : CodeAtom :=
  reify_gen_atom% "AtomSep.Testing.PlacementTransport.FixtureGen.alphaAtom"

theorem test_reify_local_elab_coexistence :
    reifiedAlphaWithLocalElab = FixtureGen.alphaAtom := rfl
end LegacyLocalElabCoexistence

/-! ## 2. `CodeAtomLoaded.retag` & `retag0` (`.call26`, `ADRP+ADD`, GOT Pair, `idMap` + `symMap`) -/

def canonFnId : AtomId := ⟨"canon.o", 10⟩
def realFnId : AtomId := ⟨"real.o", 100⟩
def canonCalleeId : AtomId := ⟨"canon.o", 11⟩
def realCalleeId : AtomId := ⟨"real.o", 101⟩
def canonDataId : AtomId := ⟨"canon.o", 12⟩
def realDataId : AtomId := ⟨"real.o", 102⟩
def unchangedId : AtomId := ⟨"shared.o", 7⟩

-- Template words: BL #0; ADRP X0, #0; ADD X0, X0, #0; ADRP X1, #0; LDR X1, [X1, #0]; RET
def sampleCodeBytes : List (BitVec 8) :=
  Arm64.leBytes32 0x94000000#32 ++
  Arm64.leBytes32 0x90000000#32 ++
  Arm64.leBytes32 0x91000000#32 ++
  Arm64.leBytes32 0x90000001#32 ++
  Arm64.leBytes32 0xf9400021#32 ++
  Arm64.leBytes32 0xd65f03c0#32

def sampleIdMap : AtomId → AtomId :=
  lookupOrId [(canonFnId, realFnId), (canonCalleeId, realCalleeId), (canonDataId, realDataId)]

def sampleSymMap : String → String :=
  lookupOrId [("canon_ext", "real_ext")]

def sampleShift : AtomId → BitVec 64 :=
  lookupAtomShift [(canonDataId, 32#64)]

def canonCodeAtom : CodeAtom :=
  { id := canonFnId
    align := 4
    bytes := sampleCodeBytes
    relocs :=
      [ { offset := 0, kind := .call26, target := .atom canonCalleeId 0, addend := 0 },
        { offset := 4, kind := .adrpHi21, target := .atom canonDataId 0, addend := 0 },
        { offset := 8, kind := .addLo12, target := .atom canonDataId 0, addend := 0 },
        { offset := 12, kind := .adrGotPage, target := .sym "canon_ext" false, addend := 0 },
        { offset := 16, kind := .ld64GotLo12Nc, target := .sym "canon_ext" false, addend := 0 } ] }

def realCodeAtomShifted : CodeAtom :=
  { id := realFnId
    align := 16
    bytes := sampleCodeBytes
    relocs :=
      [ { offset := 0, kind := .call26, target := .atom realCalleeId 0, addend := 0 },
        { offset := 4, kind := .adrpHi21, target := .atom realDataId 0, addend := 32 },
        { offset := 8, kind := .addLo12, target := .atom realDataId 0, addend := 32 },
        { offset := 12, kind := .adrGotPage, target := .sym "real_ext" false, addend := 0 },
        { offset := 16, kind := .ld64GotLo12Nc, target := .sym "real_ext" false, addend := 0 } ] }

def realCodeAtomZero : CodeAtom :=
  { id := realFnId
    align := 4
    bytes := sampleCodeBytes
    relocs :=
      [ { offset := 0, kind := .call26, target := .atom realCalleeId 0, addend := 0 },
        { offset := 4, kind := .adrpHi21, target := .atom realDataId 0, addend := 0 },
        { offset := 8, kind := .addLo12, target := .atom realDataId 0, addend := 0 },
        { offset := 12, kind := .adrGotPage, target := .sym "real_ext" false, addend := 0 },
        { offset := 16, kind := .ld64GotLo12Nc, target := .sym "real_ext" false, addend := 0 } ] }

def unchangedAtom : CodeAtom :=
  { id := unchangedId
    align := 4
    bytes := Arm64.leBytes32 0xd65f03c0#32
    relocs := [] }

theorem test_codeAtomLoaded_retag (pl : LinkPlacement) :
    CodeAtomLoaded realCodeAtomShifted pl ⊢
      CodeAtomLoaded canonCodeAtom (pullPlacement pl sampleIdMap sampleSymMap sampleShift) :=
  CodeAtomLoaded.retag

theorem test_codeAtomLoaded_retag0 (pl : LinkPlacement) :
    CodeAtomLoaded realCodeAtomZero pl ⊢
      CodeAtomLoaded canonCodeAtom (pullPlacement0 pl sampleIdMap sampleSymMap) :=
  CodeAtomLoaded.retag0

theorem test_codeAtomLoaded_pull_unchanged (pl : LinkPlacement) :
    CodeAtomLoaded unchangedAtom pl =
      CodeAtomLoaded unchangedAtom (pullPlacement pl sampleIdMap sampleSymMap sampleShift) :=
  CodeAtomLoaded.pull_unchanged (by decide) (by decide) (by intro _ h; cases h)

theorem test_retaggableRelocs_check :
    retaggableRelocs canonCodeAtom.relocs = true := by decide

/-! ## 3. `CodeAtomRangeLoaded.retag_shift` (Positive & Negative `delta : Int`) -/

def canonSubId : AtomId := ⟨"canon_merged.o", 1⟩
def realSubId : AtomId := ⟨"real_merged.o", 1⟩

def rangeIdMap : AtomId → AtomId :=
  lookupOrId [(canonSubId, realSubId), (canonCalleeId, realCalleeId)]

def posShiftMap : AtomId → BitVec 64 :=
  lookupAtomShift [(canonSubId, 16#64)]

def negShiftMap : AtomId → BitVec 64 :=
  lookupAtomShift [(canonSubId, BitVec.ofInt 64 (-16))]

def subBytes : List (BitVec 8) :=
  Arm64.leBytes32 0x94000000#32 ++ Arm64.leBytes32 0xd65f03c0#32

def canonSubAtom : CodeAtom :=
  { id := canonSubId
    align := 4
    bytes := subBytes
    relocs := [{ offset := 32, kind := .call26, target := .atom canonCalleeId 0, addend := 0 }] }

def realSubAtomPos : CodeAtom :=
  { id := realSubId
    align := 16
    bytes := subBytes
    relocs := [{ offset := 48, kind := .call26, target := .atom realCalleeId 0, addend := 0 }] }

def realSubAtomNeg : CodeAtom :=
  { id := realSubId
    align := 16
    bytes := subBytes
    relocs := [{ offset := 16, kind := .call26, target := .atom realCalleeId 0, addend := 0 }] }

def canonFullSub : CodeAtom :=
  { id := canonSubId
    align := 4
    bytes := subBytes
    relocs := [{ offset := 0, kind := .call26, target := .atom canonCalleeId 0, addend := 0 }] }

def realFullSubShifted : CodeAtom :=
  { id := realSubId
    align := 16
    bytes := subBytes
    relocs := [{ offset := 16, kind := .call26, target := .atom realCalleeId 0, addend := 0 }] }

def realPrefixSub : CodeAtom :=
  { id := realSubId
    align := 16
    bytes := subBytes ++ Arm64.leBytes32 0xd503201f#32
    relocs := [{ offset := 0, kind := .call26, target := .atom realCalleeId 0, addend := 0 }] }

theorem test_codeAtomRangeLoaded_retag_shift_pos (pl : LinkPlacement) :
    CodeAtomRangeLoaded realSubAtomPos pl 48 56 ⊢
      CodeAtomRangeLoaded canonSubAtom (pullPlacement pl rangeIdMap id posShiftMap) 32 40 :=
  CodeAtomRangeLoaded.retag_shift (delta := 16) rfl rfl

theorem test_codeAtomRangeLoaded_retag_shift_neg (pl : LinkPlacement)
    (hbase : 16 ≤ (pl.atomAddr realSubAtomNeg.id).toNat) :
    CodeAtomRangeLoaded realSubAtomNeg pl 16 24 ⊢
      CodeAtomRangeLoaded canonSubAtom (pullPlacement pl rangeIdMap id negShiftMap) 32 40 :=
  CodeAtomRangeLoaded.retag_shift (delta := -16) rfl rfl

theorem test_codeAtomRangeLoaded_retag_shift_to_full (pl : LinkPlacement) :
    CodeAtomRangeLoaded realFullSubShifted pl 16 24 ⊢
      CodeAtomLoaded canonFullSub (pullPlacement pl rangeIdMap id posShiftMap) :=
  CodeAtomRangeLoaded.retag_shift_to_full (delta := 16) rfl rfl

theorem test_codeAtomRangeLoaded_retag_prefix (pl : LinkPlacement) :
    CodeAtomRangeLoaded realPrefixSub pl 0 8 ⊢
      CodeAtomLoaded canonFullSub (pullPlacement pl rangeIdMap id (fun _ => 0#64)) :=
  CodeAtomRangeLoaded.retag_prefix

/-! ## 4. `ROData`, `RWData`, `Bss`, `GotSlotFrozen`, `Veneer`, and `pullOff` Addend Folding -/

def canonRoId : AtomId := ⟨"canon.o", 20⟩
def realRoId : AtomId := ⟨"real.o", 200⟩
def canonBssId : AtomId := ⟨"canon.o", 21⟩
def realBssId : AtomId := ⟨"real.o", 201⟩
def canonRwId : AtomId := ⟨"canon.o", 22⟩
def realRwId : AtomId := ⟨"real.o", 202⟩

def dataIdMap : AtomId → AtomId :=
  lookupOrId [(canonRoId, realRoId), (canonBssId, realBssId), (canonRwId, realRwId),
    (canonCalleeId, realCalleeId)]

def canonRoAtom : ObjDataAtom :=
  { id := canonRoId, kind := .rodata, align := 8, size := 8
    bytes := List.replicate 8 0#8
    relocs := [{ offset := 0, kind := .abs64, target := .atom canonCalleeId 0, addend := 0 }] }

def realRoAtom : ObjDataAtom :=
  { id := realRoId, kind := .rodata, align := 8, size := 8
    bytes := List.replicate 8 0#8
    relocs := [{ offset := 0, kind := .abs64, target := .atom realCalleeId 0, addend := 0 }] }

def realPoolRo : ObjDataAtom :=
  { id := realRoId, kind := .rodata, align := 8, size := 16
    bytes := [0#8, 0#8, 0#8, 0#8, 10#8, 20#8, 30#8, 40#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]
    relocs := [] }

def canonSliceRo : ObjDataAtom :=
  { id := canonRoId, kind := .rodata, align := 4, size := 4
    bytes := [10#8, 20#8, 30#8, 40#8]
    relocs := [] }

def canonRwAtom : ObjDataAtom :=
  { id := canonRwId, kind := .writableData, align := 4, size := 4
    bytes := [1#8, 2#8, 3#8, 4#8], relocs := [] }

def realRwAtom : ObjDataAtom :=
  { id := realRwId, kind := .writableData, align := 8, size := 4
    bytes := [1#8, 2#8, 3#8, 4#8], relocs := [] }

def canonBssAtom : ObjDataAtom :=
  { id := canonBssId, kind := .bss, align := 8, size := 32 }

def realBssAtom : ObjDataAtom :=
  { id := realBssId, kind := .bss, align := 16, size := 32 }

theorem test_roDataAtomLoaded_retag (pl : LinkPlacement) :
    RODataAtomLoaded realRoAtom pl ⊢
      RODataAtomLoaded canonRoAtom (pullPlacement0 pl dataIdMap) :=
  RODataAtomLoaded.retag0

theorem test_roDataAtomLoaded_to_ptsTo_slice (pl : LinkPlacement) :
    RODataAtomLoaded realPoolRo pl ⊢
      ptsTo (pl.atomAddr realRoId + 4#64) .discarded [10#8, 20#8, 30#8, 40#8] :=
  RODataAtomLoaded.to_ptsTo_slice (off := 4) (len := 4)

theorem test_roDataAtomLoaded_extract_subslice_retag (pl : LinkPlacement) :
    RODataAtomLoaded realPoolRo pl ⊢
      RODataAtomLoaded canonSliceRo
        (pullPlacement pl dataIdMap id (lookupAtomShift [(canonRoId, 4#64)])) :=
  RODataAtomLoaded.extract_subslice_retag (off := 4) (by
    change pl.atomAddr (dataIdMap canonRoId) + lookupAtomShift [(canonRoId, 4#64)] canonRoId =
      pl.atomAddr realRoId + 4#64
    have h1 : dataIdMap canonRoId = realRoId := by decide
    have h2 : lookupAtomShift [(canonRoId, 4#64)] canonRoId = 4#64 := by decide
    rw [h1, h2])

theorem test_rwDataAtomInit_retag (pl : LinkPlacement) :
    RWDataAtomInit realRwAtom pl ⊢
      RWDataAtomInit canonRwAtom (pullPlacement0 pl dataIdMap) :=
  RWDataAtomInit.retag0

theorem test_bssDataAtomInit_retag (pl : LinkPlacement) :
    BssDataAtomInit realBssAtom pl ⊢
      BssDataAtomInit canonBssAtom (pullPlacement0 pl dataIdMap) :=
  BssDataAtomInit.retag0

theorem test_gotSlotFrozen_pull (pl : LinkPlacement) :
    GotSlotFrozen pl (.sym "real_ext" false) ⊢
      GotSlotFrozen (pullPlacement pl sampleIdMap sampleSymMap sampleShift) (.sym "canon_ext" false) :=
  GotSlotFrozen.pull

theorem test_veneerLoaded_transport (v t : BitVec 64) :
    VeneerLoaded v t ⊢ VeneerLoaded (v + 0#64) (t + 0#64) :=
  VeneerLoaded.transport (by bv_omega) (by bv_omega)

def offIdMap : AtomId → AtomId × Nat :=
  lookupOr [(canonFnId, (realFnId, 0)), (canonCalleeId, (realCalleeId, 16)), (canonRoId, (realRoId, 0))]
    (canonFnId, 0)

def canonFoldAtom : CodeAtom :=
  { id := canonFnId, align := 4, bytes := subBytes
    relocs := [{ offset := 0, kind := .call26, target := .atom canonCalleeId 0, addend := 24 }] }

def realFoldAtom : CodeAtom :=
  { id := realFnId, align := 4, bytes := subBytes
    relocs := [{ offset := 0, kind := .call26, target := .atom realCalleeId 40, addend := 0 }] }

def realSliceRo : ObjDataAtom :=
  { id := realRoId, kind := .rodata, align := 8, size := 4
    bytes := [10#8, 20#8, 30#8, 40#8], relocs := [] }

theorem test_codeAtomLoaded_pullOff_fold (pl : LinkPlacement) :
    CodeAtomLoaded realFoldAtom pl ⊢
      CodeAtomLoaded canonFoldAtom (pullPlacementOff pl offIdMap) :=
  CodeAtomLoaded.pullOff

theorem test_roDataAtomLoaded_pullOff_noRelocs (pl : LinkPlacement) :
    RODataAtomLoaded realSliceRo pl ⊢
      RODataAtomLoaded canonSliceRo (pullPlacementOff pl offIdMap) :=
  RODataAtomLoaded.pullOff_noRelocs

theorem test_relaxable_mem {atom : CodeAtom} {off : Nat} {rd : BitVec 32} {r1 : RelocSite} :
    (relaxableAdrpAddAt atom off = some (rd, r1) → r1 ∈ atom.relocs) ∧
    (relaxableGotPairAt atom off = some (rd, r1) → r1 ∈ atom.relocs) :=
  ⟨relaxableAdrpAddAt_mem, relaxableGotPairAt_mem⟩

end AtomSep.Testing.PlacementTransport
