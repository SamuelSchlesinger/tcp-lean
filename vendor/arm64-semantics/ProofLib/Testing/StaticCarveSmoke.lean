/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Process.StaticCarve
meta import Lean
meta import ProofLib.Process.StaticCarve

/-!
# End-to-End Smoke Tests for `ProofLib.Process.StaticCarve` (`ProofLib:Testing`)
-/

set_option autoImplicit false

/-! ## 5. Self-Contained End-to-End Smoke Test -/

section SmokeTest

namespace AtomSep.Process.StaticCarveSmoke

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process

set_option maxRecDepth 20000

private def u16le (n : Nat) : List (BitVec 8) := bytesLE 2 (BitVec.ofNat 64 n)
private def u32le (n : Nat) : List (BitVec 8) := bytesLE 4 (BitVec.ofNat 64 n)
private def u64le (n : Nat) : List (BitVec 8) := bytesLE 8 (BitVec.ofNat 64 n)

/-- Minimal 64-byte AArch64 `ET_EXEC` ELF64 header (`e_entry = 0x2000b0`, `e_phoff = 64`,
    `e_phnum = 2`). -/
private def smokeEhdr : List (BitVec 8) :=
  [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 2#8, 1#8, 1#8, 0#8,
   0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++
  u16le 2 ++ u16le 183 ++ u32le 1 ++
  u64le 0x2000b0 ++ u64le 64 ++ u64le 0 ++
  u32le 0 ++ u16le 64 ++ u16le 56 ++ u16le 2 ++ u16le 0 ++ u16le 0 ++ u16le 0

/-- Program header 0: `PT_LOAD` `PF_R | PF_X` (`5`) mapping `[0, 192)` at `0x200000`. -/
private def smokePhdr0 : List (BitVec 8) :=
  u32le 1 ++ u32le 5 ++ u64le 0 ++ u64le 0x200000 ++ u64le 0x200000 ++
  u64le 192 ++ u64le 192 ++ u64le 0x1000

/-- Program header 1: `PT_LOAD` `PF_R | PF_W` (`6`) mapping `[192, 216)` at `0x2010c0`
    (`0x2010c0 % 0x1000 = 192`) with 8-byte `.bss` tail (`p_memsz = 32`). -/
private def smokePhdr1 : List (BitVec 8) :=
  u32le 1 ++ u32le 6 ++ u64le 192 ++ u64le 0x2010c0 ++ u64le 0x2010c0 ++
  u64le 24 ++ u64le 32 ++ u64le 0x1000

/-- Complete 216-byte static ELF64 image for smoke testing `elab_static_carve`. -/
private def smokeElfBytes : List (BitVec 8) :=
  smokeEhdr ++ smokePhdr0 ++ smokePhdr1 ++
  -- 0x2000b0 (off 176, 8 bytes): `movz x0, #0; ret`
  (u32le 0xd2800000 ++ u32le 0xd65f03c0) ++
  -- 0x2000b8 (off 184, 8 bytes): `.rodata` atom
  u64le 0x1122334455667788 ++
  -- 0x2010c0 (off 192, 8 bytes): RW GOT slot pointing to `0x2000b8`
  u64le 0x2000b8 ++
  -- 0x2010c8 (off 200, 8 bytes): `.data.rel.ro` atom
  u64le 0xdeadbeefcafebabe ++
  -- 0x2010d0 (off 208, 8 bytes): writable `.data` atom
  u64le 42

private def smokeHdrBytes : List (BitVec 8) :=
  smokeElfBytes.take 176

private def smokePhdrBytes : List (BitVec 8) :=
  (smokeHdrBytes.drop 64).take 112

private def smokeStartId : AtomId := { unit := "smoke.o", idx := 0 }
private def smokeRoId : AtomId := { unit := "smoke.o", idx := 1 }
private def smokeRelroId : AtomId := { unit := "smoke.o", idx := 2 }
private def smokeRwId : AtomId := { unit := "smoke.o", idx := 3 }
private def smokeBssId : AtomId := { unit := "smoke.o", idx := 4 }

private def smokeStartAtom : CodeAtom :=
  { id := smokeStartId
    bytes := u32le 0xd2800000 ++ u32le 0xd65f03c0
    align := 4
    relocs := [] }

private def smokeRoAtom : ObjDataAtom :=
  { id := smokeRoId, kind := .rodata, size := 8, align := 8,
    bytes := u64le 0x1122334455667788, relocs := [] }

private def smokeRelroAtom : ObjDataAtom :=
  { id := smokeRelroId, kind := .dataRelRo, size := 8, align := 8,
    bytes := u64le 0xdeadbeefcafebabe, relocs := [] }

private def smokeRwAtom : ObjDataAtom :=
  { id := smokeRwId, kind := .writableData, size := 8, align := 8,
    bytes := u64le 42, relocs := [] }

private def smokeBssAtom : ObjDataAtom :=
  { id := smokeBssId, kind := .bss, size := 8, align := 8, bytes := [], relocs := [] }

private def smokeStartSlice : List (BitVec 8) := (smokeElfBytes.drop 176).take 8
private def smokeRoSlice : List (BitVec 8) := (smokeElfBytes.drop 184).take 8
private def smokeGot0Slice : List (BitVec 8) := (smokeElfBytes.drop 192).take 8
private def smokeRelroSlice : List (BitVec 8) := (smokeElfBytes.drop 200).take 8
private def smokeRwSlice : List (BitVec 8) := (smokeElfBytes.drop 208).take 8

private def smokePl : LinkPlacement where
  atomAddr id :=
    if id == smokeStartId then 0x2000b0#64
    else if id == smokeRoId then 0x2000b8#64
    else if id == smokeRelroId then 0x2010c8#64
    else if id == smokeRwId then 0x2010d0#64
    else if id == smokeBssId then 0x2010d8#64
    else 0#64
  gotSlot t :=
    if t == .atom smokeRoId 0 then 0x2010c0#64 else 0#64

private theorem smoke_phdr_maps_ro :
    phdrMapsFileSlice smokeHdrBytes 2 64 0x200040#64 112 4 2 = true := by decide

private theorem smoke_start_slice_ok :
    checkPhdrSliceCodeAtom smokeHdrBytes 176 smokeStartAtom smokePl smokeStartSlice = true := by
  decide

private theorem smoke_ro_slice_ok :
    checkPhdrSliceRODataAtom smokeHdrBytes 184 smokeRoAtom smokePl smokeRoSlice = true := by
  decide

private theorem smoke_got0_phdr_ok :
    phdrMapsFileSlice smokeHdrBytes 2 192 (smokePl.gotSlot (.atom smokeRoId 0)) 8 6 1 = true := by
  decide

private theorem smoke_got0_bytes_ok :
    smokeGot0Slice = bytesLE 8 (smokePl.targetBase (.atom smokeRoId 0)) := by
  decide

private theorem smoke_relro_phdr_ok :
    phdrMapsFileSlice smokeHdrBytes 2 200 (smokePl.atomAddr smokeRelroAtom.id)
      smokeRelroAtom.size 6 1 = true := by
  decide

private theorem smoke_relro_realizes_ok :
    dataAtomRealizesSlice smokeRelroAtom smokePl smokeRelroSlice = true := by
  decide

private theorem smoke_rw_phdr_ok :
    phdrMapsFileSlice smokeHdrBytes 2 208 (smokePl.atomAddr smokeRwAtom.id)
      smokeRwAtom.size 6 1 = true := by
  decide

private theorem smoke_rw_realizes_ok :
    dataAtomRealizesSlice smokeRwAtom smokePl smokeRwSlice = true := by
  decide

private theorem smoke_bss_ok :
    checkPhdrBssDataAtom smokeHdrBytes smokeBssAtom smokePl = true := by
  decide

private def smokeStaticConfig : StaticElfConfig where
  placementConst := ``smokePl
  hdrBytesConst := ``smokeHdrBytes
  phdrBytesConst? := some ``smokePhdrBytes
  phdrVaddr := 0x200040#64
  entryVaddr := 0x2000b0#64
  ePhnum := 2
  elfFileSize := 216
  elfRelPath := none
  entries := #[
    { vaddr := 0x200040#64, size := 112,
      kind := .rawRoSlice 64 ``smokePhdrBytes ``smoke_phdr_maps_ro },
    { vaddr := 0x2000b0#64, size := 8,
      kind := .codeSlice 176 ``smokeStartAtom ``smokeStartSlice ``smoke_start_slice_ok },
    { vaddr := 0x2000b8#64, size := 8,
      kind := .roDataSlice 184 ``smokeRoAtom ``smokeRoSlice ``smoke_ro_slice_ok },
    { vaddr := 0x2010c0#64, size := 8,
      kind := .gotSlot 192 true (.atom smokeRoId 0)
        ``smokeGot0Slice ``smoke_got0_phdr_ok ``smoke_got0_bytes_ok },
    { vaddr := 0x2010c8#64, size := 8,
      kind := .relroDataAtom 200 ``smokeRelroAtom ``smokeRelroSlice
        ``smoke_relro_phdr_ok ``smoke_relro_realizes_ok },
    { vaddr := 0x2010d0#64, size := 8,
      kind := .rwDataAtom 208 ``smokeRwAtom ``smokeRwSlice
        ``smoke_rw_phdr_ok ``smoke_rw_realizes_ok },
    { vaddr := 0x2010d8#64, size := 8,
      kind := .bssDataAtom ``smokeBssAtom ``smoke_bss_ok }
  ]

elab_static_carve smoke from smokeElfBytes using smokeStaticConfig

private def smokePhdrVaddrAlias : BitVec 64 := 0x200040#64

private def smokeInnerBundle (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded smokeRelroAtom pl ∗ GotSlotFrozen pl (.atom smokeRoId 0)

private def smokeRuntimeBundle (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded smokeStartAtom pl ∗ smokeInnerBundle pl ∗ RODataAtomLoaded smokeRoAtom pl

private theorem smoke_extract_bundle :
    smokeLoadedCtx ⊢ smokeRuntimeBundle smokePl :=
  smokeLoadedCtx_extract _

private theorem smoke_extract_self_and_phdr :
    smokeLoadedCtx ⊢
      smokeLoadedCtx ∗ ptsTo smokePhdrVaddrAlias .discarded smokePhdrBytes := by
  extract_loaded_ctx

private def smokeGlobalsSubset (pl : LinkPlacement) : SepProp :=
  BssDataAtomInit smokeBssAtom pl

private theorem smoke_extract_writable_subset :
    smokeWritableInit ⊢ smokeGlobalsSubset smokePl :=
  smokeWritableInit_extract _

/-! ## 6. `maxRecDepth` Floor Preservation Regression Tests -/

section MaxRecDepthFloorTests

-- 1. Direct unit check on `maxRecDepthWithFloor`: raises lower values to the floor,
--    and preserves higher outer `maxRecDepth` values without clamping downward.
open Lean Elab Command in
run_cmd do
  let oLow := Lean.maxRecDepth.set {} 20000
  let oHigh := Lean.maxRecDepth.set {} 20000000
  if maxRecDepthWithFloor oLow 100000 != 100000 then
    throwError "expected floor 100000 for lower outer maxRecDepth"
  if maxRecDepthWithFloor oLow 200000 != 200000 then
    throwError "expected floor 200000 for lower outer maxRecDepth"
  if maxRecDepthWithFloor oHigh 100000 != 20000000 then
    throwError "expected outer maxRecDepth 20000000 to be preserved above 100000 floor"
  if maxRecDepthWithFloor oHigh 200000 != 20000000 then
    throwError "expected outer maxRecDepth 20000000 to be preserved above 200000 floor"

-- 2. End-to-end `elab_static_carve` check: a byte-list definition whose WHNF reduction
--    exceeds the 100000 floor fails at the default floor but succeeds when the caller
--    sets an outer `set_option maxRecDepth` above 100000.
private def deepIdStep (xs : List (BitVec 8)) : List (BitVec 8) :=
  match xs with
  | [] => []
  | b :: bs => b :: bs

private def deepIdBytes : Nat → List (BitVec 8) → List (BitVec 8)
  | 0, xs => xs
  | n + 1, xs =>
    deepIdStep (deepIdStep (deepIdStep (deepIdStep (deepIdBytes n xs))))

private def smokeDeepPhdrBytes : List (BitVec 8) :=
  deepIdBytes 10000 smokePhdrBytes

private def smokeDeepStaticConfig : StaticElfConfig :=
  { smokeStaticConfig with phdrBytesConst? := some ``smokeDeepPhdrBytes }

/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
---
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
set_option maxRecDepth 20000 in
elab_static_carve smokeDeepFail from smokeElfBytes using smokeDeepStaticConfig

set_option maxRecDepth 1000000 in
elab_static_carve smokeDeepOk from smokeElfBytes using smokeDeepStaticConfig

private example : smokeDeepPhdrBytes.length = 56 * 2 :=
  smokeDeepOkPhdrBytes_length

private example : ∀ i < 2, word32OfBytesLE smokeDeepPhdrBytes (56 * i) ≠ 7#32 :=
  smokeDeepOkPhdrBytes_no_pt_tls

end MaxRecDepthFloorTests

end AtomSep.Process.StaticCarveSmoke

end SmokeTest
