/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Process.StaticCarve
public meta import ProofLib.Process.StaticCarve
public import Arm64.Trusted.Surface.IncludeBytes
public import Specs.Codec
import ProofLib.Logic.DslSymbolLookup

/-!
# Regression & Soundness Tests for `ProofLib.Process.FastElf` & `StaticCarve`

- **Layer / Role**: Untrusted regression test suite (`ProofLib.Testing`).
- **Purpose & Coverage**:
  1. WHNF guards (`withNat`, `withList`) and strided list primitives (`fastDrop`, `fastLen`,
     `fastLenAndDrop`, `fastTake`, `fastBytesEq`, `fastGet?`) across multi-KiB byte lists.
  2. Balanced `ByteTree` cross-leaf slice extraction (`extractSlice`, `extractSlice_eq_drop_take`).
  3. Symbol-table-free `fastCheckElfDesc` / `fastCheckElfParse` (`exists_parse_of_fastCheckDesc`,
     `exists_parse_of_fastCheck`, `parse_ok_of_fastCheckElfDesc`) over an AArch64 static ELF64
     binary containing `.symtab` + `.strtab`, plus negative rejection tests for malformed symbol
     and string tables.
  4. Single-pass `O(|seg|)` subslice verifiers (`checkSortedSubslices`, `checkSegDescSubslices`,
     `SliceTree`, `checkSliceTree_sound`, and separation-logic bridges).
  5. `AtomId`-indexed lookup (`findById`, `forall_of_findById`, `mem_of_findById`, `AtomIdTree`,
     `forall_of_atomIdTree`).
  6. WHNF-guarded `ObjLink` checkers (`fastPhdrMapsFileSlice_sound`,
     `fastCheckPhdrSliceCodeAtom_sound`, `fastCheckPhdrSliceRODataAtom_sound`) and end-to-end
     `elab_static_carve` synthesis (`extract_loaded_ctx`, `extract_writable_init`).
-/

@[expose] public section

namespace ProofLib.Testing.FastElfCodecTest

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Process
open AtomSep.ObjLink

/-! ## 1. WHNF Guards & Strided List Primitives -/

def sampleLargeBytes : List (BitVec 8) :=
  List.replicate 4096 0x11#8 ++ [0xaa#8, 0xbb#8, 0xcc#8, 0xdd#8] ++ List.replicate 100 0x22#8

example : withNat (4000 + 96) (fun n => n) = 4096 := rfl
example : withList [1#8, 2#8] (fun xs => xs.length) = 2 := rfl
example : fastLen sampleLargeBytes = 4200 := rfl
example : fastTake 4 (fastDrop 4096 sampleLargeBytes) = [0xaa#8, 0xbb#8, 0xcc#8, 0xdd#8] := rfl
example : (fastLenAndDrop 4096 sampleLargeBytes).1 = 4200 := rfl
example : fastTake 4 (fastLenAndDrop 4096 sampleLargeBytes).2 = [0xaa#8, 0xbb#8, 0xcc#8, 0xdd#8] := rfl
example : fastBytesEq [0xaa#8, 0xbb#8] [0xaa#8, 0xbb#8] = true := rfl
example : fastBytesEq [0xaa#8, 0xbb#8] [0xaa#8, 0xbc#8] = false := rfl
example : fastGet? [10, 20, 30] 1 = some 20 := rfl
example : fastGet? [10, 20, 30] 5 = none := rfl

/-! ## 2. Balanced `ByteTree` Cross-Boundary Extraction -/

def sampleTree : ByteTree :=
  .node 6 12
    (.node 3 6 (.leaf [0x01#8, 0x02#8, 0x03#8]) (.leaf [0x04#8, 0x05#8, 0x06#8]))
    (.node 4 6 (.leaf [0x07#8, 0x08#8, 0x09#8, 0x0a#8]) (.leaf [0x0b#8, 0x0c#8]))

theorem sampleTree_wf : sampleTree.WF :=
  ⟨⟨trivial, trivial, rfl, rfl⟩, ⟨trivial, trivial, rfl, rfl⟩, rfl, rfl⟩

example : sampleTree.extractSlice 2 6 = [0x03#8, 0x04#8, 0x05#8, 0x06#8, 0x07#8, 0x08#8] := rfl
example : sampleTree.extractSlice 9 3 = [0x0a#8, 0x0b#8, 0x0c#8] := rfl
example : sampleTree.extractSlice 15 4 = [] := rfl
example : sampleTree.readU32LE 4 = 0x08070605 := rfl

theorem sampleTree_extract_eq (off len : Nat) :
    sampleTree.extractSlice off len = (sampleTree.toList.drop off).take len :=
  ByteTree.extractSlice_eq_drop_take sampleTree_wf off len

/-! ## 3. Synthetic Static ELF64 With `.symtab` + `.strtab` -/

def u16le (n : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 (n % 256), BitVec.ofNat 8 ((n / 256) % 256)]

def u32le (n : Nat) : List (BitVec 8) :=
  u16le (n % 65536) ++ u16le ((n / 65536) % 65536)

def u64le (n : Nat) : List (BitVec 8) :=
  u32le (n % 4294967296) ++ u32le ((n / 4294967296) % 4294967296)

def mkPhdr (pType pFlags pOffset pVaddr pFilesz pMemsz pAlign : Nat) : List (BitVec 8) :=
  u32le pType ++ u32le pFlags ++ u64le pOffset ++ u64le pVaddr ++
  u64le pVaddr ++ u64le pFilesz ++ u64le pMemsz ++ u64le pAlign

def mkShdr (shName shType shFlags shAddr shOffset shSize shLink shInfo shAlign shEntsize : Nat) :
    List (BitVec 8) :=
  u32le shName ++ u32le shType ++ u64le shFlags ++ u64le shAddr ++
  u64le shOffset ++ u64le shSize ++ u32le shLink ++ u32le shInfo ++
  u64le shAlign ++ u64le shEntsize

def mkSym (stName stInfo stOther stShndx stValue stSize : Nat) : List (BitVec 8) :=
  u32le stName ++ [BitVec.ofNat 8 stInfo, BitVec.ofNat 8 stOther] ++ u16le stShndx ++
  u64le stValue ++ u64le stSize

/-- `.strtab` (20 bytes):
    `0: "\0"`, `1: "loc\0"`, `5: "alpha\0"`, `11: "widget\0"` (indices `0..17`, padded with `0, 0`). -/
def widgetStrtab : List (BitVec 8) :=
  [0x00#8,
   0x6c#8, 0x6f#8, 0x63#8, 0x00#8,
   0x61#8, 0x6c#8, 0x70#8, 0x68#8, 0x61#8, 0x00#8,
   0x77#8, 0x69#8, 0x64#8, 0x67#8, 0x65#8, 0x74#8, 0x00#8,
   0x00#8, 0x00#8]

/-- `.symtab` (4 * 24 = 96 bytes):
    0: null, 1: local (`shInfo = 2`), 2: global `STT_FUNC` `alpha`, 3: global `STT_FUNC` `widget`. -/
def widgetSymtab : List (BitVec 8) :=
  mkSym 0 0 0 0 0 0 ++
  mkSym 1 0x02 0 1 0x410000 4 ++
  mkSym 5 0x12 0 1 0x410000 8 ++
  mkSym 11 0x12 0 1 0x410008 4

/-- Section header table (3 * 64 = 192 bytes) placed at file offset `0x2080`:
    0: null, 1: `.strtab` (`0x2008`, size 20), 2: `.symtab` (`0x2020`, size 96, link 1, info 2). -/
def widgetShdrs : List (BitVec 8) :=
  mkShdr 0 0 0 0 0 0 0 0 0 0 ++
  mkShdr 0 3 0 0 0x2008 20 0 0 1 0 ++
  mkShdr 0 2 0 0 0x2020 96 1 2 8 24

/-- Three `PT_LOAD` headers (`RO` at `0x400000`, `RX` at `0x410000`, `RW`+`.bss` at `0x420000`). -/
def widgetElfHdrWithShoff (eShoff eShnum : Nat) : List (BitVec 8) :=
  [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 2#8, 1#8, 1#8, 0#8] ++
  List.replicate 8 0#8 ++
  u16le 2 ++ u16le 183 ++ u32le 1 ++
  u64le 0x410000 ++ u64le 64 ++ u64le eShoff ++
  u32le 0 ++ u16le 64 ++ u16le 56 ++ u16le 3 ++ u16le 64 ++ u16le eShnum ++ u16le 1 ++
  mkPhdr 1 4 0 0x400000 0x210 0x210 0x1000 ++
  mkPhdr 1 5 0x1000 0x410000 12 12 0x1000 ++
  mkPhdr 1 6 0x2000 0x420000 8 16 0x1000

def widgetHdrBytes : List (BitVec 8) :=
  widgetElfHdrWithShoff 0x2080 3

def widgetPhdrBytes : List (BitVec 8) :=
  (widgetHdrBytes.drop 64).take 168

def widgetRoSlice : List (BitVec 8) :=
  [0x11#8, 0x22#8, 0x33#8, 0x44#8, 0x55#8, 0x66#8, 0x77#8, 0x88#8]

def widgetGot0Slice : List (BitVec 8) :=
  u64le 0x410008

def alphaCodeSlice : List (BitVec 8) :=
  [0x40#8, 0x05#8, 0x80#8, 0xd2#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

def widgetCodeSlice : List (BitVec 8) :=
  [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

def widgetRwSlice : List (BitVec 8) :=
  [0x01#8, 0x02#8, 0x03#8, 0x04#8, 0x05#8, 0x06#8, 0x07#8, 0x08#8]

/-- Full static ELF64 image (`0x2140` bytes) with RO (`0x0..0x210`), RX (`0x1000..0x100c`),
    RW (`0x2000..0x2008`), `.strtab` (`0x2008..0x201c`), `.symtab` (`0x2020..0x2080`), and
    section headers (`0x2080..0x2140`). -/
def widgetElfBytes : List (BitVec 8) :=
  widgetHdrBytes ++
  List.replicate (0x200 - 232) 0#8 ++
  widgetRoSlice ++
  widgetGot0Slice ++
  List.replicate (0x1000 - 0x210) 0#8 ++
  alphaCodeSlice ++ widgetCodeSlice ++
  List.replicate (0x2000 - 0x100c) 0#8 ++
  widgetRwSlice ++
  widgetStrtab ++
  List.replicate 4 0#8 ++
  widgetSymtab ++
  widgetShdrs

def rxSegDesc : FastSegDesc :=
  { start := 0x410000#64, perm := Perm.rx, regionSize := 0x1000,
    fileStart := 0x1000, fileLen := 0x1000, padLen := 0, nonAnonLen := 0x1000 }

def widgetExpectedDesc : FastElfDesc :=
  { entry := 0x410000#64
    phdrVaddr := 0x400040#64
    phent := 56
    phnum := 3
    segments :=
      [ { start := 0x400000#64, perm := Perm.ro, regionSize := 0x1000,
          fileStart := 0, fileLen := 0x1000, padLen := 0, nonAnonLen := 0x1000 },
        rxSegDesc,
        { start := 0x420000#64, perm := Perm.rw, regionSize := 0x1000,
          fileStart := 0x2000, fileLen := 8, padLen := 4088, nonAnonLen := 0x1000 } ]
    brkStart := 0x421000#64 }

section
set_option maxRecDepth 65536

theorem widget_fastCheckElfDesc_ok :
    fastCheckElfDesc widgetElfBytes widgetExpectedDesc = true :=
  Eq.refl true

theorem widget_exists_parse_desc :
    ∃ syms, ElfImage.parse widgetElfBytes =
      .ok { widgetExpectedDesc.toElfImage widgetElfBytes with symbols := syms } :=
  ElfImage.exists_parse_of_fastCheckDesc widget_fastCheckElfDesc_ok

theorem widget_exists_parse_base :
    ∃ syms, ElfImage.parse widgetElfBytes =
      .ok { widgetExpectedDesc.toElfImage widgetElfBytes with symbols := syms } :=
  ElfImage.exists_parse_of_fastCheck (fastCheckElfParse_of_fastCheckDesc widget_fastCheckElfDesc_ok)

theorem widget_parse_summary :
    ∃ img,
      ElfImage.parse widgetElfBytes = .ok img ∧
      img.WellFormed = true ∧
      img.entry = 0x410000#64 ∧
      img.phdrVaddr = 0x400040#64 ∧
      img.phent = 56 ∧
      img.phnum = 3 ∧
      img.brkStart.toNat ≤ 0x500000 :=
  parse_ok_of_fastCheckElfDesc widget_fastCheckElfDesc_ok (Eq.refl true)

theorem manual_widget_hdr_eq :
    widgetHdrBytes = widgetElfBytes.take 232 :=
  hdr_eq_of_fastBytesEq (Eq.refl true)

/-- Negative test: `.symtab` with out-of-range `st_name = 99 ≥ strSize` is rejected. -/
def badSymNameElfBytes : List (BitVec 8) :=
  widgetHdrBytes ++
  List.replicate (0x2000 - 232) 0#8 ++
  widgetRwSlice ++
  widgetStrtab ++
  List.replicate 4 0#8 ++
  (mkSym 0 0 0 0 0 0 ++ mkSym 1 0x02 0 1 0x410000 4 ++
   mkSym 99 0x12 0 1 0x410000 8 ++ mkSym 11 0x12 0 1 0x410008 4) ++
  widgetShdrs

example : fastCheckElfDesc badSymNameElfBytes widgetExpectedDesc = false := rfl

/-- Negative test: `.strtab` missing a trailing NUL byte is rejected. -/
def badStrtabNoNullElfBytes : List (BitVec 8) :=
  widgetHdrBytes ++
  List.replicate (0x2000 - 232) 0#8 ++
  widgetRwSlice ++
  (List.replicate 20 0x41#8) ++
  List.replicate 4 0#8 ++
  widgetSymtab ++
  widgetShdrs

example : fastCheckElfDesc badStrtabNoNullElfBytes widgetExpectedDesc = false := rfl

/-! ## 4. Single-Pass `O(|seg|)` `checkSortedSubslices`, `checkSegDescSubslices`, & `SliceTree` -/

def rxItems : List (Nat × List (BitVec 8)) :=
  [(0, alphaCodeSlice), (8, widgetCodeSlice)]

theorem rx_seg_val : rxSegDesc.ValidFor widgetElfBytes.length :=
  FastSegDesc.validFor_of_fastCheckDesc_get? widget_fastCheckElfDesc_ok (segIdx := 1) rfl

theorem rx_seg_desc_subslices_ok :
    checkSegDescSubslices widgetElfBytes rxSegDesc rxItems = true :=
  Eq.refl true

theorem rx_sorted_subslices_ok :
    checkSortedSubslices (rxSegDesc.toBytes widgetElfBytes) rxItems = true :=
  checkSortedSubslices_of_checkSegDescSubslices rx_seg_val rx_seg_desc_subslices_ok

theorem rx_carve_widget_code :
    codeAt 0x410000#64 (rxSegDesc.toBytes widgetElfBytes) ⊢
      codeAt (0x410000#64 + BitVec.ofNat 64 8) widgetCodeSlice :=
  codeAt_of_checkSortedSubslices_get? rx_sorted_subslices_ok
    (by rw [FastSegDesc.toBytes_length rx_seg_val]; decide)
    (idx := 1) rfl

theorem ro_carve_discarded :
    ptsTo 0x400000#64 .discarded [0xaa#8, 0xbb#8, 0xcc#8, 0xdd#8, 0xee#8] ⊢
      ptsTo (0x400000#64 + BitVec.ofNat 64 1) .discarded [0xbb#8, 0xcc#8] :=
  ptsTo_discarded_of_checkSortedSubslices_get?
    (items := [(1, [0xbb#8, 0xcc#8]), (4, [0xee#8])])
    (Eq.refl true) (by decide) (idx := 0) rfl

theorem rw_carve_full :
    ptsTo 0x420000#64 .full [0x10#8, 0x20#8, 0x30#8, 0x40#8, 0x50#8, 0x60#8] ⊢
      sepList [ptsTo (0x420000#64 + BitVec.ofNat 64 1) .full [0x20#8, 0x30#8],
               ptsTo (0x420000#64 + BitVec.ofNat 64 4) .full [0x50#8]] :=
  ptsTo_full_carve_of_checkSortedSubslices
    (items := [(1, [0x20#8, 0x30#8]), (4, [0x50#8])])
    (Eq.refl true) (by decide)

/-- Negative tests: overlapping or mismatched subslices return `false`. -/
example : checkSortedSubslices [1#8, 2#8, 3#8, 4#8] [(1, [2#8, 3#8]), (2, [3#8])] = false := rfl
example : checkSortedSubslices [1#8, 2#8, 3#8, 4#8] [(1, [2#8, 9#8])] = false := rfl

def widgetSliceTree : SliceTree :=
  .node
    (.node (.leaf 0x200 8 widgetRoSlice) (.leaf 0x208 8 widgetGot0Slice))
    (.node (.leaf 0x1000 8 alphaCodeSlice) (.leaf 0x1008 4 widgetCodeSlice))

theorem widgetSliceTree_ok :
    AllSlicesMatch widgetElfBytes widgetSliceTree :=
  checkSliceTree_sound (Eq.refl true)

theorem widgetCodeSlice_eq_drop_take :
    widgetCodeSlice = (widgetElfBytes.drop 0x1008).take 4 :=
  AllSlicesMatch.leaf_eq (AllSlicesMatch.right (AllSlicesMatch.right widgetSliceTree_ok))

/-! ## 5. `AtomId`-Indexed Lookup (`findById`, `AtomIdTree`) -/

def alphaAtomId : AtomId := ⟨"alpha.o", 0⟩
def widgetAtomId : AtomId := ⟨"widget.o", 0⟩
def widgetRoAtomId : AtomId := ⟨"widget.o", 1⟩
def widgetRwAtomId : AtomId := ⟨"widget.o", 2⟩
def widgetBssAtomId : AtomId := ⟨"widget.o", 3⟩

def alphaCodeAtom : CodeAtom :=
  { id := alphaAtomId, debugName := "alpha", align := 4, bytes := alphaCodeSlice, relocs := [] }

def widgetCodeAtom : CodeAtom :=
  { id := widgetAtomId, debugName := "widget", align := 4, bytes := widgetCodeSlice, relocs := [] }

theorem widget_mem_by_id :
    widgetCodeAtom ∈ [alphaCodeAtom, widgetCodeAtom] :=
  mem_of_findById CodeAtom.id rfl

theorem subset_atoms_by_findById {P : CodeAtom → Prop}
    (hall : ∀ a ∈ [alphaCodeAtom, widgetCodeAtom], P a) :
    ∀ a ∈ [widgetCodeAtom], P a :=
  forall_of_findById CodeAtom.id hall rfl

def peerAtom : CodeAtom :=
  { id := ⟨"beta1.o", 0⟩, debugName := "peer", align := 4, bytes := widgetCodeSlice, relocs := [] }

theorem subset_atoms_by_tree {P : CodeAtom → Prop}
    (hall : ∀ a ∈ [alphaCodeAtom, peerAtom, widgetCodeAtom], P a) :
    ∀ a ∈ [widgetCodeAtom, peerAtom, alphaCodeAtom], P a :=
  forall_of_atomIdTree CodeAtom.id (AtomIdTree.all_of_forall_mem CodeAtom.id hall) rfl

/-! ## 6. WHNF-Guarded `ObjLink` Proofs & End-to-End `elab_static_carve` -/

def widgetRoAtom : ObjDataAtom :=
  { id := widgetRoAtomId, debugName := "ro", kind := .rodata,
    align := 8, size := 8, bytes := widgetRoSlice, relocs := [] }

def widgetRwAtom : ObjDataAtom :=
  { id := widgetRwAtomId, debugName := "rw", kind := .writableData,
    align := 8, size := 8, bytes := widgetRwSlice, relocs := [] }

def widgetBssAtom : ObjDataAtom :=
  { id := widgetBssAtomId, debugName := "bss", kind := .bss,
    align := 8, size := 8, bytes := [], relocs := [] }

def widgetPl : LinkPlacement where
  atomAddr id :=
    if id == alphaAtomId then 0x410000#64
    else if id == widgetAtomId then 0x410008#64
    else if id == widgetRoAtomId then 0x400200#64
    else if id == widgetRwAtomId then 0x420000#64
    else if id == widgetBssAtomId then 0x420008#64
    else 0#64
  symAddr name :=
    if name == "widget" then 0x410008#64 else 0#64
  gotSlot t :=
    if t == .sym "widget" false then 0x400208#64 else 0#64

theorem widget_phdr_ro_ok :
    phdrMapsFileSlice widgetHdrBytes 3 64 0x400040#64 168 4 2 = true :=
  fastPhdrMapsFileSlice_sound (Eq.refl true)

theorem alpha_code_slice_ok :
    checkPhdrSliceCodeAtom widgetHdrBytes 0x1000 alphaCodeAtom widgetPl alphaCodeSlice = true :=
  fastCheckPhdrSliceCodeAtom_sound (Eq.refl true)

theorem widget_code_phdr_ok :
    phdrMapsFileSlice widgetHdrBytes 3 0x1008 (widgetPl.atomAddr widgetCodeAtom.id)
      widgetCodeAtom.bytes.length 5 2 = true :=
  fastPhdrMapsFileSlice_sound (Eq.refl true)

theorem widget_code_realizes_ok :
    codeAtomRealizesSlice widgetCodeAtom widgetPl widgetCodeSlice = true :=
  fastCodeAtomRealizesSlice_sound (Eq.refl true)

theorem widget_ro_slice_ok :
    checkPhdrSliceRODataAtom widgetHdrBytes 0x200 widgetRoAtom widgetPl widgetRoSlice = true :=
  fastCheckPhdrSliceRODataAtom_sound (Eq.refl true)

theorem widget_got0_phdr_ok :
    phdrMapsFileSlice widgetHdrBytes 3 0x208 (widgetPl.gotSlot (.sym "widget" false)) 8 4 2 = true :=
  fastPhdrMapsFileSlice_sound (Eq.refl true)

theorem widget_got0_bytes_ok :
    widgetGot0Slice = Obj.bytesLE 8 (widgetPl.targetBase (.sym "widget" false)) :=
  rfl

theorem widget_rw_phdr_ok :
    phdrMapsFileSlice widgetHdrBytes 3 0x2000 (widgetPl.atomAddr widgetRwAtom.id)
      widgetRwAtom.size 6 1 = true :=
  fastPhdrMapsFileSlice_sound (Eq.refl true)

theorem widget_rw_realizes_ok :
    dataAtomRealizesSlice widgetRwAtom widgetPl widgetRwSlice = true :=
  fastDataAtomRealizesSlice_sound (Eq.refl true)

theorem widget_bss_ok :
    checkPhdrBssDataAtom widgetHdrBytes widgetBssAtom widgetPl = true :=
  Eq.refl true

def widgetStaticEntries : Array StaticAtomEntry := #[
  { vaddr := 0x400040#64, size := 168,
    kind := .rawRoSlice 64 ``widgetPhdrBytes ``widget_phdr_ro_ok },
  { vaddr := 0x400200#64, size := 8,
    kind := .roDataSlice 0x200 ``widgetRoAtom ``widgetRoSlice ``widget_ro_slice_ok },
  { vaddr := 0x400208#64, size := 8,
    kind := .gotSlot 0x208 false (.sym "widget" false)
      ``widgetGot0Slice ``widget_got0_phdr_ok ``widget_got0_bytes_ok },
  { vaddr := 0x410000#64, size := 8,
    kind := .codeSlice 0x1000 ``alphaCodeAtom ``alphaCodeSlice ``alpha_code_slice_ok },
  { vaddr := 0x410008#64, size := 4,
    kind := .codePhdrAndRealizes 0x1008 ``widgetCodeAtom ``widgetCodeSlice
      ``widget_code_phdr_ok ``widget_code_realizes_ok },
  { vaddr := 0x420000#64, size := 8,
    kind := .rwDataAtom 0x2000 ``widgetRwAtom ``widgetRwSlice
      ``widget_rw_phdr_ok ``widget_rw_realizes_ok },
  { vaddr := 0x420008#64, size := 8,
    kind := .bssDataAtom ``widgetBssAtom ``widget_bss_ok }
]

def widgetStaticConfig : StaticElfConfig where
  placementConst := ``widgetPl
  hdrBytesConst := ``widgetHdrBytes
  phdrBytesConst? := some ``widgetPhdrBytes
  phdrVaddr := 0x400040#64
  entryVaddr := 0x410000#64
  ePhnum := 3
  elfFileSize := 0x2140
  entries := widgetStaticEntries

elab_static_carve widget from widgetElfBytes using widgetStaticConfig

end

theorem widget_extract_ctx :
    widgetLoadedCtx ⊢
      CodeAtomLoaded alphaCodeAtom widgetPl ∗
      CodeAtomLoaded widgetCodeAtom widgetPl ∗
      RODataAtomLoaded widgetRoAtom widgetPl ∗
      GotSlotFrozen widgetPl (.sym "widget" false) := by
  extract_loaded_ctx

theorem widget_extract_rw :
    widgetWritableInit ⊢
      RWDataAtomInit widgetRwAtom widgetPl ∗
      BssDataAtomInit widgetBssAtom widgetPl := by
  extract_writable_init

/-- `AtomId`-keyed extraction matches `abbrev` aliases without unfolding `.bytes`. -/
abbrev alphaAliasCodeAtom : CodeAtom := alphaCodeAtom
abbrev widgetAliasRwAtom : ObjDataAtom := widgetRwAtom

theorem widget_extract_ctx_via_abbrev :
    widgetLoadedCtx ⊢ CodeAtomLoaded alphaAliasCodeAtom widgetPl :=
  widgetLoadedCtx_extract _

theorem widget_extract_rw_via_abbrev :
    widgetWritableInit ⊢ RWDataAtomInit widgetAliasRwAtom widgetPl :=
  widgetWritableInit_extract _

/-- Negative test: `extract_loaded_ctx` fails cleanly when a requested atom is absent. -/
def missingBetaAtom : CodeAtom where
  id := { unit := "missing_unit.o", idx := 99 }
  debugName := "missing_beta"
  align := 4
  bytes := [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []

/-- error: extract_loaded_ctx: persistent leaf not found in context:
  CodeAtomLoaded missingBetaAtom widgetPl
-/
#guard_msgs in
example : widgetLoadedCtx ⊢ CodeAtomLoaded missingBetaAtom widgetPl := by
  extract_loaded_ctx

/-! ## Regression Tests for Strided `SliceTree`, Sorted/Unsorted Code Relocs, & Data/BSS Checkers -/

def block64Image : List (BitVec 8) :=
  List.range 64 |>.map fun i => BitVec.ofNat 8 (i + 1)

def block36Slice : List (BitVec 8) :=
  (block64Image.drop 4).take 36

def block20Slice : List (BitVec 8) :=
  (block64Image.drop 40).take 20

def blockSliceTree : SliceTree :=
  .node (.leaf 4 36 block36Slice) (.leaf 40 20 block20Slice)

theorem blockSliceTree_matches : AllSlicesMatch block64Image blockSliceTree :=
  checkSliceTree_sound (by exact_refl_true)

theorem widget_bss_fast_ok :
    checkPhdrBssDataAtom widgetHdrBytes widgetBssAtom widgetPl = true :=
  fastCheckPhdrBssDataAtom_sound (by exact_refl_true)

def unsortedRelocCodeAtom : CodeAtom where
  id := alphaAtomId
  debugName := "unsorted_relocs"
  align := 4
  bytes :=
    Arm64.leBytes32 0x94000000#32 ++
    Arm64.leBytes32 0xd503201f#32 ++
    Arm64.leBytes32 0x14000000#32
  relocs := [
    { offset := 8, kind := .jump26, target := .sym "widget" false, addend := 0 },
    { offset := 0, kind := .call26, target := .sym "widget" false, addend := 0 }
  ]

def sortedRelocCodeAtom : CodeAtom :=
  { unsortedRelocCodeAtom with relocs := unsortedRelocCodeAtom.relocs.reverse }

def twoBranchCodeSlice : List (BitVec 8) :=
  Arm64.leBytes32 (Arm64.Obj.branchWord 0x94000000#32 0x410000#64 0x410008#64) ++
  Arm64.leBytes32 0xd503201f#32 ++
  Arm64.leBytes32 (Arm64.Obj.branchWord 0x14000000#32 0x410008#64 0x410008#64)

theorem sorted_reloc_code_realizes_ok :
    codeAtomRealizesSlice sortedRelocCodeAtom widgetPl twoBranchCodeSlice = true :=
  fastCodeAtomRealizesSlice_sound (by exact_refl_true)

theorem unsorted_reloc_code_realizes_ok :
    codeAtomRealizesSlice unsortedRelocCodeAtom widgetPl twoBranchCodeSlice = true :=
  fastCodeAtomRealizesSlice_sound (by exact_refl_true)

/-- TLS IE -> LE adjacent pair (`MOVZ x8, #0, lsl #16; MOVK x8, #0x50`) + scheduled non-adjacent
    `TLSIE` pair (`MOVZ x9, #1, lsl #16; NOP; MOVK x9, #0x2340`) witness test. -/
def tlsIePl : LinkPlacement where
  atomAddr _ := 0x410000#64
  symAddr name := if name == "tls_keys" then 0x50#64 else 0x12340#64
  gotSlot _ := 0#64

def tlsIeCodeAtom : CodeAtom where
  id := alphaAtomId
  debugName := "tlsie_relax"
  align := 4
  bytes :=
    Arm64.leBytes32 0x90000008#32 ++
    Arm64.leBytes32 0xf9400108#32 ++
    Arm64.leBytes32 0x90000009#32 ++
    Arm64.leBytes32 0xd503201f#32 ++
    Arm64.leBytes32 0xf9400129#32
  relocs := [
    { offset := 0,  kind := .tlsieAdrGottprelPage21, target := .sym "tls_keys" false, addend := 0 },
    { offset := 4,  kind := .tlsieLd64GottprelLo12Nc, target := .sym "tls_keys" false, addend := 0 },
    { offset := 8,  kind := .tlsieAdrGottprelPage21, target := .sym "tls_far" false, addend := 0 },
    { offset := 16, kind := .tlsieLd64GottprelLo12Nc, target := .sym "tls_far" false, addend := 0 }
  ]

def tlsIeUnsortedCodeAtom : CodeAtom :=
  { tlsIeCodeAtom with relocs := tlsIeCodeAtom.relocs.reverse }

def tlsIeRelaxedSlice : List (BitVec 8) :=
  Arm64.leBytes32 0xd2a00008#32 ++
  Arm64.leBytes32 0xf2800a08#32 ++
  Arm64.leBytes32 0xd2a00029#32 ++
  Arm64.leBytes32 0xd503201f#32 ++
  Arm64.leBytes32 0xf2846809#32

theorem tlsie_sorted_code_realizes_ok :
    codeAtomRealizesSlice tlsIeCodeAtom tlsIePl tlsIeRelaxedSlice = true :=
  fastCodeAtomRealizesSlice_sound (by exact_refl_true)

theorem tlsie_unsorted_code_realizes_ok :
    codeAtomRealizesSlice tlsIeUnsortedCodeAtom tlsIePl tlsIeRelaxedSlice = true :=
  fastCodeAtomRealizesSlice_sound (by exact_refl_true)

/-- Negative test: corrupted `MOVK` immediate in `TLSIE -> LE` relaxation is rejected. -/
example :
    fastCodeAtomRealizesSlice tlsIeCodeAtom tlsIePl
      (Arm64.leBytes32 0xd2a00008#32 ++
       Arm64.leBytes32 0xf2800a28#32 ++
       Arm64.leBytes32 0xd2a00029#32 ++
       Arm64.leBytes32 0xd503201f#32 ++
       Arm64.leBytes32 0xf2846809#32) = false := rfl

/-- Unrelaxed `TLSIE` pair (`g != 0`) backed by a GOT slot at `0x420000`. -/
def tlsIeUnrelaxedPl : LinkPlacement where
  atomAddr _ := 0x410000#64
  symAddr _ := 0x50#64
  gotSlot _ := 0x420000#64

def tlsIePairOnlyAtom : CodeAtom where
  id := alphaAtomId
  debugName := "tlsie_unrelaxed"
  align := 4
  bytes := Arm64.leBytes32 0x90000008#32 ++ Arm64.leBytes32 0xf9400108#32
  relocs := [
    { offset := 0, kind := .tlsieAdrGottprelPage21, target := .sym "tls_keys" false, addend := 0 },
    { offset := 4, kind := .tlsieLd64GottprelLo12Nc, target := .sym "tls_keys" false, addend := 0 }
  ]

def tlsIeUnrelaxedSlice : List (BitVec 8) :=
  Arm64.leBytes32 (Arm64.Obj.adrpWord 0x90000008#32 0x410000#64 0x420000#64) ++
  Arm64.leBytes32 (Arm64.Obj.lo12Word 3 0xf9400108#32 0x420000#64)

theorem tlsie_unrelaxed_got_realizes_ok :
    codeAtomRealizesSlice tlsIePairOnlyAtom tlsIeUnrelaxedPl tlsIeUnrelaxedSlice = true :=
  fastCodeAtomRealizesSlice_sound (by exact_refl_true)

/-- Negative test: unrelaxed `ADRP + LDR` is rejected when `pl.gotSlot = 0#64`. -/
example :
    fastCodeAtomRealizesSlice tlsIePairOnlyAtom tlsIePl
      (Arm64.leBytes32 (Arm64.Obj.adrpWord 0x90000008#32 0x410000#64 0#64) ++
       Arm64.leBytes32 (Arm64.Obj.lo12Word 3 0xf9400108#32 0#64)) = false := rfl

def relocatedRoAtom : ObjDataAtom where
  id := widgetRoAtomId
  debugName := "ro_reloc"
  kind := .rodata
  align := 8
  size := 16
  bytes := List.replicate 16 0#8
  relocs := [{ offset := 8, kind := .abs64, target := .sym "widget" false, addend := 0 }]

def relocatedRoSlice : List (BitVec 8) :=
  List.replicate 8 0#8 ++ Arm64.leBytes64 0x410008#64

theorem relocated_ro_data_realizes_ok :
    dataAtomRealizesSlice relocatedRoAtom widgetPl relocatedRoSlice = true :=
  fastDataAtomRealizesSlice_sound (by exact_refl_true)

def widgetPtLoads : List ParsedPtLoad :=
  [ { pFlags := 4, pOffset := 0, pVaddr := 0x400000, pFilesz := 0x210, pMemsz := 0x210 }
  , { pFlags := 5, pOffset := 0x1000, pVaddr := 0x410000, pFilesz := 12, pMemsz := 12 }
  , { pFlags := 6, pOffset := 0x2000, pVaddr := 0x420000, pFilesz := 8, pMemsz := 16 } ]

theorem widget_phdr_valid : ParsedPhdrValid widgetHdrBytes 3 widgetPtLoads :=
  fastParsedPhdrValid_sound (by exact_refl_true)

/-- Negative test: tampered `PT_LOAD` list is rejected by `fastCheckParsedPhdrValid`. -/
example : fastCheckParsedPhdrValid widgetHdrBytes 3 [] = false := rfl

theorem widget_phdr_ro_with_loads_ok :
    phdrMapsFileSlice widgetHdrBytes 3 64 0x400040#64 168 4 2 = true :=
  fastPhdrMapsWithLoads_sound widget_phdr_valid (by exact_refl_true)

theorem alpha_code_with_loads_ok :
    checkPhdrSliceCodeAtom widgetHdrBytes 0x1000 alphaCodeAtom widgetPl alphaCodeSlice = true :=
  fastCheckCodeAtomWithLoads_sound widget_phdr_valid (by exact_refl_true)

theorem widget_ro_with_loads_ok :
    checkPhdrSliceRODataAtom widgetHdrBytes 0x200 widgetRoAtom widgetPl widgetRoSlice = true :=
  fastCheckRODataAtomWithLoads_sound widget_phdr_valid (by exact_refl_true)

theorem widget_bss_with_loads_ok :
    checkPhdrBssDataAtom widgetHdrBytes widgetBssAtom widgetPl = true :=
  fastCheckBssAtomWithLoads_sound widget_phdr_valid (by exact_refl_true)

/-! ## Large (`> 150 KiB`) `RODataAtom` Placement Regression Tests -/

def prepend16 (tail : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.IncludeBytes.cons16
    0x01#8 0x23#8 0x45#8 0x67#8 0x89#8 0xab#8 0xcd#8 0xef#8
    0x10#8 0x32#8 0x54#8 0x76#8 0x98#8 0xba#8 0xdc#8 0xfe#8 tail

def prepend16Tampered (tail : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.IncludeBytes.cons16
    0x01#8 0x23#8 0x45#8 0x67#8 0x89#8 0xab#8 0xcd#8 0xef#8
    0x10#8 0x32#8 0x54#8 0x76#8 0x98#8 0xba#8 0xdc#8 0xff#8 tail

def prepend32     (t : List (BitVec 8)) : List (BitVec 8) := prepend16 (prepend16 t)
def prepend64     (t : List (BitVec 8)) : List (BitVec 8) := prepend32 (prepend32 t)
def prepend128    (t : List (BitVec 8)) : List (BitVec 8) := prepend64 (prepend64 t)
def prepend256    (t : List (BitVec 8)) : List (BitVec 8) := prepend128 (prepend128 t)
def prepend512    (t : List (BitVec 8)) : List (BitVec 8) := prepend256 (prepend256 t)
def prepend1024   (t : List (BitVec 8)) : List (BitVec 8) := prepend512 (prepend512 t)
def prepend2048   (t : List (BitVec 8)) : List (BitVec 8) := prepend1024 (prepend1024 t)
def prepend4096   (t : List (BitVec 8)) : List (BitVec 8) := prepend2048 (prepend2048 t)
def prepend8192   (t : List (BitVec 8)) : List (BitVec 8) := prepend4096 (prepend4096 t)
def prepend16384  (t : List (BitVec 8)) : List (BitVec 8) := prepend8192 (prepend8192 t)
def prepend32768  (t : List (BitVec 8)) : List (BitVec 8) := prepend16384 (prepend16384 t)
def prepend65536  (t : List (BitVec 8)) : List (BitVec 8) := prepend32768 (prepend32768 t)
def prepend131072 (t : List (BitVec 8)) : List (BitVec 8) := prepend65536 (prepend65536 t)

/-- `163,840`-byte (`160 KiB > 150 KiB`) ROData atom bytes built with `IncludeBytes.cons16`. -/
def bigRoAtomBytes : List (BitVec 8) :=
  prepend131072 (prepend32768 [])

/-- Syntactically distinct `163,840`-byte ELF slice with identical contents so the kernel must
    inspect every byte rather than short-circuiting pointer equality. -/
def bigRoSliceBytes : List (BitVec 8) :=
  prepend65536 (prepend65536 (prepend16384 (prepend16384 [])))

/-- `163,840`-byte slice matching `bigRoAtomBytes` except at the very last byte (`163,839`). -/
def bigRoSliceTampered : List (BitVec 8) :=
  prepend65536 (prepend65536 (prepend16384 (prepend8192 (prepend4096 (prepend2048
    (prepend1024 (prepend512 (prepend256 (prepend128 (prepend64 (prepend32
      (prepend16 (prepend16Tampered [])))))))))))))

def bigRoHdrBytes : List (BitVec 8) :=
  [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 0x02#8, 0x01#8, 0x01#8, 0x00#8] ++
  List.replicate 8 0#8 ++
  Arm64.leBytes16 2#16 ++ Arm64.leBytes16 183#16 ++ Arm64.leBytes32 1#32 ++
  Arm64.leBytes64 0x401000#64 ++ Arm64.leBytes64 64#64 ++ Arm64.leBytes64 0#64 ++
  Arm64.leBytes32 0#32 ++ Arm64.leBytes16 64#16 ++ Arm64.leBytes16 56#16 ++
  Arm64.leBytes16 1#16 ++ Arm64.leBytes16 0#16 ++ Arm64.leBytes16 0#16 ++ Arm64.leBytes16 0#16 ++
  Arm64.leBytes32 1#32 ++ Arm64.leBytes32 4#32 ++
  Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0x400000#64 ++ Arm64.leBytes64 0x400000#64 ++
  Arm64.leBytes64 0x40000#64 ++ Arm64.leBytes64 0x40000#64 ++ Arm64.leBytes64 0x1000#64

def bigRoPtLoads : List ParsedPtLoad :=
  [{ pFlags := 4, pOffset := 0, pVaddr := 0x400000, pFilesz := 0x40000, pMemsz := 0x40000 }]

theorem bigRo_phdr_valid : ParsedPhdrValid bigRoHdrBytes 1 bigRoPtLoads :=
  fastParsedPhdrValid_sound (by exact_refl_true)

def bigRoAtomId : AtomId := ⟨"big_ro", 0⟩

def bigRoAtom : ObjDataAtom where
  id := bigRoAtomId
  debugName := ".rodata.big_table"
  kind := .rodata
  align := 64
  size := 163840
  bytes := bigRoAtomBytes
  relocs := []

def bigRoPl : LinkPlacement where
  atomAddr id := if id == bigRoAtomId then 0x402000#64 else 0#64
  symAddr _ := 0#64

section
set_option maxRecDepth 2000
set_option maxHeartbeats 1000000

/-- Positive regression test: a `163,840`-byte (`160 KiB > 150 KiB`) ROData atom slice check
    discharges via `fastCheckRODataAtomWithLoads_sound` at `maxRecDepth 2000` (well below `65536`). -/
theorem big_ro_160k_with_loads_ok :
    checkPhdrSliceRODataAtom bigRoHdrBytes 0x2000 bigRoAtom bigRoPl bigRoSliceBytes = true := by
  exact fastCheckRODataAtomWithLoads_sound bigRo_phdr_valid (by exact_refl_true)

/-- Negative regression test: a single-byte tamper at index `163,839` (final byte) is rejected. -/
theorem big_ro_160k_tampered_rejected :
    (!fastCheckRODataAtomWithLoads bigRoPtLoads 0x2000 bigRoAtom bigRoPl bigRoSliceTampered) = true := by
  exact_refl_true

end

/-! ## `world_init_with_sigs_of_carve_static` & `Specs.Codec` Integration Smoke Tests -/

/-- Verify `world_init_with_sigs_of_carve_static` composes cleanly with `elab_static_carve`'s
    `widget_carve_static` theorem while retaining `sigActionsOwn (fun _ => {})`. -/
theorem widget_world_init_with_sigs {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse widgetElfBytes = .ok img)
    (hentry : img.entry = 0x410000#64)
    (hphdr : img.phdrVaddr = 0x400040#64)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = 3)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : inputs.Valid)
    (hload : img.loadState inputs = .ok s0) :
    fullStateWorld s0 ⊢
      |==> (widgetLoadedCtx ∗
            regsOwn (initMachineRegs s0.sp) ∗
            ExecveStackLayout s0.sp inputs 0x400040#64 56 3 0x410000#64 ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            widgetWritableInit ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlots 3998 ∗
            sigActionsOwn (fun _ => {}) ∗
            sigAltStackOwn {} ∗
            sigMaskOwn 0#64 ∗
            sigPendingOwn 0#64 ∗
            stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries) :=
  world_init_with_sigs_of_carve_static widget_carve_static
    hparse hentry hphdr hphent hphnum hbrk hvalid hload

/-- RFC 1950 §9 Adler-32 test vector: `"Wikipedia"` hashes to `0x11e60398`. -/
example :
    Specs.Codec.adler32Pure 1#64 (bytesOfString "Wikipedia") = 0x11e60398#64 :=
  rfl

/-- Stored-block RFC 1950 zlib stream for `"A"` (`0x41`). -/
def sampleZlibStoredA : Specs.Codec.Bytes :=
  [0x78#8, 0x01#8, 0x01#8, 0x01#8, 0x00#8, 0xfe#8, 0xff#8, 0x41#8,
   0x00#8, 0x42#8, 0x00#8, 0x42#8]

section
set_option maxRecDepth 65536

theorem sampleZlibStoredA_decode :
    Specs.Codec.Deflate.zlibDecode sampleZlibStoredA = some [0x41#8] :=
  Eq.refl (some [0x41#8])

end

def sampleZlibCodecSpec : Specs.Codec.CodecSpec Specs.Codec.Bytes :=
  Specs.Codec.CodecSpec.ofDecompress
    (fun w => Specs.Codec.Deflate.zlibDecode w)
    id
    [(sampleZlibStoredA, [0x41#8])]

theorem sampleZlibCodecSpec_covers : sampleZlibCodecSpec.Covers := by
  have hlen_w : sampleZlibStoredA.length = 12 := rfl
  have hlen_d : ([0x41#8] : Specs.Codec.Bytes).length = 1 := rfl
  refine ⟨⟨(sampleZlibStoredA, [0x41#8]), List.Mem.head _, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro ex hex
    rcases List.mem_singleton.mp hex with rfl
    refine ⟨sampleZlibStoredA_decode, ?_, ?_, ?_, trivial, ?_, ?_, trivial⟩
    · intro _
      refine ⟨⟨[0x41#8], sampleZlibStoredA_decode, rfl⟩, ?_⟩
      rintro out' ⟨v', hv', rfl⟩
      exact (Option.some.inj (sampleZlibStoredA_decode.symm.trans hv')).symm
    · show sampleZlibStoredA.length ≤ 2 ^ 24; omega
    · show sampleZlibStoredA.length ≤ 2 ^ 24; omega
    · show ([0x41#8] : Specs.Codec.Bytes).length ≤ 2 ^ 24; omega
    · show ([0x41#8] : Specs.Codec.Bytes).length ≤ 2 ^ 24; omega
  · intro h
    cases h
  · show 2 ^ 16 ≤ 2 ^ 24; omega
  · show 2 ^ 24 ≤ 2 ^ 24; omega
  · show 2 ^ 28 + 32 * (2 ^ 24 + 2 ^ 24) ≤ 2 ^ 34; omega

example :
    sampleZlibCodecSpec.CodecStmt widgetElfBytes ↔
      sampleZlibCodecSpec.DecodeStmt widgetElfBytes ∧
      sampleZlibCodecSpec.EncodeStmt widgetElfBytes :=
  Iff.rfl

/-! ## `VaGranularity` (`widget_world_init_at`) Positive & Negative Tests -/

/-- Positive test: `elab_static_carve` generates `widget_world_init_at` for `.gib2` (`130,800`
    2 GiB VA slots). -/
theorem widget_world_init_gib2 {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse widgetElfBytes = .ok img)
    (hentry : img.entry = 0x410000#64)
    (hphdr : img.phdrVaddr = 0x400040#64)
    (hphent : img.phent = 56)
    (hphnum : img.phnum = 3)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : inputs.Valid)
    (hload : img.loadState inputs = .ok s0) :
    fullStateWorldAt .gib2 s0 ⊢
      |==> (widgetLoadedCtx ∗
            regsOwn (initMachineRegs s0.sp) ∗
            ExecveStackLayout s0.sp inputs 0x400040#64 56 3 0x410000#64 ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            widgetWritableInit ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlotsAt .gib2 130800 ∗
            sigAltStackOwn {} ∗
            stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries) :=
  widget_world_init_at .gib2 hparse hentry hphdr hphent hphnum hbrk hvalid hload

/-- error: extract_loaded_ctx: persistent leaf not found in context:
  vaSlotsAt VaGranularity.gib2 2
-/
#guard_msgs in
example : widgetLoadedCtx ⊢ vaSlotsAt .gib2 2 := by
  extract_loaded_ctx

/-! ## `STB_LOCAL` Symbol Lookup & Global-Over-Local Precedence Tests -/

/-- `STB_LOCAL` `STT_FUNC` symbol `"loc"` (entry 1, `< sh_info = 2`) in `widgetElfBytes` resolves
    to `0x410000` via `findSymbolAddr_of_fastCheckSymbol`. -/
private theorem widget_stb_local_loc_resolves {img : ElfImage}
    (hparse : ElfImage.parse widgetElfBytes = .ok img) :
    Specs.Dsl.findSymbolAddr? img "loc" = some 0x410000#64 :=
  AtomSep.DslBridge.findSymbolAddr_of_fastCheckSymbol
    (target := [0x6c#8, 0x6f#8, 0x63#8]) hparse (by decide)

/-- Global `STT_FUNC` symbol `"widget"` in `widgetElfBytes` still resolves to `0x410008`. -/
private theorem widget_stb_global_resolves {img : ElfImage}
    (hparse : ElfImage.parse widgetElfBytes = .ok img) :
    Specs.Dsl.findSymbolAddr? img "widget" = some 0x410008#64 :=
  AtomSep.DslBridge.findSymbolAddr_of_fastCheckSymbol
    (target := [0x77#8, 0x69#8, 0x64#8, 0x67#8, 0x65#8, 0x74#8]) hparse (by decide)

/-- Variant of `widgetElfBytes` where entry 1 is an `STB_LOCAL` `STT_FUNC` named `"alpha"` at
    `0x410008` shadowing entry 2 (`STB_GLOBAL` `STT_FUNC` `"alpha"` at `0x410000`). -/
def widgetShadowSymtab : List (BitVec 8) :=
  mkSym 0 0 0 0 0 0 ++
  mkSym 5 0x02 0 1 0x410008 4 ++
  mkSym 5 0x12 0 1 0x410000 8 ++
  mkSym 11 0x12 0 1 0x410008 4

def widgetShadowElfBytes : List (BitVec 8) :=
  widgetHdrBytes ++
  List.replicate (0x200 - 232) 0#8 ++
  widgetRoSlice ++
  widgetGot0Slice ++
  List.replicate (0x1000 - 0x210) 0#8 ++
  alphaCodeSlice ++
  widgetCodeSlice ++
  List.replicate (0x2000 - 0x100c) 0#8 ++
  widgetRwSlice ++
  widgetStrtab ++
  List.replicate 4 0#8 ++
  widgetShadowSymtab ++
  widgetShdrs

/-- Global-over-local precedence: when both an `STB_LOCAL` `"alpha"` (`0x410008`) and an
    `STB_GLOBAL` `"alpha"` (`0x410000`) appear in `.symtab`, `findSymbolAddr?` resolves to the
    global address `0x410000` (and rejects `0x410008`). -/
private theorem widget_global_beats_local_precedence {img : ElfImage}
    (hparse : ElfImage.parse widgetShadowElfBytes = .ok img) :
    Specs.Dsl.findSymbolAddr? img "alpha" = some 0x410000#64 :=
  AtomSep.DslBridge.findSymbolAddr_of_fastCheckSymbol
    (target := [0x61#8, 0x6c#8, 0x70#8, 0x68#8, 0x61#8]) hparse (by decide)

example :
    AtomSep.DslBridge.fastCheckSymbol widgetShadowElfBytes
      [0x61#8, 0x6c#8, 0x70#8, 0x68#8, 0x61#8] 0x410008#64 = false := by
  decide

/-! ## Ambiguous Local-Only Symbol Fail-Closed Regression Tests -/

example :
    filterUnambiguousSymbols [("a", 0x10#64), ("b", 0x20#64)] =
      [("a", 0x10#64), ("b", 0x20#64)] := rfl

example :
    filterUnambiguousSymbols [("a", 0x10#64), ("a", 0x10#64), ("b", 0x20#64)] =
      [("a", 0x10#64), ("a", 0x10#64), ("b", 0x20#64)] := rfl

example :
    filterUnambiguousSymbols [("a", 0x10#64), ("a", 0x14#64), ("b", 0x20#64)] =
      [("b", 0x20#64)] := rfl

/-- Section headers identical to `widgetShdrs`, except `.symtab` `sh_info = 3` (entries 0..2 are
    `STB_LOCAL`, entry 3 is `STB_GLOBAL`). -/
def widgetShdrsLocal3 : List (BitVec 8) :=
  mkShdr 0 0 0 0 0 0 0 0 0 0 ++
  mkShdr 0 3 0 0 0x2008 20 0 0 1 0 ++
  mkShdr 0 2 0 0 0x2020 96 1 3 8 24

/-- Build a `widgetElfBytes` variant with custom `.symtab` and section headers. -/
def mkWidgetElfVariant (symtab shdrs : List (BitVec 8)) : List (BitVec 8) :=
  widgetHdrBytes ++
  List.replicate (0x200 - 232) 0#8 ++
  widgetRoSlice ++
  widgetGot0Slice ++
  List.replicate (0x1000 - 0x210) 0#8 ++
  alphaCodeSlice ++
  widgetCodeSlice ++
  List.replicate (0x2000 - 0x100c) 0#8 ++
  widgetRwSlice ++
  widgetStrtab ++
  List.replicate 4 0#8 ++
  symtab ++
  shdrs

/-- Two `STB_LOCAL` `STT_FUNC` entries named `"loc"` at distinct addresses (`0x410000`, `0x410008`)
    with no global `"loc"`, plus one `STB_GLOBAL` `"widget"` at `0x410008`. -/
def widgetAmbigLocalElfBytes : List (BitVec 8) :=
  mkWidgetElfVariant
    (mkSym 0 0 0 0 0 0 ++
     mkSym 1 0x02 0 1 0x410000 4 ++
     mkSym 1 0x02 0 1 0x410008 4 ++
     mkSym 11 0x12 0 1 0x410008 4)
    widgetShdrsLocal3

/-- Ambiguous local-only symbol `"loc"` fails closed (`none`) in `findSymbolAddr?`. -/
private theorem widget_ambig_local_fails_closed {img : ElfImage}
    (hparse : ElfImage.parse widgetAmbigLocalElfBytes = .ok img) :
    Specs.Dsl.findSymbolAddr? img "loc" = none := by
  have hsym := AtomSep.DslBridge.elfImage_parse_symbols hparse
  have hval :
      (match parseSymtab widgetAmbigLocalElfBytes widgetAmbigLocalElfBytes.length
          (listReadU64LE widgetAmbigLocalElfBytes 40)
          (listReadU16LE widgetAmbigLocalElfBytes 58)
          (listReadU16LE widgetAmbigLocalElfBytes 60) with
       | .ok syms => syms == [("widget", 0x410008#64)]
       | .error _ => false) = true := by
    decide +kernel
  rw [hsym] at hval
  have hsyms : img.symbols = [("widget", 0x410008#64)] := beq_iff_eq.mp hval
  unfold Specs.Dsl.findSymbolAddr?
  rw [hsyms]
  rfl

/-- No `ElfLib.subroutineOk` contract can be proved for an ambiguous local-only static name. -/
private theorem widget_ambig_local_not_subroutineOk {α : Type} (spec : Specs.Dsl.Spec α) :
    ¬ Specs.Dsl.ElfLib.subroutineOk ⟨widgetAmbigLocalElfBytes⟩ "loc" spec := by
  rintro ⟨img, entry, hparse, hsym, _⟩
  rw [widget_ambig_local_fails_closed hparse] at hsym
  cases hsym

example :
    AtomSep.DslBridge.fastCheckSymbol widgetAmbigLocalElfBytes
      [0x6c#8, 0x6f#8, 0x63#8] 0x410000#64 = false := by
  decide

example :
    AtomSep.DslBridge.fastCheckSymbol widgetAmbigLocalElfBytes
      [0x6c#8, 0x6f#8, 0x63#8] 0x410008#64 = false := by
  decide

/-- Unrelated global `"widget"` still resolves in a binary containing ambiguous local `"loc"`. -/
private theorem widget_ambig_local_global_still_resolves {img : ElfImage}
    (hparse : ElfImage.parse widgetAmbigLocalElfBytes = .ok img) :
    Specs.Dsl.findSymbolAddr? img "widget" = some 0x410008#64 :=
  AtomSep.DslBridge.findSymbolAddr_of_fastCheckSymbol
    (target := [0x77#8, 0x69#8, 0x64#8, 0x67#8, 0x65#8, 0x74#8]) hparse (by decide)

/-- Two `STB_LOCAL` `STT_FUNC` entries named `"loc"` at the same address (`0x410000`) with no
    global `"loc"` remain unambiguous and resolve to `0x410000`. -/
def widgetSameAddrLocalElfBytes : List (BitVec 8) :=
  mkWidgetElfVariant
    (mkSym 0 0 0 0 0 0 ++
     mkSym 1 0x02 0 1 0x410000 4 ++
     mkSym 1 0x02 0 1 0x410000 4 ++
     mkSym 11 0x12 0 1 0x410008 4)
    widgetShdrsLocal3

private theorem widget_same_addr_local_resolves {img : ElfImage}
    (hparse : ElfImage.parse widgetSameAddrLocalElfBytes = .ok img) :
    Specs.Dsl.findSymbolAddr? img "loc" = some 0x410000#64 :=
  AtomSep.DslBridge.findSymbolAddr_of_fastCheckSymbol
    (target := [0x6c#8, 0x6f#8, 0x63#8]) hparse (by decide)

example :
    AtomSep.DslBridge.fastCheckSymbol widgetSameAddrLocalElfBytes
      [0x6c#8, 0x6f#8, 0x63#8] 0x410008#64 = false := by
  decide

/-- Two `STB_LOCAL` `"alpha"` entries at distinct addresses (`0x410004`, `0x410008`) alongside an
    `STB_GLOBAL` `"alpha"` at `0x410000`: global precedence still resolves `"alpha"` to `0x410000`. -/
def widgetGlobalOverAmbigLocalElfBytes : List (BitVec 8) :=
  mkWidgetElfVariant
    (mkSym 0 0 0 0 0 0 ++
     mkSym 5 0x02 0 1 0x410004 4 ++
     mkSym 5 0x02 0 1 0x410008 4 ++
     mkSym 5 0x12 0 1 0x410000 8)
    widgetShdrsLocal3

private theorem widget_global_beats_ambig_local {img : ElfImage}
    (hparse : ElfImage.parse widgetGlobalOverAmbigLocalElfBytes = .ok img) :
    Specs.Dsl.findSymbolAddr? img "alpha" = some 0x410000#64 :=
  AtomSep.DslBridge.findSymbolAddr_of_fastCheckSymbol
    (target := [0x61#8, 0x6c#8, 0x70#8, 0x68#8, 0x61#8]) hparse (by decide)

example :
    AtomSep.DslBridge.fastCheckSymbol widgetGlobalOverAmbigLocalElfBytes
      [0x61#8, 0x6c#8, 0x70#8, 0x68#8, 0x61#8] 0x410004#64 = false := by
  decide

example :
    AtomSep.DslBridge.fastCheckSymbol widgetGlobalOverAmbigLocalElfBytes
      [0x61#8, 0x6c#8, 0x70#8, 0x68#8, 0x61#8] 0x410008#64 = false := by
  decide

end ProofLib.Testing.FastElfCodecTest

end
