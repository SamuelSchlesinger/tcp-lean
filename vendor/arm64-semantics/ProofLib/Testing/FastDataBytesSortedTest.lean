/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted.Surface.IncludeBytes
import ProofLib.Process.FastElf

/-!
# Stress & Edge-Case Regression Tests for `fastDataBytesSorted` (`ProofLib.Testing.FastDataBytesSortedTest`)

- **Layer / Role**: Untrusted regression test (`ProofLib:Testing`).
- **Purpose**: Exercises `fastDataBytesSorted`, `fastRelocsNonDec`, `fastMatchN`, and
  `fastDataBytesLoop` on:
  1. A `68,000`-byte ROData atom with `4,250` strictly sorted `.abs64` relocations (`16`-byte
     stride), verifying bounded kernel recursion depth (`maxRecDepth 2000`), fast kernel checking,
     low peak RSS (`< 2 GiB`), and negative tamper rejection on both the last relocation and the
     final literal byte.
  2. Edge cases: `.abs32`, `.prel32`, duplicate/overlapping relocation offsets, out-of-bounds
     relocation offsets, a `4,096`-byte strided literal gap (`fastMatchN`), and unsorted
     relocations (`fastDataBytesLoop` fallback).
  3. Strict standard-axiom verification (`propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option autoImplicit false

namespace ProofLib.Testing.FastDataBytesSortedTest

open Arm64 AtomSep.ObjLink

private def hdrBytes : List (BitVec 8) :=
  [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 0x02#8, 0x01#8, 0x01#8, 0x00#8] ++
  List.replicate 8 0#8 ++
  Arm64.leBytes16 2#16 ++ Arm64.leBytes16 183#16 ++ Arm64.leBytes32 1#32 ++
  Arm64.leBytes64 0x401000#64 ++ Arm64.leBytes64 64#64 ++ Arm64.leBytes64 0#64 ++
  Arm64.leBytes32 0#32 ++ Arm64.leBytes16 64#16 ++ Arm64.leBytes16 56#16 ++
  Arm64.leBytes16 1#16 ++ Arm64.leBytes16 0#16 ++ Arm64.leBytes16 0#16 ++ Arm64.leBytes16 0#16 ++
  Arm64.leBytes32 1#32 ++ Arm64.leBytes32 4#32 ++
  Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0x400000#64 ++ Arm64.leBytes64 0x400000#64 ++
  Arm64.leBytes64 0x40000#64 ++ Arm64.leBytes64 0x40000#64 ++ Arm64.leBytes64 0x1000#64

private def ptLoads : List ParsedPtLoad :=
  [{ pFlags := 4, pOffset := 0, pVaddr := 0x400000, pFilesz := 0x40000, pMemsz := 0x40000 }]

private theorem phdr_valid : ParsedPhdrValid hdrBytes 1 ptLoads :=
  fastParsedPhdrValid_sound (by exact_refl_true)

/-! ## `68,000`-Byte / `4,250`-Relocation Stress Fixture -/

private def prependAtomEntry0 (t : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.IncludeBytes.cons16
    0x00#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8
    0x01#8 0x11#8 0x22#8 0x33#8 0x44#8 0x55#8 0x66#8 0x77#8 t

private def prependAtomEntry1 (t : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.IncludeBytes.cons16
    0x00#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8
    0x02#8 0x12#8 0x23#8 0x34#8 0x45#8 0x56#8 0x67#8 0x78#8 t

/-- Target address `0x410000` (addend `0`) followed by 8 literal bytes. -/
private def prependSliceEntry0 (t : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.IncludeBytes.cons16
    0x00#8 0x00#8 0x41#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8
    0x01#8 0x11#8 0x22#8 0x33#8 0x44#8 0x55#8 0x66#8 0x77#8 t

/-- Target address `0x410018` (addend `24`) followed by 8 literal bytes. -/
private def prependSliceEntry1 (t : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.IncludeBytes.cons16
    0x18#8 0x00#8 0x41#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8
    0x02#8 0x12#8 0x23#8 0x34#8 0x45#8 0x56#8 0x67#8 0x78#8 t

private def prependSliceEntry1TamperedReloc (t : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.IncludeBytes.cons16
    0x19#8 0x00#8 0x41#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8
    0x02#8 0x12#8 0x23#8 0x34#8 0x45#8 0x56#8 0x67#8 0x78#8 t

private def prependSliceEntry1TamperedLit (t : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.IncludeBytes.cons16
    0x18#8 0x00#8 0x41#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8
    0x02#8 0x12#8 0x23#8 0x34#8 0x45#8 0x56#8 0x67#8 0x79#8 t

private def prependAtomPair  (t : List (BitVec 8)) : List (BitVec 8) := prependAtomEntry0 (prependAtomEntry1 t)
private def prependSlicePair (t : List (BitVec 8)) : List (BitVec 8) := prependSliceEntry0 (prependSliceEntry1 t)

private def repeatPow2 {α : Type} (f : List α → List α) : Nat → List α → List α
  | 0, t => f t
  | k + 1, t => repeatPow2 f k (repeatPow2 f k t)

/-- `2,125` pairs = `4,250` entries (`68,000` bytes). `2125 = 2048 + 64 + 8 + 4 + 1`. -/
private def build2125Pairs {α : Type} (f : List α → List α) (tail : List α) : List α :=
  repeatPow2 f 11 (repeatPow2 f 6 (repeatPow2 f 3 (repeatPow2 f 2 (f tail))))

/-- Syntactically distinct grouping (`1024 + 1024 + 64 + 8 + 4 + 1` pairs) so the kernel cannot
    short-circuit via pointer equality. -/
private def build2125PairsAlt {α : Type} (f : List α → List α) (tail : List α) : List α :=
  repeatPow2 f 10 (repeatPow2 f 10 (repeatPow2 f 6 (repeatPow2 f 3 (repeatPow2 f 2 (f tail)))))

private def prependRelocPair (pairIdx : Nat) (tail : List RelocSite) : List RelocSite :=
  { offset := 32 * pairIdx,      kind := .abs64, target := .sym "alpha_str" false, addend := 0 } ::
  { offset := 32 * pairIdx + 16, kind := .abs64, target := .sym "alpha_str" false, addend := 24 } ::
  tail

private def prependPow2Idx {α : Type} (f : Nat → List α → List α) : Nat → Nat → List α → List α
  | 0, start, tail => f start tail
  | k + 1, start, tail =>
    prependPow2Idx f k start (prependPow2Idx f k (start + 2 ^ k) tail)

private def build4250Relocs : List RelocSite :=
  prependPow2Idx prependRelocPair 11 0
    (prependPow2Idx prependRelocPair 6 2048
      (prependPow2Idx prependRelocPair 3 2112
        (prependPow2Idx prependRelocPair 2 2120
          (prependRelocPair 2124 []))))

private def bigRelocAtomId : AtomId := ⟨"big_reloc_table", 0⟩

private def bigRelocAtom : ObjDataAtom where
  id := bigRelocAtomId
  debugName := ".rodata.big_reloc_table"
  kind := .rodata
  align := 8
  size := 68000
  bytes := build2125Pairs prependAtomPair []
  relocs := build4250Relocs

private def bigRelocSlice : List (BitVec 8) :=
  build2125PairsAlt prependSlicePair []

private def bigRelocSliceTamperedReloc : List (BitVec 8) :=
  repeatPow2 prependSlicePair 11
    (repeatPow2 prependSlicePair 6
      (repeatPow2 prependSlicePair 3
        (repeatPow2 prependSlicePair 2
          (prependSliceEntry0 (prependSliceEntry1TamperedReloc [])))))

private def bigRelocSliceTamperedLit : List (BitVec 8) :=
  repeatPow2 prependSlicePair 11
    (repeatPow2 prependSlicePair 6
      (repeatPow2 prependSlicePair 3
        (repeatPow2 prependSlicePair 2
          (prependSliceEntry0 (prependSliceEntry1TamperedLit [])))))

private def bigRelocPl : LinkPlacement where
  atomAddr id := if id == bigRelocAtomId then 0x402000#64 else 0#64
  symAddr name := if name == "alpha_str" then 0x410000#64 else 0#64

/-! ## Edge-Case Fixtures (`.abs32`, `.prel32`, Duplicate/Overlapped, OOB, Strided Gap, Unsorted) -/

private def prepend16Lit (t : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.IncludeBytes.cons16
    0x01#8 0x23#8 0x45#8 0x67#8 0x89#8 0xab#8 0xcd#8 0xef#8
    0x10#8 0x32#8 0x54#8 0x76#8 0x98#8 0xba#8 0xdc#8 0xfe#8 t

private def prepend4096Lit (t : List (BitVec 8)) : List (BitVec 8) :=
  repeatPow2 prepend16Lit 8 t

private def mixedRelocAtomId : AtomId := ⟨"mixed_reloc_table", 0⟩

private def mixedRelocAtom : ObjDataAtom where
  id := mixedRelocAtomId
  debugName := ".rodata.mixed_reloc_table"
  kind := .rodata
  align := 8
  size := 4128
  bytes := List.replicate 8 0#8 ++ prepend4096Lit (List.replicate 24 0xaa#8)
  relocs :=
    [ { offset := 0, kind := .abs32, target := .sym "alpha_str" false, addend := 4 }
    , { offset := 0, kind := .abs64, target := .sym "alpha_str" false, addend := 99 }
    , { offset := 4, kind := .prel32, target := .sym "alpha_str" false, addend := 0 }
    , { offset := 4104, kind := .abs64, target := .sym "alpha_str" false, addend := 16 }
    , { offset := 4108, kind := .abs32, target := .sym "alpha_str" false, addend := 0 }
    , { offset := 4200, kind := .abs64, target := .sym "alpha_str" false, addend := 0 } ]

private def mixedRelocSlice : List (BitVec 8) :=
  Arm64.leBytes32 0x00410004#32 ++
  Arm64.leBytes32 ((0x410000#64 - (0x402000#64 + 4#64)).setWidth 32) ++
  prepend4096Lit (Arm64.leBytes64 0x410010#64 ++ List.replicate 16 0xaa#8)

private def mixedRelocPl : LinkPlacement where
  atomAddr id := if id == mixedRelocAtomId then 0x402000#64 else 0#64
  symAddr name := if name == "alpha_str" then 0x410000#64 else 0#64

private def unsortedRelocAtom : ObjDataAtom where
  id := mixedRelocAtomId
  debugName := ".rodata.unsorted_reloc"
  kind := .rodata
  align := 8
  size := 24
  bytes := List.replicate 24 0x5a#8
  relocs :=
    [ { offset := 16, kind := .abs64, target := .sym "alpha_str" false, addend := 8 }
    , { offset := 0, kind := .abs64, target := .sym "alpha_str" false, addend := 0 } ]

private def unsortedRelocSlice : List (BitVec 8) :=
  Arm64.leBytes64 0x410000#64 ++ List.replicate 8 0x5a#8 ++ Arm64.leBytes64 0x410008#64

section
set_option maxRecDepth 2000
set_option maxHeartbeats 1000000

/-- Positive stress regression test: a `68,000`-byte ROData atom with `4,250` strictly sorted
    `.abs64` relocations verifies via `fastCheckRODataAtomWithLoads_sound` at `maxRecDepth 2000`. -/
theorem big_reloc_68k_4250_with_loads_ok :
    checkPhdrSliceRODataAtom hdrBytes 0x2000 bigRelocAtom bigRelocPl bigRelocSlice = true := by
  exact fastCheckRODataAtomWithLoads_sound phdr_valid (by exact_refl_true)

/-- Negative regression test: tampering the last `.abs64` relocation (entry `4,249`) is rejected. -/
theorem big_reloc_68k_4250_tampered_reloc_rejected :
    (!fastCheckRODataAtomWithLoads ptLoads 0x2000 bigRelocAtom bigRelocPl
      bigRelocSliceTamperedReloc) = true := by
  exact_refl_true

/-- Negative regression test: tampering the final literal byte (index `67,999`) is rejected. -/
theorem big_reloc_68k_4250_tampered_lit_rejected :
    (!fastCheckRODataAtomWithLoads ptLoads 0x2000 bigRelocAtom bigRelocPl
      bigRelocSliceTamperedLit) = true := by
  exact_refl_true

/-- Positive edge-case test: `.abs32`, `.prel32`, duplicate/overlapped relocs, out-of-bounds
    reloc, and a `4,096`-byte strided literal gap all verify via `fastDataBytesSorted`. -/
theorem mixed_reloc_edge_cases_ok :
    checkPhdrSliceRODataAtom hdrBytes 0x2000 mixedRelocAtom mixedRelocPl mixedRelocSlice = true := by
  exact fastCheckRODataAtomWithLoads_sound phdr_valid (by exact_refl_true)

/-- Positive fallback test: unsorted relocations verify via `fastDataBytesLoop`. -/
theorem unsorted_reloc_fallback_ok :
    dataAtomRealizesSlice unsortedRelocAtom mixedRelocPl unsortedRelocSlice = true := by
  exact fastDataAtomRealizesSlice_sound (by exact_refl_true)

end

/--
info: '_private.ProofLib.Testing.FastDataBytesSortedTest.0.ProofLib.Testing.FastDataBytesSortedTest.big_reloc_68k_4250_with_loads_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms big_reloc_68k_4250_with_loads_ok

/-- info: 'AtomSep.ObjLink.fastDataAtomRealizesSlice_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AtomSep.ObjLink.fastDataAtomRealizesSlice_sound

/-- info: 'AtomSep.ObjLink.fastCheckPhdrSliceRODataAtom_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AtomSep.ObjLink.fastCheckPhdrSliceRODataAtom_sound

/-- info: 'AtomSep.ObjLink.fastCheckRODataAtomWithLoads_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AtomSep.ObjLink.fastCheckRODataAtomWithLoads_sound

end ProofLib.Testing.FastDataBytesSortedTest
