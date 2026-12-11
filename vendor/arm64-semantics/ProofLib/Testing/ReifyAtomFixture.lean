/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.Types

/-!
# External `meta import` Fixture for `reify_gen_atom%` (`ProofLib.Testing.ReifyAtomFixture`)

- **Layer / Role**: Untrusted test fixture (`ProofLib:Testing`).
- **Purpose**: Provides an external module imported strictly via `meta import` (never `public
  import`) by `ProofLib.Testing.PlacementTransportTests`, including chained `*AtomId` aliases
  (`chainedCodeAtomId := baseCodeAtomId`), to verify recursive `*AtomId` unfolding and
  cross-module `reify_gen_atom%` elaboration.
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.ReifyAtomFixture

open Arm64 AtomSep.ObjLink

@[expose] def baseCodeAtomId : AtomId := ⟨"ext_fixture.o", 10⟩
@[expose] def chainedCodeAtomId : AtomId := baseCodeAtomId
@[expose] def baseCalleeAtomId : AtomId := ⟨"ext_fixture.o", 11⟩
@[expose] def chainedCalleeAtomId : AtomId := baseCalleeAtomId
@[expose] def baseTableAtomId : AtomId := ⟨"ext_fixture.o", 12⟩
@[expose] def chainedTableAtomId : AtomId := baseTableAtomId

@[expose] def extCodeAtom : CodeAtom :=
  { id := chainedCodeAtomId
    debugName := "ext_fn"
    align := 4
    bytes := Arm64.leBytes32 0x94000000#32 ++ Arm64.leBytes32 0xd65f03c0#32
    relocs := [{ offset := 0, kind := .call26, target := .atom chainedCalleeAtomId 0, addend := 0 }] }

@[expose] def extTableAtom : ObjDataAtom :=
  { id := chainedTableAtomId
    debugName := "ext_table"
    kind := .rodata
    align := 8
    size := 4
    bytes := [0xaa#8, 0xbb#8, 0xcc#8, 0xdd#8]
    relocs := [] }

@[expose] def extLargeAtom_includeBytes : List (BitVec 8) :=
  Arm64.leBytes32 0xd65f03c0#32

@[expose] def extLargeCodeAtom : CodeAtom :=
  { id := chainedCodeAtomId
    debugName := "ext_large_fn"
    align := 4
    bytes := extLargeAtom_includeBytes
    relocs := [] }

end AtomSep.Testing.ReifyAtomFixture

end
