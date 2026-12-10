/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Cross-Module `@[abi_struct_pack]` & `#abi_struct_pack` Fixtures

- **Layer / Role**: Untrusted regression test fixtures (`ProofLib.Testing`).
- **Purpose**: Declares public fixed-width byte-packer fixtures (`Widget` curried, structure,
  inherited `extends` structure, nested packer, and post-hoc `#abi_struct_pack` forms) so
  downstream test modules can verify cross-module `@[simp]` lemma visibility and `@[irreducible]`
  status across `module` boundaries.
-/

public section

set_option autoImplicit false

namespace AtomSep.Testing.StructPackFixtures

open Arm64

/-- Curried all-width byte packer combining 64/32/16/8-bit fields and 1-byte padding (16 bytes). -/
@[expose, abi_struct_pack]
def packWidgetCurried (w64 : BitVec 64) (w32 : BitVec 32) (w16 : BitVec 16) (b : BitVec 8) :
    List (BitVec 8) :=
  Arm64.leBytes64 w64 ++ Arm64.leBytes32 w32 ++ Arm64.leBytes16 w16 ++
    [b] ++ List.replicate 1 0#8

/-- Base header record for structure-based byte packing (16 bytes serialized). -/
structure WidgetHdr where
  tag   : BitVec 32
  flags : BitVec 16
  kind  : BitVec 8
  addr  : BitVec 64

/-- Structure byte packer over `WidgetHdr` with 1-byte internal padding (16 bytes). -/
@[expose, abi_struct_pack]
def packWidgetHdr (h : WidgetHdr) : List (BitVec 8) :=
  Arm64.leBytes32 h.tag ++ Arm64.leBytes16 h.flags ++ [h.kind] ++
    List.replicate 1 0#8 ++ Arm64.leBytes64 h.addr

/-- Extended header record inheriting `WidgetHdr` fields via `extends`. -/
structure WidgetExtHdr extends WidgetHdr where
  seq : BitVec 64
  aux : BitVec 32

/-- Inherited structure byte packer exercising both parent and child projections (32 bytes). -/
@[expose, abi_struct_pack]
def packWidgetExtHdr (e : WidgetExtHdr) : List (BitVec 8) :=
  Arm64.leBytes32 e.tag ++ Arm64.leBytes16 e.flags ++ [e.kind] ++
    List.replicate 1 0#8 ++ Arm64.leBytes64 e.addr ++
    Arm64.leBytes64 e.seq ++ Arm64.leBytes32 e.aux ++ List.replicate 4 0#8

/-- Nested byte packer embedding `packWidgetHdr` alongside 64-bit and 128-bit fields (40 bytes). -/
@[expose, abi_struct_pack]
def packWidgetNested (h : WidgetHdr) (payload : BitVec 64) (digest : BitVec 128) :
    List (BitVec 8) :=
  packWidgetHdr h ++ Arm64.leBytes64 payload ++ Arm64.leBytes128 digest

/-- Plain byte packer registered post-hoc via `#abi_struct_pack` (24 bytes). -/
@[expose]
def packWidgetPostHoc (id : BitVec 32) (val : BitVec 64) (mode : BitVec 8) :
    List (BitVec 8) :=
  Arm64.leBytes32 id ++ List.replicate 4 0#8 ++ Arm64.leBytes64 val ++
    [mode] ++ List.replicate 7 0#8

#abi_struct_pack packWidgetPostHoc

end AtomSep.Testing.StructPackFixtures

end
