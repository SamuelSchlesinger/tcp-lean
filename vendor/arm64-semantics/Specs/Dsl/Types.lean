/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.SepLogic

/-!
# Functional Refinement Types (`Specs.Dsl.Types`)

- **Role:** Opt-in library specification vocabulary (`Lib::Specs`, `Role::Spec`, in
  `LIBRARY_SPEC_MODULES`, `0` macros/syntax, `0` `ProofLib` / `Iris` imports, `0` theorems).
- **Purpose:** Defines `SemType M`—pairing a mathematical model `m : M` with its spatial memory
  representation `interp p m` and pure well-formedness predicate `pureWf p m`—plus the
  combinators active specs use (`Bytes`, the `U64Cell` scalar cell, and `outPtrPost`) for
  optional `arg` / `ret` clauses inside `c_spec` and `rust_spec`. Add further combinators
  (nullable pointers, C strings, fixed arrays, narrower cells) together with their first
  consumer, keeping zero dead declarations in trusted spec modules.
-/

set_option autoImplicit false

@[expose] public section

namespace Specs.Dsl

open Arm64
open scoped Specs.Dsl

/-! ## Semantic Refinement Type Core (`SemType`) -/

/-- A semantic refinement type for pointer-addressed data in C and Rust FFI specifications:
    pairs a mathematical model `m : M` with its spatial footprint `interp p m` and pure
    well-formedness invariant `pureWf p m` (alignment, non-null, bounds, length, etc.). -/
structure SemType (M : Type) where
  tyName : String
  interp : BitVec 64 → M → SepProp
  pureWf : BitVec 64 → M → Prop := fun _ _ => True

/-! ## Spatial Scalar Memory Cell -/

/-- Spatial 8-byte little-endian scalar cell `p ↦₆₄ v`. -/
def U64Cell : SemType (BitVec 64) :=
  { tyName := "uint64_t", interp := fun p v => p ↦₆₄ v }

/-! ## Byte Buffers and Output Pointers -/

/-- Variable-length read-write byte buffer `p ↦ₛ bs` (may be `NULL` when `bs = []`). -/
def Bytes : SemType (List (BitVec 8)) :=
  { tyName := "uint8_t[]", interp := fun p bs => p ↦ₛ bs }

/-- Postcondition of an output pointer `T **out`: the slot now holds some `v` representing `m`. -/
def outPtrPost {M : Type} (T : SemType M) (p : BitVec 64) (m : M) : SepProp :=
  ∃∗ v : BitVec 64, ⌜T.pureWf v m⌝ ∗ (p ↦₆₄ v) ∗ T.interp v m

end Specs.Dsl
