/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbTree
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Containers.RbTreeAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.SharedCount
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringCore
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringCtor
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringPushBack
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringGrow
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringAppendFill
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringAssignExt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringReserveAppend
public import VerifiedLibraries.Libcxx.Proofs.Iface

import ProofLib.SymExec.FnRegistry

/-!
# Verified LLVM `libc++` Runtime & Parametric Container Umbrella (`VerifiedLibraries.Libcxx`)

- **Layer / Role**: Reusable verified LLVM `libc++` library
  (`VerifiedLibraries.Libcxx`, layered over `VerifiedLibraries.CxxAbi` and
  `VerifiedLibraries.Mallocng`).
- **Purpose**:
  1. Re-exports pure ABI/data-structure models (`Proofs.Pure.{SsoString,RbTree}`),
     parametric C++ template container representations and ramified-frame loop rules
     (`Proofs.Containers.{ElemRep,StringAt,RbTreeAt}`), machine-code runtime proofs
     (`Proofs.Runtime.{SharedCount,StringCore,StringCtor,StringPushBack,StringGrow,StringAppendFill,StringAssignExt,StringReserveAppend}`),
     and placement/existential interface bundles (`Proofs.Iface`).
  2. Verifies `@[fn_spec]` registry completeness across all 37 verified `memory.cpp`,
     `new_helpers.cpp`, and `string.cpp` code atoms via `#check_fn_specs` (with zero
     ignored `libc++` / `basic_string` internal callees — only lower-layer `CxxAbi`
     and `MuslRust` primitives).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

-- Verify `@[fn_spec]` coverage across all 37 verified `libc++` code atoms
-- (12 `memory.cpp` atoms from `Runtime.SharedCount` + 13 `new_helpers.cpp` / `string.cpp`
-- atoms from `Runtime.StringCore` + 6 atoms from `Runtime.StringCtor` + 1 atom from
-- `Runtime.StringPushBack` + 2 atoms from `Runtime.StringReserveAppend` + 3 closing
-- growth/fill/assign atoms from `Runtime.{StringGrow,StringAppendFill,StringAssignExt}`).
-- Ignored external callees are strictly lower-layer `CxxAbi` and `MuslRust` primitives
-- (zero ignored `libc++` / `basic_string` callees):
--   `"_Znwm"`, `"_ZdlPvm"`, `"_ZNSt3__122__libcpp_verbose_abortEPKcz"`,
--   `"memmove"`, `"memcpy"`, `"memset"`, `"strlen"`.
#check_fn_specs [
  -- Runtime.SharedCount (`memory.cpp`, 12 atoms)
  std_1_shared_count_shared_countAtom,
  memory_std_1_shared_count_shared_countAtom,
  std_1_shared_weak_count_shared_weak_countAtom,
  std_1_shared_count_add_sharedAtom,
  std_1_shared_weak_count_add_sharedAtom,
  std_1_shared_weak_count_add_weakAtom,
  std_1_shared_weak_count_get_deleterAtom,
  std_1_shared_weak_count_lockAtom,
  std_1_shared_weak_count_release_weakAtom,
  std_1_shared_count_release_sharedAtom,
  std_1_shared_weak_count_release_sharedAtom,
  std_1_alignAtom,
  -- Runtime.StringCore (`new_helpers.cpp` + `string.cpp`, 13 atoms)
  std_throw_bad_allocAtom,
  std_1_throw_length_errorAtom,
  std_1_throw_out_of_rangeAtom,
  std_1_basic_string_common_true_throw_length_errorAtom,
  std_1_basic_string_common_true_throw_out_of_rangeAtom,
  std_1_basic_string_throw_length_errorAtom,
  std_1_basic_string_throw_out_of_rangeAtom,
  string_std_1_basic_string_basic_stringAtom,
  std_1_basic_string_operatorAtom,
  std_1_basic_string_atAtom,
  string_std_1_basic_string_atAtom,
  string_std_1_basic_string_assign_s12Atom,
  std_1_basic_string_resizeAtom,
  -- Runtime.StringCtor (`string.cpp`, 6 atoms)
  std_1_basic_string_init_copy_ctor_externalAtom,
  string_std_1_basic_string_basic_string_s46Atom,
  string_std_1_basic_string_basic_string_s48Atom,
  string_std_1_basic_string_init_s3Atom,
  string_std_1_basic_string_assign_s49Atom,
  std_1_basic_string_assign_externalAtom,
  -- Runtime.StringPushBack (`string.cpp`, 1 atom)
  std_1_basic_string_push_backAtom,
  -- Runtime.StringReserveAppend (`string.cpp`, 2 atoms)
  std_1_basic_string_reserveAtom,
  string_std_1_basic_string_append_s15Atom,
  -- Runtime.{StringGrow,StringAppendFill,StringAssignExt} (`string.cpp`, 3 atoms)
  std_1_basic_string_grow_by_and_replaceAtom,
  std_1_basic_string_appendAtom,
  string_std_1_basic_string_assign_externalAtom
] ignoring [
  "_Znwm",
  "_ZdlPvm",
  "_ZNSt3__122__libcpp_verbose_abortEPKcz",
  "memmove",
  "memcpy",
  "memset",
  "strlen"
]

end VerifiedLibraries.Libcxx

end
