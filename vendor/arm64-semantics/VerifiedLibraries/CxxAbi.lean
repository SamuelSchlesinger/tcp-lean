/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.CxxAbi.Generated.CxxAbiAtoms
public import VerifiedLibraries.CxxAbi.Proofs.Vtable
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.CxxAbi.Proofs.GuardsAndAbort
public import VerifiedLibraries.CxxAbi.Proofs.Iface

import ProofLib.SymExec.FnRegistry

/-!
# Verified Freestanding Itanium C++ ABI Runtime Umbrella (`VerifiedLibraries.CxxAbi`)

- **Layer / Role**: Reusable verified freestanding C++ ABI runtime library
  (`VerifiedLibraries.CxxAbi`, paired with `VerifiedLibraries.Mallocng` for heap allocation).
- **Purpose**:
  1. Re-exports all verified C++ ABI modules: vtable/polymorphic-object/virtual-dispatch
     abstractions (`Proofs.Vtable`), all 20 `operator new` / `operator delete` proofs
     (`Proofs.NewDelete`), static-local guards / `__cxa_atexit` / abort wrappers
     (`Proofs.GuardsAndAbort`), and placement/existential interface bundles (`Proofs.Iface`).
  2. Verifies `@[fn_spec]` registry completeness across all 26 exported C++ ABI code atoms
     (plus the empty `.text` header atom `cxx_abi_text_s0Atom`) via `#check_fn_specs`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.CxxAbi

-- Verify `@[fn_spec]` coverage across all 26 exported C++ ABI code atoms in `cxx_abi.cc`
-- (plus the empty `.text` atom `cxx_abi_text_s0Atom`).
-- Ignored external C-runtime leaf callees (supplied parametrically via `MallocngIface`,
-- `mkCxxAbiAlignedNew_ok`, and `mkCxxAbiAbort_ok`):
--   `"malloc"`, `"aligned_alloc"`, `"free"`, `"abort"`.
#check_fn_specs [
  cxx_abi_text_s0Atom,
  operator_newAtom,
  operator_new_arrayAtom,
  cxx_abi_operator_newAtom,
  cxx_abi_operator_new_arrayAtom,
  cxx_abi_operator_new_s5Atom,
  cxx_abi_operator_new_array_s6Atom,
  cxx_abi_operator_new_s7Atom,
  cxx_abi_operator_new_array_s8Atom,
  operator_deleteAtom,
  cxx_abi_operator_deleteAtom,
  operator_delete_arrayAtom,
  cxx_abi_operator_delete_arrayAtom,
  cxx_abi_operator_delete_s13Atom,
  cxx_abi_operator_delete_array_s14Atom,
  cxx_abi_operator_delete_s15Atom,
  cxx_abi_operator_delete_array_s16Atom,
  cxx_abi_operator_delete_s17Atom,
  cxx_abi_operator_delete_array_s18Atom,
  cxx_abi_operator_delete_s19Atom,
  cxx_abi_operator_delete_array_s20Atom,
  std_1_libcpp_verbose_abortAtom,
  cxa_pure_virtualAtom,
  cxa_guard_acquireAtom,
  cxa_guard_releaseAtom,
  cxa_guard_abortAtom,
  cxa_atexitAtom
] ignoring [
  "malloc",
  "aligned_alloc",
  "free",
  "abort"
]

end VerifiedLibraries.CxxAbi

end
