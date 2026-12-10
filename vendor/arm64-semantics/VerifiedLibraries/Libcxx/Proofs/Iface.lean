/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep
public import VerifiedLibraries.Libcxx.Proofs.Runtime.SharedCount
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringCore
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringCtor
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringPushBack
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringGrow
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringAppendFill
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringAssignExt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringReserveAppend
public import VerifiedLibraries.CxxAbi.Proofs.Iface

import ProofLib.Sep.Tactics

/-!
# Existential LLVM `libc++` Runtime Interfaces (`VerifiedLibraries.Libcxx.Proofs.Iface`)

Decidable placement predicates, persistent loaded code-atom bundles, and existential
separation-logic interfaces for the verified LLVM `libc++` runtime subsets:

- **Control blocks & alignment** (`memory.cpp`, 12 code atoms, 15 exported symbols):
  `LibcxxSharedCountPlacement`, `LibcxxSharedCountLoadedAtoms`, `LibcxxSharedCountIface`,
  and `mkLibcxxSharedCountIface`.
- **Core `std::string` & no-exceptions throw helpers** (`string.cpp` + `new_helpers.cpp`,
  13 code atoms, 14 exported symbols):
  `LibcxxStringCorePlacement`, `LibcxxStringCoreLoadedAtoms`, `LibcxxThrowHelpersOk`,
  `mkLibcxxThrowHelpers_ok`, `LibcxxStringCoreIface`, and `mkLibcxxStringCoreIface`.
- **`std::string` constructors & mutators** (`string.cpp`, 9 code atoms, 11 exported symbols):
  `LibcxxStringMutPlacement`, `LibcxxStringMutLoadedAtoms`, `LibcxxStringMutIface`, and
  `mkLibcxxStringMutIface`.
- **`std::string` growth & fill/assign closure** (`string.cpp`, 3 code atoms, 3 exported symbols):
  `LibcxxStringGrowPlacement`, `LibcxxStringGrowLoadedAtoms`, `LibcxxStringGrowIface`, and
  `mkLibcxxStringGrowIface` (closing `append(const char*, size_t)`, `resize(size_t, char)`,
  `assign(const char*, size_t)`, and `assign(const char*)` over `CxxAbi` + `MuslRust`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.MuslRust

/-! ## 1. Placement Predicates -/

/-- Decidable placement predicate covering all 15 exported symbols across the 12 verified
    `memory.cpp` atoms (`__shared_count`, `__shared_weak_count`, and `std::__1::align`). -/
@[expose] def LibcxxSharedCountPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_ZNSt3__114__shared_countD2Ev" =
    pl.atomAddr std_1_shared_count_shared_countAtom.id ∧
  pl.symAddr "_ZNSt3__114__shared_countD1Ev" =
    pl.atomAddr std_1_shared_count_shared_countAtom.id ∧
  pl.symAddr "_ZNSt3__119__shared_weak_countD2Ev" =
    pl.atomAddr std_1_shared_count_shared_countAtom.id ∧
  pl.symAddr "_ZNSt3__119__shared_weak_countD1Ev" =
    pl.atomAddr std_1_shared_count_shared_countAtom.id ∧
  pl.symAddr "_ZNSt3__114__shared_countD0Ev" =
    pl.atomAddr memory_std_1_shared_count_shared_countAtom.id ∧
  pl.symAddr "_ZNSt3__119__shared_weak_countD0Ev" =
    pl.atomAddr std_1_shared_weak_count_shared_weak_countAtom.id ∧
  pl.symAddr "_ZNSt3__114__shared_count12__add_sharedEv" =
    pl.atomAddr std_1_shared_count_add_sharedAtom.id ∧
  pl.symAddr "_ZNSt3__119__shared_weak_count12__add_sharedEv" =
    pl.atomAddr std_1_shared_weak_count_add_sharedAtom.id ∧
  pl.symAddr "_ZNSt3__119__shared_weak_count10__add_weakEv" =
    pl.atomAddr std_1_shared_weak_count_add_weakAtom.id ∧
  pl.symAddr "_ZNKSt3__119__shared_weak_count13__get_deleterERKSt9type_info" =
    pl.atomAddr std_1_shared_weak_count_get_deleterAtom.id ∧
  pl.symAddr "_ZNSt3__119__shared_weak_count4lockEv" =
    pl.atomAddr std_1_shared_weak_count_lockAtom.id ∧
  pl.symAddr "_ZNSt3__119__shared_weak_count14__release_weakEv" =
    pl.atomAddr std_1_shared_weak_count_release_weakAtom.id ∧
  pl.symAddr "_ZNSt3__114__shared_count16__release_sharedEv" =
    pl.atomAddr std_1_shared_count_release_sharedAtom.id ∧
  pl.symAddr "_ZNSt3__119__shared_weak_count16__release_sharedEv" =
    pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id ∧
  pl.symAddr "_ZNSt3__15alignEmmRPvRm" =
    pl.atomAddr std_1_alignAtom.id

/-- Decidable placement predicate covering all 13 verified `string.cpp` / `new_helpers.cpp` atoms
    (7 no-exceptions throw helpers + 6 core `basic_string<char>` methods) and every
    `veneerAt ... = none` / `undefWeak ... = false` requirement used by `StringCore`. -/
@[expose] def LibcxxStringCorePlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_ZSt17__throw_bad_allocv" =
    pl.atomAddr std_throw_bad_allocAtom.id ∧
  pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" =
    pl.atomAddr std_1_throw_length_errorAtom.id ∧
  pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" =
    pl.atomAddr std_1_throw_out_of_rangeAtom.id ∧
  pl.symAddr "_ZNKSt3__121__basic_string_commonILb1EE20__throw_length_errorEv" =
    pl.atomAddr std_1_basic_string_common_true_throw_length_errorAtom.id ∧
  pl.symAddr "_ZNKSt3__121__basic_string_commonILb1EE20__throw_out_of_rangeEv" =
    pl.atomAddr std_1_basic_string_common_true_throw_out_of_rangeAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqn220108Ev" =
    pl.atomAddr std_1_basic_string_throw_length_errorAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_out_of_rangeB9nqn220108Ev" =
    pl.atomAddr std_1_basic_string_throw_out_of_rangeAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED2Ev" =
    pl.atomAddr string_std_1_basic_string_basic_stringAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED1Ev" =
    pl.atomAddr string_std_1_basic_string_basic_stringAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEaSEc" =
    pl.atomAddr std_1_basic_string_operatorAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm" =
    pl.atomAddr std_1_basic_string_atAtom.id ∧
  pl.symAddr "_ZNKSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm" =
    pl.atomAddr string_std_1_basic_string_atAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKcm" =
    pl.atomAddr string_std_1_basic_string_assign_s12Atom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc" =
    pl.atomAddr std_1_basic_string_resizeAtom.id ∧
  pl.veneerAt std_throw_bad_allocAtom.id 0x10 = none ∧
  pl.veneerAt std_1_throw_length_errorAtom.id 0x14 = none ∧
  pl.veneerAt std_1_throw_out_of_rangeAtom.id 0x14 = none ∧
  pl.veneerAt std_1_basic_string_common_true_throw_length_errorAtom.id 0x10 = none ∧
  pl.veneerAt std_1_basic_string_common_true_throw_out_of_rangeAtom.id 0x10 = none ∧
  pl.veneerAt std_1_basic_string_throw_length_errorAtom.id 0x10 = none ∧
  pl.veneerAt std_1_basic_string_throw_out_of_rangeAtom.id 0x10 = none ∧
  pl.veneerAt string_std_1_basic_string_basic_stringAtom.id 0x1c = none ∧
  pl.veneerAt string_std_1_basic_string_assign_s12Atom.id 0 = none ∧
  pl.veneerAt std_1_basic_string_resizeAtom.id 0x20 = none ∧
  pl.undefWeak "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" = false ∧
  pl.undefWeak "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" = false ∧
  pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" = false ∧
  pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc" = false

/-! ## 2. Persistent Loaded Code-Atom Bundles -/

/-- Persistent loaded code atoms for the 12 verified `memory.cpp` functions. -/
@[expose] def LibcxxSharedCountLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded std_1_shared_count_shared_countAtom pl ∗
  CodeAtomLoaded memory_std_1_shared_count_shared_countAtom pl ∗
  CodeAtomLoaded std_1_shared_weak_count_shared_weak_countAtom pl ∗
  CodeAtomLoaded std_1_shared_count_add_sharedAtom pl ∗
  CodeAtomLoaded std_1_shared_weak_count_add_sharedAtom pl ∗
  CodeAtomLoaded std_1_shared_weak_count_add_weakAtom pl ∗
  CodeAtomLoaded std_1_shared_weak_count_get_deleterAtom pl ∗
  CodeAtomLoaded std_1_shared_weak_count_lockAtom pl ∗
  CodeAtomLoaded std_1_shared_weak_count_release_weakAtom pl ∗
  CodeAtomLoaded std_1_shared_count_release_sharedAtom pl ∗
  CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗
  CodeAtomLoaded std_1_alignAtom pl

instance instSepPersistentLibcxxSharedCountLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (LibcxxSharedCountLoadedAtoms pl) := by
  unfold LibcxxSharedCountLoadedAtoms
  infer_instance

instance instSepNoStopLibcxxSharedCountLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (LibcxxSharedCountLoadedAtoms pl) := by
  unfold LibcxxSharedCountLoadedAtoms
  infer_instance

/-- Persistent loaded code atoms for the 13 verified `string.cpp` / `new_helpers.cpp` functions. -/
@[expose] def LibcxxStringCoreLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded std_throw_bad_allocAtom pl ∗
  CodeAtomLoaded std_1_throw_length_errorAtom pl ∗
  CodeAtomLoaded std_1_throw_out_of_rangeAtom pl ∗
  CodeAtomLoaded std_1_basic_string_common_true_throw_length_errorAtom pl ∗
  CodeAtomLoaded std_1_basic_string_common_true_throw_out_of_rangeAtom pl ∗
  CodeAtomLoaded std_1_basic_string_throw_length_errorAtom pl ∗
  CodeAtomLoaded std_1_basic_string_throw_out_of_rangeAtom pl ∗
  CodeAtomLoaded string_std_1_basic_string_basic_stringAtom pl ∗
  CodeAtomLoaded std_1_basic_string_operatorAtom pl ∗
  CodeAtomLoaded std_1_basic_string_atAtom pl ∗
  CodeAtomLoaded string_std_1_basic_string_atAtom pl ∗
  CodeAtomLoaded string_std_1_basic_string_assign_s12Atom pl ∗
  CodeAtomLoaded std_1_basic_string_resizeAtom pl

instance instSepPersistentLibcxxStringCoreLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (LibcxxStringCoreLoadedAtoms pl) := by
  unfold LibcxxStringCoreLoadedAtoms
  infer_instance

instance instSepNoStopLibcxxStringCoreLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (LibcxxStringCoreLoadedAtoms pl) := by
  unfold LibcxxStringCoreLoadedAtoms
  infer_instance

private theorem sep_take_l {A B : SepProp} : (A ∗ B) ⊢ A :=
  sepConj_elim_left A B

private theorem sep_take_r {A B C : SepProp} (h : B ⊢ C) : (A ∗ B) ⊢ C :=
  Entails.trans (sepConj_elim_right A B) h

/-! ## 3. Existential `LibcxxSharedCountIface` Bundle -/

/-- Existential separation-logic interface for the 12 verified `libc++` `memory.cpp` control-block
    and alignment functions (`__shared_count`, `__shared_weak_count`, `std::__1::align`) over
    abstract `pl : LinkPlacement`, hiding concrete code-atom internals behind `Ctx`. -/
structure LibcxxSharedCountIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persist : SepPersistent Ctx]
  dtor_d2_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__114__shared_countD2Ev") Ctx sharedCountDtorD2Spec
  dtor_d1_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__114__shared_countD1Ev") Ctx sharedCountDtorD2Spec
  weak_dtor_d2_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_countD2Ev") Ctx sharedCountDtorD2Spec
  weak_dtor_d1_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_countD1Ev") Ctx sharedCountDtorD2Spec
  dtor_d0_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__114__shared_countD0Ev") Ctx sharedCountDtorD0Spec
  weak_dtor_d0_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_countD0Ev") Ctx sharedCountDtorD0Spec
  add_shared_ok : ∀ sharedOwners : BitVec 64,
    AbiCallOk onExit (pl.symAddr "_ZNSt3__114__shared_count12__add_sharedEv") Ctx
      (sharedCountAddSharedSpec sharedOwners)
  weak_add_shared_ok : ∀ sharedOwners : BitVec 64,
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_count12__add_sharedEv") Ctx
      (sharedCountAddSharedSpec sharedOwners)
  weak_add_weak_ok : ∀ weakOwners : BitVec 64,
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_count10__add_weakEv") Ctx
      (sharedWeakCountAddWeakSpec weakOwners)
  weak_get_deleter_ok :
    AbiCallOk onExit (pl.symAddr "_ZNKSt3__119__shared_weak_count13__get_deleterERKSt9type_info")
      Ctx sharedWeakCountGetDeleterSpec
  weak_lock_ok : ∀ sharedOwners : BitVec 64,
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_count4lockEv") Ctx
      (sharedWeakCountLockSpec sharedOwners)
  weak_release_weak_ok : ∀ (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (weakOwners : BitVec 64) (onZeroWeakStack : Nat)
    (extraPre zeroWeakPost : BitVec 64 → SepProp),
    (vctx ⊢ CxxVtableAt vtablePtr .discarded slots) →
    (hslot4 : 4 < slots.length) →
    AbiCallOk onExit (slots[4]'hslot4) vctx
      (cxxVoidThisMethodSpec onZeroWeakStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗ extraPre p)
        zeroWeakPost) →
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_count14__release_weakEv")
      (Ctx ∗ vctx)
      (sharedWeakCountReleaseWeakSpec vtablePtr dqVptr weakOwners onZeroWeakStack
        extraPre zeroWeakPost)
  release_shared_ok : ∀ (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (sharedOwners : BitVec 64) (onZeroSharedStack : Nat)
    (extraPre zeroSharedPost : BitVec 64 → SepProp),
    (vctx ⊢ CxxVtableAt vtablePtr .discarded slots) →
    (hslot2 : 2 < slots.length) →
    AbiCallOk onExit (slots[2]'hslot2) vctx
      (cxxVoidThisMethodSpec onZeroSharedStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
        zeroSharedPost) →
    AbiCallOk onExit (pl.symAddr "_ZNSt3__114__shared_count16__release_sharedEv")
      (Ctx ∗ vctx)
      (sharedCountReleaseSharedSpec vtablePtr dqVptr sharedOwners onZeroSharedStack
        extraPre zeroSharedPost)
  weak_release_shared_ok : ∀ (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (sharedOwners weakAfter : BitVec 64) (onZeroSharedStack onZeroWeakStack : Nat)
    (extraPre afterSharedRes zeroWeakPost : BitVec 64 → SepProp),
    (vctx ⊢ CxxVtableAt vtablePtr .discarded slots) →
    (hslot2 : 2 < slots.length) →
    (hslot4 : 4 < slots.length) →
    AbiCallOk onExit (slots[2]'hslot2) vctx
      (cxxVoidThisMethodSpec onZeroSharedStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full weakAfter ∗
          afterSharedRes p)) →
    AbiCallOk onExit (slots[4]'hslot4) vctx
      (cxxVoidThisMethodSpec onZeroWeakStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗
          afterSharedRes p)
        zeroWeakPost) →
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_count16__release_sharedEv")
      (Ctx ∗ vctx)
      (sharedWeakCountReleaseSharedSpec vtablePtr dqVptr sharedOwners weakAfter
        onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost)
  align_ok : ∀ ptr space : BitVec 64,
    AbiCallOk onExit (pl.symAddr "_ZNSt3__15alignEmmRPvRm") Ctx (stdAlignSpec ptr space)

/-- Construct a `LibcxxSharedCountIface` directly from `LibcxxSharedCountPlacement pl`, using
    `LibcxxSharedCountLoadedAtoms pl` as the persistent context. -/
def mkLibcxxSharedCountIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxSharedCountPlacement pl) : LibcxxSharedCountIface onExit pl :=
  let ⟨hs_sc_d2, hs_sc_d1, hs_swc_d2, hs_swc_d1, hs_sc_d0, hs_swc_d0,
       hs_sc_add, hs_swc_add, hs_swc_addw, hs_get_del, hs_lock,
       hs_rel_w, hs_sc_rel, hs_swc_rel, hs_align⟩ := hpl
  { Ctx := LibcxxSharedCountLoadedAtoms pl
    ctx_persist := instSepPersistentLibcxxSharedCountLoadedAtoms pl
    dtor_d2_ok :=
      AbiCallOk.mono_ctx sep_take_l (shared_count_dtor_d2_sym_ok hs_sc_d2)
    dtor_d1_ok :=
      AbiCallOk.mono_ctx sep_take_l (shared_count_dtor_d1_sym_ok hs_sc_d1)
    weak_dtor_d2_ok :=
      AbiCallOk.mono_ctx sep_take_l (shared_weak_count_dtor_d2_sym_ok hs_swc_d2)
    weak_dtor_d1_ok :=
      AbiCallOk.mono_ctx sep_take_l (shared_weak_count_dtor_d1_sym_ok hs_swc_d1)
    dtor_d0_ok :=
      AbiCallOk.mono_ctx (sep_take_r sep_take_l) (shared_count_dtor_d0_sym_ok hs_sc_d0)
    weak_dtor_d0_ok :=
      AbiCallOk.mono_ctx (sep_take_r (sep_take_r sep_take_l))
        (shared_weak_count_dtor_d0_sym_ok hs_swc_d0)
    add_shared_ok := fun sharedOwners =>
      AbiCallOk.mono_ctx (sep_take_r (sep_take_r (sep_take_r sep_take_l)))
        (shared_count_add_shared_sym_ok sharedOwners hs_sc_add)
    weak_add_shared_ok := fun sharedOwners =>
      AbiCallOk.mono_ctx (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))
        (shared_weak_count_add_shared_sym_ok sharedOwners hs_swc_add)
    weak_add_weak_ok := fun weakOwners =>
      AbiCallOk.mono_ctx
        (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))
        (shared_weak_count_add_weak_sym_ok weakOwners hs_swc_addw)
    weak_get_deleter_ok :=
      AbiCallOk.mono_ctx
        (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))
        (shared_weak_count_get_deleter_sym_ok hs_get_del)
    weak_lock_ok := fun sharedOwners =>
      AbiCallOk.mono_ctx
        (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
          (sep_take_r sep_take_l)))))))
        (shared_weak_count_lock_sym_ok sharedOwners hs_lock)
    weak_release_weak_ok := fun vctx _ vtablePtr dqVptr slots weakOwners onZeroWeakStack
        extraPre zeroWeakPost hvtable hslot4 honZeroWeak =>
      AbiCallOk.mono_ctx
        (sepConj_mono_left vctx
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r sep_take_l)))))))))
        (shared_weak_count_release_weak_sym_ok vctx hs_rel_w vtablePtr dqVptr slots
          weakOwners onZeroWeakStack extraPre zeroWeakPost hvtable hslot4 honZeroWeak)
    release_shared_ok := fun vctx _ vtablePtr dqVptr slots sharedOwners onZeroSharedStack
        extraPre zeroSharedPost hvtable hslot2 honZeroShared =>
      AbiCallOk.mono_ctx
        (sepConj_mono_left vctx
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))))))
        (shared_count_release_shared_sym_ok vctx hs_sc_rel vtablePtr dqVptr slots
          sharedOwners onZeroSharedStack extraPre zeroSharedPost hvtable hslot2 honZeroShared)
    weak_release_shared_ok := fun vctx _ vtablePtr dqVptr slots sharedOwners weakAfter
        onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost
        hvtable hslot2 hslot4 honZeroShared honZeroWeak =>
      AbiCallOk.mono_ctx
        (sepConj_mono_left vctx
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))))))))
        (shared_weak_count_release_shared_sym_ok vctx hs_swc_rel vtablePtr dqVptr slots
          sharedOwners weakAfter onZeroSharedStack onZeroWeakStack extraPre afterSharedRes
          zeroWeakPost hvtable hslot2 hslot4 honZeroShared honZeroWeak)
    align_ok := fun ptr space =>
      AbiCallOk.mono_ctx
        (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (Entails.refl _))))))))))))
        (std_align_sym_ok ptr space hs_align) }

@[simp] theorem mkLibcxxSharedCountIface_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxSharedCountPlacement pl) :
    (mkLibcxxSharedCountIface (onExit := onExit) hpl).Ctx = LibcxxSharedCountLoadedAtoms pl := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

namespace LibcxxSharedCountIface

/-- Lift `__shared_weak_count::__add_shared()` over a full `CxxSharedWeakCountAt` control block. -/
theorem weak_add_shared_ctrl_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sc : LibcxxSharedCountIface onExit pl)
    (vtablePtr : BitVec 64) (slots : List (BitVec 64))
    (sharedOwners weakOwners : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_count12__add_sharedEv") sc.Ctx
      { stackNeed := 0
        pre := fun rb => CxxSharedWeakCountAt rb.x0 vtablePtr slots sharedOwners weakOwners
        post := fun rb _ =>
          CxxSharedWeakCountAt rb.x0 vtablePtr slots (sharedOwners + 1#64) weakOwners } := by
  intro rb cap hsp hle
  have hbase := AbiCallOk.frame
    (⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64⌝ ∗
     ptsToU64 rb.x0 .full vtablePtr ∗
     ptsToU64 (rb.x0 + 16#64) .full weakOwners ∗
     CxxVtableAt vtablePtr .discarded slots)
    (sc.weak_add_shared_ok sharedOwners) rb cap hsp hle
  refine Reaches.conseq ?_ (fun _ => ?_) hbase
  · simp only [CxxSharedWeakCountAt, AbiSpec.frame, sharedCountAddSharedSpec]
    sep_perm
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    simp only [CxxSharedWeakCountAt, AbiSpec.frame, sharedCountAddSharedSpec]
    sep_perm

/-- Lift `__shared_weak_count::__add_weak()` over a full `CxxSharedWeakCountAt` control block. -/
theorem weak_add_weak_ctrl_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sc : LibcxxSharedCountIface onExit pl)
    (vtablePtr : BitVec 64) (slots : List (BitVec 64))
    (sharedOwners weakOwners : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_count10__add_weakEv") sc.Ctx
      { stackNeed := 0
        pre := fun rb => CxxSharedWeakCountAt rb.x0 vtablePtr slots sharedOwners weakOwners
        post := fun rb _ =>
          CxxSharedWeakCountAt rb.x0 vtablePtr slots sharedOwners (weakOwners + 1#64) } := by
  intro rb cap hsp hle
  have hbase := AbiCallOk.frame
    (⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64⌝ ∗
     ptsToU64 rb.x0 .full vtablePtr ∗
     ptsToU64 (rb.x0 + 8#64) .full sharedOwners ∗
     CxxVtableAt vtablePtr .discarded slots)
    (sc.weak_add_weak_ok weakOwners) rb cap hsp hle
  refine Reaches.conseq ?_ (fun _ => ?_) hbase
  · simp only [CxxSharedWeakCountAt, AbiSpec.frame, sharedWeakCountAddWeakSpec]
    sep_perm
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    simp only [CxxSharedWeakCountAt, AbiSpec.frame, sharedWeakCountAddWeakSpec]
    sep_perm

end LibcxxSharedCountIface

/-! ## 4. Optional Throw-Helpers Bundle (`LibcxxThrowHelpersOk`) -/

/-- Optional bundle of all 7 no-exceptions `libc++` throw-helper contracts
    (`std::__throw_bad_alloc`, `std::__1::__throw_length_error`, `std::__1::__throw_out_of_range`,
    `__basic_string_common<true>::__throw_{length_error,out_of_range}`, and
    `basic_string<char>::__throw_{length_error,out_of_range}`), lifted from `CxxAbiAbortOk`. -/
structure LibcxxThrowHelpersOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (abortPre : SepProp) (vaStack : Nat) where
  throw_bad_alloc_ok :
    AbiCallOk onExit (pl.symAddr "_ZSt17__throw_bad_allocv") ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16))
  throw_length_error_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16))
  throw_out_of_range_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16))
  basic_string_common_throw_length_error_ok :
    AbiCallOk onExit
      (pl.symAddr "_ZNKSt3__121__basic_string_commonILb1EE20__throw_length_errorEv") ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 32))
  basic_string_common_throw_out_of_range_ok :
    AbiCallOk onExit
      (pl.symAddr "_ZNKSt3__121__basic_string_commonILb1EE20__throw_out_of_rangeEv") ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 32))
  basic_string_throw_length_error_ok :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqn220108Ev")
      ctx (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 32))
  basic_string_throw_out_of_range_ok :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_out_of_rangeB9nqn220108Ev")
      ctx (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 32))

/-- Lift an optional `CxxAbiAbortOk` contract into all 7 `libc++` no-exceptions throw helpers. -/
theorem mkLibcxxThrowHelpers_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {abortPre : SepProp} {vaStack : Nat}
    (hpl : LibcxxStringCorePlacement pl)
    (hcode : ctx ⊢ LibcxxStringCoreLoadedAtoms pl)
    (habort : CxxAbiAbortOk onExit pl ctx (fun _ => abortPre) vaStack) :
    LibcxxThrowHelpersOk onExit pl ctx abortPre vaStack := by
  rcases hpl with
    ⟨hs_ba, hs_le, hs_oor, hs_cmn_le, hs_cmn_oor, hs_bs_le, hs_bs_oor,
     _, _, _, _, _, _, _,
     hv_ba, hv_le, hv_oor, hv_cmn_le, hv_cmn_oor, hv_bs_le, hv_bs_oor,
     _, _, _,
     hd_le, hd_oor, _, _⟩
  have hc_ba : ctx ⊢ CodeAtomLoaded std_throw_bad_allocAtom pl :=
    Entails.trans hcode sep_take_l
  have hc_le : ctx ⊢ CodeAtomLoaded std_1_throw_length_errorAtom pl :=
    Entails.trans hcode (sep_take_r sep_take_l)
  have hc_oor : ctx ⊢ CodeAtomLoaded std_1_throw_out_of_rangeAtom pl :=
    Entails.trans hcode (sep_take_r (sep_take_r sep_take_l))
  have hc_cmn_le : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_length_errorAtom pl :=
    Entails.trans hcode (sep_take_r (sep_take_r (sep_take_r sep_take_l)))
  have hc_cmn_oor :
      ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_out_of_rangeAtom pl :=
    Entails.trans hcode (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))
  have hc_bs_le : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_length_errorAtom pl :=
    Entails.trans hcode
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))
  have hc_bs_oor : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_out_of_rangeAtom pl :=
    Entails.trans hcode
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))
  have hva := habort.verbose_abort_ok
  exact
    { throw_bad_alloc_ok :=
        std_throw_bad_alloc_sym_ok abortPre vaStack hs_ba hc_ba hv_ba hva
      throw_length_error_ok :=
        std_1_throw_length_error_sym_ok abortPre vaStack hs_le hc_le hv_le hva
      throw_out_of_range_ok :=
        std_1_throw_out_of_range_sym_ok abortPre vaStack hs_oor hc_oor hv_oor hva
      basic_string_common_throw_length_error_ok :=
        hs_cmn_le ▸ basic_string_common_throw_length_error_via_va_ok
          abortPre vaStack hc_cmn_le hc_le hs_le hv_cmn_le hv_le hd_le hva
      basic_string_common_throw_out_of_range_ok :=
        hs_cmn_oor ▸ basic_string_common_throw_out_of_range_via_va_ok
          abortPre vaStack hc_cmn_oor hc_oor hs_oor hv_cmn_oor hv_oor hd_oor hva
      basic_string_throw_length_error_ok :=
        hs_bs_le ▸ basic_string_throw_length_error_via_va_ok
          abortPre vaStack hc_bs_le hc_le hs_le hv_bs_le hv_le hd_le hva
      basic_string_throw_out_of_range_ok :=
        hs_bs_oor ▸ basic_string_throw_out_of_range_via_va_ok
          abortPre vaStack hc_bs_oor hc_oor hs_oor hv_bs_oor hv_oor hd_oor hva }

/-! ## 5. Existential `LibcxxStringCoreIface` Bundle -/

/-- Existential separation-logic interface for core LLVM `libc++` `std::string` operations
    (`~basic_string()` D2/D1, `operator=(char)`, mutable & const `at(size_t)`, `resize(size_t, char)`
    shrink & full, `assign(const char*, size_t)`, plus on-demand throw-helper lifting from any
    `CxxAbiAbortOk`) over abstract `pl : LinkPlacement`, hiding concrete allocator and code-atom
    internals behind `Ctx`, `Heap`, and `Block`. -/
structure LibcxxStringCoreIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persist : SepPersistent Ctx]
  Heap : Nat → Nat → SepProp
  Block : BitVec 64 → Nat → SepProp
  deleteStackNeed : Nat
  dtor_d2_ok : ∀ (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED2Ev") Ctx
      (libcxxStringDtorBudgetSpec Heap Block bs physAvail slotsAvail deleteStackNeed)
  dtor_d1_ok : ∀ (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED1Ev") Ctx
      (libcxxStringDtorBudgetSpec Heap Block bs physAvail slotsAvail deleteStackNeed)
  assign_char_ok : ∀ (bs : List (BitVec 8)),
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEaSEc") Ctx
      (libcxxStringAssignCharSpec Block bs)
  at_ok : ∀ (bs : List (BitVec 8)),
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm") Ctx
      (libcxxStringAtSpec Block bs)
  at_const_ok : ∀ (bs : List (BitVec 8)),
    AbiCallOk onExit
      (pl.symAddr "_ZNKSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm") Ctx
      (libcxxStringAtSpec Block bs)
  resize_shrink_ok : ∀ (bs : List (BitVec 8)),
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc") Ctx
      (libcxxStringResizeShrinkSpec Block bs)
  resize_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (bs : List (BitVec 8))
    (countGuard : Nat → Prop) (appendStack : Nat),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc") ctx
      (libcxxStringAppendFillSpec heapPre heapPost Block bs countGuard appendStack) →
    (heapPre ⊢ heapPost) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc") ctx
      (libcxxStringResizeSpec heapPre heapPost Block bs countGuard appendStack)
  assign_ptr_len_ok : ∀ {ctx : SepProp} [SepPersistent ctx] (spec : AbiSpec),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx spec →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKcm")
      ctx spec
  throw_helpers_of_abort : ∀ {ctx ctxAbort : SepProp} [SepPersistent ctx]
    {abortPre : SepProp} {vaStack : Nat},
    (ctx ⊢ Ctx) →
    (ctx ⊢ ctxAbort) →
    CxxAbiAbortOk onExit pl ctxAbort (fun _ => abortPre) vaStack →
    LibcxxThrowHelpersOk onExit pl ctx abortPre vaStack

/-- Construct a `LibcxxStringCoreIface` directly from `LibcxxStringCorePlacement pl` and any
    `CxxAbiIface onExit pl`, combining `LibcxxStringCoreLoadedAtoms pl ∗ cxx.Ctx` as the
    persistent context. Optional throw-helper contracts are lifted on demand via
    `throw_helpers_of_abort` from any `CxxAbiAbortOk`. -/
def mkLibcxxStringCoreIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringCorePlacement pl) (cxx : CxxAbiIface onExit pl) :
    LibcxxStringCoreIface onExit pl :=
  let ⟨_, _, _, _, _, _, _,
       hs_d2, hs_d1, hs_assign_c, hs_at, hs_at_c, hs_assign_pl, hs_resize,
       _, _, _, _, _, _, _,
       hv_dtor, hv_assign_pl, hv_resize,
       _, _, hd_assign_ext, hd_append⟩ := hpl
  let fullCtx : SepProp := LibcxxStringCoreLoadedAtoms pl ∗ cxx.Ctx
  haveI : SepPersistent fullCtx := inferInstance
  have hcodeAll : fullCtx ⊢ LibcxxStringCoreLoadedAtoms pl := sep_take_l
  have hcode_dtor : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_stringAtom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
        (sep_take_r sep_take_l)))))))
  have hcode_assign_c : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_operatorAtom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
        (sep_take_r (sep_take_r sep_take_l))))))))
  have hcode_at : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_atAtom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
        (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))))))
  have hcode_at_c : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_atAtom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
        (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))))))
  have hcode_assign_pl :
      fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s12Atom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
        (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))))))))
  have hcode_resize : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_resizeAtom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
        (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
          (Entails.refl _)))))))))))))
  { Ctx := fullCtx
    ctx_persist := inferInstance
    Heap := cxx.Heap
    Block := cxx.Block
    deleteStackNeed := cxx.deleteStackNeed
    dtor_d2_ok := fun bs physAvail slotsAvail =>
      hs_d2 ▸ libcxx_string_dtor_budget_atom_ok cxx.Heap cxx.Block bs physAvail slotsAvail
        cxx.deleteStackNeed hcode_dtor hv_dtor
        (fun ptr cap => AbiCallOk.mono_ctx (sep_take_r (Entails.refl _))
          (cxx.delete_sized_block_ok ptr cap physAvail slotsAvail))
    dtor_d1_ok := fun bs physAvail slotsAvail =>
      hs_d1 ▸ libcxx_string_dtor_budget_atom_ok cxx.Heap cxx.Block bs physAvail slotsAvail
        cxx.deleteStackNeed hcode_dtor hv_dtor
        (fun ptr cap => AbiCallOk.mono_ctx (sep_take_r (Entails.refl _))
          (cxx.delete_sized_block_ok ptr cap physAvail slotsAvail))
    assign_char_ok := fun bs =>
      libcxx_string_assign_char_sym_ok cxx.Block bs hs_assign_c hcode_assign_c
    at_ok := fun bs =>
      libcxx_string_at_sym_ok cxx.Block bs hs_at hcode_at
    at_const_ok := fun bs =>
      libcxx_string_at_const_sym_ok cxx.Block bs hs_at_c hcode_at_c
    resize_shrink_ok := fun bs =>
      libcxx_string_resize_shrink_sym_ok cxx.Block bs hs_resize hcode_resize
    resize_ok := fun {_} _ heapPre heapPost bs countGuard appendStack hctx happend hheap =>
      libcxx_string_resize_sym_ok heapPre heapPost cxx.Block bs countGuard appendStack
        hs_resize (Entails.trans hctx hcode_resize) hv_resize hd_append happend hheap
    assign_ptr_len_ok := fun {_} _ _ hctx hcallee =>
      libcxx_string_assign_ptr_len_sym_ok hs_assign_pl (Entails.trans hctx hcode_assign_pl)
        hv_assign_pl hd_assign_ext hcallee
    throw_helpers_of_abort := fun {_ _} _ {_ _} hctx hctxAbort habort =>
      mkLibcxxThrowHelpers_ok hpl (Entails.trans hctx hcodeAll)
        { pure_virtual_ok := AbiCallOk.mono_ctx hctxAbort habort.pure_virtual_ok
          verbose_abort_ok := AbiCallOk.mono_ctx hctxAbort habort.verbose_abort_ok } }

@[simp] theorem mkLibcxxStringCoreIface_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringCorePlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringCoreIface hpl cxx).Ctx = (LibcxxStringCoreLoadedAtoms pl ∗ cxx.Ctx) := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringCoreIface_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringCorePlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringCoreIface hpl cxx).Heap = cxx.Heap := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringCoreIface_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringCorePlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringCoreIface hpl cxx).Block = cxx.Block := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringCoreIface_deleteStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStringCorePlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringCoreIface hpl cxx).deleteStackNeed = cxx.deleteStackNeed := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

/-! ## 6. Existential `LibcxxStringMutIface` Bundle (Constructors & Mutators) -/

/-- Decidable placement predicate covering all 9 verified `string.cpp` constructor and mutator
    atoms (11 exported symbols: `__init_copy_ctor_external`, `basic_string(const basic_string&)`
    `C2`/`C1`, `basic_string(const basic_string&, const allocator&)` `C2`/`C1`,
    `__init(const char*, size_t)`, `assign(const char*)`, `__assign_external(const char*)`,
    `push_back(char)`, `reserve(size_t)`, and `append(const char*, size_t)`) plus every
    `veneerAt ... = none` and `undefWeak ... = false` requirement. -/
@[expose] def LibcxxStringMutPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
    pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_" =
    pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_" =
    pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_RKS4_" =
    pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_RKS4_" =
    pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6__initEPKcm" =
    pl.atomAddr string_std_1_basic_string_init_s3Atom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKc" =
    pl.atomAddr string_std_1_basic_string_assign_s49Atom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" =
    pl.atomAddr std_1_basic_string_assign_externalAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc" =
    pl.atomAddr std_1_basic_string_push_backAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7reserveEm" =
    pl.atomAddr std_1_basic_string_reserveAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKcm" =
    pl.atomAddr string_std_1_basic_string_append_s15Atom.id ∧
  pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none ∧
  pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none ∧
  pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none ∧
  pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none ∧
  pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x50 = none ∧
  pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x70 = none ∧
  pl.veneerAt string_std_1_basic_string_assign_s49Atom.id 0 = none ∧
  pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x18 = none ∧
  pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x30 = none ∧
  pl.veneerAt std_1_basic_string_push_backAtom.id 0xac = none ∧
  pl.veneerAt std_1_basic_string_push_backAtom.id 0xc4 = none ∧
  pl.veneerAt std_1_basic_string_push_backAtom.id 0xd4 = none ∧
  pl.veneerAt std_1_basic_string_reserveAtom.id 0x60 = none ∧
  pl.veneerAt std_1_basic_string_reserveAtom.id 0x84 = none ∧
  pl.veneerAt std_1_basic_string_reserveAtom.id 0x94 = none ∧
  pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x70 = none ∧
  pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x94 = none ∧
  pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false ∧
  pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" = false ∧
  pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" = false ∧
  pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" = false

/-- Persistent loaded code atoms for the 9 verified `string.cpp` constructor and mutator atoms. -/
@[expose] def LibcxxStringMutLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl ∗
  CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl ∗
  CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl ∗
  CodeAtomLoaded string_std_1_basic_string_init_s3Atom pl ∗
  CodeAtomLoaded string_std_1_basic_string_assign_s49Atom pl ∗
  CodeAtomLoaded std_1_basic_string_assign_externalAtom pl ∗
  CodeAtomLoaded std_1_basic_string_push_backAtom pl ∗
  CodeAtomLoaded std_1_basic_string_reserveAtom pl ∗
  CodeAtomLoaded string_std_1_basic_string_append_s15Atom pl

instance instSepPersistentLibcxxStringMutLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (LibcxxStringMutLoadedAtoms pl) := by
  unfold LibcxxStringMutLoadedAtoms
  infer_instance

instance instSepNoStopLibcxxStringMutLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (LibcxxStringMutLoadedAtoms pl) := by
  unfold LibcxxStringMutLoadedAtoms
  infer_instance

/-- Existential separation-logic interface for LLVM `libc++` `std::string` constructors and
    mutators (`__init_copy_ctor_external`, copy constructors `C2`/`C1`, `__init(const char*, size_t)`,
    `assign(const char*)`, `push_back(char)`, `reserve(size_t)`, and `append(const char*, size_t)`)
    over abstract `pl : LinkPlacement`, discharging `_Znwm` and `_ZdlPvm` internally via
    `CxxAbiIface` and keeping `memmove`/`strlen` and `__grow_by_and_replace` parametric. -/
structure LibcxxStringMutIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persist : SepPersistent Ctx]
  Heap : Nat → Nat → SepProp
  Block : BitVec 64 → Nat → SepProp
  newStackNeed : Nat
  deleteStackNeed : Nat
  init_copy_ctor_external_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec Heap Block dq bs physAvail slotsAvail newStackNeed)
  copy_ctor_c2_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (srcBlock : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs (bs ++ [0#8]))) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_")
      ctx (libcxxStringCopyCtorSpec Heap Block srcBlock bs physAvail slotsAvail (newStackNeed + 48))
  copy_ctor_c1_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (srcBlock : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs (bs ++ [0#8]))) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_")
      ctx (libcxxStringCopyCtorSpec Heap Block srcBlock bs physAvail slotsAvail (newStackNeed + 48))
  copy_ctor_ro_c2_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_")
      ctx (libcxxStringCopyCtorRoSpec Heap Block dq bs physAvail slotsAvail (newStackNeed + 48))
  copy_ctor_alloc_c2_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (srcBlock : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs (bs ++ [0#8]))) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_RKS4_")
      ctx (libcxxStringCopyCtorSpec Heap Block srcBlock bs physAvail slotsAvail (newStackNeed + 48))
  copy_ctor_alloc_c1_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (srcBlock : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs (bs ++ [0#8]))) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_RKS4_")
      ctx (libcxxStringCopyCtorSpec Heap Block srcBlock bs physAvail slotsAvail (newStackNeed + 48))
  init_ptr_len_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs bs)) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6__initEPKcm")
      ctx (libcxxStringInitPtrLenSpec Heap Block dq bs physAvail slotsAvail newStackNeed)
  assign_cstr_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (strlenStack assignStack : Nat),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit (pl.symAddr "strlen") ctx (cstrStrlenSpec dq newBs strlenStack) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec heapPre heapPost Block dq oldBs newBs assignStack) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKc")
      ctx (libcxxStringAssignCstrSpec heapPre heapPost Block dq oldBs newBs
        (Nat.max (strlenStack + 32) assignStack))
  assign_external_cstr_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (strlenStack assignStack : Nat),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit (pl.symAddr "strlen") ctx (cstrStrlenSpec dq newBs strlenStack) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec heapPre heapPost Block dq oldBs newBs assignStack) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc")
      ctx (libcxxStringAssignCstrSpec heapPre heapPost Block dq oldBs newBs
        (Nat.max (strlenStack + 32) assignStack))
  push_back_inplace_ok : ∀ (bs : List (BitVec 8)),
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc")
      Ctx (libcxxStringPushBackInplaceSpec Block bs)
  push_back_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc")
      ctx (libcxxStringPushBackSpec Heap Block bs physAvail slotsAvail
        (80 + Nat.max newStackNeed deleteStackNeed))
  reserve_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full (bs ++ [0#8])) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7reserveEm")
      ctx (libcxxStringReserveSpec Heap Block bs physAvail slotsAvail newStackNeed deleteStackNeed)
  append_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop) (growStack : Nat),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost Block dq bs srcBs growGuard growStack) →
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq srcBs) →
    (heapPre ⊢ heapPost) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKcm")
      ctx (libcxxStringAppendSpec heapPre heapPost Block dq bs srcBs growGuard growStack)

/-- Construct a `LibcxxStringMutIface` from `LibcxxStringMutPlacement pl` and any
    `CxxAbiIface onExit pl`, combining `LibcxxStringMutLoadedAtoms pl ∗ cxx.Ctx` as the
    persistent context. -/
def mkLibcxxStringMutIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringMutPlacement pl) (cxx : CxxAbiIface onExit pl) :
    LibcxxStringMutIface onExit pl :=
  let ⟨hs_init_cc, hs_cc_c2, hs_cc_c1, hs_cca_c2, hs_cca_c1, hs_init_pl,
       hs_assign_cstr, hs_assign_ext_cstr, hs_pb, hs_res, hs_app,
       hv_init_cc_new, hv_init_cc_mm, hv_cc, hv_cca, hv_init_pl_new, hv_init_pl_mm,
       hv_assign_cstr, hv_assign_ext_sl, hv_assign_ext_as,
       hv_pb_new, hv_pb_mm, hv_pb_del, hv_res_new, hv_res_mm, hv_res_del,
       hv_app_grow, hv_app_mm,
       hd_init_cc, hd_assign_ext_cstr, hd_assign_ext_pl, hd_grow⟩ := hpl
  let fullCtx : SepProp := LibcxxStringMutLoadedAtoms pl ∗ cxx.Ctx
  haveI : SepPersistent fullCtx := inferInstance
  have hcodeAll : fullCtx ⊢ LibcxxStringMutLoadedAtoms pl := sep_take_l
  have hcxxCtx : fullCtx ⊢ cxx.Ctx := sep_take_r (Entails.refl _)
  have hcode_init_cc : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl :=
    Entails.trans hcodeAll sep_take_l
  have hcode_cc : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl :=
    Entails.trans hcodeAll (sep_take_r sep_take_l)
  have hcode_cca : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl :=
    Entails.trans hcodeAll (sep_take_r (sep_take_r sep_take_l))
  have hcode_init_pl : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_init_s3Atom pl :=
    Entails.trans hcodeAll (sep_take_r (sep_take_r (sep_take_r sep_take_l)))
  have hcode_assign_cstr : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s49Atom pl :=
    Entails.trans hcodeAll (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))
  have hcode_assign_ext : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_assign_externalAtom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))
  have hcode_pb : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))
  have hcode_res : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_reserveAtom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
        (sep_take_r sep_take_l)))))))
  have hcode_app : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_append_s15Atom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
        (sep_take_r (sep_take_r (Entails.refl _)))))))))
  { Ctx := fullCtx
    ctx_persist := inferInstance
    Heap := cxx.Heap
    Block := cxx.Block
    newStackNeed := cxx.newStackNeed
    deleteStackNeed := cxx.deleteStackNeed
    init_copy_ctor_external_ok := fun {_} _ dq bs physAvail slotsAvail hctx hmemmove =>
      libcxx_string_init_copy_ctor_external_sym_ok cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed hs_init_cc (Entails.trans hctx hcode_init_cc)
        hv_init_cc_new hv_init_cc_mm
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
    copy_ctor_c2_ok := fun {_} _ srcBlock bs physAvail slotsAvail hctx hmemmove =>
      hs_cc_c2 ▸ libcxx_string_copy_ctor_composed_atom_ok cxx.Heap cxx.Block srcBlock bs
        physAvail slotsAvail cxx.newStackNeed
        (Entails.trans hctx hcode_cc) (Entails.trans hctx hcode_init_cc) hs_init_cc
        hv_cc hd_init_cc hv_init_cc_new hv_init_cc_mm
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
    copy_ctor_c1_ok := fun {_} _ srcBlock bs physAvail slotsAvail hctx hmemmove =>
      hs_cc_c1 ▸ libcxx_string_copy_ctor_composed_atom_ok cxx.Heap cxx.Block srcBlock bs
        physAvail slotsAvail cxx.newStackNeed
        (Entails.trans hctx hcode_cc) (Entails.trans hctx hcode_init_cc) hs_init_cc
        hv_cc hd_init_cc hv_init_cc_new hv_init_cc_mm
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
    copy_ctor_ro_c2_ok := fun {_} _ dq bs physAvail slotsAvail hctx hmemmove =>
      hs_cc_c2 ▸ libcxx_string_copy_ctor_ro_composed_atom_ok cxx.Heap cxx.Block dq bs
        physAvail slotsAvail cxx.newStackNeed
        (Entails.trans hctx hcode_cc) (Entails.trans hctx hcode_init_cc) hs_init_cc
        hv_cc hd_init_cc hv_init_cc_new hv_init_cc_mm
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
    copy_ctor_alloc_c2_ok := fun {_} _ srcBlock bs physAvail slotsAvail hctx hmemmove =>
      hs_cca_c2 ▸ libcxx_string_copy_ctor_alloc_composed_atom_ok cxx.Heap cxx.Block srcBlock bs
        physAvail slotsAvail cxx.newStackNeed
        (Entails.trans hctx hcode_cca) (Entails.trans hctx hcode_init_cc) hs_init_cc
        hv_cca hd_init_cc hv_init_cc_new hv_init_cc_mm
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
    copy_ctor_alloc_c1_ok := fun {_} _ srcBlock bs physAvail slotsAvail hctx hmemmove =>
      hs_cca_c1 ▸ libcxx_string_copy_ctor_alloc_composed_atom_ok cxx.Heap cxx.Block srcBlock bs
        physAvail slotsAvail cxx.newStackNeed
        (Entails.trans hctx hcode_cca) (Entails.trans hctx hcode_init_cc) hs_init_cc
        hv_cca hd_init_cc hv_init_cc_new hv_init_cc_mm
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
    init_ptr_len_ok := fun {_} _ dq bs physAvail slotsAvail hctx hmemmove =>
      libcxx_string_init_ptr_len_sym_ok cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed hs_init_pl (Entails.trans hctx hcode_init_pl)
        hv_init_pl_new hv_init_pl_mm
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
    assign_cstr_ok := fun {_} _ heapPre heapPost dq oldBs newBs strlenStack assignStack
        hctx hstrlen hassign =>
      hs_assign_cstr ▸ libcxx_string_assign_cstr_composed_atom_ok heapPre heapPost cxx.Block dq
        oldBs newBs strlenStack assignStack
        (Entails.trans hctx hcode_assign_cstr) (Entails.trans hctx hcode_assign_ext)
        hs_assign_ext_cstr hv_assign_cstr hd_assign_ext_cstr
        hv_assign_ext_sl hv_assign_ext_as hd_assign_ext_pl hstrlen hassign
    assign_external_cstr_ok := fun {_} _ heapPre heapPost dq oldBs newBs strlenStack assignStack
        hctx hstrlen hassign =>
      libcxx_string_assign_external_cstr_sym_ok heapPre heapPost cxx.Block dq oldBs newBs
        strlenStack assignStack hs_assign_ext_cstr (Entails.trans hctx hcode_assign_ext)
        hv_assign_ext_sl hv_assign_ext_as hd_assign_ext_pl hstrlen hassign
    push_back_inplace_ok := fun bs =>
      libcxx_string_push_back_inplace_sym_ok cxx.Block bs hs_pb hcode_pb
    push_back_ok := fun {_} _ bs physAvail slotsAvail hctx hmemmove =>
      libcxx_string_push_back_sym_ok cxx.Heap cxx.Block bs physAvail slotsAvail
        cxx.newStackNeed cxx.deleteStackNeed hs_pb (Entails.trans hctx hcode_pb)
        hv_pb_new hv_pb_mm hv_pb_del
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
        (fun ptr => AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx)
          (cxx.delete_sized_block_ok ptr (bs.length + 1)
            (physAvail - Mallocng.Pure.mallocPhysCost (pushBackGrowCap bs.length))
            (slotsAvail - Mallocng.Pure.mallocSlotsCost (pushBackGrowCap bs.length))))
    reserve_ok := fun {_} _ bs physAvail slotsAvail hctx hmemmove =>
      libcxx_string_reserve_sym_ok cxx.Heap cxx.Block bs physAvail slotsAvail
        cxx.newStackNeed cxx.deleteStackNeed hs_res (Entails.trans hctx hcode_res)
        hv_res_new hv_res_mm hv_res_del
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
        (fun ptr cap physAfter slotsAfter => AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx)
          (cxx.delete_sized_block_ok ptr cap physAfter slotsAfter))
    append_ok := fun {_} _ heapPre heapPost dq bs srcBs growGuard growStack
        hctx hgrow hmemmove hheap =>
      libcxx_string_append_sym_ok heapPre heapPost cxx.Block dq bs srcBs growGuard growStack
        hs_app (Entails.trans hctx hcode_app) hv_app_grow hd_grow hv_app_mm hgrow hmemmove hheap }

@[simp] theorem mkLibcxxStringMutIface_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringMutPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringMutIface hpl cxx).Ctx = (LibcxxStringMutLoadedAtoms pl ∗ cxx.Ctx) := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringMutIface_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringMutPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringMutIface hpl cxx).Heap = cxx.Heap := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringMutIface_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringMutPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringMutIface hpl cxx).Block = cxx.Block := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringMutIface_newStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStringMutPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringMutIface hpl cxx).newStackNeed = cxx.newStackNeed := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringMutIface_deleteStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStringMutPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringMutIface hpl cxx).deleteStackNeed = cxx.deleteStackNeed := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

/-! ## 7. Existential `LibcxxStringGrowIface` Bundle (Growth, Fill-Append, & External Assign) -/

/-- Decidable placement predicate covering the 3 closing `string.cpp` growth/fill/assign atoms
    (`__grow_by_and_replace`, `append(size_t, char)`, and `__assign_external(const char*, size_t)`)
    plus all 13 `veneerAt ... = none` requirements. -/
@[expose] def LibcxxStringGrowPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
    pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc" =
    pl.atomAddr std_1_basic_string_appendAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" =
    pl.atomAddr string_std_1_basic_string_assign_externalAtom.id ∧
  pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none ∧
  pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none ∧
  pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none ∧
  pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none ∧
  pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none ∧
  pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none ∧
  pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none ∧
  pl.veneerAt std_1_basic_string_appendAtom.id 0xe4 = none ∧
  pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none ∧
  pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0x94 = none ∧
  pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xa8 = none ∧
  pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xbc = none ∧
  pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xe4 = none

/-- Persistent loaded code atoms for the 3 closing `string.cpp` growth/fill/assign atoms. -/
@[expose] def LibcxxStringGrowLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl ∗
  CodeAtomLoaded std_1_basic_string_appendAtom pl ∗
  CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl

instance instSepPersistentLibcxxStringGrowLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (LibcxxStringGrowLoadedAtoms pl) := by
  unfold LibcxxStringGrowLoadedAtoms
  infer_instance

instance instSepNoStopLibcxxStringGrowLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (LibcxxStringGrowLoadedAtoms pl) := by
  unfold LibcxxStringGrowLoadedAtoms
  infer_instance

/-- Existential separation-logic interface for the 3 closing LLVM `libc++` `std::string`
    growth/fill/assign runtime atoms (`__grow_by_and_replace`, `append(size_t, char)`, and
    `__assign_external(const char*, size_t)`) over abstract `pl : LinkPlacement`, discharging
    `_Znwm` and `_ZdlPvm` internally via `CxxAbiIface`. These plug directly into
    `LibcxxStringMutIface.append_ok`, `LibcxxStringCoreIface.resize_ok`,
    `LibcxxStringCoreIface.assign_ptr_len_ok`, and `LibcxxStringMutIface.assign_cstr_ok`. -/
structure LibcxxStringGrowIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persist : SepPersistent Ctx]
  Heap : Nat → Nat → SepProp
  Block : BitVec 64 → Nat → SepProp
  newStackNeed : Nat
  deleteStackNeed : Nat
  grow_by_and_replace_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (bs srcBs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice)) →
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx (libcxxStringGrowByAndReplaceCappedSpec
        (Heap physAvail slotsAvail) (∃ₛ phys' slots', Heap phys' slots')
        Block dq bs srcBs (growByAndReplaceGuard physAvail slotsAvail)
        (112 + Nat.max newStackNeed deleteStackNeed))
  append_fill_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs) →
    AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc")
      ctx (libcxxStringAppendFillSpec
        (Heap physAvail slotsAvail) (∃ₛ phys' slots', Heap phys' slots')
        Block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
        (96 + Nat.max newStackNeed deleteStackNeed))
  assign_external_ptr_len_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (oldBs newBs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    libcxxStringAssignExtGuard newBs.length physAvail slotsAvail →
    (ctx ⊢ Ctx) →
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq newBs) →
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq newBs) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec
        (Heap physAvail slotsAvail) (∃ₛ phys' slots', Heap phys' slots')
        Block dq oldBs newBs (80 + Nat.max newStackNeed deleteStackNeed))

/-- Construct a `LibcxxStringGrowIface` from `LibcxxStringGrowPlacement pl` and any
    `CxxAbiIface onExit pl`, combining `LibcxxStringGrowLoadedAtoms pl ∗ cxx.Ctx` as the
    persistent context. -/
def mkLibcxxStringGrowIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringGrowPlacement pl) (cxx : CxxAbiIface onExit pl) :
    LibcxxStringGrowIface onExit pl :=
  let ⟨hs_grow, hs_app_fill, hs_assign_ext,
       hv_grow_new, hv_grow_mm1, hv_grow_mc, hv_grow_mm2, hv_grow_del,
       hv_af_new, hv_af_mm, hv_af_del, hv_af_ms,
       hv_ae_new, hv_ae_mc, hv_ae_del, hv_ae_mm⟩ := hpl
  let fullCtx : SepProp := LibcxxStringGrowLoadedAtoms pl ∗ cxx.Ctx
  haveI : SepPersistent fullCtx := inferInstance
  have hcodeAll : fullCtx ⊢ LibcxxStringGrowLoadedAtoms pl := sep_take_l
  have hcxxCtx : fullCtx ⊢ cxx.Ctx := sep_take_r (Entails.refl _)
  have hcode_grow : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl :=
    Entails.trans hcodeAll sep_take_l
  have hcode_af : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl :=
    Entails.trans hcodeAll (sep_take_r sep_take_l)
  have hcode_ae : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl :=
    Entails.trans hcodeAll (sep_take_r (sep_take_r (Entails.refl _)))
  { Ctx := fullCtx
    ctx_persist := inferInstance
    Heap := cxx.Heap
    Block := cxx.Block
    newStackNeed := cxx.newStackNeed
    deleteStackNeed := cxx.deleteStackNeed
    grow_by_and_replace_ok := fun {_} _ dq bs srcBs physAvail slotsAvail hctx hmemmove hmemcpy =>
      libcxx_string_grow_by_and_replace_sym_ok cxx.Heap cxx.Block dq bs srcBs
        physAvail slotsAvail cxx.newStackNeed cxx.deleteStackNeed
        hs_grow (Entails.trans hctx hcode_grow)
        hv_grow_new hv_grow_mm1 hv_grow_mc hv_grow_mm2 hv_grow_del
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove hmemcpy
        (fun ptr cap physAfter slotsAfter => AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx)
          (cxx.delete_sized_block_ok ptr cap physAfter slotsAfter))
    append_fill_ok := fun {_} _ bs physAvail slotsAvail hctx hmemmove hmemset =>
      libcxx_string_append_fill_sym_ok cxx.Heap cxx.Block bs
        physAvail slotsAvail cxx.newStackNeed cxx.deleteStackNeed
        hs_app_fill (Entails.trans hctx hcode_af)
        hv_af_new hv_af_mm hv_af_del hv_af_ms
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
        (fun ptr cap physAfter slotsAfter => AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx)
          (cxx.delete_sized_block_ok ptr cap physAfter slotsAfter))
        hmemset
    assign_external_ptr_len_ok := fun {_} _ dq oldBs newBs physAvail slotsAvail
        hguard hctx hmemcpy hmemmove =>
      libcxx_string_assign_external_ptr_len_sym_ok cxx.Heap cxx.Block dq oldBs newBs
        physAvail slotsAvail cxx.newStackNeed cxx.deleteStackNeed hguard
        hs_assign_ext (Entails.trans hctx hcode_ae)
        hv_ae_new hv_ae_mc hv_ae_del hv_ae_mm
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemcpy hmemmove
        (fun ptr cap physAfter slotsAfter => AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx)
          (cxx.delete_sized_block_ok ptr cap physAfter slotsAfter)) }

@[simp] theorem mkLibcxxStringGrowIface_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringGrowPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringGrowIface hpl cxx).Ctx = (LibcxxStringGrowLoadedAtoms pl ∗ cxx.Ctx) := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringGrowIface_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringGrowPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringGrowIface hpl cxx).Heap = cxx.Heap := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringGrowIface_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringGrowPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringGrowIface hpl cxx).Block = cxx.Block := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringGrowIface_newStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStringGrowPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringGrowIface hpl cxx).newStackNeed = cxx.newStackNeed := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringGrowIface_deleteStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStringGrowPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringGrowIface hpl cxx).deleteStackNeed = cxx.deleteStackNeed := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

end VerifiedLibraries.Libcxx

end
