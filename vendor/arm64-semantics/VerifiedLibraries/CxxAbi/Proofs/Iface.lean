/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.AlignedAllocBase
public import VerifiedLibraries.CxxAbi.Generated.CxxAbiAtoms
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.CxxAbi.Proofs.GuardsAndAbort

import ProofLib.Sep.Tactics

/-!
# Existential C++ ABI Runtime Interface (`VerifiedLibraries.CxxAbi.Proofs.Iface`)

Bundles layout-parametric placement predicates (`CxxAbiCorePlacement`, `CxxAbiPlacement`),
persistent loaded-atom predicates (`CxxAbiCoreLoadedAtoms`, `CxxAbiLoadedAtoms`), the
existential `CxxAbiIface` contract constructed from any `MallocngIface` via `mkCxxAbiIface`,
and optional lifters for aligned allocation (`mkCxxAbiAlignedNew_ok`) and abort paths
(`mkCxxAbiAbort_ok`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.CxxAbi

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.Mallocng

/-! ## 1. Placement Predicates (`CxxAbiCorePlacement`, `CxxAbiPlacement`) -/

/-- Minimal decidable placement predicate for binaries that link only the core 10 C++ ABI
    runtime symbols (`_Znwm`, `_Znam`, `_ZnwmRKSt9nothrow_t`, `_ZnamRKSt9nothrow_t`, `_ZdlPv`,
    `_ZdlPvm`, `_ZdaPv`, `_ZdaPvm`, `__cxa_pure_virtual`,
    `_ZNSt3__122__libcpp_verbose_abortEPKcz`) without aligned allocation or static-local guards. -/
@[expose] def CxxAbiCorePlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_Znwm" = pl.atomAddr operator_newAtom.id ∧
  pl.veneerAt operator_newAtom.id 0x10 = none ∧
  pl.symAddr "_Znam" = pl.atomAddr operator_new_arrayAtom.id ∧
  pl.veneerAt operator_new_arrayAtom.id 0 = none ∧
  pl.symAddr "_ZnwmRKSt9nothrow_t" = pl.atomAddr cxx_abi_operator_newAtom.id ∧
  pl.veneerAt cxx_abi_operator_newAtom.id 0x08 = none ∧
  pl.symAddr "_ZnamRKSt9nothrow_t" = pl.atomAddr cxx_abi_operator_new_arrayAtom.id ∧
  pl.veneerAt cxx_abi_operator_new_arrayAtom.id 0x08 = none ∧
  pl.symAddr "_ZdlPv" = pl.atomAddr operator_deleteAtom.id ∧
  pl.veneerAt operator_deleteAtom.id 0 = none ∧
  pl.symAddr "_ZdlPvm" = pl.atomAddr cxx_abi_operator_deleteAtom.id ∧
  pl.veneerAt cxx_abi_operator_deleteAtom.id 0 = none ∧
  pl.symAddr "_ZdaPv" = pl.atomAddr operator_delete_arrayAtom.id ∧
  pl.veneerAt operator_delete_arrayAtom.id 0 = none ∧
  pl.symAddr "_ZdaPvm" = pl.atomAddr cxx_abi_operator_delete_arrayAtom.id ∧
  pl.veneerAt cxx_abi_operator_delete_arrayAtom.id 0 = none ∧
  pl.symAddr "__cxa_pure_virtual" = pl.atomAddr cxa_pure_virtualAtom.id ∧
  pl.veneerAt cxa_pure_virtualAtom.id 0x08 = none ∧
  pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz" =
    pl.atomAddr std_1_libcpp_verbose_abortAtom.id ∧
  pl.veneerAt std_1_libcpp_verbose_abortAtom.id 0x08 = none

/-- Full decidable placement predicate covering all 26 exported C++ ABI runtime symbols and every
    `veneerAt ... = none` requirement used by `NewDelete` and `GuardsAndAbort`. -/
@[expose] def CxxAbiPlacement (pl : LinkPlacement) : Prop :=
  CxxAbiCorePlacement pl ∧
  pl.symAddr "_ZnwmSt11align_val_t" = pl.atomAddr cxx_abi_operator_new_s5Atom.id ∧
  pl.veneerAt cxx_abi_operator_new_s5Atom.id 0x18 = none ∧
  pl.symAddr "_ZnamSt11align_val_t" = pl.atomAddr cxx_abi_operator_new_array_s6Atom.id ∧
  pl.veneerAt cxx_abi_operator_new_array_s6Atom.id 0 = none ∧
  pl.symAddr "_ZnwmSt11align_val_tRKSt9nothrow_t" =
    pl.atomAddr cxx_abi_operator_new_s7Atom.id ∧
  pl.veneerAt cxx_abi_operator_new_s7Atom.id 0x10 = none ∧
  pl.symAddr "_ZnamSt11align_val_tRKSt9nothrow_t" =
    pl.atomAddr cxx_abi_operator_new_array_s8Atom.id ∧
  pl.veneerAt cxx_abi_operator_new_array_s8Atom.id 0x10 = none ∧
  pl.symAddr "_ZdlPvRKSt9nothrow_t" = pl.atomAddr cxx_abi_operator_delete_s13Atom.id ∧
  pl.veneerAt cxx_abi_operator_delete_s13Atom.id 0 = none ∧
  pl.symAddr "_ZdaPvRKSt9nothrow_t" = pl.atomAddr cxx_abi_operator_delete_array_s14Atom.id ∧
  pl.veneerAt cxx_abi_operator_delete_array_s14Atom.id 0 = none ∧
  pl.symAddr "_ZdlPvSt11align_val_t" = pl.atomAddr cxx_abi_operator_delete_s15Atom.id ∧
  pl.veneerAt cxx_abi_operator_delete_s15Atom.id 0 = none ∧
  pl.symAddr "_ZdaPvSt11align_val_t" = pl.atomAddr cxx_abi_operator_delete_array_s16Atom.id ∧
  pl.veneerAt cxx_abi_operator_delete_array_s16Atom.id 0 = none ∧
  pl.symAddr "_ZdlPvmSt11align_val_t" = pl.atomAddr cxx_abi_operator_delete_s17Atom.id ∧
  pl.veneerAt cxx_abi_operator_delete_s17Atom.id 0 = none ∧
  pl.symAddr "_ZdaPvmSt11align_val_t" = pl.atomAddr cxx_abi_operator_delete_array_s18Atom.id ∧
  pl.veneerAt cxx_abi_operator_delete_array_s18Atom.id 0 = none ∧
  pl.symAddr "_ZdlPvSt11align_val_tRKSt9nothrow_t" =
    pl.atomAddr cxx_abi_operator_delete_s19Atom.id ∧
  pl.veneerAt cxx_abi_operator_delete_s19Atom.id 0 = none ∧
  pl.symAddr "_ZdaPvSt11align_val_tRKSt9nothrow_t" =
    pl.atomAddr cxx_abi_operator_delete_array_s20Atom.id ∧
  pl.veneerAt cxx_abi_operator_delete_array_s20Atom.id 0 = none ∧
  pl.symAddr "__cxa_guard_acquire" = pl.atomAddr cxa_guard_acquireAtom.id ∧
  pl.symAddr "__cxa_guard_release" = pl.atomAddr cxa_guard_releaseAtom.id ∧
  pl.symAddr "__cxa_guard_abort" = pl.atomAddr cxa_guard_abortAtom.id ∧
  pl.symAddr "__cxa_atexit" = pl.atomAddr cxa_atexitAtom.id

theorem CxxAbiPlacement.toCore {pl : LinkPlacement} (hpl : CxxAbiPlacement pl) :
    CxxAbiCorePlacement pl :=
  hpl.1

/-! ## 2. Persistent Loaded Code-Atom Predicates -/

/-- Persistent loaded code atoms for the core 10 C++ ABI runtime functions. -/
@[expose] def CxxAbiCoreLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded operator_newAtom pl ∗
  CodeAtomLoaded operator_new_arrayAtom pl ∗
  CodeAtomLoaded cxx_abi_operator_newAtom pl ∗
  CodeAtomLoaded cxx_abi_operator_new_arrayAtom pl ∗
  CodeAtomLoaded operator_deleteAtom pl ∗
  CodeAtomLoaded cxx_abi_operator_deleteAtom pl ∗
  CodeAtomLoaded operator_delete_arrayAtom pl ∗
  CodeAtomLoaded cxx_abi_operator_delete_arrayAtom pl ∗
  CodeAtomLoaded cxa_pure_virtualAtom pl ∗
  CodeAtomLoaded std_1_libcpp_verbose_abortAtom pl

instance instSepPersistentCxxAbiCoreLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (CxxAbiCoreLoadedAtoms pl) := by
  unfold CxxAbiCoreLoadedAtoms
  infer_instance

instance instSepNoStopCxxAbiCoreLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (CxxAbiCoreLoadedAtoms pl) := by
  unfold CxxAbiCoreLoadedAtoms
  infer_instance

/-- Persistent loaded code atoms for all 26 C++ ABI runtime functions. -/
@[expose] def CxxAbiLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CxxAbiCoreLoadedAtoms pl ∗
  CodeAtomLoaded cxx_abi_operator_new_s5Atom pl ∗
  CodeAtomLoaded cxx_abi_operator_new_array_s6Atom pl ∗
  CodeAtomLoaded cxx_abi_operator_new_s7Atom pl ∗
  CodeAtomLoaded cxx_abi_operator_new_array_s8Atom pl ∗
  CodeAtomLoaded cxx_abi_operator_delete_s13Atom pl ∗
  CodeAtomLoaded cxx_abi_operator_delete_array_s14Atom pl ∗
  CodeAtomLoaded cxx_abi_operator_delete_s15Atom pl ∗
  CodeAtomLoaded cxx_abi_operator_delete_array_s16Atom pl ∗
  CodeAtomLoaded cxx_abi_operator_delete_s17Atom pl ∗
  CodeAtomLoaded cxx_abi_operator_delete_array_s18Atom pl ∗
  CodeAtomLoaded cxx_abi_operator_delete_s19Atom pl ∗
  CodeAtomLoaded cxx_abi_operator_delete_array_s20Atom pl ∗
  CodeAtomLoaded cxa_guard_acquireAtom pl ∗
  CodeAtomLoaded cxa_guard_releaseAtom pl ∗
  CodeAtomLoaded cxa_guard_abortAtom pl ∗
  CodeAtomLoaded cxa_atexitAtom pl

instance instSepPersistentCxxAbiLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (CxxAbiLoadedAtoms pl) := by
  unfold CxxAbiLoadedAtoms
  infer_instance

instance instSepNoStopCxxAbiLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (CxxAbiLoadedAtoms pl) := by
  unfold CxxAbiLoadedAtoms
  infer_instance

theorem cxxAbiLoadedAtoms_toCore (pl : LinkPlacement) :
    CxxAbiLoadedAtoms pl ⊢ CxxAbiCoreLoadedAtoms pl := by
  unfold CxxAbiLoadedAtoms
  exact sepConj_elim_left _ _

/-! ## 3. Existential `CxxAbiIface` Bundle -/

/-- Existential separation-logic interface for the C++ ABI runtime (`operator new`, all 12
    `operator delete` overloads, static-local guards, and `__cxa_atexit`) over abstract
    `pl : LinkPlacement`, hiding concrete allocator and code-atom internals behind `Ctx`,
    `Heap`, and `Block`. -/
structure CxxAbiIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persist : SepPersistent Ctx]
  Heap : Nat → Nat → SepProp
  Block : BitVec 64 → Nat → SepProp
  newStackNeed : Nat
  newAlignedStackNeed : Nat
  deleteStackNeed : Nat
  abortStackNeed : Nat
  new_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_Znwm") Ctx
      (cxxNewNonOomSpec Heap Block physAvail slotsAvail newStackNeed)
  new_array_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_Znam") Ctx
      (cxxNewNonOomSpec Heap Block physAvail slotsAvail newStackNeed)
  new_nothrow_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZnwmRKSt9nothrow_t") Ctx
      (cxxNewNonOomSpec Heap Block physAvail slotsAvail newStackNeed)
  new_array_nothrow_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZnamRKSt9nothrow_t") Ctx
      (cxxNewNonOomSpec Heap Block physAvail slotsAvail newStackNeed)
  delete_ok : ∀ refund physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZdlPv") Ctx
      (freeBudgetSpec Heap Block refund physAvail slotsAvail deleteStackNeed)
  delete_sized_ok : ∀ refund physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZdlPvm") Ctx
      (freeBudgetSpec Heap Block refund physAvail slotsAvail deleteStackNeed)
  delete_array_ok : ∀ refund physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZdaPv") Ctx
      (freeBudgetSpec Heap Block refund physAvail slotsAvail deleteStackNeed)
  delete_array_sized_ok : ∀ refund physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZdaPvm") Ctx
      (freeBudgetSpec Heap Block refund physAvail slotsAvail deleteStackNeed)
  delete_nothrow_ok : ∀ refund physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZdlPvRKSt9nothrow_t") Ctx
      (freeBudgetSpec Heap Block refund physAvail slotsAvail deleteStackNeed)
  delete_array_nothrow_ok : ∀ refund physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZdaPvRKSt9nothrow_t") Ctx
      (freeBudgetSpec Heap Block refund physAvail slotsAvail deleteStackNeed)
  delete_aligned_ok : ∀ refund physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZdlPvSt11align_val_t") Ctx
      (freeBudgetSpec Heap Block refund physAvail slotsAvail deleteStackNeed)
  delete_array_aligned_ok : ∀ refund physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZdaPvSt11align_val_t") Ctx
      (freeBudgetSpec Heap Block refund physAvail slotsAvail deleteStackNeed)
  delete_sized_aligned_ok : ∀ refund physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZdlPvmSt11align_val_t") Ctx
      (freeBudgetSpec Heap Block refund physAvail slotsAvail deleteStackNeed)
  delete_array_sized_aligned_ok : ∀ refund physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZdaPvmSt11align_val_t") Ctx
      (freeBudgetSpec Heap Block refund physAvail slotsAvail deleteStackNeed)
  delete_aligned_nothrow_ok : ∀ refund physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZdlPvSt11align_val_tRKSt9nothrow_t") Ctx
      (freeBudgetSpec Heap Block refund physAvail slotsAvail deleteStackNeed)
  delete_array_aligned_nothrow_ok : ∀ refund physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZdaPvSt11align_val_tRKSt9nothrow_t") Ctx
      (freeBudgetSpec Heap Block refund physAvail slotsAvail deleteStackNeed)
  guard_acquire_ok : ∀ (dq : Dfrac) (b : BitVec 8),
    AbiCallOk onExit (pl.symAddr "__cxa_guard_acquire") Ctx (cxaGuardAcquireSpec dq b)
  guard_release_ok : ∀ (old : BitVec 8),
    AbiCallOk onExit (pl.symAddr "__cxa_guard_release") Ctx (cxaGuardReleaseSpec old)
  guard_abort_ok :
    AbiCallOk onExit (pl.symAddr "__cxa_guard_abort") Ctx cxaGuardAbortSpec
  atexit_ok :
    AbiCallOk onExit (pl.symAddr "__cxa_atexit") Ctx cxaAtexitSpec

attribute [instance] CxxAbiIface.ctx_persist

namespace CxxAbiIface

/-- Derive a null-pointer `freeNullBudgetSpec` contract from any unified `freeBudgetSpec`
    contract (applicable to every `operator delete` overload in `CxxAbiIface`). -/
theorem freeNull_of_budget {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx (freeBudgetSpec heap block 0 physAvail slotsAvail stackNeed)) :
    AbiCallOk onExit entry ctx (freeNullBudgetSpec heap physAvail slotsAvail stackNeed) := by
  refine AbiCallOk.conseq (spec := freeBudgetSpec heap block 0 physAvail slotsAvail stackNeed)
    (spec' := freeNullBudgetSpec heap physAvail slotsAvail stackNeed)
    (Nat.le_refl _) ?_ ?_ hok
  · intro rb
    simp only [freeNullBudgetSpec, freeBudgetSpec]
    rw [sepConj_comm]
    apply sepConj_mono_right
    exact Entails.trans (pure_elim fun h => pure_intro ⟨h, trivial⟩) (sepOr_intro_left _ _)
  · intro _ _
    simp only [freeNullBudgetSpec, freeBudgetSpec, Nat.add_zero]
    exact Entails.refl _

/-- Derive a non-null block `freeBlockBudgetSpec` contract from any unified `freeBudgetSpec`
    contract (applicable to every `operator delete` overload in `CxxAbiIface`). -/
theorem freeBlock_of_budget {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {req physAvail slotsAvail stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx
      (freeBudgetSpec heap block (Pure.freePhysRefund req) physAvail slotsAvail stackNeed)) :
    AbiCallOk onExit entry ctx
      (freeBlockBudgetSpec heap block ptr req physAvail slotsAvail stackNeed) := by
  refine AbiCallOk.conseq
    (spec := freeBudgetSpec heap block (Pure.freePhysRefund req) physAvail slotsAvail stackNeed)
    (spec' := freeBlockBudgetSpec heap block ptr req physAvail slotsAvail stackNeed)
    (Nat.le_refl _) ?_ ?_ hok
  · intro rb
    simp only [freeBlockBudgetSpec, freeBudgetSpec]
    apply pure_sepConj_elim_left
    rintro ⟨hx0, hne⟩
    subst hx0
    apply Entails.trans
      (show (ptsToUninit rb.x0 req ∗ block rb.x0 req ∗ heap physAvail slotsAvail) ⊢
          (heap physAvail slotsAvail ∗ (ptsToUninit rb.x0 req ∗ block rb.x0 req)) by sep_perm)
    apply sepConj_mono_right
    apply Entails.trans _ (sepOr_intro_right _ _)
    apply Entails.trans _ (sepExists_intro _ req)
    exact pure_sepConj_intro_left ⟨hne, rfl⟩ (Entails.refl _)
  · intro _ _
    simp only [freeBlockBudgetSpec, freeBudgetSpec]
    exact Entails.refl _

theorem new_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : CxxAbiIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ c.Ctx)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec c.Heap c.Block physAvail slotsAvail c.newStackNeed) :=
  AbiCallOk.mono_ctx hctx (c.new_ok physAvail slotsAvail)

theorem new_array_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : CxxAbiIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ c.Ctx)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "_Znam") ctx
      (cxxNewNonOomSpec c.Heap c.Block physAvail slotsAvail c.newStackNeed) :=
  AbiCallOk.mono_ctx hctx (c.new_array_ok physAvail slotsAvail)

theorem new_nothrow_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : CxxAbiIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ c.Ctx)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZnwmRKSt9nothrow_t") ctx
      (cxxNewNonOomSpec c.Heap c.Block physAvail slotsAvail c.newStackNeed) :=
  AbiCallOk.mono_ctx hctx (c.new_nothrow_ok physAvail slotsAvail)

theorem new_array_nothrow_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : CxxAbiIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ c.Ctx)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZnamRKSt9nothrow_t") ctx
      (cxxNewNonOomSpec c.Heap c.Block physAvail slotsAvail c.newStackNeed) :=
  AbiCallOk.mono_ctx hctx (c.new_array_nothrow_ok physAvail slotsAvail)

theorem delete_null_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : CxxAbiIface onExit pl) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZdlPv") c.Ctx
      (freeNullBudgetSpec c.Heap physAvail slotsAvail c.deleteStackNeed) :=
  freeNull_of_budget (c.delete_ok 0 physAvail slotsAvail)

theorem delete_block_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : CxxAbiIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZdlPv") c.Ctx
      (freeBlockBudgetSpec c.Heap c.Block ptr req physAvail slotsAvail c.deleteStackNeed) :=
  freeBlock_of_budget (c.delete_ok (Pure.freePhysRefund req) physAvail slotsAvail)

theorem delete_sized_null_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : CxxAbiIface onExit pl) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvm") c.Ctx
      (freeNullBudgetSpec c.Heap physAvail slotsAvail c.deleteStackNeed) :=
  freeNull_of_budget (c.delete_sized_ok 0 physAvail slotsAvail)

theorem delete_sized_block_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : CxxAbiIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvm") c.Ctx
      (freeBlockBudgetSpec c.Heap c.Block ptr req physAvail slotsAvail c.deleteStackNeed) :=
  freeBlock_of_budget (c.delete_sized_ok (Pure.freePhysRefund req) physAvail slotsAvail)

theorem delete_array_null_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : CxxAbiIface onExit pl) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZdaPv") c.Ctx
      (freeNullBudgetSpec c.Heap physAvail slotsAvail c.deleteStackNeed) :=
  freeNull_of_budget (c.delete_array_ok 0 physAvail slotsAvail)

theorem delete_array_block_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : CxxAbiIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZdaPv") c.Ctx
      (freeBlockBudgetSpec c.Heap c.Block ptr req physAvail slotsAvail c.deleteStackNeed) :=
  freeBlock_of_budget (c.delete_array_ok (Pure.freePhysRefund req) physAvail slotsAvail)

theorem delete_array_sized_null_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : CxxAbiIface onExit pl) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvm") c.Ctx
      (freeNullBudgetSpec c.Heap physAvail slotsAvail c.deleteStackNeed) :=
  freeNull_of_budget (c.delete_array_sized_ok 0 physAvail slotsAvail)

theorem delete_array_sized_block_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : CxxAbiIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvm") c.Ctx
      (freeBlockBudgetSpec c.Heap c.Block ptr req physAvail slotsAvail c.deleteStackNeed) :=
  freeBlock_of_budget (c.delete_array_sized_ok (Pure.freePhysRefund req) physAvail slotsAvail)

end CxxAbiIface

/-! ## 4. Turnkey Constructor (`mkCxxAbiIface`) & Optional Aligned-New / Abort Lifters -/

private theorem sep_take_l {A B : SepProp} [SepPersistent B] : (A ∗ B) ⊢ A :=
  sepConj_elim_left A B

private theorem sep_take_r {A B C : SepProp} [SepPersistent A] (h : B ⊢ C) : (A ∗ B) ⊢ C :=
  Entails.trans (sepConj_elim_right A B) h

/-- Construct a `CxxAbiIface` directly from `CxxAbiPlacement pl` and any `MallocngIface`,
    combining `CxxAbiLoadedAtoms pl ∗ alloc.Ctx` as the persistent context. -/
def mkCxxAbiIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : CxxAbiPlacement pl) (alloc : MallocngIface onExit pl)
    (newAlignedStackNeed : Nat := alloc.mallocStackNeed + 16)
    (abortStackNeed : Nat := 272) : CxxAbiIface onExit pl :=
  let ctx := CxxAbiLoadedAtoms pl ∗ alloc.Ctx
  let hcore : CxxAbiCorePlacement pl := hpl.1
  let hrest := hpl.2
  have hctx_atoms : ctx ⊢ CxxAbiLoadedAtoms pl := sepConj_elim_left _ _
  have hctx_core : ctx ⊢ CxxAbiCoreLoadedAtoms pl :=
    Entails.trans hctx_atoms (cxxAbiLoadedAtoms_toCore pl)
  have hctx_alloc : ctx ⊢ alloc.Ctx := sepConj_elim_right _ _
  have hmalloc : ∀ physAvail slotsAvail,
      AbiCallOk onExit (pl.symAddr "malloc") ctx
        (mallocNonOomSpec alloc.Heap alloc.Block physAvail slotsAvail alloc.mallocStackNeed) :=
    fun pa sa => alloc.malloc_ok_in_ctx hctx_alloc pa sa
  have hfree : ∀ refund physAvail slotsAvail,
      AbiCallOk onExit (pl.symAddr "free") ctx
        (freeBudgetSpec alloc.Heap alloc.Block refund physAvail slotsAvail alloc.freeStackNeed) :=
    fun ref pa sa => alloc.free_ok_in_ctx hctx_alloc ref pa sa
  have hnew : ∀ physAvail slotsAvail,
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (cxxNewNonOomSpec alloc.Heap alloc.Block physAvail slotsAvail (alloc.mallocStackNeed + 16)) :=
    fun pa sa =>
      hcore.1 ▸ operator_new_atom_ok
        (Entails.trans hctx_core sep_take_l)
        hcore.2.1 (hmalloc pa sa)
  { Ctx := ctx
    ctx_persist := inferInstance
    Heap := alloc.Heap
    Block := alloc.Block
    newStackNeed := alloc.mallocStackNeed + 16
    newAlignedStackNeed := newAlignedStackNeed
    deleteStackNeed := alloc.freeStackNeed
    abortStackNeed := abortStackNeed
    new_ok := hnew
    new_array_ok := fun pa sa =>
      hcore.2.2.1 ▸ operator_new_array_atom_ok
        (Entails.trans hctx_core (sep_take_r sep_take_l))
        hcore.2.2.2.1 (hnew pa sa)
    new_nothrow_ok := fun pa sa =>
      AbiCallOk.mono_stackNeed (Nat.le_add_right _ 16)
        (hcore.2.2.2.2.1 ▸ operator_new_nothrow_atom_ok
          (Entails.trans hctx_core (sep_take_r (sep_take_r sep_take_l)))
          hcore.2.2.2.2.2.1 (hmalloc pa sa))
    new_array_nothrow_ok := fun pa sa =>
      AbiCallOk.mono_stackNeed (Nat.le_add_right _ 16)
        (hcore.2.2.2.2.2.2.1 ▸ operator_new_array_nothrow_atom_ok
          (Entails.trans hctx_core (sep_take_r (sep_take_r (sep_take_r sep_take_l))))
          hcore.2.2.2.2.2.2.2.1 (hmalloc pa sa))
    delete_ok := fun ref pa sa =>
      operator_delete_sym_ok hcore.2.2.2.2.2.2.2.2.1
        (Entails.trans hctx_core
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))
        hcore.2.2.2.2.2.2.2.2.2.1 (hfree ref pa sa)
    delete_sized_ok := fun ref pa sa =>
      operator_delete_sized_sym_ok hcore.2.2.2.2.2.2.2.2.2.2.1
        (Entails.trans hctx_core
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))
        hcore.2.2.2.2.2.2.2.2.2.2.2.1 (hfree ref pa sa)
    delete_array_ok := fun ref pa sa =>
      operator_delete_array_sym_ok hcore.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Entails.trans hctx_core
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))))
        hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hfree ref pa sa)
    delete_array_sized_ok := fun ref pa sa =>
      operator_delete_array_sized_sym_ok hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Entails.trans hctx_core
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))))
        hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hfree ref pa sa)
    delete_nothrow_ok := fun ref pa sa =>
      operator_delete_nothrow_sym_ok hrest.2.2.2.2.2.2.2.2.1
        (Entails.trans hctx_atoms
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))
        hrest.2.2.2.2.2.2.2.2.2.1 (hfree ref pa sa)
    delete_array_nothrow_ok := fun ref pa sa =>
      operator_delete_array_nothrow_sym_ok hrest.2.2.2.2.2.2.2.2.2.2.1
        (Entails.trans hctx_atoms
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))))
        hrest.2.2.2.2.2.2.2.2.2.2.2.1 (hfree ref pa sa)
    delete_aligned_ok := fun ref pa sa =>
      operator_delete_aligned_sym_ok hrest.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Entails.trans hctx_atoms
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))))
        hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hfree ref pa sa)
    delete_array_aligned_ok := fun ref pa sa =>
      operator_delete_array_aligned_sym_ok hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Entails.trans hctx_atoms
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))))))
        hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hfree ref pa sa)
    delete_sized_aligned_ok := fun ref pa sa =>
      operator_delete_sized_aligned_sym_ok hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Entails.trans hctx_atoms
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))))))
        hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hfree ref pa sa)
    delete_array_sized_aligned_ok := fun ref pa sa =>
      operator_delete_array_sized_aligned_sym_ok hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Entails.trans hctx_atoms
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))))))))
        hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hfree ref pa sa)
    delete_aligned_nothrow_ok := fun ref pa sa =>
      operator_delete_aligned_nothrow_sym_ok hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Entails.trans hctx_atoms
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))))))))
        hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hfree ref pa sa)
    delete_array_aligned_nothrow_ok := fun ref pa sa =>
      operator_delete_array_aligned_nothrow_sym_ok
        hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Entails.trans hctx_atoms
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r (sep_take_r (sep_take_r
              (sep_take_r (sep_take_r sep_take_l)))))))))))))
        hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hfree ref pa sa)
    guard_acquire_ok := fun dq b =>
      AbiCallOk.mono_ctx
        (Entails.trans hctx_atoms
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r (sep_take_r (sep_take_r
              (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))))))))))
        (cxa_guard_acquire_sym_ok dq b
          hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    guard_release_ok := fun old =>
      AbiCallOk.mono_ctx
        (Entails.trans hctx_atoms
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r (sep_take_r (sep_take_r
              (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))))))))))))
        (cxa_guard_release_sym_ok old
          hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    guard_abort_ok :=
      AbiCallOk.mono_ctx
        (Entails.trans hctx_atoms
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r (sep_take_r (sep_take_r
              (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))))))))))))
        (cxa_guard_abort_sym_ok
          hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    atexit_ok :=
      AbiCallOk.mono_ctx
        (Entails.trans hctx_atoms
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r (sep_take_r (sep_take_r
              (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
                (sep_take_r (Entails.refl _))))))))))))))))))
        (cxa_atexit_sym_ok
          hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) }

@[simp] theorem mkCxxAbiIface_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : CxxAbiPlacement pl) (alloc : MallocngIface onExit pl)
    (newAlignedStackNeed : Nat := alloc.mallocStackNeed + 16)
    (abortStackNeed : Nat := 272) :
    (mkCxxAbiIface hpl alloc newAlignedStackNeed abortStackNeed).Ctx =
      (CxxAbiLoadedAtoms pl ∗ alloc.Ctx) := by
  unfold mkCxxAbiIface; rfl

@[simp] theorem mkCxxAbiIface_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : CxxAbiPlacement pl) (alloc : MallocngIface onExit pl)
    (newAlignedStackNeed : Nat := alloc.mallocStackNeed + 16)
    (abortStackNeed : Nat := 272) :
    (mkCxxAbiIface hpl alloc newAlignedStackNeed abortStackNeed).Heap = alloc.Heap := by
  unfold mkCxxAbiIface; rfl

@[simp] theorem mkCxxAbiIface_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : CxxAbiPlacement pl) (alloc : MallocngIface onExit pl)
    (newAlignedStackNeed : Nat := alloc.mallocStackNeed + 16)
    (abortStackNeed : Nat := 272) :
    (mkCxxAbiIface hpl alloc newAlignedStackNeed abortStackNeed).Block = alloc.Block := by
  unfold mkCxxAbiIface; rfl

@[simp] theorem mkCxxAbiIface_newStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : CxxAbiPlacement pl) (alloc : MallocngIface onExit pl)
    (newAlignedStackNeed : Nat := alloc.mallocStackNeed + 16)
    (abortStackNeed : Nat := 272) :
    (mkCxxAbiIface hpl alloc newAlignedStackNeed abortStackNeed).newStackNeed =
      alloc.mallocStackNeed + 16 := by
  unfold mkCxxAbiIface; rfl

@[simp] theorem mkCxxAbiIface_deleteStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : CxxAbiPlacement pl) (alloc : MallocngIface onExit pl)
    (newAlignedStackNeed : Nat := alloc.mallocStackNeed + 16)
    (abortStackNeed : Nat := 272) :
    (mkCxxAbiIface hpl alloc newAlignedStackNeed abortStackNeed).deleteStackNeed =
      alloc.freeStackNeed := by
  unfold mkCxxAbiIface; rfl

/-- Optional bundle of all 4 aligned `operator new` / `operator new[]` contracts lifted from
    an `aligned_alloc` `alignedAllocNonOomSpec` contract. -/
structure CxxAbiAlignedNewOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq alignedStack : Nat) where
  new_aligned_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZnwmSt11align_val_t") ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq (alignedStack + 16))
  new_array_aligned_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZnamSt11align_val_t") ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq (alignedStack + 16))
  new_aligned_nothrow_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZnwmSt11align_val_tRKSt9nothrow_t") ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq alignedStack)
  new_array_aligned_nothrow_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr "_ZnamSt11align_val_tRKSt9nothrow_t") ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq alignedStack)

/-- Lift an optional `aligned_alloc` contract into all 4 aligned `operator new` symbols. -/
theorem mkCxxAbiAlignedNew_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {maxReq alignedStack : Nat}
    (hpl : CxxAbiPlacement pl)
    (hcode : ctx ⊢ CxxAbiLoadedAtoms pl)
    (haligned : ∀ physAvail slotsAvail : Nat,
      AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
        (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedStack)) :
    CxxAbiAlignedNewOk onExit pl ctx heap block maxReq alignedStack :=
  let hrest := hpl.2
  have hnew5 : ∀ physAvail slotsAvail,
      AbiCallOk onExit (pl.symAddr "_ZnwmSt11align_val_t") ctx
        (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq (alignedStack + 16)) :=
    fun pa sa =>
      hrest.1 ▸ operator_new_aligned_atom_ok
        (Entails.trans hcode (sep_take_r sep_take_l))
        hrest.2.1 (haligned pa sa)
  { new_aligned_ok := hnew5
    new_array_aligned_ok := fun pa sa =>
      hrest.2.2.1 ▸ operator_new_array_aligned_atom_ok
        (Entails.trans hcode (sep_take_r (sep_take_r sep_take_l)))
        hrest.2.2.2.1 (hnew5 pa sa)
    new_aligned_nothrow_ok := fun pa sa =>
      hrest.2.2.2.2.1 ▸ operator_new_aligned_nothrow_atom_ok
        (Entails.trans hcode (sep_take_r (sep_take_r (sep_take_r sep_take_l))))
        hrest.2.2.2.2.2.1 (haligned pa sa)
    new_array_aligned_nothrow_ok := fun pa sa =>
      hrest.2.2.2.2.2.2.1 ▸ operator_new_array_aligned_nothrow_atom_ok
        (Entails.trans hcode (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))
        hrest.2.2.2.2.2.2.2.1 (haligned pa sa) }

/-- Optional bundle of `__cxa_pure_virtual` and `std::__1::__libcpp_verbose_abort` contracts
    lifted from an `abort` contract. -/
structure CxxAbiAbortOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (abortPre : MachineRegs → SepProp) (stackNeed : Nat) where
  pure_virtual_ok :
    AbiCallOk onExit (pl.symAddr "__cxa_pure_virtual") ctx (cxxAbortCallSpec abortPre stackNeed)
  verbose_abort_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec abortPre stackNeed)

private theorem pers_dup_mono_left {C A : SepProp} [SepPersistent C] (h : C ⊢ A) :
    C ⊢ (A ∗ C) :=
  Entails.trans (Eq.mp (congrArg (C ⊢ ·) (pers_dup C)) (Entails.refl C)) (sepConj_mono_left C h)

/-- Lift an optional `abort` contract into both `__cxa_pure_virtual` and
    `std::__1::__libcpp_verbose_abort` (requires only `CxxAbiCorePlacement` and
    `CxxAbiCoreLoadedAtoms`). -/
theorem mkCxxAbiAbort_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CxxAbiCorePlacement pl)
    (hcode : ctx ⊢ CxxAbiCoreLoadedAtoms pl)
    (abortSpec : AbiSpec)
    (habort : AbiCallOk onExit (pl.symAddr "abort") ctx abortSpec)
    (hpost : ∀ rb rb', abortSpec.post rb rb' ⊢ ⌜False⌝ := by intro _ _; exact Entails.refl _)
    (hpre_frame : ∀ rb sp' x29' x30',
      abortSpec.pre rb ⊢ abortSpec.pre { rb with sp := sp', x29 := x29', x30 := x30' } := by
      intro _ _ _ _; exact Entails.refl _) :
    CxxAbiAbortOk onExit pl ctx abortSpec.pre (abortSpec.stackNeed + 16) :=
  { pure_virtual_ok :=
      AbiCallOk.mono_ctx
        (pers_dup_mono_left
          (Entails.trans hcode
            (sep_take_r (sep_take_r (sep_take_r (sep_take_r
              (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))))))
        (cxa_pure_virtual_sym_ok ctx abortSpec habort
          hpl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hpl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hpost hpre_frame)
    verbose_abort_ok :=
      AbiCallOk.mono_ctx
        (pers_dup_mono_left
          (Entails.trans hcode
            (sep_take_r (sep_take_r (sep_take_r (sep_take_r
              (sep_take_r (sep_take_r (sep_take_r (sep_take_r
                (sep_take_r (Entails.refl _))))))))))))
        (libcpp_verbose_abort_sym_ok ctx abortSpec habort
          hpl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hpl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          hpost hpre_frame) }

end VerifiedLibraries.CxxAbi

end
