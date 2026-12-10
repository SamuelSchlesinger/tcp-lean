/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.Core.ObjUnit
public import VerifiedLibraries.CxxAbi.Proofs.Vtable
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.ABI.DeriveFnSpecs
import ProofLib.SymExec.FnRegistry
import ProofLib.SymExec.Stepper
import ProofLib.Sep.Tactics
import ProofLib.BV.Solve
import ProofLib.ABI.FrameAuto

set_option autoImplicit false

/-!
# LLVM `libc++` Control-Block & Alignment Runtime Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.SharedCount`)

Verifies all 12 `memory.cpp` runtime atoms in `VerifiedLibraries.Libcxx.Generated.LibcxxAtoms`
(compiled single-threaded with `-D_LIBCPP_HAS_NO_THREADS -fno-exceptions -fno-rtti`):

1. `~__shared_count()` D2/D1 & `~__shared_weak_count()` D2/D1 (`std_1_shared_count_shared_countAtom`)
   and unreachable deleting destructors D0 (`memory_std_1_shared_count_shared_countAtom`,
   `std_1_shared_weak_count_shared_weak_countAtom`)
2. `__shared_count::__add_shared()` (`std_1_shared_count_add_sharedAtom`)
3. `__shared_weak_count::__add_shared()` (`std_1_shared_weak_count_add_sharedAtom`)
4. `__shared_weak_count::__add_weak()` (`std_1_shared_weak_count_add_weakAtom`)
5. `__shared_weak_count::__get_deleter()` (`std_1_shared_weak_count_get_deleterAtom`)
6. `__shared_weak_count::lock()` (`std_1_shared_weak_count_lockAtom`)
7. `__shared_weak_count::__release_weak()` (`std_1_shared_weak_count_release_weakAtom`)
8. `__shared_count::__release_shared()` (`std_1_shared_count_release_sharedAtom`) &
   `__shared_weak_count::__release_shared()` (`std_1_shared_weak_count_release_sharedAtom`)
9. `std::__1::align()` (`std_1_alignAtom`)
-/

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.CxxAbi

/-! ## Shared Virtual-Callback Helper -/

/-- AAPCS64 contract for a `void` virtual member function taking `this` in `x0`
    (such as `__on_zero_shared` at vtable slot `2` or `__on_zero_shared_weak` at slot `4`). -/
@[expose] def cxxVoidThisMethodSpec (stackNeed : Nat)
    (pre post : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => pre rb.x0
  post := fun rb _ => post rb.x0

#derive_abi_frames cxxVoidThisMethodSpec

private theorem vctx_extract_vtable_slot {vctx : SepProp} [SepPersistent vctx]
    {vtablePtr : BitVec 64} {slots : List (BitVec 64)} {i : Nat}
    (hvtable : vctx ⊢ CxxVtableAt vtablePtr .discarded slots) (hi : i < slots.length) :
    vctx ⊢ vctx ∗ ptsToU64 (vtablePtr + BitVec.ofNat 64 (8 * i)) .discarded (slots[i]'hi) :=
  Entails.trans
    (Eq.mp (congrArg (fun x => x ⊢ vctx ∗ vctx) (pers_dup vctx).symm) (Entails.refl (vctx ∗ vctx)))
    (sepConj_mono (Entails.refl _) (Entails.trans hvtable (cxxVtableAt_slot_extract hi)))

/-! ## 1. Base & Deleting Destructors (`~__shared_count`, `~__shared_weak_count`) -/

/-- AAPCS64 contract for base/complete destructors `~__shared_count()` / `~__shared_weak_count()`
    (`stackNeed := 0`): immediate `ret` no-op. -/
@[expose] def sharedCountDtorD2Spec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames sharedCountDtorD2Spec

/-- `std_1_shared_count_shared_countAtom` satisfies `sharedCountDtorD2Spec`. -/
theorem shared_count_dtor_d2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_count_shared_countAtom.id)
      (CodeAtomLoaded std_1_shared_count_shared_countAtom pl)
      sharedCountDtorD2Spec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [sharedCountDtorD2Spec]
  sym_ret

#derive_fn_specs sym "_ZNSt3__114__shared_countD2Ev" from shared_count_dtor_d2_atom_ok as shared_count_dtor_d2_sym_ok
#derive_fn_specs sym "_ZNSt3__114__shared_countD1Ev" from shared_count_dtor_d2_atom_ok as shared_count_dtor_d1_sym_ok
#derive_fn_specs sym "_ZNSt3__119__shared_weak_countD2Ev" from shared_count_dtor_d2_atom_ok as shared_weak_count_dtor_d2_sym_ok
#derive_fn_specs sym "_ZNSt3__119__shared_weak_countD1Ev" from shared_count_dtor_d2_atom_ok as shared_weak_count_dtor_d1_sym_ok

/-- AAPCS64 contract for unreachable abstract-base deleting destructors (`brk #0x1`). -/
@[expose] def sharedCountDtorD0Spec : AbiSpec where
  stackNeed := 0
  pre := fun _ => ⌜False⌝
  post := fun _ _ => ⌜False⌝

#derive_abi_frames sharedCountDtorD0Spec

/-- `memory_std_1_shared_count_shared_countAtom` (`__shared_count::~__shared_count()` D0,
    `brk #0x1`) satisfies `sharedCountDtorD0Spec`. -/
theorem shared_count_dtor_d0_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr memory_std_1_shared_count_shared_countAtom.id)
      (CodeAtomLoaded memory_std_1_shared_count_shared_countAtom pl)
      sharedCountDtorD0Spec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [sharedCountDtorD0Spec]
  refine Reaches.mono_pre ?_ (Reaches.false_left onExit _ _)
  simp only [sepConj_pure_false]
  exact Entails.refl _

#derive_fn_specs sym "_ZNSt3__114__shared_countD0Ev" from shared_count_dtor_d0_atom_ok as shared_count_dtor_d0_sym_ok

/-- `std_1_shared_weak_count_shared_weak_countAtom` (`__shared_weak_count::~__shared_weak_count()`
    D0, `brk #0x1`) satisfies `sharedCountDtorD0Spec`. -/
theorem shared_weak_count_dtor_d0_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_shared_weak_countAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_shared_weak_countAtom pl)
      sharedCountDtorD0Spec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [sharedCountDtorD0Spec]
  refine Reaches.mono_pre ?_ (Reaches.false_left onExit _ _)
  simp only [sepConj_pure_false]
  exact Entails.refl _

#derive_fn_specs sym "_ZNSt3__119__shared_weak_countD0Ev" from shared_weak_count_dtor_d0_atom_ok as shared_weak_count_dtor_d0_sym_ok

/-! ## 2 & 3. `__shared_count::__add_shared()` & `__shared_weak_count::__add_shared()` -/

/-- AAPCS64 contract for single-threaded `__add_shared()` (`stackNeed := 0`):
    increments `__shared_owners_` at `[x0, #8]` by `1#64`. -/
@[expose] def sharedCountAddSharedSpec (sharedOwners : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU64 (rb.x0 + 8#64) .full sharedOwners
  post := fun rb _ => ptsToU64 (rb.x0 + 8#64) .full (sharedOwners + 1#64)

#derive_abi_frames sharedCountAddSharedSpec

/-- `std_1_shared_count_add_sharedAtom` satisfies `sharedCountAddSharedSpec`. -/
theorem shared_count_add_shared_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sharedOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_count_add_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_count_add_sharedAtom pl)
      (sharedCountAddSharedSpec sharedOwners) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [sharedCountAddSharedSpec]
  sym_steps
  sym_ret

#derive_fn_specs sym "_ZNSt3__114__shared_count12__add_sharedEv" from shared_count_add_shared_atom_ok as shared_count_add_shared_sym_ok

/-- `std_1_shared_weak_count_add_sharedAtom` satisfies `sharedCountAddSharedSpec`. -/
theorem shared_weak_count_add_shared_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sharedOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_add_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_add_sharedAtom pl)
      (sharedCountAddSharedSpec sharedOwners) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [sharedCountAddSharedSpec]
  sym_steps
  sym_ret

#derive_fn_specs sym "_ZNSt3__119__shared_weak_count12__add_sharedEv" from shared_weak_count_add_shared_atom_ok as shared_weak_count_add_shared_sym_ok

/-! ## 4. `__shared_weak_count::__add_weak()` -/

/-- AAPCS64 contract for single-threaded `__shared_weak_count::__add_weak()` (`stackNeed := 0`):
    increments `__shared_weak_owners_` at `[x0, #16]` by `1#64`. -/
@[expose] def sharedWeakCountAddWeakSpec (weakOwners : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU64 (rb.x0 + 16#64) .full weakOwners
  post := fun rb _ => ptsToU64 (rb.x0 + 16#64) .full (weakOwners + 1#64)

#derive_abi_frames sharedWeakCountAddWeakSpec

/-- `std_1_shared_weak_count_add_weakAtom` satisfies `sharedWeakCountAddWeakSpec`. -/
theorem shared_weak_count_add_weak_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (weakOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_add_weakAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_add_weakAtom pl)
      (sharedWeakCountAddWeakSpec weakOwners) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [sharedWeakCountAddWeakSpec]
  sym_steps
  sym_ret

#derive_fn_specs sym "_ZNSt3__119__shared_weak_count10__add_weakEv" from shared_weak_count_add_weak_atom_ok as shared_weak_count_add_weak_sym_ok

/-! ## 5. `__shared_weak_count::__get_deleter()` -/

/-- AAPCS64 contract for `__shared_weak_count::__get_deleter(const type_info&)` (`stackNeed := 0`):
    returns `nullptr` (`0#64`) without touching memory. -/
@[expose] def sharedWeakCountGetDeleterSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames sharedWeakCountGetDeleterSpec

/-- `std_1_shared_weak_count_get_deleterAtom` satisfies `sharedWeakCountGetDeleterSpec`. -/
theorem shared_weak_count_get_deleter_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_get_deleterAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_get_deleterAtom pl)
      sharedWeakCountGetDeleterSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [sharedWeakCountGetDeleterSpec]
  sym_steps
  sym_ret

#derive_fn_specs sym "_ZNKSt3__119__shared_weak_count13__get_deleterERKSt9type_info" from shared_weak_count_get_deleter_atom_ok as shared_weak_count_get_deleter_sym_ok

/-! ## 6. `__shared_weak_count::lock()` -/

/-- AAPCS64 contract for single-threaded `__shared_weak_count::lock()` (`stackNeed := 0`):
    if `__shared_owners_ = -1#64` (expired), leaves `__shared_owners_` unchanged and returns `0#64`;
    otherwise increments `__shared_owners_` by `1#64` and returns `this` (`rb.x0`). -/
@[expose] def sharedWeakCountLockSpec (sharedOwners : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU64 (rb.x0 + 8#64) .full sharedOwners
  post := fun rb rb' =>
    ⌜rb'.x0 = (if sharedOwners = (-1#64) then 0#64 else rb.x0)⌝ ∗
    ptsToU64 (rb.x0 + 8#64) .full
      (if sharedOwners = (-1#64) then sharedOwners else sharedOwners + 1#64)

#derive_abi_frames sharedWeakCountLockSpec

/-- `std_1_shared_weak_count_lockAtom` satisfies `sharedWeakCountLockSpec`. -/
theorem shared_weak_count_lock_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sharedOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_lockAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_lockAtom pl)
      (sharedWeakCountLockSpec sharedOwners) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [sharedWeakCountLockSpec]
  sym_steps
  sym_branch hbr
  · have hneg1 : sharedOwners = (-1#64) := by bv_solve
    subst hneg1
    sym_steps
    sym_ret
  · have hne : sharedOwners ≠ (-1#64) := by bv_solve
    simp only [hne, ↓reduceIte]
    sym_steps
    sym_ret

#derive_fn_specs sym "_ZNSt3__119__shared_weak_count4lockEv" from shared_weak_count_lock_atom_ok as shared_weak_count_lock_sym_ok

/-! ## 7. `__shared_weak_count::__release_weak()` -/

/-- AAPCS64 contract for single-threaded `__shared_weak_count::__release_weak()`:
    when `weakOwners ≠ 0#64`, decrements `__shared_weak_owners_` at `[x0, #16]` (`stackNeed := 0`);
    when `weakOwners = 0#64`, tail-calls virtual `__on_zero_shared_weak()` at vtable slot `4`
    (`[vtable, #32]`) transferring `[x0]` (`vptr`), `[x0, #16]` (`0#64`), and `extraPre x0`. -/
@[expose] def sharedWeakCountReleaseWeakSpec
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (weakOwners : BitVec 64)
    (onZeroWeakStack : Nat) (extraPre zeroWeakPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := if weakOwners = 0#64 then onZeroWeakStack else 0
  pre := fun rb =>
    ptsToU64 (rb.x0 + 16#64) .full weakOwners ∗
    (if weakOwners = 0#64 then ptsToU64 rb.x0 dqVptr vtablePtr ∗ extraPre rb.x0 else emp)
  post := fun rb _ =>
    if weakOwners = 0#64 then
      zeroWeakPost rb.x0
    else
      ptsToU64 (rb.x0 + 16#64) .full (weakOwners - 1#64)

#derive_abi_frames sharedWeakCountReleaseWeakSpec

/-- `std_1_shared_weak_count_release_weakAtom` satisfies `sharedWeakCountReleaseWeakSpec`,
    lifting any virtual-method contract for `__on_zero_shared_weak` at vtable slot `4`. -/
theorem shared_weak_count_release_weak_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (weakOwners : BitVec 64) (onZeroWeakStack : Nat)
    (extraPre zeroWeakPost : BitVec 64 → SepProp)
    (hvtable : vctx ⊢ CxxVtableAt vtablePtr .discarded slots)
    (hslot4 : 4 < slots.length)
    (honZeroWeak : AbiCallOk onExit (slots[4]'hslot4) vctx
      (cxxVoidThisMethodSpec onZeroWeakStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗ extraPre p)
        zeroWeakPost)) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_release_weakAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_release_weakAtom pl ∗ vctx)
      (sharedWeakCountReleaseWeakSpec vtablePtr dqVptr weakOwners onZeroWeakStack
        extraPre zeroWeakPost) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [sharedWeakCountReleaseWeakSpec]
  sym_steps
  sym_branch hbr
  · have hzero : weakOwners = 0#64 := beq_iff_eq.mp hbr
    subst hzero
    simp only [↓reduceIte]
    sep_apply (vctx_extract_vtable_slot hvtable hslot4)
    sym_steps to 0x1c
    have htail := AbiCallOk.mono_ctx (sepConj_elim_right
      (CodeAtomLoaded std_1_shared_weak_count_release_weakAtom pl) vctx) honZeroWeak
    sym_call htail
  · have hne : weakOwners ≠ 0#64 := beq_eq_false_iff_ne.mp hbr
    simp only [hne, ↓reduceIte]
    sym_steps
    sym_ret

#derive_fn_specs sym "_ZNSt3__119__shared_weak_count14__release_weakEv" from shared_weak_count_release_weak_atom_ok as shared_weak_count_release_weak_sym_ok

/-! ## 8a. `__shared_count::__release_shared()` -/

/-- AAPCS64 contract for single-threaded `__shared_count::__release_shared()`:
    decrements `__shared_owners_` at `[x0, #8]`; if the prior value was `0#64`, invokes virtual
    `__on_zero_shared()` at vtable slot `2` (`[vtable, #16]`) and returns `1#64` (`true`), else
    returns `0#64` (`false`). -/
@[expose] def sharedCountReleaseSharedSpec
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (sharedOwners : BitVec 64)
    (onZeroSharedStack : Nat) (extraPre zeroSharedPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := if sharedOwners = 0#64 then onZeroSharedStack + 32 else 32
  pre := fun rb =>
    ptsToU64 (rb.x0 + 8#64) .full sharedOwners ∗
    (if sharedOwners = 0#64 then ptsToU64 rb.x0 dqVptr vtablePtr ∗ extraPre rb.x0 else emp)
  post := fun rb rb' =>
    ⌜rb'.x0 = (if sharedOwners = 0#64 then 1#64 else 0#64)⌝ ∗
    (if sharedOwners = 0#64 then
      zeroSharedPost rb.x0
    else
      ptsToU64 (rb.x0 + 8#64) .full (sharedOwners - 1#64))

#derive_abi_frames sharedCountReleaseSharedSpec

/-- `std_1_shared_count_release_sharedAtom` satisfies `sharedCountReleaseSharedSpec`,
    lifting any virtual-method contract for `__on_zero_shared` at vtable slot `2`. -/
theorem shared_count_release_shared_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (sharedOwners : BitVec 64) (onZeroSharedStack : Nat)
    (extraPre zeroSharedPost : BitVec 64 → SepProp)
    (hvtable : vctx ⊢ CxxVtableAt vtablePtr .discarded slots)
    (hslot2 : 2 < slots.length)
    (honZeroShared : AbiCallOk onExit (slots[2]'hslot2) vctx
      (cxxVoidThisMethodSpec onZeroSharedStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
        zeroSharedPost)) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_count_release_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_count_release_sharedAtom pl ∗ vctx)
      (sharedCountReleaseSharedSpec vtablePtr dqVptr sharedOwners onZeroSharedStack
        extraPre zeroSharedPost) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [sharedCountReleaseSharedSpec]
  by_cases hzero : sharedOwners = 0#64
  · subst hzero
    simp only [↓reduceIte]
    sym_stack_alloc 32
    sep_apply (vctx_extract_vtable_slot hvtable hslot2)
    sym_steps to 0x24
    have hcall := AbiCallOk.mono_ctx (sepConj_elim_right
      (CodeAtomLoaded std_1_shared_count_release_sharedAtom pl) vctx) honZeroShared
    sym_call hcall
    sym_steps
    sym_stack_free
    sym_ret
  · simp only [hzero, ↓reduceIte]
    sym_stack_alloc 32
    sym_steps
    sym_branch hbr
    · sym_steps
      sym_stack_free
      sym_ret
    · exfalso
      exact hzero (bne_eq_false_iff_eq.mp hbr)

#derive_fn_specs sym "_ZNSt3__114__shared_count16__release_sharedEv" from shared_count_release_shared_atom_ok as shared_count_release_shared_sym_ok

/-! ## 8b. `__shared_weak_count::__release_shared()` -/

/-- AAPCS64 contract for single-threaded `__shared_weak_count::__release_shared()`:
    1. Decrements `__shared_owners_` at `[x0, #8]`; if the prior value was non-zero, returns.
    2. If the prior value was `0#64`, calls virtual `__on_zero_shared()` at vtable slot `2`
       (`[vtable, #16]`), leaving `[x0]` (`vptr`), `[x0, #16]` (`weakAfter`), and `afterSharedRes x0`.
    3. Inspects `__shared_weak_owners_` (`weakAfter`): if non-zero, decrements it and returns;
       if `0#64`, frees the 32-byte frame and tail-calls virtual `__on_zero_shared_weak()` at
       vtable slot `4` (`[vtable, #32]`). -/
@[expose] def sharedWeakCountReleaseSharedSpec
    (vtablePtr : BitVec 64) (dqVptr : Dfrac)
    (sharedOwners weakAfter : BitVec 64)
    (onZeroSharedStack onZeroWeakStack : Nat)
    (extraPre afterSharedRes zeroWeakPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed :=
    if sharedOwners = 0#64 then
      if weakAfter = 0#64 then Nat.max (onZeroSharedStack + 32) onZeroWeakStack
      else onZeroSharedStack + 32
    else 32
  pre := fun rb =>
    ptsToU64 (rb.x0 + 8#64) .full sharedOwners ∗
    (if sharedOwners = 0#64 then ptsToU64 rb.x0 dqVptr vtablePtr ∗ extraPre rb.x0 else emp)
  post := fun rb _ =>
    if sharedOwners = 0#64 then
      if weakAfter = 0#64 then zeroWeakPost rb.x0
      else ptsToU64 rb.x0 dqVptr vtablePtr ∗
        ptsToU64 (rb.x0 + 16#64) .full (weakAfter - 1#64) ∗ afterSharedRes rb.x0
    else ptsToU64 (rb.x0 + 8#64) .full (sharedOwners - 1#64)

#derive_abi_frames sharedWeakCountReleaseSharedSpec

/-- `std_1_shared_weak_count_release_sharedAtom` satisfies `sharedWeakCountReleaseSharedSpec`,
    lifting virtual-method contracts for `__on_zero_shared` (slot `2`) and
    `__on_zero_shared_weak` (slot `4`). -/
theorem shared_weak_count_release_shared_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (sharedOwners weakAfter : BitVec 64)
    (onZeroSharedStack onZeroWeakStack : Nat)
    (extraPre afterSharedRes zeroWeakPost : BitVec 64 → SepProp)
    (hvtable : vctx ⊢ CxxVtableAt vtablePtr .discarded slots)
    (hslot2 : 2 < slots.length)
    (hslot4 : 4 < slots.length)
    (honZeroShared : AbiCallOk onExit (slots[2]'hslot2) vctx
      (cxxVoidThisMethodSpec onZeroSharedStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full weakAfter ∗
          afterSharedRes p)))
    (honZeroWeak : AbiCallOk onExit (slots[4]'hslot4) vctx
      (cxxVoidThisMethodSpec onZeroWeakStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗
          afterSharedRes p)
        zeroWeakPost)) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗ vctx)
      (sharedWeakCountReleaseSharedSpec vtablePtr dqVptr sharedOwners weakAfter
        onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [sharedWeakCountReleaseSharedSpec]
  by_cases hzero : sharedOwners = 0#64
  · subst hzero
    simp only [↓reduceIte]
    have hcallShared := AbiCallOk.mono_ctx (sepConj_elim_right
      (CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl) vctx) honZeroShared
    by_cases hweak : weakAfter = 0#64
    · subst hweak
      simp only [↓reduceIte]
      sym_stack_alloc 32
      sep_apply (vctx_extract_vtable_slot hvtable hslot2)
      sym_steps to 0x28
      sym_call hcallShared
      sep_apply (vctx_extract_vtable_slot hvtable hslot4)
      sym_steps to 0x5c
      sym_stack_free
      have htailWeak := AbiCallOk.mono_ctx (sepConj_elim_right
        (CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl) vctx) honZeroWeak
      sym_call htailWeak
    · simp only [hweak, ↓reduceIte]
      sym_stack_alloc 32
      sep_apply (vctx_extract_vtable_slot hvtable hslot2)
      sym_steps to 0x28
      sym_call hcallShared
      sym_steps
      sym_branch hbrw
      · exfalso
        exact hweak (beq_iff_eq.mp hbrw)
      · sym_steps
        sym_stack_free
        sym_ret
  · simp only [hzero, ↓reduceIte]
    sym_stack_alloc 32
    sym_steps
    sym_branch hbr
    · sym_steps
      sym_stack_free
      sym_ret
    · exfalso
      exact hzero (bne_eq_false_iff_eq.mp hbr)

#derive_fn_specs sym "_ZNSt3__119__shared_weak_count16__release_sharedEv" from shared_weak_count_release_shared_atom_ok as shared_weak_count_release_shared_sym_ok

/-! ## 9. `std::__1::align(size_t alignment, size_t size, void*& ptr, size_t& space)` -/

/-- Pure success predicate of LLVM `libc++`'s `std::__1::align(alignment, size, ptr, space)`:
    `true` iff `size ≤u space` and the alignment advance `aligned - ptr ≤u space - size`. -/
@[expose] def cxxAlignOk (alignment size ptr space : BitVec 64) : Bool :=
  let aligned := (ptr + alignment - 1#64) &&& (0#64 - alignment)
  !(space.ult size) && !((space - size).ult (aligned - ptr))

/-- AAPCS64 contract for `std::__1::align(alignment, size, void*& ptr, size_t& space)`
    (`stackNeed := 0`): returns `aligned` and updates `*(&ptr)` and `*(&space)` when
    `cxxAlignOk` holds, or returns `0#64` leaving `*(&ptr)` and `*(&space)` unchanged. -/
@[expose] def stdAlignSpec (ptr space : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU64 rb.x2 .full ptr ∗ ptsToU64 rb.x3 .full space
  post := fun rb rb' =>
    let aligned := (ptr + rb.x0 - 1#64) &&& (0#64 - rb.x0)
    let ok := cxxAlignOk rb.x0 rb.x1 ptr space
    ⌜rb'.x0 = (if ok then aligned else 0#64)⌝ ∗
    ptsToU64 rb.x2 .full (if ok then aligned else ptr) ∗
    ptsToU64 rb.x3 .full (if ok then space - (aligned - ptr) else space)

#derive_abi_frames stdAlignSpec

/-- `std_1_alignAtom` satisfies `stdAlignSpec`. -/
theorem std_align_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr space : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_alignAtom.id)
      (CodeAtomLoaded std_1_alignAtom pl)
      (stdAlignSpec ptr space) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stdAlignSpec]
  sym_steps
  sym_branch hge
  · have hnotlt : space.ult rb0.x1 = false := by bv_solve
    sym_steps
    sym_branch hle
    · have hok : cxxAlignOk rb0.x0 rb0.x1 ptr space = true := by
        dsimp only [cxxAlignOk]
        have h2 : (space - rb0.x1).ult
            (((ptr + rb0.x0 - 1#64) &&& (0#64 - rb0.x0)) - ptr) = false := by bv_solve
        simp only [hnotlt, h2, Bool.not_false, Bool.and_self]
      simp only [hok, ↓reduceIte]
      sym_steps
      sym_ret
    · have hok : cxxAlignOk rb0.x0 rb0.x1 ptr space = false := by
        dsimp only [cxxAlignOk]
        have h2 : (space - rb0.x1).ult
            (((ptr + rb0.x0 - 1#64) &&& (0#64 - rb0.x0)) - ptr) = true := by bv_solve
        simp only [hnotlt, h2, Bool.not_true, Bool.and_false]
      simp only [hok]
      sym_steps
      sym_ret
  · have hok : cxxAlignOk rb0.x0 rb0.x1 ptr space = false := by
      dsimp only [cxxAlignOk]
      have h1 : space.ult rb0.x1 = true := by bv_solve
      simp only [h1, Bool.not_true, Bool.false_and]
    simp only [hok]
    sym_steps
    sym_ret

#derive_fn_specs sym "_ZNSt3__15alignEmmRPvRm" from std_align_atom_ok as std_align_sym_ok

/-! ## `CxxSharedWeakCountAt` Convenience Lifting Lemmas -/

/-- Lift `__shared_weak_count::__add_shared()` over a full `CxxSharedWeakCountAt` control block. -/
theorem shared_weak_count_add_shared_ctrl_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (vtablePtr : BitVec 64) (slots : List (BitVec 64))
    (sharedOwners weakOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_add_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_add_sharedAtom pl)
      { stackNeed := 0
        pre := fun rb => CxxSharedWeakCountAt rb.x0 vtablePtr slots sharedOwners weakOwners
        post := fun rb _ =>
          CxxSharedWeakCountAt rb.x0 vtablePtr slots (sharedOwners + 1#64) weakOwners } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [CxxSharedWeakCountAt]
  sym_steps
  sym_ret
  exact ⟨hpure.1, hpure.2.1, by omega⟩

/-- Lift `__shared_weak_count::__add_weak()` over a full `CxxSharedWeakCountAt` control block. -/
theorem shared_weak_count_add_weak_ctrl_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (vtablePtr : BitVec 64) (slots : List (BitVec 64))
    (sharedOwners weakOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_add_weakAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_add_weakAtom pl)
      { stackNeed := 0
        pre := fun rb => CxxSharedWeakCountAt rb.x0 vtablePtr slots sharedOwners weakOwners
        post := fun rb _ =>
          CxxSharedWeakCountAt rb.x0 vtablePtr slots sharedOwners (weakOwners + 1#64) } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [CxxSharedWeakCountAt]
  sym_steps
  sym_ret
  exact ⟨hpure.1, hpure.2.1, by omega⟩

end VerifiedLibraries.Libcxx

end
