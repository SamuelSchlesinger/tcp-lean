/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.StdoutPure
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Sync.Once
public import VerifiedLibraries.RustStd.Proofs.Io.UnixStdout
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLock
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutInit
public import VerifiedLibraries.RustStd.Proofs.Rt.Cleanup

/-!
# `Stdout` Cleanup `OnceLock` & `LineWriter<StdoutRaw>` Drop Glue (`Io.StdoutCleanup`)

Verifies the 4 `std::rt::cleanup` `STDOUT` helper atoms and aligns directly with
`onceLockStdoutCleanupInitSpec` and `dropGlueLineWriterStdoutSpec` in `Rt.Cleanup`:
1. `cleanup` `OnceLock` closure (`...7cleanup0E0zE0E0BcAtom`, 64 B)
2. `cleanup` `OnceLock` `FnOnce::call_once` vtable shim (`...7cleanup0E0zE0E0...vtableBhAtom`, 64 B)
3. `OnceLock<Stdout>::initialize` (`cleanup`, `onceLockStdoutCleanupInitAtomId`, 100 B)
4. `core::ptr::drop_glue<LineWriter<StdoutRaw>>` (`dropGlueLineWriterStdoutAtomId`, 156 B)
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

attribute [local simp]
  outlinedFunction72Spec_frameX16 outlinedFunction72Spec_frameX30
  onceClosureSpec_frameX16 onceClosureSpec_frameX30
  onceCallIncompleteSpec_frameX16 onceCallIncompleteSpec_frameX30
  bufWriterFlushBufSpec_frameX16 bufWriterFlushBufSpec_frameX30
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30

abbrev stdoutCleanupInitializeAtom : CodeAtom :=
  rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_7cleanup0E0zEB7Atom

abbrev stdoutCleanupClosureAtom : CodeAtom :=
  rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB30_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3H_7cleanup0E0zE0E0BcAtom

abbrev stdoutCleanupVtableShimAtom : CodeAtom :=
  rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockINtNtBf_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtBh_2io8buffered10linewriter10LineWriterNtNtB35_5stdio9StdoutRawEEEE10initializeNCINvB1f_11get_or_initNCNvB3M_7cleanup0E0zE0E0INtNtNtB2t_3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom

abbrev stdoutCleanupVtableDataAtom : ObjDataAtom :=
  lanon_1699e6c0cf99637dfdb5a66151c647f0_6Atom

abbrev dropGlueLineWriterStdoutAtom : CodeAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std2io8buffered10linewriter10LineWriterNtNtBH_5stdio9StdoutRawEEBJAtom

/-! ## 1. Dummy-Initialized `STDOUT` Payload & Vtable Slots -/

/-- Dummy 56-byte `STDOUT` payload `[+0..+56)` written by `rt::cleanup` when `STDOUT` was never
    used (`cap = 0`, `ptr = 1#64`, `len = 0`, `need_flush = 0`, zero lock/owner/borrow). -/
def StdoutPayloadDummy (pl : LinkPlacement) : SepProp :=
  let base := stdoutGlobalAddr pl
  ptsTo base .full (List.replicate 32 0#8) ∗
  ptsToU64 (base + 32#64) .full 1#64 ∗
  ptsToU64 (base + 40#64) .full 0#64 ∗
  ptsToU8 (base + 48#64) .full 0#8 ∗
  ptsTo (base + 49#64) .full (List.replicate 7 0#8)

/-- `.data.rel.ro` vtable slot `+0x18` (`FnOnce::call_once`) for `cleanup` `OnceLock` closure. -/
theorem stdoutCleanupVtable_fnOnce_slot (pl : LinkPlacement) :
    RODataAtomLoaded stdoutCleanupVtableDataAtom pl ⊢
      ptsToU64 (pl.atomAddr stdoutCleanupVtableDataAtom.id + 0x18#64) .discarded
        (pl.atomAddr stdoutCleanupVtableShimAtom.id) :=
  roDataAtomLoaded_abs64_slot (atom := stdoutCleanupVtableDataAtom) (pl := pl) (off := 0x18)

/-- `.data.rel.ro` vtable slot `+0x20` (`FnMut::call_mut`) for `cleanup` `OnceLock` closure. -/
theorem stdoutCleanupVtable_fnMut_slot (pl : LinkPlacement) :
    RODataAtomLoaded stdoutCleanupVtableDataAtom pl ⊢
      ptsToU64 (pl.atomAddr stdoutCleanupVtableDataAtom.id + 0x20#64) .discarded
        (pl.atomAddr stdoutCleanupClosureAtom.id) :=
  roDataAtomLoaded_abs64_slot (atom := stdoutCleanupVtableDataAtom) (pl := pl) (off := 0x20)

/-! ## 2. `cleanup` `Once::call_once_force` Closure & Vtable Shim -/

def stdoutCleanupClosurePre (pl : LinkPlacement) (closurePtr envPtr flagPtr : BitVec 64) : SepProp :=
  let base := stdoutGlobalAddr pl
  ⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
    envPtr.toNat % 8 = 0 ∧ envPtr.toNat + 16 ≤ 2 ^ 64 ∧
    flagPtr ≠ 0#64 ∧
    base.toNat % 8 = 0 ∧ base.toNat + 64 ≤ 2 ^ 48⌝ ∗
  ptsToU64 closurePtr .full envPtr ∗
  ptsToU64 envPtr .full flagPtr ∗
  ptsToU64 (envPtr + 8#64) .full base ∗
  ptsToU8 flagPtr .full 0#8 ∗
  StdoutPayloadZero pl

def stdoutCleanupClosurePost (pl : LinkPlacement) (closurePtr envPtr flagPtr : BitVec 64) : SepProp :=
  ptsToU64 closurePtr .full envPtr ∗
  ptsToU64 envPtr .full 0#64 ∗
  ptsToU64 (envPtr + 8#64) .full (stdoutGlobalAddr pl) ∗
  ptsToU8 flagPtr .full 1#8 ∗
  StdoutPayloadDummy pl

private theorem merge_zero32 (base : BitVec 64) :
    (ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8)) =
      ptsTo base .full (List.replicate 32 0#8) := by
  have heq : List.replicate 32 (0#8 : BitVec 8) =
      List.replicate 16 0#8 ++ List.replicate 16 0#8 := by decide
  rw [heq, ptsTo_append (by decide)]
  rfl

private theorem split_u64_pair_clean (addr off1 off2 v1 v2 : BitVec 64)
    (heq : off1 + 8#64 = off2) :
    ptsTo (addr + off1) .full (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 (addr + off1) .full v1 ∗ ptsToU64 (addr + off2) .full v2) := by
  have hbnd : (leBytes64 v1).length + (leBytes64 v2).length ≤ 2 ^ 64 := by
    simp only [length_leBytes64]; decide
  rw [ptsTo_append hbnd]
  have hlen : BitVec.ofNat 64 (leBytes64 v1).length = 8#64 := rfl
  rw [hlen, BitVec.add_assoc, heq]; rfl

private theorem merge_env_pair (envPtr v1 v2 : BitVec 64) :
    (ptsToU64 envPtr .full v1 ∗ ptsToU64 (envPtr + 8#64) .full v2) =
      ptsTo envPtr .full (leBytes64 v1 ++ leBytes64 v2) := by
  have hbnd : (leBytes64 v1).length + (leBytes64 v2).length ≤ 2 ^ 64 := by
    simp only [length_leBytes64]; decide
  rw [ptsTo_append hbnd]
  rfl

theorem stdout_cleanup_closure_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (closurePtr envPtr flagPtr : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutCleanupClosureAtom pl) :
    AbiCallOk onExit (pl.atomAddr stdoutCleanupClosureAtom.id) ctx
      (onceClosureSpec closurePtr 0
        (stdoutCleanupClosurePre pl closurePtr envPtr flagPtr)
        (stdoutCleanupClosurePost pl closurePtr envPtr flagPtr)) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [onceClosureSpec, stdoutCleanupClosurePre, stdoutCleanupClosurePost,
    StdoutPayloadZero, StdoutPayloadDummy]
  apply Reaches.assert_pure (φ := rb.x0 = closurePtr) (by sep_frame); intro hx0
  apply Reaches.assert_pure
    (φ := closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
      envPtr.toNat % 8 = 0 ∧ envPtr.toNat + 16 ≤ 2 ^ 64 ∧
      flagPtr ≠ 0#64 ∧
      (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48)
    (by sep_frame)
  rintro ⟨hcl_al, hcl_bnd, henv_al, henv_bnd, hflag_ne, hbase_al, hbase_bnd⟩
  subst hx0
  refine Reaches.mono_pre
    (P' := ptsTo (stdoutGlobalAddr pl) .full (List.replicate 32 0#8) ∗
      ptsTo envPtr .full (leBytes64 flagPtr ++ leBytes64 (stdoutGlobalAddr pl)) ∗ ?_)
    (by rw [← merge_zero32, ← merge_env_pair]; sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  rw [← merge_env_pair envPtr flagPtr (stdoutGlobalAddr pl)]
  sym_steps 1
  sym_branch hcbz_flag
  · exfalso; exact hflag_ne (eq_of_beq hcbz_flag)
  · sym_steps
    have hzero32 : leBytes128 0#128 ++ leBytes128 0#128 = List.replicate 32 0#8 := by decide
    rw [hzero32, split_u64_pair_clean (stdoutGlobalAddr pl) 32#64 40#64 _ _ rfl]
    sym_ret

theorem stdout_cleanup_vtable_shim_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (closurePtr envPtr flagPtr : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutCleanupVtableShimAtom pl) :
    AbiCallOk onExit (pl.atomAddr stdoutCleanupVtableShimAtom.id) ctx
      (onceClosureSpec closurePtr 0
        (stdoutCleanupClosurePre pl closurePtr envPtr flagPtr)
        (stdoutCleanupClosurePost pl closurePtr envPtr flagPtr)) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [onceClosureSpec, stdoutCleanupClosurePre, stdoutCleanupClosurePost,
    StdoutPayloadZero, StdoutPayloadDummy]
  apply Reaches.assert_pure (φ := rb.x0 = closurePtr) (by sep_frame); intro hx0
  apply Reaches.assert_pure
    (φ := closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
      envPtr.toNat % 8 = 0 ∧ envPtr.toNat + 16 ≤ 2 ^ 64 ∧
      flagPtr ≠ 0#64 ∧
      (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48)
    (by sep_frame)
  rintro ⟨hcl_al, hcl_bnd, henv_al, henv_bnd, hflag_ne, hbase_al, hbase_bnd⟩
  subst hx0
  refine Reaches.mono_pre
    (P' := ptsTo (stdoutGlobalAddr pl) .full (List.replicate 32 0#8) ∗
      ptsTo envPtr .full (leBytes64 flagPtr ++ leBytes64 (stdoutGlobalAddr pl)) ∗ ?_)
    (by rw [← merge_zero32, ← merge_env_pair]; sep_frame; exact Entails.rfl) ?_
  sym_steps 2
  rw [← merge_env_pair envPtr flagPtr (stdoutGlobalAddr pl)]
  sym_steps 1
  sym_branch hcbz_flag
  · exfalso; exact hflag_ne (eq_of_beq hcbz_flag)
  · sym_steps
    have hzero32 : leBytes128 0#128 ++ leBytes128 0#128 = List.replicate 32 0#8 := by decide
    rw [hzero32, split_u64_pair_clean (stdoutGlobalAddr pl) 32#64 40#64 _ _ rfl]
    sym_ret

/-! ## 3. `OnceLock<Stdout>::initialize` (`cleanup`, `onceLockStdoutCleanupInitAtomId`) -/

/-- Fast-path contract for `OnceLock<Stdout>::initialize` (`cleanup`) when `STDOUT` is already
    initialized (`Once.state = 0#32` at `+56`): leaves `[flagPtr]` and `STDOUT` untouched. -/
def stdoutCleanupInitializeCompleteSpec (pl : LinkPlacement) (dqOnce : Dfrac) : AbiSpec where
  stackNeed := 0
  pre := fun _ =>
    ⌜(stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48⌝ ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32
  post := fun _ _ =>
    ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32

#derive_abi_frames stdoutCleanupInitializeCompleteSpec

theorem stdout_cleanup_initialize_complete_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (dqOnce : Dfrac)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutCleanupInitializeAtom pl) :
    AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) ctx
      (stdoutCleanupInitializeCompleteSpec pl dqOnce) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [stdoutCleanupInitializeCompleteSpec]
  apply Reaches.assert_pure
    (φ := (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48)
    (by sep_frame)
  rintro ⟨hbase_al, hbase_bnd⟩
  have honce_al := stdoutGlobal_once_align hbase_al hbase_bnd
  sym_steps 1
  rw [resolve_stdoutGlobal56 pl]
  sym_steps
  sym_ret

private def StdoutCleanupVtabSlot (pl : LinkPlacement) : SepProp :=
  ptsToU64 (pl.atomAddr stdoutCleanupVtableDataAtom.id + 0x20#64) .discarded
    (pl.atomAddr stdoutCleanupClosureAtom.id)

private theorem sp_sub64_bounds {sp : BitVec 64}
    (hsp : sp.toNat % 16 = 0) (hbnd : 64 ≤ sp.toNat) :
    (sp - 64#64 + 8#64).toNat % 8 = 0 ∧
      (sp - 64#64 + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
      (sp - 64#64 + 32#64).toNat % 8 = 0 ∧
      (sp - 64#64 + 32#64).toNat + 8 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 64 ≤ sp.toNat; omega))]
    rfl
  have hadd8 : (sp - 64#64 + 8#64).toNat = sp.toNat - 56 := by
    rw [BitVec.toNat_add, hsub, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hadd32 : (sp - 64#64 + 32#64).toNat = sp.toNat - 32 := by
    rw [BitVec.toNat_add, hsub, show (32#64 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem cleanup_reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C R : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  have heq : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) := by ac_rfl
  rw [heq]
  exact Reaches.pure_left h

/-- Discharges `Rt.Cleanup`'s exact `onceLockStdoutCleanupInitSpec` (`initStack = 160`) when
    `STDOUT` is uninitialized (`Once.state = 3#32`). -/
theorem stdout_cleanup_initialize_incomplete_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hbase_al : (stdoutGlobalAddr pl).toNat % 8 = 0)
    (hbase_bnd : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48)
    (hnonnull : ∀ {pc : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp},
      Reaches onExit pc (ptsToU8 0#64 .full 0#8 ∗ R) post)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutCleanupInitializeAtom pl)
    (hcode_clos : ctx ⊢ CodeAtomLoaded stdoutCleanupClosureAtom pl)
    (hcode_out72 : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_72Atom pl)
    (hcode_once :
      ctx ⊢ CodeAtomLoaded
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl)
    (hcode_cas : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl)
    (hcode_swp : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl)
    (hvtab : ctx ⊢ RODataAtomLoaded stdoutCleanupVtableDataAtom pl)
    (hsym_once :
      pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call" =
        pl.atomAddr
          rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id)
    (hsym_cas : pl.symAddr "__aarch64_cas4_acq" = pl.atomAddr aarch64_cas4_acqAtom.id)
    (hsym_swp : pl.symAddr "__aarch64_swp4_rel" = pl.atomAddr aarch64_swp4_relAtom.id)
    (hven_out72 : pl.veneerAt stdoutCleanupInitializeAtom.id 0x40 = none)
    (hven_once : pl.veneerAt stdoutCleanupInitializeAtom.id 0x54 = none)
    (hven_once_cas1 :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x60 = none)
    (hven_once_cas2 :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x1f4 = none)
    (hven_once_swp :
      pl.veneerAt
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x124 = none) :
    AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) ctx
      (onceLockStdoutCleanupInitSpec pl 160
        (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          StdoutPayloadZero pl)
        (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          StdoutPayloadDummy pl)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [onceLockStdoutCleanupInitSpec]
  by_cases hflag_ne : rb.x0 = 0#64
  · rw [hflag_ne]
    exact Reaches.mono_pre (P' := ptsToU8 0#64 .full 0#8 ∗ ?_)
      (by sep_frame; exact Entails.rfl) hnonnull
  · have hvtab_fn : ctx ⊢ StdoutCleanupVtabSlot pl :=
      Entails.trans hvtab (stdoutCleanupVtable_fnMut_slot pl)
    have hctx_dup : ctx ⊢ ctx ∗ StdoutCleanupVtabSlot pl :=
      Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (sepConj_mono_right _ hvtab_fn)
    refine Reaches.mono_pre (P' :=
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp 160 ∗
          ptsToU8 rb.x0 .full 0#8 ∗
          ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          StdoutCleanupVtabSlot pl ∗
          StdoutPayloadZero pl)
      (Entails.trans (sepConj_mono_left _ hctx_dup) (by sep_cancel)) ?_
    have honce_al := stdoutGlobal_once_align hbase_al hbase_bnd
    sym_steps 1
    rw [resolve_stdoutGlobal56 pl]
    sym_steps 2
    sym_stack_alloc 64
    have ⟨henv_al, henv_16, hcl_al, hcl_8⟩ := sp_sub64_bounds hsp hsp_bound
    sym_steps
    have hout72 := AbiCallOk.mono_ctx hcode_out72 (outlined_function_72_atom_ok onExit pl)
    sym_call hout72
    have hcs72 := ‹CalleeSavedPreserved _ rb_ret›
    have hrb72 : rb_ret = { rb_ret with sp := rb.sp - 64#64, x29 := rb.sp - 64#64 + 48#64 } := by
      cases rb_ret; cases hcs72; subst_vars; rfl
    conv => arg 3; rw [hrb72]
    refine cleanup_reaches_pure_4th fun ⟨_, _, _, hx3_eq, _, _, _, _, hx8_eq, hx9_eq, _, _⟩ => ?_
    dsimp only at hx3_eq hx8_eq hx9_eq
    try rw [resolve_stdoutGlobal0 pl] at hx8_eq
    sym_steps
    rw [hx3_eq, hx8_eq, hx9_eq]
    rw [split_u64_pair_clean (rb.sp - 64#64) 8#64 16#64 _ _ rfl]
    have hsub16 : rb.sp - 64#64 + 48#64 - 16#64 = rb.sp - 64#64 + 32#64 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have h24_8 : rb.sp - 64#64 + 24#64 + 8#64 = rb.sp - 64#64 + 32#64 := by
      rw [BitVec.add_assoc]; rfl
    have h32_8 : rb.sp - 64#64 + 32#64 + 8#64 = rb.sp - 64#64 + 40#64 := by
      rw [BitVec.add_assoc]; rfl
    simp only [hsub16, h24_8, h32_8]
    have hclos_ok := stdout_cleanup_closure_atom_ok (onExit := onExit)
      (rb.sp - 64#64 + 32#64) (rb.sp - 64#64 + 8#64) rb.x0 hcode_clos
    have honce_ok := once_call_incomplete_builtins_sym_ok
      (stdoutGlobalAddr pl + 56#64) (rb.sp - 64#64 + 32#64)
      (pl.atomAddr stdoutCleanupVtableDataAtom.id)
      (pl.atomAddr stdoutCleanupClosureAtom.id) dqLse .discarded lseFlag 0
      (stdoutCleanupClosurePre pl (rb.sp - 64#64 + 32#64) (rb.sp - 64#64 + 8#64) rb.x0)
      (stdoutCleanupClosurePost pl (rb.sp - 64#64 + 32#64) (rb.sp - 64#64 + 8#64) rb.x0)
      hsym_once hsym_cas hsym_swp hcode_once hcode_cas hcode_swp
      hven_once_cas1 hven_once_cas2 hven_once_swp hclos_ok
    dsimp only [StdoutCleanupVtabSlot]
    have h8_8 : (rb.sp - 64#64 + 8#64) + 8#64 = rb.sp - 64#64 + 16#64 := by
      rw [BitVec.add_assoc]; rfl
    refine Reaches.mono_pre
      (P' := stdoutCleanupClosurePre pl (rb.sp - 64#64 + 32#64) (rb.sp - 64#64 + 8#64) rb.x0 ∗ ?_)
      (by
        dsimp only [stdoutCleanupClosurePre, ptsToU64, stdoutGlobalAddr]
        rw [h8_8]
        refine Entails.trans ?_ (sepConj_mono
          (pure_sepConj_intro_left ⟨hcl_al, hcl_8, henv_al, henv_16, hflag_ne, hbase_al, hbase_bnd⟩ Entails.rfl)
          Entails.rfl)
        sep_frame; exact Entails.rfl) ?_
    have hcode_ext :
        ctx ∗ ptsToU64 (pl.atomAddr stdoutCleanupVtableDataAtom.id + 32#64) .discarded
            (pl.atomAddr stdoutCleanupClosureAtom.id) ⊢
          CodeAtomLoaded stdoutCleanupInitializeAtom pl :=
      Entails.trans (by sep_cancel) hcode
    sym_call honce_ok
    dsimp only [stdoutCleanupClosurePost]
    sym_steps
    sym_stack_free
    sym_ret

/-! ## 4. `core::ptr::drop_glue<LineWriter<StdoutRaw>>` (`dropGlueLineWriterStdoutAtomId`) -/

private theorem bwFields_pad7_to_uninit32 (bwPtr cap bufPtr : BitVec 64) :
    (bufWriterStdoutFields bwPtr cap bufPtr 0 ∗
      ptsTo (bwPtr + 25#64) .full (List.replicate 7 0#8)) ⊢
      |==> ptsToUninit bwPtr 32 := by
  unfold bufWriterStdoutFields ptsToU64 ptsToU8
  let bs32 := leBytes64 cap ++ (leBytes64 bufPtr ++ (leBytes64 0#64 ++ ([0#8] ++ List.replicate 7 0#8)))
  have h1 : (leBytes64 cap).length = 8 := rfl
  have h2 : (leBytes64 bufPtr).length = 8 := rfl
  have h3 : (leBytes64 0#64 ++ ([0#8] ++ List.replicate 7 0#8)).length = 16 := rfl
  have hb1 : (leBytes64 cap).length + (leBytes64 bufPtr ++ (leBytes64 0#64 ++ ([0#8] ++ List.replicate 7 0#8))).length ≤ 2 ^ 64 := by
    rw [List.length_append, h1, h2, h3]; decide
  have hb2 : (leBytes64 bufPtr).length + (leBytes64 0#64 ++ ([0#8] ++ List.replicate 7 0#8)).length ≤ 2 ^ 64 := by
    rw [h2, h3]; decide
  have hlen : bs32.length = 32 := by
    dsimp only [bs32]; rw [List.length_append, List.length_append, h1, h2, h3]
  have hmerge :
      ptsTo bwPtr .full bs32 =
        ((ptsTo bwPtr .full (leBytes64 cap) ∗
          ptsTo (bwPtr + 0x8#64) .full (leBytes64 bufPtr) ∗
          ptsTo (bwPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 0)) ∗
          ptsTo (bwPtr + 0x18#64) .full [0#8]) ∗
          ptsTo (bwPtr + 25#64) .full (List.replicate 7 0#8)) := by
    dsimp only [bs32]
    rw [ptsTo_append hb1, ptsTo_append hb2,
        ptsTo_append (by decide), ptsTo_append (by decide)]
    simp only [BitVec.add_assoc]
    ac_rfl
  refine Entails.trans (Entails.of_eq hmerge.symm) ?_
  rw [← hlen]
  exact ptsTo_uninit_of_full bwPtr bs32

/-- Discharges `Rt.Cleanup`'s exact `dropGlueLineWriterStdoutSpec` for initialized `STDOUT`,
    flushing any remaining `bufBytes` via `buf_writer_flush_buf_atom_ok`, freeing the 1024-byte
    heap buffer via `rdl_dealloc_block_sym_ok`, and returning `ptsToUninit (STDOUT + 24) 32`. -/
theorem drop_glue_line_writer_stdout_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (physAvail slotsAvail : Nat)
    (bufBytes outBytes : List (BitVec 8))
    (hbase_al : (stdoutGlobalAddr pl).toNat % 8 = 0)
    (hbase_bnd : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueLineWriterStdoutAtom pl)
    (hcode_flush : ctx ⊢ CodeAtomLoaded
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom pl)
    (hcode_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hsym_dealloc :
      pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" =
        pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc")
    (hsym_rdl_dealloc :
      pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc" =
        pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
    (hven_flush : pl.veneerAt dropGlueLineWriterStdoutAtom.id 0x20 = none)
    (hven_dealloc : pl.veneerAt dropGlueLineWriterStdoutAtom.id 0x68 = none)
    (hven_rdl_dealloc : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none)
    (hven_write : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0x64 = none)
    (hven_memmove : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0xfc = none)
    (hwrite : AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec .full bufBytes outBytes))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full [] [])) :
    AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) ctx
      (dropGlueLineWriterStdoutSpec pl (48 + Nat.max 144 m.freeStackNeed)
        (StdoutLineWriterReady pl m bufBytes ∗
          m.Heap physAvail slotsAvail ∗
          stdoutStream outBytes)
        (m.Heap physAvail slotsAvail ∗
          stdoutStream (outBytes ++ bufBytes))) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [dropGlueLineWriterStdoutSpec]
  apply Reaches.assert_pure (φ := rb.x0 = stdoutGlobalAddr pl + 24#64) (by sep_frame); intro hx0
  conv =>
    arg 3
    dsimp only [StdoutLineWriterReady]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun bufPtr => ?_
  apply Reaches.assert_pure
    (φ := bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧
      Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes)
    (by sep_frame)
  rintro ⟨hbuf_ne, _hbuf_al, _hbuf_va, hbuf_64, hinv⟩
  have hlt24 : (stdoutGlobalAddr pl).toNat + 24 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by omega) hbase_bnd
  have hadd24 : (stdoutGlobalAddr pl + 24#64).toNat = (stdoutGlobalAddr pl).toNat + 24 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt hlt24]
  have hbw_al : (stdoutGlobalAddr pl + 24#64).toNat % 8 = 0 := by omega
  have hbw_25 : (stdoutGlobalAddr pl + 24#64).toNat + 25 ≤ 2 ^ 64 :=
    Nat.le_trans (by omega) hbase_bnd
  have hbuf_len : bufBytes.length ≤ 1024 := hinv.1
  have hbuf_cap64 : bufPtr.toNat + 1024 ≤ 2 ^ 64 := hbuf_64
  have hcap_err : 1024 < syscallErrThreshold.toNat := by decide
  sym_stack_alloc 48
  rw [show 48 + Nat.max 144 m.freeStackNeed - 48 = Nat.max 144 m.freeStackNeed by omega]
  dsimp only [bufWriterStdoutFields]
  sym_steps 3
  rw [hx0]
  sym_steps
  refine Reaches.mono_pre
    (P' := bufWriterStdoutFields (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr bufBytes.length ∗ ?_)
    (by dsimp only [bufWriterStdoutFields]; sep_frame; exact Entails.rfl) ?_
  have hflush := buf_writer_flush_buf_atom_ok
    (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr bufBytes outBytes
    hcode_flush hven_write hven_memmove hwrite hmemmove
  sym_call hflush
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_fl
  rw [hx0_fl]
  dsimp only [bufWriterStdoutFields]
  sym_steps
  have hctx_rdl : ctx ⊢ rdlDeallocCtx pl m :=
    Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (sepConj_mono hcode_dealloc hm_ctx)
  have hdealloc0 := AbiCallOk.mono_ctx hctx_rdl
    (rdl_dealloc_block_sym_ok m bufPtr 1024 physAvail slotsAvail hsym_rdl_dealloc hven_rdl_dealloc)
  rw [← hsym_dealloc] at hdealloc0
  dsimp only [Pure.STDOUT_BUF_CAP]
  sym_call hdealloc0
  have hrefund : Mallocng.Pure.freePhysRefund 1024 = 0 := by decide
  rw [hrefund, Nat.add_zero]
  sym_steps
  sym_stack_free
  rw [show Nat.max 144 m.freeStackNeed + 48 = 48 + Nat.max 144 m.freeStackNeed by omega]
  have h49 : stdoutGlobalAddr pl + 49#64 = (stdoutGlobalAddr pl + 24#64) + 25#64 := by
    simp only [BitVec.add_assoc]; rfl
  rw [h49]
  have huninit := bwFields_pad7_to_uninit32 (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr
  dsimp only [bufWriterStdoutFields] at huninit
  apply Reaches.bupd_left
    (Q := ptsToUninit (stdoutGlobalAddr pl + 24#64) 32 ∗
      (ctx ∗ regsOwn _ ∗ StackBelow rb.sp (48 + Nat.max 144 m.freeStackNeed) ∗
        m.Heap physAvail slotsAvail ∗ stdoutStream (outBytes ++ bufBytes)))
  · refine Entails.trans ?_ (Entails.trans (sepConj_mono huninit Entails.rfl) (bupd_frame_r _ _))
    sep_cancel
  · sym_ret

end VerifiedLibraries.RustStd

end
