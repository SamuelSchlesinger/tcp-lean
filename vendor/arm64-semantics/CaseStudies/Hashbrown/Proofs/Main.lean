/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.RustMain

/-!
# Layout-Generic `hashbrown_cli` Entrypoint Proofs (`CaseStudies.Hashbrown.Proofs.Main`)

Verifies the `std::rt::lang_start` wrappers (`backtraceAtom`, 20 B; `langStartClosureAtom` and
`langStartVtableShimAtom`, 28 B each; `.data.rel.ro` vtable `langStartVtableDataAtom`) and the C-ABI
entrypoint `main` (`mainAtom`, 64 B, `@[fn_spec "main"]`) strictly over `pl : LinkPlacement`,
`MallocngIface`, `HashbrownTableAlloc`, and `RustStdIface` (`D16.A` modularity invariant — zero
`*Placement.lean` imports), parameterized over `hrust_main` (`rustMainSpec`).

Unifies both `cliFinalSc origStdin = false` (`STDOUT` initialized during the CLI loop, flushed and
dropped via `rs.lang_start_internal_ok`) and `cliFinalSc origStdin = true` (`STDOUT` never touched,
dummy-initialized during `rt::cleanup` with stack-allocated non-null `flagPtr`) into a single
postcondition `hashbrownMainSpec` returning `rb'.x0 = (cliExitByte origStdin).zeroExtend 64`.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure

attribute [local irreducible] langStartSigActionsPost

/-! ## 1. Wrapper Symbols, Static Placement, & Code Context -/

abbrev backtraceSym : String :=
  "_RINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace28___rust_begin_short_backtraceFENtNtB6_7process8ExitCodeB19_ECsgSBH4q8JdHO_13hashbrown_cli"

abbrev langStartClosureSym : String :=
  "_RNCINvNtCsiKaSbYLw9fL_3std2rt10lang_startNtNtB6_7process8ExitCodeE0CsgSBH4q8JdHO_13hashbrown_cli"

abbrev langStartVtableShimSym : String :=
  "_RNSNvYNCINvNtCsiKaSbYLw9fL_3std2rt10lang_startNtNtBb_7process8ExitCodeE0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceuE9call_once6vtableCsgSBH4q8JdHO_13hashbrown_cli"

abbrev mainSym : String := "main"

abbrev langStartVtableGlobalAtom : ObjDataAtom := langStartVtableDataAtom

/-- Static symbol-to-atom, non-null global, and direct-branch (`veneerAt = none`) conditions for
    the `hashbrown_cli` C-ABI `main` and `lang_start` wrapper atoms.
    Every field defaults to `by decide` so `Link.lean` discharges `{}` in 1 line. -/
structure HashbrownMainPlacement (pl : LinkPlacement) : Prop where
  sym_main : pl.symAddr "main" = pl.atomAddr mainAtom.id := by decide
  stdin_nonnull : stdinInstanceAddr pl ≠ 0#64 := by decide
  stdout_nonnull : stdoutGlobalAddr pl ≠ 0#64 := by decide
  ven_closure_bt : pl.veneerAt langStartClosureAtom.id 0xc = none := by decide
  ven_vtable_bt : pl.veneerAt langStartVtableShimAtom.id 0xc = none := by decide
  ven_c_main_ls : pl.veneerAt mainAtom.id 0x30 = none := by decide

/-- Persistent `CodeAtomLoaded` and `RODataAtomLoaded` bundle for `hashbrown_cli`'s `lang_start`
    wrappers and C `main` entrypoint. -/
def HashbrownMainCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded backtraceAtom pl ∗
  CodeAtomLoaded langStartClosureAtom pl ∗
  CodeAtomLoaded langStartVtableShimAtom pl ∗
  CodeAtomLoaded mainAtom pl ∗
  RODataAtomLoaded langStartVtableDataAtom pl

instance instSepPersistentHashbrownMainCodeCtx (pl : LinkPlacement) :
    SepPersistent (HashbrownMainCodeCtx pl) := by
  unfold HashbrownMainCodeCtx; infer_instance

/-- Extract 8-byte alignment and the `+0x28` (`Fn::call`) `.abs64` vtable slot pointing to
    `langStartClosureAtom` from `RODataAtomLoaded langStartVtableDataAtom pl`. -/
theorem langStartVtable_fn_slot (pl : LinkPlacement) :
    RODataAtomLoaded langStartVtableDataAtom pl ⊢
      ⌜(pl.atomAddr langStartVtableDataAtom.id + 40#64).toNat % 8 = 0⌝ ∗
      ptsToU64 (pl.atomAddr langStartVtableDataAtom.id + 40#64) .discarded
        (pl.atomAddr langStartClosureAtom.id) := by
  have hdup : RODataAtomLoaded langStartVtableDataAtom pl ⊢
      RODataAtomLoaded langStartVtableDataAtom pl ∗
        RODataAtomLoaded langStartVtableDataAtom pl := by
    rw [← pers_dup (RODataAtomLoaded langStartVtableDataAtom pl)]; exact Entails.rfl
  refine Entails.trans hdup (sepConj_mono ?_
    (roDataAtomLoaded_abs64_slot (atom := langStartVtableDataAtom) (pl := pl) (off := 0x28)))
  refine Entails.trans (roDataAtomLoaded_bounds langStartVtableDataAtom pl) ?_
  apply pure_elim; rintro ⟨hal, hbnd⟩
  apply pure_intro
  change (pl.atomAddr langStartVtableDataAtom.id).toNat % 8 = 0 at hal
  change (pl.atomAddr langStartVtableDataAtom.id).toNat + 48 ≤ 2 ^ 48 at hbnd
  have hlt : (pl.atomAddr langStartVtableDataAtom.id).toNat + 40 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, show (40#64 : BitVec 64).toNat = 40 from rfl, Nat.mod_eq_of_lt hlt]
  omega

/-! ## 2. Indirect Call (`BLR Xn`), `backtrace`, & `lang_start` Closure / Vtable Shim -/

private theorem step_atom_call_blr {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {rn : Reg} {entry : BitVec 64}
    {ctx P R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {post : BitVec 64 → SepProp}
    (hfx30 : spec.FrameX30)
    (hpre_perm : P ⊢ StackBelow rb.sp cap ∗ spec.pre rb ∗ R)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide +kernel)
    (hnone : relocSiteAt atom.relocs off = none := by decide +kernel)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide +kernel)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.blr rn) := by decide +kernel)
    (htarget : rb.readReg64 rn = entry)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit entry ctx spec)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R)
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hpre_perm)) ?_
  let retPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4)
  have hpc_add : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 = retPc := by
    rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add off 4).symm
  have heval :
      evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.blr rn) rb =
        some (entry, { rb with x30 := retPc }) := by
    change some (rb.readReg64 rn,
      { rb with x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 }) = _
    rw [htarget, hpc_add]
  apply step_atom_pure_noReloc hcode hoff_align hoff_bound hnone halign_atom hdec heval
  let rb1 : MachineRegs := { rb with x30 := retPc }
  have hpre_eq :
      (ctx ∗ regsOwn rb1 ∗ (StackBelow rb.sp cap ∗ spec.pre rb ∗ R)) =
        ((ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp cap ∗ spec.pre rb1) ∗ (ctx ∗ R)) := by
    change (ctx ∗ regsOwn rb1 ∗ (StackBelow rb.sp cap ∗ spec.pre rb ∗ R)) =
      ((ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp cap ∗ spec.pre rb1) ∗ (ctx ∗ R))
    rw [hfx30.1 rb retPc]
    conv => lhs; rw [pers_dup ctx]
    ac_rfl
  rw [hpre_eq]
  refine ReachesAt.to_reaches (ReachesAt.frame (ctx ∗ R) (hok rb1 cap hsp hcap)) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb' => ?_
  have hpure_front :
      ((⌜CalleeSavedPreserved rb1 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb1.sp cap ∗
          spec.post rb1 rb') ∗ (ctx ∗ R)) =
        (⌜CalleeSavedPreserved rb1 rb'⌝ ∗
          (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R)) := by
    change ((⌜CalleeSavedPreserved rb1 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb1.sp cap ∗
      spec.post rb1 rb') ∗ (ctx ∗ R)) = _
    rw [hfx30.2 rb rb' retPc]
    ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun hcs => ?_
  exact hcont rb' ((calleeSavedPreserved_with_x30_left rb rb' retPc).mp hcs)

/-- AAPCS64 contract for zero-argument `fn() -> ExitCode` (`u8` in `w0` low byte). -/
def exitCodeFnSpec (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp) : AbiSpec where
  stackNeed := fnStack
  pre := fun _ => fnPre
  post := fun _ rb' => ⌜rb'.x0.truncate 8 = retByte⌝ ∗ fnPost

#derive_abi_frames exitCodeFnSpec

/-- AAPCS64 contract for `__rust_begin_short_backtrace(f: fn() -> ExitCode) -> ExitCode` (`x0 = f`). -/
def backtraceSpec (fnAddr : BitVec 64) (retByte : BitVec 8) (fnStack : Nat)
    (fnPre fnPost : SepProp) : AbiSpec where
  stackNeed := 16 + fnStack
  pre := fun rb => ⌜rb.x0 = fnAddr⌝ ∗ fnPre
  post := fun _ rb' => ⌜rb'.x0.truncate 8 = retByte⌝ ∗ fnPost

#derive_abi_frames backtraceSpec

attribute [local simp]
  exitCodeFnSpec_frameX16 exitCodeFnSpec_frameX30
  backtraceSpec_frameX16 backtraceSpec_frameX30
  rustMainSpec_frameX16 rustMainSpec_frameX30
  outlinedFunction72Spec_frameX16 outlinedFunction72Spec_frameX30
  onceClosureSpec_frameX16 onceClosureSpec_frameX30
  onceCallIncompleteSpec_frameX16 onceCallIncompleteSpec_frameX30
  errnoLocationSpec_frameX16 errnoLocationSpec_frameX30
  aarch64Cas8AcqSpec_frameX16 aarch64Cas8AcqSpec_frameX30

/-- `__rust_begin_short_backtrace` (`backtraceAtom`, 20 B) calls `blr x0` after allocating a
    16-byte frame record and returns `rb'.x0.truncate 8 = retByte`. -/
theorem backtrace_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fnAddr : BitVec 64) (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.atomAddr backtraceAtom.id) ctx
      (backtraceSpec fnAddr retByte fnStack fnPre fnPost) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [backtraceSpec]
  apply Reaches.assert_pure (φ := rb.x0 = fnAddr) (by sep_frame)
  intro hx0
  sym_stack_alloc 16
  rw [show 16 + fnStack - 16 = fnStack by omega]
  sym_steps 2
  have hsp' : (rb.sp - 16#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 16 ≤ rb.sp.toNat; omega))]
    change (rb.sp.toNat - 16) % 16 = 0
    omega
  refine step_atom_call_blr (rn := .x0)
    (R := ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30))
    (exitCodeFnSpec_frameX30 retByte fnStack fnPre fnPost)
    (by dsimp only [exitCodeFnSpec]; sep_cancel)
    hcode (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by dsimp [MachineRegs.readReg64]; exact hx0) hsp' (Nat.le_refl _) hfn ?_
  intro rb_ret hcs
  dsimp only [exitCodeFnSpec]
  apply Reaches.assert_pure (φ := rb_ret.x0.truncate 8 = retByte) (by sep_frame)
  intro hret
  have hrb_sp : rb_ret.sp = rb.sp - 16#64 := hcs.sp_eq
  have hrb_x29 : rb_ret.x29 = rb.sp - 16#64 := hcs.x29_eq
  have hreg_norm :
      regsOwn rb_ret = regsOwn { rb_ret with sp := rb.sp - 16#64, x29 := rb.sp - 16#64 } := by
    congr 1; cases rb_ret; simp_all
  rw [hreg_norm]
  sym_steps
  sym_stack_free
  rw [show fnStack + 16 = 16 + fnStack by omega]
  sym_ret

@[fn_spec "_RINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace28___rust_begin_short_backtraceFENtNtB6_7process8ExitCodeB19_ECsgSBH4q8JdHO_13hashbrown_cli"]
theorem backtrace_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fnAddr : BitVec 64) (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (hsym : pl.symAddr backtraceSym = pl.atomAddr backtraceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.symAddr backtraceSym) ctx
      (backtraceSpec fnAddr retByte fnStack fnPre fnPost) := by
  rw [hsym]
  exact backtrace_atom_ok fnAddr retByte fnStack fnPre fnPost hcode hfn

private theorem setWidth32_and_ff_eq (x : BitVec 64) :
    (BitVec.setWidth 32 x &&& 255#32) = (x.truncate 8).zeroExtend 32 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_setWidth, BitVec.zeroExtend, BitVec.truncate]
  have h255 : ∀ (j : Nat) (hj : j < 32), (255#32)[j] = decide (j < 8) := by decide
  rw [h255 i hi]
  by_cases h8 : i < 8 <;> simp [h8]

local macro "prove_lang_start_closure_body"
    mainDataPtr:ident retByte:ident fnStack:ident hbt:ident : tactic =>
  `(tactic| (
    apply AbiCallOk.of_exact_stack
    intro rb hsp
    dsimp only [langStartMainCallbackSpec]
    apply Reaches.assert_pure (φ := rb.x0 = $mainDataPtr) (by sep_frame)
    intro hx0
    sym_stack_alloc 16
    rw [show 32 + $fnStack - 16 = 16 + $fnStack by omega]
    sym_steps 2
    rw [hx0]
    sym_steps 1
    sym_call $hbt
    sym_steps
    sym_stack_free
    rw [show 16 + $fnStack + 16 = 32 + $fnStack by omega]
    sym_ret
    · have hret := ‹_ = $retByte›
      simp only [setWidth32_and_ff_eq, hret]))

/-- `lang_start` closure (`langStartClosureAtom`, 28 B) satisfies `langStartMainCallbackSpec`
    with `retCode = retByte.zeroExtend 32` and `mainStack = 32 + fnStack`. -/
theorem lang_start_closure_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainDataPtr fnAddr : BitVec 64) (dqData : Dfrac)
    (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded langStartClosureAtom pl)
    (hcode_bt : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hven_bt : pl.veneerAt langStartClosureAtom.id 0xc = none)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.atomAddr langStartClosureAtom.id) ctx
      (langStartMainCallbackSpec mainDataPtr (retByte.zeroExtend 32) (32 + fnStack)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPre)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPost)) := by
  have hbt := backtrace_atom_ok fnAddr retByte fnStack fnPre fnPost hcode_bt hfn
  prove_lang_start_closure_body mainDataPtr retByte fnStack hbt

@[fn_spec "_RNCINvNtCsiKaSbYLw9fL_3std2rt10lang_startNtNtB6_7process8ExitCodeE0CsgSBH4q8JdHO_13hashbrown_cli"]
theorem lang_start_closure_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainDataPtr fnAddr : BitVec 64) (dqData : Dfrac)
    (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (hsym : pl.symAddr langStartClosureSym = pl.atomAddr langStartClosureAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded langStartClosureAtom pl)
    (hcode_bt : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hven_bt : pl.veneerAt langStartClosureAtom.id 0xc = none)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.symAddr langStartClosureSym) ctx
      (langStartMainCallbackSpec mainDataPtr (retByte.zeroExtend 32) (32 + fnStack)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPre)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPost)) := by
  rw [hsym]
  exact lang_start_closure_atom_ok mainDataPtr fnAddr dqData retByte fnStack fnPre fnPost
    hcode hcode_bt hven_bt hfn

/-- `FnOnce::call_once` vtable shim (`langStartVtableShimAtom`, 28 B) satisfies the identical
    `langStartMainCallbackSpec` contract. -/
theorem lang_start_vtable_shim_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainDataPtr fnAddr : BitVec 64) (dqData : Dfrac)
    (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded langStartVtableShimAtom pl)
    (hcode_bt : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hven_bt : pl.veneerAt langStartVtableShimAtom.id 0xc = none)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.atomAddr langStartVtableShimAtom.id) ctx
      (langStartMainCallbackSpec mainDataPtr (retByte.zeroExtend 32) (32 + fnStack)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPre)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPost)) := by
  have hbt := backtrace_atom_ok fnAddr retByte fnStack fnPre fnPost hcode_bt hfn
  prove_lang_start_closure_body mainDataPtr retByte fnStack hbt

@[fn_spec "_RNSNvYNCINvNtCsiKaSbYLw9fL_3std2rt10lang_startNtNtBb_7process8ExitCodeE0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceuE9call_once6vtableCsgSBH4q8JdHO_13hashbrown_cli"]
theorem lang_start_vtable_shim_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainDataPtr fnAddr : BitVec 64) (dqData : Dfrac)
    (retByte : BitVec 8) (fnStack : Nat) (fnPre fnPost : SepProp)
    (hsym : pl.symAddr langStartVtableShimSym = pl.atomAddr langStartVtableShimAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded langStartVtableShimAtom pl)
    (hcode_bt : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hven_bt : pl.veneerAt langStartVtableShimAtom.id 0xc = none)
    (hfn : AbiCallOk onExit fnAddr ctx (exitCodeFnSpec retByte fnStack fnPre fnPost)) :
    AbiCallOk onExit (pl.symAddr langStartVtableShimSym) ctx
      (langStartMainCallbackSpec mainDataPtr (retByte.zeroExtend 32) (32 + fnStack)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPre)
        (ptsToU64 mainDataPtr dqData fnAddr ∗ fnPost)) := by
  rw [hsym]
  exact lang_start_vtable_shim_atom_ok mainDataPtr fnAddr dqData retByte fnStack fnPre fnPost
    hcode hcode_bt hven_bt hfn

/-! ## 3. Non-Null `OnceLock<Stdout>::initialize` & Uninitialized-`STDOUT` `lang_start_internal` -/

private def onceLockStdoutCleanupInitNonnullSpec (pl : LinkPlacement)
    (dqLse : Dfrac) (lseFlag : BitVec 8) : AbiSpec where
  stackNeed := 160
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64⌝ ∗
    ptsToU8 rb.x0 .full 0#8 ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutPayloadZero pl
  post := fun rb _ =>
    ptsToU8 rb.x0 .full 1#8 ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutPayloadDummy pl

private #derive_abi_frames onceLockStdoutCleanupInitNonnullSpec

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
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem split_u64_pair_clean (addr off1 off2 v1 v2 : BitVec 64)
    (heq : off1 + 8#64 = off2) :
    ptsTo (addr + off1) .full (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 (addr + off1) .full v1 ∗ ptsToU64 (addr + off2) .full v2) := by
  have hbnd : (leBytes64 v1).length + (leBytes64 v2).length ≤ 2 ^ 64 := by
    simp only [length_leBytes64]; decide
  rw [ptsTo_append hbnd]
  have hlen : BitVec.ofNat 64 (leBytes64 v1).length = 8#64 := rfl
  rw [hlen, BitVec.add_assoc, heq]; rfl

private theorem cleanup_reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C R : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  have heq : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) := by ac_rfl
  rw [heq]
  exact Reaches.pure_left h

private def StdoutCleanupVtabSlotHb (pl : LinkPlacement) : SepProp :=
  ptsToU64 (pl.atomAddr stdoutCleanupVtableDataAtom.id + 0x20#64) .discarded
    (pl.atomAddr stdoutCleanupClosureAtom.id)

private theorem stdout_cleanup_initialize_nonnull_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hpl : RustStdPlacement pl)
    (hrs_code : ctx ⊢ RustStdCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) ctx
      (onceLockStdoutCleanupInitNonnullSpec pl dqLse lseFlag) := by
  have hcode : ctx ⊢ CodeAtomLoaded stdoutCleanupInitializeAtom pl :=
    Entails.trans hrs_code (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_clos : ctx ⊢ CodeAtomLoaded stdoutCleanupClosureAtom pl :=
    Entails.trans hrs_code (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_out72 : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_72Atom pl :=
    Entails.trans hrs_code (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_once :
      ctx ⊢ CodeAtomLoaded
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl :=
    Entails.trans hrs_code
      (by dsimp only [RustStdCodeCtx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
  have hcode_cas : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl :=
    Entails.trans hrs_code
      (by dsimp only [RustStdCodeCtx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
  have hcode_swp : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl :=
    Entails.trans hrs_code
      (by dsimp only [RustStdCodeCtx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
  have hvtab : ctx ⊢ RODataAtomLoaded stdoutCleanupVtableDataAtom pl :=
    Entails.trans hrs_code (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hven_out72 := hpl.ven_stdout_cl_out72
  have hven_once := hpl.ven_stdout_cl_once
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [onceLockStdoutCleanupInitNonnullSpec]
  apply Reaches.assert_pure (φ := rb.x0 ≠ 0#64) (by sep_frame)
  intro hflag_ne
  have hvtab_fn : ctx ⊢ StdoutCleanupVtabSlotHb pl :=
    Entails.trans hvtab (stdoutCleanupVtable_fnMut_slot pl)
  have hctx_dup : ctx ⊢ ctx ∗ StdoutCleanupVtabSlotHb pl :=
    Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (sepConj_mono_right _ hvtab_fn)
  refine Reaches.mono_pre (P' :=
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp 160 ∗
        ptsToU8 rb.x0 .full 0#8 ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutCleanupVtabSlotHb pl ∗
        StdoutPayloadZero pl)
    (Entails.trans (sepConj_mono_left _ hctx_dup) (by sep_cancel)) ?_
  have honce_al := stdoutGlobal_once_align hpl.stdout_align hpl.stdout_bound48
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
    hpl.sym_once_call hpl.sym_cas4_acq hpl.sym_swp4_rel hcode_once hcode_cas hcode_swp
    hpl.ven_once_60 hpl.ven_once_1f4 hpl.ven_once_124 hclos_ok
  dsimp only [StdoutCleanupVtabSlotHb]
  have h8_8 : (rb.sp - 64#64 + 8#64) + 8#64 = rb.sp - 64#64 + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre
    (P' := stdoutCleanupClosurePre pl (rb.sp - 64#64 + 32#64) (rb.sp - 64#64 + 8#64) rb.x0 ∗ ?_)
    (by
      dsimp only [stdoutCleanupClosurePre, ptsToU64, stdoutGlobalAddr]
      rw [h8_8]
      refine Entails.trans ?_ (sepConj_mono
        (pure_sepConj_intro_left
          ⟨hcl_al, hcl_8, henv_al, henv_16, hflag_ne, hpl.stdout_align, hpl.stdout_bound48⟩
          Entails.rfl)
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

private theorem stdoutPayloadDummy_to_cleaned (pl : LinkPlacement) :
    StdoutPayloadDummy pl ⊢ stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl := by
  dsimp only [StdoutPayloadDummy, stdoutReentrantLockUnlocked, stdoutLineWriterCleaned]
  let base := stdoutGlobalAddr pl
  change (ptsTo base .full (List.replicate 32 0#8) ∗
      ptsToU64 (base + 32#64) .full 1#64 ∗
      ptsToU64 (base + 40#64) .full 0#64 ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8)) ⊢ _
  have hrep32 :
      List.replicate 32 (0#8 : BitVec 8) =
        (leBytes64 0#64 ++ leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes64 0#64) ++ leBytes64 0#64 := by
    decide
  have hsplit24 := ptsTo_append (addr := base) (dq := .full)
    (bs1 := leBytes64 0#64 ++ leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes64 0#64)
    (bs2 := leBytes64 0#64) (by decide)
  rw [show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes64 0#64).length = 24#64 from rfl] at hsplit24
  have hsplit16 := ptsTo_append (addr := base) (dq := .full)
    (bs1 := leBytes64 0#64 ++ leBytes32 0#32 ++ leBytes32 0#32)
    (bs2 := leBytes64 0#64) (by decide)
  rw [show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes32 0#32 ++ leBytes32 0#32).length = 16#64 from rfl] at hsplit16
  have hsplit12 := ptsTo_append (addr := base) (dq := .full)
    (bs1 := leBytes64 0#64 ++ leBytes32 0#32)
    (bs2 := leBytes32 0#32) (by decide)
  rw [show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes32 0#32).length = 12#64 from rfl] at hsplit12
  have hsplit8 := ptsTo_append (addr := base) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := leBytes32 0#32) (by decide)
  rw [show BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 from rfl] at hsplit8
  rw [hrep32, hsplit24, hsplit16, hsplit12, hsplit8]
  have hm48 := ptsTo_append (addr := base + 48#64) (dq := .full)
    (bs1 := [0#8]) (bs2 := List.replicate 7 0#8) (by decide)
  rw [show base + 48#64 + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = base + 49#64 by
    simp only [List.length_singleton, BitVec.add_assoc]; rfl] at hm48
  have hm40 := ptsTo_append (addr := base + 40#64) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := [0#8] ++ List.replicate 7 0#8) (by decide)
  rw [show base + 40#64 + BitVec.ofNat 64 (leBytes64 0#64).length = base + 48#64 by
    simp only [length_leBytes64, BitVec.add_assoc]; rfl] at hm40
  have hm32 := ptsTo_append (addr := base + 32#64) (dq := .full)
    (bs1 := leBytes64 1#64) (bs2 := leBytes64 0#64 ++ ([0#8] ++ List.replicate 7 0#8)) (by decide)
  rw [show base + 32#64 + BitVec.ofNat 64 (leBytes64 1#64).length = base + 40#64 by
    simp only [length_leBytes64, BitVec.add_assoc]; rfl] at hm32
  have hm24 := ptsTo_append (addr := base + 24#64) (dq := .full)
    (bs1 := leBytes64 0#64)
    (bs2 := leBytes64 1#64 ++ (leBytes64 0#64 ++ ([0#8] ++ List.replicate 7 0#8))) (by decide)
  rw [show base + 24#64 + BitVec.ofNat 64 (leBytes64 0#64).length = base + 32#64 by
    simp only [length_leBytes64, BitVec.add_assoc]; rfl] at hm24
  dsimp only [ptsToU64, ptsToU32, ptsToU8]
  refine Entails.trans ?_
    (sepConj_mono_right _
      (Entails.trans
        (pure_sepConj_intro_left (φ := (List.replicate 7 (0#8 : BitVec 8)).length = 7)
          rfl Entails.rfl)
        (sepExists_intro
          (fun padBs => ⌜padBs.length = 7⌝ ∗
            ptsTo (base + 24#64) .full
              (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64 ++ [0#8] ++ padBs))
          (List.replicate 7 0#8))))
  simp only [← List.append_assoc] at hm24 hm32 hm40
  rw [hm24, hm32, hm40, hm48]
  sep_cancel

private theorem sp_sub96_aligned_and_flag_ne {sp : BitVec 64}
    (hsp : sp.toNat % 16 = 0) (hcap : 96 ≤ sp.toNat) :
    (sp - 96#64).toNat % 16 = 0 ∧ (sp - 96#64) + 60#64 ≠ 0#64 := by
  have hlt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 96#64).toNat = sp.toNat - 96 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ sp.toNat; omega))]; rfl
  refine ⟨by omega, fun heq => ?_⟩
  have h0 : ((sp - 96#64) + 60#64).toNat = 0 := by rw [heq]; rfl
  rw [BitVec.toNat_add, hsub, show (60#64 : BitVec 64).toNat = 60 from rfl,
    Nat.mod_eq_of_lt (by omega)] at h0
  omega

private theorem resolve_stdoutGlobal_off (pl : LinkPlacement) (off : Int) :
    pl.resolveTarget (.atom rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId 0) off =
      stdoutGlobalAddr pl + BitVec.ofInt 64 off := by
  simp [LinkPlacement.resolveTarget, stdoutGlobalAddr]

private theorem readSlice16_word0_hb (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_zero]

private theorem readSlice16_word8_hb (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_eight]
  exact (List.append_nil (leBytes64 b)) ▸ word64OfBytesLE_append_leBytes64_zero b []

private def rtCleanupUninitSeqPre (pl : LinkPlacement)
    (closurePtr optPtr handlerVal : BitVec 64) (dqCl dqHandler dqLse : Dfrac)
    (lseFlag : BitVec 8) (dropPre : SepProp) : SepProp :=
  ⌜closurePtr.toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
    (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
    (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64⌝ ∗
  ptsToU64 closurePtr dqCl optPtr ∗ ptsToU8 optPtr .full 1#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler handlerVal ∗
  ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  StdoutPayloadZero pl ∗ dropPre

private def rtCleanupUninitSeqPost (pl : LinkPlacement)
    (closurePtr optPtr handlerVal : BitVec 64) (dqCl dqHandler dqLse : Dfrac)
    (lseFlag : BitVec 8) (dropPost : SepProp) : SepProp :=
  ptsToU64 closurePtr dqCl optPtr ∗ ptsToU8 optPtr .full 0#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler handlerVal ∗
  ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  StdoutPayloadDummy pl ∗ dropPost

set_option maxHeartbeats 400000 in
private theorem rt_cleanup_closure_uninit_seq_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (closurePtr optPtr handlerVal : BitVec 64) (dqCl dqHandler dqLse : Dfrac)
    (lseFlag : BitVec 8) (dropPre dropPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rtCleanupClosureAtom pl)
    (hinit : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) ctx
      (onceLockStdoutCleanupInitNonnullSpec pl dqLse lseFlag))
    (hdrop : AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerCallSpec handlerVal 304
        (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ dropPre)
        (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ dropPost)))
    (hven_1bc : pl.veneerAt rtCleanupClosureAtom.id 0x1bc = none)
    (hven_18c : pl.veneerAt rtCleanupClosureAtom.id 0x18c = none) :
    AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id) ctx
      (onceClosureSpec closurePtr (96 + Nat.max 160 304)
        (rtCleanupUninitSeqPre pl closurePtr optPtr handlerVal dqCl dqHandler dqLse lseFlag dropPre)
        (rtCleanupUninitSeqPost pl closurePtr optPtr handlerVal dqCl dqHandler dqLse lseFlag dropPost)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [onceClosureSpec, rtCleanupUninitSeqPre, rtCleanupUninitSeqPost]
  apply Reaches.assert_pure (φ := rb.x0 = closurePtr) (by sep_frame); intro hx0
  apply Reaches.assert_pure (φ := closurePtr.toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
    (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
    (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hcl_al, hstd_al, hstd_bnd, hunix_al, hunix_bnd⟩
  apply Reaches.assert_pure (φ := 96 + Nat.max 160 304 ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  obtain ⟨hsp96, hflag_ne⟩ := sp_sub96_aligned_and_flag_ne hsp (by omega)
  have hstd56_al : (stdoutGlobalAddr pl + 56#64).toNat % 4 = 0 := by
    let M := 2 ^ 64; have _ : (stdoutGlobalAddr pl).toNat + 64 ≤ M := hstd_bnd
    have hlt56 : (stdoutGlobalAddr pl).toNat + 56 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, show (56#64 : BitVec 64).toNat = 56 from rfl,
      Nat.mod_eq_of_lt hlt56]; omega
  have hhand_al : (unixGlobalsAddr pl + 80#64).toNat % 8 = 0 := by
    let M := 2 ^ 64; have _ : (unixGlobalsAddr pl).toNat + 88 ≤ M := hunix_bnd
    have hlt80 : (unixGlobalsAddr pl).toNat + 80 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, show (80#64 : BitVec 64).toNat = 80 from rfl,
      Nat.mod_eq_of_lt hlt80]; omega
  rw [hx0]
  sym_stack_alloc 96
  sym_steps 10
  sym_branch hbne_opt
  sym_steps 2
  simp only [resolve_stdoutGlobal_off, show (BitVec.ofInt 64 56) = 56#64 from rfl]
  sym_steps 1
  sym_branch hcbnz_once
  sym_steps 1
  norm_regs
  sym_call hinit
  sym_steps 1
  sym_branch htbz_init
  sym_steps 3
  norm_regs
  sym_call hdrop
  sym_steps 6
  sym_stack_free
  simp only [readSlice16_word0_hb, readSlice16_word8_hb]
  sym_ret

private theorem base_add_4096_ne_zero_hb {base : BitVec 64} {pgLen : Nat}
    (hmin : MMAP_MIN_ADDR ≤ base.toNat) (hlim : base.toNat + pgLen ≤ USER_VA_LIMIT) :
    base + 4096#64 ≠ 0#64 := by
  intro heq
  have h0 : (base + 4096#64).toNat = 0 := by rw [heq]; rfl
  have hmin' : 0x10000 ≤ base.toNat := hmin
  have hlim' : base.toNat + pgLen ≤ 2 ^ 48 := hlim
  have hM : 2 ^ 48 + 4096 < 2 ^ 64 := by decide
  rw [BitVec.toNat_add, show (4096#64 : BitVec 64).toNat = 4096 from rfl,
    Nat.mod_eq_of_lt (by omega)] at h0
  omega

private theorem drop_anon_left_hb {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {len : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ anonRange addr len ∗ R)
    (h : Reaches onExit pc R post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm
    (Entails.trans (sepConj_mono_left R (anonRange_drop addr len))
      (Entails.trans (bupd_frame_r emp R) (by rw [emp_sepConj]; exact Entails.rfl)))) h

/-- `std::rt::lang_start_internal` on the uninitialized-`STDOUT` path (`Once = 3#32`,
    `StdoutPayloadZero pl`), dummy-initializing `STDOUT` via `onceLockStdoutCleanupInitNonnullSpec`
    and unifying its postcondition directly into `langStartInternalSpec`! -/
private theorem lang_start_internal_uninit_ready_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry)
    (mainStack dropGlueStack : Nat)
    (P_main lineWriterPost postMainRest : SepProp)
    (hpl : RustStdPlacement pl)
    (hrs_code : ctx ⊢ RustStdCodeCtx pl)
    (hdeps : LangStartMuslDeps onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr ctx
      (langStartMainCallbackSpec mainDataPtr retCode mainStack
        (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
        (langStartMainUninitPost pl tp dqTidOut dqLse dqPanic dqLibc lseFlag
          (StdoutPayloadZero pl) (lineWriterPost ∗ postMainRest)))) :
    AbiCallOk onExit (pl.symAddr langStartInternalSym) ctx
      (langStartInternalSpec pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
        dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab .full dqPanic dqRoot dqPoison
        dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack dropGlueStack
        P_main lineWriterPost postMainRest) := by
  have hlk := hpl.toLangStartLinked
  have hls_code : ctx ⊢ langStartCodeCtx pl :=
    Entails.trans hrs_code (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hdup_ls : ctx ⊢ langStartCodeCtx pl ∗ ctx :=
    Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (sepConj_mono_left _ hls_code)
  rw [hlk.sym_lang_start]
  refine AbiCallOk.conseq
    (spec := langStartInternalSpec pl tp auxvPtr mainDataPtr vtablePtr mainFnAddr retCode
      dqTidOut dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab .full dqPanic dqRoot dqPoison
      dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack 160
      P_main lineWriterPost postMainRest)
    (by
      change 256 + max 544 (max mainStack (192 + max 160 304)) ≤
        256 + max 544 (max mainStack (192 + max dropGlueStack 304))
      omega)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (AbiCallOk.mono_ctx hdup_ls ?_)
  intro rb cap hsp_al hcap
  dsimp only [langStartInternalSpec, langStartEntryPre, langStartExitPostCommon] at hcap ⊢
  have ⟨hcap_eq, hst544, hst_main, hst_cl⟩ :
      cap = 256 + (cap - 256) ∧ 544 ≤ cap - 256 ∧ mainStack ≤ cap - 256 ∧
        192 + 304 ≤ cap - 256 := by
    change 256 + max 544 (max mainStack (192 + max 160 304)) ≤ cap at hcap
    omega
  let stackTail := cap - 256; rw [hcap_eq]
  apply Reaches.assert_pure (φ := 256 + stackTail ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  apply Reaches.assert_pure (φ := rb.x0 = mainDataPtr ∧ rb.x1 = vtablePtr ∧
      rb.x4.truncate 32 = 0#32 ∧ (vtablePtr + 40#64).toNat % 8 = 0 ∧
      (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (by generalize altStackTotalPgLen auxPairs = pgLen; sep_frame)
  rintro ⟨hx0, hx1, hw4, hvtab_al, htls_al, he1, he2, haux_51, haux_nz, haux_bnd⟩
  -- Step 1: `+0x000 .. +0x390` (`lang_start_init_reaches`)
  let ctxInit := langStartCodeCtx pl ∗ ctx
  have hsub_init : ctxInit ⊢ ctx := by dsimp only [ctxInit]; sep_frame
  have hcas8_relax := AbiCallOk.mono_ctx (ctx' := ctxInit)
    (by dsimp only [ctxInit, langStartCodeCtx]; sep_frame)
    (aarch64_cas8_relax_sym_ok (onExit := onExit) dqLse lseFlag 0#64 hlk.sym_cas8_relax)
  have hmake := AbiCallOk.mono_ctx (ctx' := ctxInit)
    (by dsimp only [ctxInit, langStartCodeCtx]; sep_frame)
    (make_handler_main_ok_of_deps onExit pl ctx (pl.symAddr "__libc") auxvPtr
      .full .full dqLibc dqAuxv auxPairs
      hdeps.sigaltstack_query_ok hdeps.getauxval_ok hdeps.mmap_ok
      hdeps.mprotect_ok hdeps.sigaltstack_set_ok
      hlk.ven_mk_c8 hlk.ven_mk_dc hlk.ven_mk_110 hlk.ven_mk_128 hlk.ven_mk_148)
  have hvtab_rb : (rb.x1 + 40#64).toNat % 8 = 0 := by rw [hx1]; exact hvtab_al
  have hinit_ls := lang_start_init_reaches onExit pl ctxInit rb stackTail tp auxvPtr mainFnAddr
    dqLse dqThr dqLibc dqAuxv dqVt dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2
    (ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗
      langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison ∗
      ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
      ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
      P_main)
    hsp_al hst544 hw4 htls_al hlk.unix_align hlk.unix_bound_124 hvtab_rb he1 he2
    haux_51 haux_nz haux_bnd hcas8_relax
    (AbiCallOk.mono_ctx hsub_init hdeps.poll_ok)
    (fun acts => AbiCallOk.mono_ctx hsub_init (hdeps.signal_ok acts))
    (AbiCallOk.mono_ctx hsub_init hdeps.sysconf_ok)
    (fun acts => AbiCallOk.mono_ctx hsub_init (hdeps.sigaction_query_ok acts))
    (fun acts actBs => AbiCallOk.mono_ctx hsub_init (hdeps.sigaction_set_ok acts actBs)) hmake
    hlk.ven_ls_7c hlk.ven_ls_b4 hlk.ven_ls_248 hlk.ven_ls_258 hlk.ven_ls_290
    hlk.ven_ls_2d8 hlk.ven_ls_308 hlk.ven_ls_318 hlk.ven_ls_374
  refine Reaches.trans (Reaches.mono_pre ?_ hinit_ls) fun _ => ?_
  · dsimp only [ctxInit, langStartCodeCtx, langStartCleanupCodeCtx, langStartUnixInitGlobals]
    rw [hx1]; generalize altStackTotalPgLen auxPairs = pgLen; sep_frame
  apply Reaches.pure_left; rintro rfl
  apply Reaches.exists_left; intro rbC; apply Reaches.exists_left; intro base
  apply Reaches.pure_left; rintro ⟨hmid, hx0C, hx8C, hbase_min, hbase_pg, hbase_lim⟩
  -- Step 2: `+0x390: blr x8` (`step_atom_call_blr`)
  have hx0C' : rbC.x0 = mainDataPtr := hx0C.trans hx0
  rcases hmid with ⟨hrbC_sp, hrbC_fp, _, _, _, _, _, hrbC_simd⟩
  have hsp0_al16 : (rb.sp - 256#64).toNat % 16 = 0 := by
    let M := 2 ^ 64; have _ : rb.sp.toNat < M := rb.sp.isLt
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 256 ≤ rb.sp.toNat; omega)),
      show (256#64 : BitVec 64).toNat = 256 from rfl]; omega
  let mainPost := langStartMainUninitPost pl tp dqTidOut dqLse dqPanic dqLibc lseFlag
    (StdoutPayloadZero pl) (lineWriterPost ∗ postMainRest)
  let R_blr :=
    ptsToUninit (rb.sp - 256#64) 160 ∗ langStartSavedRegs (rb.sp - 256#64) rb ∗
    MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
    ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
    ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
    ptsToU64 (unixGlobalsAddr pl + 24#64) .full rb.x2 ∗
    ptsToU64 (unixGlobalsAddr pl + 32#64) .full rb.x3 ∗
    ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
    ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
    ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗
    ptsToU64 (unixGlobalsAddr pl + 40#64) dqRoot 0#64 ∗
    ptsToU32 (unixGlobalsAddr pl + 64#64) .full 0#32 ∗
    ptsToU8 (unixGlobalsAddr pl + 68#64) dqPoison 0#8 ∗
    ptsToU64 (unixGlobalsAddr pl + 72#64) .full 0#64 ∗
    ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
    ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
    langStartSigActionsPost ∗
    sigMaskOwn 0#64 ∗
    altStackInstalled base auxPairs
  refine Reaches.mono_pre
    (P' := ctxInit ∗ regsOwn rbC ∗
      (StackBelow rbC.sp stackTail ∗
        (langStartMainCallbackSpec mainDataPtr retCode mainStack
          (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
          mainPost).pre rbC ∗ R_blr))
    (by
      dsimp only [ctxInit, langStartCodeCtx, langStartCleanupCodeCtx,
        langStartMainCallbackSpec, langStartMainEnvPre, langStartThreadInfoGlobals, R_blr]
      rw [hrbC_sp, hx1]
      have hp_x0 : rbC.x0 = mainDataPtr := hx0C'
      sep_frame) ?_
  refine step_atom_call_blr (atom := langStartInternalAtom) (pl := pl) (off := 0x390) (rn := .x8)
    (entry := mainFnAddr) (ctx := ctxInit) (cap := stackTail)
    (spec := langStartMainCallbackSpec mainDataPtr retCode mainStack
      (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag stdinBytes e1 e2 P_main)
      mainPost)
    (langStartMainCallbackSpec_frameX30 _ _ _ _ _)
    Entails.rfl
    (by dsimp only [ctxInit, langStartCodeCtx, langStartCleanupCodeCtx]; sep_frame)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hx8C
    (by rw [hrbC_sp]; exact hsp0_al16)
    hst_main
    (AbiCallOk.mono_ctx hsub_init hmain)
    fun rbM hcsM => ?_
  dsimp only [ctxInit, langStartMainCallbackSpec, mainPost, R_blr]
  rw [hrbC_sp]
  apply Reaches.assert_pure (φ := rbM.x0.truncate 32 = retCode) (by sep_frame); intro hretM
  have hrbM_sp : rbM.sp = rb.sp - 256#64 := hcsM.sp_eq.trans hrbC_sp
  have hrbM_fp : rbM.x29 = (rb.sp - 256#64) + 160#64 := hcsM.x29_eq.trans hrbC_fp
  have hrbM_simd : RtSimdCalleeSaved rb rbM := hrbC_simd.trans (RtSimdCalleeSaved.of_cs hcsM)
  -- Unpack `altStackInstalled` and drop `anonRange`
  rw [show langStartCodeCtx pl =
      (CodeAtomLoaded makeHandlerAtom pl ∗ CodeAtomLoaded aarch64_cas8_relaxAtom pl ∗
        langStartCleanupCodeCtx pl) from rfl]
  let ctxFull := langStartCleanupCodeCtx pl ∗ ctx
  have hsub : ctxFull ⊢ ctx := by dsimp only [ctxFull]; sep_frame
  have hsp0_al8 : (rb.sp - 256#64).toNat % 8 = 0 := by
    let M := 2 ^ 64; have _ : rb.sp.toNat < M := rb.sp.isLt
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 256 ≤ rb.sp.toNat; omega)),
      show (256#64 : BitVec 64).toNat = 256 from rfl]; omega
  have hbase_ne0 := base_add_4096_ne_zero_hb hbase_min hbase_lim
  -- Build `hinit` and `hdrop` under `ctxFull`
  have hinit := AbiCallOk.mono_ctx hsub
    (stdout_cleanup_initialize_nonnull_atom_ok (onExit := onExit)
      (dfracHalf dqLse) lseFlag hpl hrs_code)
  have hcas4_d := AbiCallOk.mono_ctx (ctx' := ctxFull)
    (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (aarch64_cas4_acq_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 0#32 hlk.sym_cas4_acq)
  have hcas8_d := AbiCallOk.mono_ctx (ctx' := ctxFull)
    (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (aarch64_cas8_acq_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 0#64 hlk.sym_cas8_acq)
  have hswp4_d := AbiCallOk.mono_ctx (ctx' := ctxFull)
    (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (aarch64_swp4_rel_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 1#32 hlk.sym_swp4_rel)
  have hdrop_raw := drop_handler_active_ok_of_deps onExit pl ctxFull
    tp (pl.symAddr "__libc") auxvPtr base
    (dfracHalf dqLse) dqPanic dqRoot dqPoison .full dqLibc dqAuxv lseFlag auxPairs
    (AbiCallOk.mono_ctx hsub hdeps.getauxval_ok)
    (AbiCallOk.mono_ctx hsub (hdeps.sigaltstack_disable_ok base))
    (AbiCallOk.mono_ctx hsub (hdeps.munmap_ok base))
    (AbiCallOk.mono_ctx hsub hdeps.errno_ok) hcas4_d hcas8_d hswp4_d
    hlk.ven_drop_28 hlk.ven_drop_58 hlk.ven_drop_64 hlk.ven_drop_68
    hlk.ven_drop_84 hlk.ven_drop_c8 hlk.ven_drop_2d4
  have hdrop_call := drop_handler_active_call_ok (ctx := ctxFull)
    tp (pl.symAddr "__libc") auxvPtr base
    (dfracHalf dqLse) dqPanic dqRoot dqPoison .full dqLibc dqAuxv lseFlag auxPairs
    (AbiCallOk.mono_ctx (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_frame) hdrop_raw)
  let dropCorePre :=
    let pgLen := altStackTotalPgLen auxPairs
    ⌜base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
      base.toNat + pgLen ≤ USER_VA_LIMIT ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧ (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗ ErrnoOwn ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
    protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (pgLen - 4096) ∗
    langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison
  let dropCorePost :=
    tpidrOwn .discarded tp ∗ ErrnoOwn ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
    physMem (altStackTotalPgLen auxPairs - 4096) ∗
    langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison
  have hdrop : AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) ctxFull
      (dropHandlerCallSpec (base + 4096#64) 304
        (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ dropCorePre)
        (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ dropCorePost)) := by
    refine AbiCallOk.conseq (Nat.le_refl 304) ?_ ?_ hdrop_call
    · intro r; dsimp only [dropHandlerCallSpec, dropHandlerActiveCallPre, dropHandlerMutexSep,
        dropCorePre, langStartThreadInfoGlobals]
      generalize altStackTotalPgLen auxPairs = pgLen; sep_frame
    · intro r r'; dsimp only [dropHandlerCallSpec, dropHandlerActiveCallPost, dropHandlerMutexSep,
        dropCorePost, langStartThreadInfoGlobals]
      generalize altStackTotalPgLen auxPairs = pgLen; sep_frame
  have hclos_raw := rt_cleanup_closure_uninit_seq_ok
    (rb.sp - 256#64) ((rb.sp - 256#64) + 156#64) (base + 4096#64) .full .full (dfracHalf dqLse)
    lseFlag dropCorePre dropCorePost
    (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_cancel)
    hinit hdrop hlk.ven_cl_1bc hlk.ven_cl_18c
  have hunix_bnd := hlk.unix_bound
  have hp_cl : (rb.sp - 256#64).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64 :=
    ⟨hsp0_al8, hlk.stdout_align, hlk.stdout_bound, hlk.unix_align, by omega⟩
  have hp_drop : base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
      base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 :=
    ⟨hbase_ne0, hbase_min, hbase_pg, hbase_lim, hlk.unix_align, by omega, haux_51, haux_nz, haux_bnd⟩
  let clPre :=
    ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
    StdoutPayloadZero pl ∗
    tpidrOwn .discarded tp ∗ ErrnoOwn ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
    protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096) ∗
    langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison
  let clPost :=
    ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
    stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ dropCorePost
  have hfn : AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id) ctxFull
      (onceClosureSpec (rb.sp - 256#64) (96 + Nat.max 160 304)
        (ptsToU64 (rb.sp - 256#64) .full ((rb.sp - 256#64) + 156#64) ∗
          ptsToU8 ((rb.sp - 256#64) + 156#64) .full 1#8 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ clPre)
        (ptsToU64 (rb.sp - 256#64) .full ((rb.sp - 256#64) + 156#64) ∗
          ptsToU8 ((rb.sp - 256#64) + 156#64) .full 0#8 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ clPost)) := by
    refine AbiCallOk.conseq (Nat.le_refl (96 + Nat.max 160 304)) ?_ ?_ hclos_raw
    · intro r; dsimp only [onceClosureSpec, rtCleanupUninitSeqPre, dropCorePre, clPre]
      generalize altStackTotalPgLen auxPairs = pgLen at hp_drop ⊢; sep_frame
    · intro r r'; dsimp only [onceClosureSpec, rtCleanupUninitSeqPost, clPost]
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_left _ (stdoutPayloadDummy_to_cleaned pl))))))) ?_
      sep_frame
  have honce := once_call_incomplete_builtins_sym_ok (onExit := onExit) (pl := pl) (ctx := ctxFull)
    (cleanupGlobalAddr pl) (rb.sp - 256#64) (cleanupVtableAddr pl) (pl.atomAddr rtCleanupClosureAtom.id)
    (dfracHalf dqLse) dqCleanupVtab lseFlag (96 + Nat.max 160 304) _ _
    hlk.sym_once_call hlk.sym_cas4_acq hlk.sym_swp4_rel
    (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    hlk.ven_once_60 hlk.ven_once_1f4 hlk.ven_once_124 hfn
  have hcas8_ep := AbiCallOk.mono_ctx (ctx' := ctxFull)
    (by dsimp only [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (aarch64_cas8_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#64 hlk.sym_cas8_acq)
  rw [show altStackInstalled base auxPairs =
      (sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
        protNoneRange base 4096 ∗
        ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096) ∗
        anonRange base (altStackTotalPgLen auxPairs)) from rfl]
  refine drop_anon_left_hb (addr := base) (len := altStackTotalPgLen auxPairs)
    (by sep_frame; exact Entails.rfl) ?_
  let restTail :=
    CodeAtomLoaded makeHandlerAtom pl ∗ CodeAtomLoaded aarch64_cas8_relaxAtom pl ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
    MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
    ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
    ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
    ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
    ptsToU64 (unixGlobalsAddr pl + 24#64) .full rb.x2 ∗
    ptsToU64 (unixGlobalsAddr pl + 32#64) .full rb.x3 ∗
    ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
    langStartSigActionsPost ∗
    sigMaskOwn 0#64 ∗
    lineWriterPost ∗ postMainRest
  refine Reaches.mono_pre
    (by dsimp only [ctxFull, langStartCleanupCodeCtx, langStartMainUninitPost,
          langStartThreadInfoGlobals, clPre, restTail]
        generalize altStackTotalPgLen auxPairs = pgLen; sep_frame)
    (Reaches.mono_post ?_
      (lang_start_cleanup_reaches onExit pl ctxFull rb rbM stackTail (96 + Nat.max 160 304)
        tp (pl.atomAddr rtCleanupClosureAtom.id) dqLse dqCleanupVtab lseFlag clPre clPost restTail
        hsp_al hsp_cap (by change 96 + (96 + 304) ≤ stackTail; omega)
        hlk.cleanup_align hlk.unix_align hlk.unix_bound
        hrbM_sp hrbM_fp hrbM_simd honce (AbiCallOk.mono_ctx hsub hdeps.errno_ok) hcas8_ep
        hlk.ven_ls_560 hlk.ven_ls_3a8 hlk.ven_ls_3c0))
  intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
  rw [hretM]
  dsimp only [ctxFull, langStartCleanupCodeCtx, langStartCodeCtx, clPost, dropCorePost,
    langStartUnixPostGlobals, langStartThreadInfoGlobals, restTail]
  generalize altStackTotalPgLen auxPairs = pgLen at hbase_lim ⊢
  have hpureOut : (retCode.signExtend 64 = retCode.signExtend 64) ∧
      MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧ base.toNat + pgLen ≤ USER_VA_LIMIT :=
    ⟨rfl, hbase_min, hbase_pg, hbase_lim⟩
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine Entails.trans ?_ (sepExists_intro _ base); sep_frame

/-! ## 4. C-ABI Entrypoint `main` (`hashbrownMainSpec` & `main_sym_ok`) -/

/-- Total stack requirement for C `main` (`32` B frame + `std::rt::lang_start_internal`). -/
abbrev hashbrownCMainStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) : Nat :=
  32 + (256 + Nat.max 544
    (Nat.max (32 + rustMainStackNeed m ta rs)
      (192 + Nat.max (48 + Nat.max 144 rs.deallocStackNeed) 304)))

/-- End-to-end AAPCS64 contract for C `main(argc, argv) -> i32` (`mainAtom`, 64 B):
    initializes the Rust runtime via `lang_start_internal`, invokes `hashbrown_cli::main` through
    the vtable closure + `__rust_begin_short_backtrace`, flushes/cleans up `Stdout` across both
    `cliFinalSc origStdin = false` and `cliFinalSc origStdin = true`, and returns
    `rb'.x0 = (cliExitByte origStdin).zeroExtend 64`. -/
def hashbrownMainSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (tp auxvPtr : BitVec 64)
    (dqCap dqLse dqThr dqLibc dqAuxv dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (origStdin outInit errInit : List (BitVec 8)) (e1 e2 : FdEntry)
    (physInit slotsInit : Nat) : AbiSpec where
  stackNeed := hashbrownCMainStackNeed m ta rs
  pre := fun _ =>
    ⌜(tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
      (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 ∧
      origStdin.length ≤ HashbrownCliMaxStdin ∧
      hashbrownMainPhysNeed origStdin.length ≤ physInit ∧
      hashbrownMainSlotsNeed ≤ slotsInit⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    MuslSigactionGlobals pl ∗
    ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗
    ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
    RWDataAtomInit stdinInstanceAtom pl ∗
    RWDataAtomInit stdoutGlobalAtom pl ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    stdinStream origStdin ∗
    stdoutStream outInit ∗
    stderrStream errInit ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2 ∗
    sigActionsOwn (fun _ => {}) ∗
    sigMaskOwn 0#64 ∗
    sigAltStackOwn {} ∗
    physMem (altStackTotalPgLen auxPairs) ∗
    vaSlots 2 ∗
    ta.InitHeap 0 physInit slotsInit
  post := fun rb rb' =>
    ∃ₛ base : BitVec 64,
      ⌜rb'.x0 = (cliExitByte origStdin).zeroExtend 64 ∧
        MMAP_MIN_ADDR ≤ base.toNat ∧
        base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
      tpidrOwn .discarded tp ∗
      ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      langStartUnixPostGlobals pl tp base ((rb.x0.truncate 32).signExtend 64) rb.x1
        dqPanic dqRoot dqPoison ∗
      ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
      langStartSigActionsPost ∗
      sigMaskOwn 0#64 ∗
      sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
      physMem (altStackTotalPgLen auxPairs - 4096) ∗
      StdinInstanceReady pl m ∗
      stdoutReentrantLockUnlocked pl ∗
      stdoutLineWriterCleaned pl ∗
      ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
      ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
      stdinStream [] ∗
      stdoutStream (outInit ++ cliFinalOut origStdin) ∗
      stderrStream (errInit ++ cliFinalErr origStdin) ∗
      fdOwn 1#64 dq1 e1 ∗
      fdOwn 2#64 dq2 e2 ∗
      m.Heap (Pure.hashbrownNetBudget origStdin.length) 64

private def cMainLsSpec (s : Nat) (dPtr vtPtr argc64 argv64 : BitVec 64)
    (spatialPre : SepProp) (postFn : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := s
  pre := fun r =>
    ⌜r.x0 = dPtr ∧ r.x1 = vtPtr ∧ r.x2 = argc64 ∧ r.x3 = argv64 ∧ r.x4 = 0#64⌝ ∗
    spatialPre
  post := fun _ rb' => postFn rb'.x0

private #derive_abi_frames cMainLsSpec

private theorem cliExitByte_eq_zero_or_one (stdin : List (BitVec 8)) :
    cliExitByte stdin = 0#8 ∨ cliExitByte stdin = 1#8 := by
  unfold cliExitByte
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem cliExitByte_zeroExtend64_truncate8 (stdin : List (BitVec 8)) :
    ((cliExitByte stdin).zeroExtend 64).truncate 8 = cliExitByte stdin := by
  rcases cliExitByte_eq_zero_or_one stdin with h | h <;> simp [h]

private theorem cliExitByte_zeroExtend32_signExtend64 (stdin : List (BitVec 8)) :
    ((cliExitByte stdin).zeroExtend 32).signExtend 64 = (cliExitByte stdin).zeroExtend 64 := by
  rcases cliExitByte_eq_zero_or_one stdin with h | h <;> simp [h]

private theorem c_main_of_lang_start_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (tp auxvPtr : BitVec 64) (retCode : BitVec 32)
    (dqTidOut dqLse dqThr dqLibc dqAuxv dqOnce dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry)
    (mainStack dropGlueStack : Nat) (P_user lineWriterPost postUserRest : SepProp)
    (hcode_main : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hvtab_ro : ctx ⊢ RODataAtomLoaded langStartVtableDataAtom pl)
    (hcl_vtab :
      ctx ⊢ ptsToU64 (cleanupVtableAddr pl + 0x20#64) .discarded
        (pl.atomAddr rtCleanupClosureAtom.id))
    (hven_ls : pl.veneerAt mainAtom.id 0x30 = none)
    (hls : ∀ mainDataPtr : BitVec 64,
      mainDataPtr.toNat % 8 = 0 →
      AbiCallOk onExit (pl.symAddr langStartInternalSym) ctx
        (langStartInternalSpec pl tp auxvPtr mainDataPtr
          (pl.atomAddr langStartVtableDataAtom.id) (pl.atomAddr langStartClosureAtom.id)
          retCode dqTidOut dqLse dqThr dqLibc dqAuxv .discarded .discarded dqOnce
          dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2
          mainStack dropGlueStack
          (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ P_user)
          lineWriterPost
          (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ postUserRest))) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      { stackNeed :=
          32 + (256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max dropGlueStack 304)))
        pre := fun _ =>
          ⌜(tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
            (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
            (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
            (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
            (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
            auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
          tpidrOwn .discarded tp ∗
          ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          MuslSigactionGlobals pl ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗
          ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
          stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
          ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗
          physMem (altStackTotalPgLen auxPairs) ∗
          vaSlots 2 ∗ P_user
        post := fun rb rb' => ∃ₛ base : BitVec 64,
          ⌜rb'.x0 = retCode.signExtend 64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
            base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
          tpidrOwn .discarded tp ∗
          ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          MuslSigactionGlobals pl ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          langStartUnixPostGlobals pl tp base ((rb.x0.truncate 32).signExtend 64) rb.x1
            dqPanic dqRoot dqPoison ∗
          ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
          ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
          sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
          physMem (altStackTotalPgLen auxPairs - 4096) ∗
          stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
          ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ postUserRest } := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only
  generalize hdqTp : (Dfrac.discarded : Dfrac) = dqTp
  apply Reaches.assert_pure
    (φ := (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
      (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (by sep_frame)
  rintro ⟨htp_al, he1, he2, haux51, haux_nz, haux_bnd⟩
  let lsNeed := 256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max dropGlueStack 304))
  sym_stack_alloc 32
  rw [show 32 + lsNeed - 32 = lsNeed by omega]
  let M := 2 ^ 64
  have hspM : rb.sp.toNat < M := rb.sp.isLt
  have hsp'_eq : (rb.sp - 32#64).toNat = rb.sp.toNat - 32 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 32 ≤ rb.sp.toNat; omega))]; rfl
  have hdata_al : (rb.sp - 32#64 + 8#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, hsp'_eq, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (show rb.sp.toNat - 32 + 8 < M by omega)]
    omega
  sym_steps 12
  have hsxtw : (rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
      (rb.x0.truncate 32).signExtend 64 := sbfm64_sxtw rb.x0
  rw [hsxtw]
  have hls_wrap : AbiCallOk onExit (pl.symAddr langStartInternalSym) ctx
      (cMainLsSpec
        (256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max dropGlueStack 304)))
        (rb.sp - 32#64 + 8#64)
        (pl.atomAddr langStartVtableDataAtom.id)
        ((rb.x0.truncate 32).signExtend 64)
        rb.x1
        (tpidrOwn dqTp tp ∗
          ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          MuslSigactionGlobals pl ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗
          ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
          stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
          ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗
          physMem (altStackTotalPgLen auxPairs) ∗
          vaSlots 2 ∗ ptsToU64 (rb.sp - 32#64 + 8#64) .full (pl.symAddr rustMainSym) ∗ P_user)
        (fun rx0 => ∃ₛ base : BitVec 64,
          ⌜rx0 = retCode.signExtend 64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
            base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
          tpidrOwn dqTp tp ∗
          ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          MuslSigactionGlobals pl ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          langStartUnixPostGlobals pl tp base ((rb.x0.truncate 32).signExtend 64) rb.x1
            dqPanic dqRoot dqPoison ∗
          ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
          ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗
          sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
          physMem (altStackTotalPgLen auxPairs - 4096) ∗
          stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
          ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
          ptsToU64 (rb.sp - 32#64 + 8#64) .full (pl.symAddr rustMainSym) ∗ postUserRest)) := by
    subst hdqTp
    apply AbiCallOk.of_exact_stack
    intro r hrsp
    dsimp only [cMainLsSpec]
    apply Reaches.assert_pure
      (φ := r.x0 = rb.sp - 32#64 + 8#64 ∧ r.x1 = pl.atomAddr langStartVtableDataAtom.id ∧
        r.x2 = (rb.x0.truncate 32).signExtend 64 ∧ r.x3 = rb.x1 ∧ r.x4 = 0#64)
      (by sep_frame)
    rintro ⟨hr0, hr1, hr2, hr3, hr4⟩
    have hdup1 : ctx ⊢ ctx ∗ (ctx ∗ ctx) := by
      have hd : ctx ⊢ ctx ∗ ctx := by rw [← pers_dup ctx]; exact Entails.rfl
      exact Entails.trans hd (sepConj_mono Entails.rfl hd)
    have hvts : ctx ⊢ ctx ∗ ((⌜(pl.atomAddr langStartVtableDataAtom.id + 40#64).toNat % 8 = 0⌝ ∗
        ptsToU64 (pl.atomAddr langStartVtableDataAtom.id + 40#64) .discarded
          (pl.atomAddr langStartClosureAtom.id)) ∗
        ptsToU64 (cleanupVtableAddr pl + 0x20#64) .discarded
          (pl.atomAddr rtCleanupClosureAtom.id)) :=
      Entails.trans hdup1 (sepConj_mono Entails.rfl
        (sepConj_mono (Entails.trans hvtab_ro (langStartVtable_fn_slot pl)) hcl_vtab))
    refine Reaches.mono_pre (sepConj_mono_left _ hvts) ?_
    apply Reaches.assert_pure
      (φ := (pl.atomAddr langStartVtableDataAtom.id + 40#64).toNat % 8 = 0)
      (by sep_frame)
    intro hvtab_al
    have hrun := (hls (rb.sp - 32#64 + 8#64) hdata_al) r lsNeed hrsp (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun)
    · dsimp only [langStartInternalSpec, langStartEntryPre]
      have hr4' : r.x4.truncate 32 = 0#32 := by rw [hr4]; rfl
      refine Entails.trans ?_
        (sepConj_mono_right ctx (sepConj_mono_right (regsOwn r)
          (sepConj_mono_right (StackBelow r.sp lsNeed)
            (pure_sepConj_intro_left
              ⟨hr0, hr1, hr4', hvtab_al, htp_al, he1, he2, haux51, haux_nz, haux_bnd⟩
              Entails.rfl))))
      sep_cancel
    · intro pc'
      apply sepConj_mono_right; apply sepExists_mono; intro rb'
      dsimp only [langStartInternalSpec, langStartExitPostCommon]
      rw [hr2, hr3]
      apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
      apply sepExists_mono; intro base
      sep_cancel
  dsimp only [lsNeed]
  sym_call hls_wrap
  conv =>
    arg 3
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun base => ?_
  apply Reaches.assert_pure
    (φ := rb_ret.x0 = retCode.signExtend 64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
      base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT)
    (by sep_frame)
  rintro ⟨hx0_ret, hbase_min, hbase_al, hbase_va⟩
  sym_steps
  sym_stack_free
  rw [show lsNeed + 32 = 32 + lsNeed by omega]
  sym_ret
  refine Entails.trans ?_ (Entails.trans (sepExists_intro _ base) (bupd_intro _))
  refine pure_sepConj_intro_left ⟨hx0_ret, hbase_min, hbase_al, hbase_va⟩ ?_
  sep_cancel

@[fn_spec "main"]
theorem main_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (tp auxvPtr : BitVec 64)
    (dqCap dqLse dqThr dqLibc dqAuxv dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (origStdin outInit errInit : List (BitVec 8)) (e1 e2 : FdEntry)
    (physInit slotsInit : Nat)
    (hpl : HashbrownMainPlacement pl)
    (hpl_rs : RustStdPlacement pl)
    (hmusl : LangStartMuslDeps onExit pl ctx tp auxvPtr dqThr dqLibc dqAuxv dq1 dq2
      thrByte auxPairs origStdin e1 e2)
    (hmain_code : ctx ⊢ HashbrownMainCodeCtx pl)
    (hrs_code : ctx ⊢ RustStdCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hrust_main : AbiCallOk onExit (pl.symAddr rustMainSym) ctx
      (rustMainSpec pl m ta rs tp 1#64 dqCap .discarded .full dqLse dqPanic lseFlag
        origStdin outInit errInit physInit slotsInit)) :
    AbiCallOk onExit (pl.symAddr "main") ctx
      (hashbrownMainSpec pl m ta rs tp auxvPtr
        dqCap dqLse dqThr dqLibc dqAuxv dqPanic dqRoot dqPoison dq1 dq2
        lseFlag thrByte auxPairs origStdin outInit errInit e1 e2 physInit slotsInit) := by
  rw [hpl.sym_main]
  have hcode_bt : ctx ⊢ CodeAtomLoaded backtraceAtom pl :=
    Entails.trans hmain_code (by dsimp only [HashbrownMainCodeCtx]; sep_cancel)
  have hcode_cl : ctx ⊢ CodeAtomLoaded langStartClosureAtom pl :=
    Entails.trans hmain_code (by dsimp only [HashbrownMainCodeCtx]; sep_cancel)
  have hcode_cm : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans hmain_code (by dsimp only [HashbrownMainCodeCtx]; sep_cancel)
  have hvtab_ro : ctx ⊢ RODataAtomLoaded langStartVtableDataAtom pl :=
    Entails.trans hmain_code (by dsimp only [HashbrownMainCodeCtx]; sep_cancel)
  have hcl_vtab := Entails.trans hrs rs.cleanup_vtable_slot
  let rmNeed := rustMainStackNeed m ta rs
  let netBudget := Pure.hashbrownNetBudget origStdin.length
  let outAfter := outInit ++ cliFinalOut origStdin
  let errAfter := errInit ++ cliFinalErr origStdin
  let retByte := cliExitByte origStdin
  let retCode := retByte.zeroExtend 32
  let P_user :=
    RWDataAtomInit stdinInstanceAtom pl ∗
    RWDataAtomInit stdoutGlobalAtom pl ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    stdoutStream outInit ∗
    stderrStream errInit ∗
    ta.InitHeapCore 0 physInit slotsInit
  let lineWriterPost := m.HeapCore netBudget 64 ∗ stdoutStream outAfter
  let postUserRest :=
    StdinInstanceReady pl m ∗
    ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
    stdinStream [] ∗
    stderrStream errAfter ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2
  have hbase_call : ∀ (hstdin_len : origStdin.length ≤ HashbrownCliMaxStdin)
      (hphys_in : hashbrownMainPhysNeed origStdin.length ≤ physInit)
      (hslots_in : hashbrownMainSlotsNeed ≤ slotsInit)
      (htp_al : (tp + currentThreadIdTlsOff pl).toNat % 8 = 0),
      AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
        (hashbrownMainSpec pl m ta rs tp auxvPtr
          dqCap dqLse dqThr dqLibc dqAuxv dqPanic dqRoot dqPoison dq1 dq2
          lseFlag thrByte auxPairs origStdin outInit errInit e1 e2 physInit slotsInit) := by
    intro hstdin_len hphys_in hslots_in htp_al
    have hc := c_main_of_lang_start_ok tp auxvPtr retCode
      .full dqLse dqThr dqLibc dqAuxv .full dqPanic dqRoot dqPoison dq1 dq2
      lseFlag thrByte auxPairs origStdin e1 e2
      (32 + rmNeed) (48 + Nat.max 144 rs.deallocStackNeed)
      P_user lineWriterPost postUserRest
      hcode_cm hvtab_ro hcl_vtab hpl.ven_c_main_ls
      (fun mainDataPtr _hdata_al => by
        let fnFrame :=
          ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
          fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2
        let fnPre :=
          tpidrOwn .discarded tp ∗
          ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
          ErrnoOwn ∗ stdinStream origStdin ∗ P_user ∗ fnFrame
        have hinvs : StdoutCliInvs pl tp 1#64 :=
          { stdout_nonnull := hpl.stdout_nonnull
            tid_nonnull := by decide
            tls_align := htp_al }
        cases hsc : cliFinalSc origStdin
        · -- `cliFinalSc origStdin = false`: `STDOUT` initialized during `rustMainSym`
          let fnPost :=
            langStartMainInitPost pl tp .full dqLse .full dqPanic dqLibc lseFlag
              (StdoutLineWriterReady pl m [] ∗ m.HeapCore netBudget 64 ∗ stdoutStream outAfter)
              postUserRest
          have hfn_ok : AbiCallOk onExit (pl.symAddr rustMainSym) ctx
              (exitCodeFnSpec retByte rmNeed fnPre fnPost) := by
            apply AbiCallOk.of_exact_stack
            intro r hrsp
            have hrun := ReachesAt.frame fnFrame (hrust_main r rmNeed hrsp (Nat.le_refl _))
            refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun)
            · dsimp only [exitCodeFnSpec, rustMainSpec, fnPre, P_user, StdoutCliEnv,
                stdinGlobalPanicCountSym, globalPanicCountSym]
              rw [show StdoutCliOwn pl m true outInit =
                    RWDataAtomInit stdoutGlobalAtom pl ∗ stdoutStream outInit from rfl,
                ta.initHeap_eq_errno_sep 0 physInit slotsInit]
              refine Entails.trans ?_
                (sepConj_mono_left fnFrame (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_right _ (pure_sepConj_intro_left
                    ⟨hpl.stdin_nonnull, hinvs, hstdin_len, hphys_in, hslots_in⟩ Entails.rfl)))))
              sep_cancel
            · intro pc'
              apply sepConj_mono_right
              rw [sepExists_sepConj_left]
              apply sepExists_mono; intro rb'
              dsimp only [exitCodeFnSpec, rustMainSpec, fnPost, langStartMainInitPost,
                postUserRest, fnFrame, StdoutCliEnv,
                stdinGlobalPanicCountSym, globalPanicCountSym, netBudget, outAfter, errAfter, retByte]
              rw [hsc,
                show StdoutCliOwn pl m false (outInit ++ cliFinalOut origStdin) =
                  StdoutInstanceReady pl m [] ∗ stdoutStream (outInit ++ cliFinalOut origStdin) from rfl,
                m.heap_eq_errno_sep (Pure.hashbrownNetBudget origStdin.length) 64]
              have hp0 :
                  (⌜rb'.x0 = (cliExitByte origStdin).zeroExtend 64⌝ : SepProp) ⊢
                    ⌜rb'.x0.truncate 8 = cliExitByte origStdin⌝ := by
                apply pure_elim; intro h0; apply pure_intro
                rw [h0]; exact cliExitByte_zeroExtend64_truncate8 origStdin
              have hstd : StdoutInstanceReady pl m [] ⊢
                  stdoutReentrantLockUnlocked pl ∗ StdoutLineWriterReady pl m [] ∗
                    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
                    ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) := by
                have hd := stdoutReady_to_cleanup pl m []
                dsimp only [StdoutReady] at hd
                refine Entails.trans hd ?_
                apply pure_sepConj_elim_left; intro _; exact Entails.rfl
              refine Entails.trans
                (sepConj_mono_left _
                  (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                    (sepConj_mono hp0
                      (sepConj_mono_right _ (sepConj_mono_right _
                        (sepConj_mono_left _ (sepConj_mono_left _ hstd))))))))) ?_
              sep_cancel
          have hclos := lang_start_closure_atom_ok mainDataPtr (pl.symAddr rustMainSym) .full
            retByte rmNeed fnPre fnPost hcode_cl hcode_bt hpl.ven_closure_bt hfn_ok
          have hclos' : AbiCallOk onExit (pl.atomAddr langStartClosureAtom.id) ctx
              (langStartMainCallbackSpec mainDataPtr retCode (32 + rmNeed)
                (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag origStdin e1 e2
                  (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ P_user))
                (langStartMainInitPost pl tp .full dqLse .full dqPanic dqLibc lseFlag
                  (StdoutLineWriterReady pl m [] ∗ m.HeapCore netBudget 64 ∗ stdoutStream outAfter)
                  (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ postUserRest))) := by
            refine AbiCallOk.conseq (Nat.le_refl (32 + rmNeed)) (fun _ => ?_) (fun _ _ => ?_) hclos
            · dsimp only [langStartMainCallbackSpec, langStartMainEnvPre, fnPre, fnFrame]
              sep_cancel
            · dsimp only [langStartMainCallbackSpec, langStartMainInitPost, fnPost, retCode]
              sep_cancel
          have hls0 := rs.lang_start_internal_ok hrs tp auxvPtr mainDataPtr
            (pl.atomAddr langStartVtableDataAtom.id) (pl.atomAddr langStartClosureAtom.id) retCode
            .full dqLse dqThr dqLibc dqAuxv .discarded .discarded .full dqPanic dqRoot dqPoison
            dq1 dq2 lseFlag thrByte auxPairs origStdin [] outAfter e1 e2
            (32 + rmNeed) netBudget 64
            (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ P_user)
            (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ postUserRest)
            hmusl hclos'
          rw [List.append_nil] at hls0
          exact hls0
        · -- `cliFinalSc origStdin = true`: `STDOUT` never initialized during `rustMainSym`
          let fnPost :=
            langStartMainUninitPost pl tp .full dqLse dqPanic dqLibc lseFlag
              (StdoutPayloadZero pl) (lineWriterPost ∗ postUserRest)
          have hfn_ok : AbiCallOk onExit (pl.symAddr rustMainSym) ctx
              (exitCodeFnSpec retByte rmNeed fnPre fnPost) := by
            apply AbiCallOk.of_exact_stack
            intro r hrsp
            have hrun := ReachesAt.frame fnFrame (hrust_main r rmNeed hrsp (Nat.le_refl _))
            refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun)
            · dsimp only [exitCodeFnSpec, rustMainSpec, fnPre, P_user, StdoutCliEnv,
                stdinGlobalPanicCountSym, globalPanicCountSym]
              rw [show StdoutCliOwn pl m true outInit =
                    RWDataAtomInit stdoutGlobalAtom pl ∗ stdoutStream outInit from rfl,
                ta.initHeap_eq_errno_sep 0 physInit slotsInit]
              refine Entails.trans ?_
                (sepConj_mono_left fnFrame (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_right _ (pure_sepConj_intro_left
                    ⟨hpl.stdin_nonnull, hinvs, hstdin_len, hphys_in, hslots_in⟩ Entails.rfl)))))
              sep_cancel
            · intro pc'
              apply sepConj_mono_right
              rw [sepExists_sepConj_left]
              apply sepExists_mono; intro rb'
              dsimp only [exitCodeFnSpec, rustMainSpec, fnPost, langStartMainUninitPost,
                lineWriterPost, postUserRest, fnFrame, StdoutCliEnv,
                stdinGlobalPanicCountSym, globalPanicCountSym, netBudget, outAfter, errAfter, retByte]
              rw [hsc,
                show StdoutCliOwn pl m true (outInit ++ cliFinalOut origStdin) =
                  RWDataAtomInit stdoutGlobalAtom pl ∗ stdoutStream (outInit ++ cliFinalOut origStdin) from rfl,
                m.heap_eq_errno_sep (Pure.hashbrownNetBudget origStdin.length) 64]
              have hp0 :
                  (⌜rb'.x0 = (cliExitByte origStdin).zeroExtend 64⌝ : SepProp) ⊢
                    ⌜rb'.x0.truncate 8 = cliExitByte origStdin⌝ := by
                apply pure_elim; intro h0; apply pure_intro
                rw [h0]; exact cliExitByte_zeroExtend64_truncate8 origStdin
              have hstd : RWDataAtomInit stdoutGlobalAtom pl ⊢
                  StdoutPayloadZero pl ∗
                    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗
                    ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) := by
                refine Entails.trans (stdoutGlobal_rwInit_split pl) ?_
                apply pure_sepConj_elim_left; intro _; exact Entails.rfl
              refine Entails.trans
                (sepConj_mono_left _
                  (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                    (sepConj_mono hp0
                      (sepConj_mono_right _ (sepConj_mono_right _
                        (sepConj_mono_left _ (sepConj_mono_left _ hstd))))))))) ?_
              sep_cancel
          have hclos := lang_start_closure_atom_ok mainDataPtr (pl.symAddr rustMainSym) .full
            retByte rmNeed fnPre fnPost hcode_cl hcode_bt hpl.ven_closure_bt hfn_ok
          have hclos' : AbiCallOk onExit (pl.atomAddr langStartClosureAtom.id) ctx
              (langStartMainCallbackSpec mainDataPtr retCode (32 + rmNeed)
                (langStartMainEnvPre pl tp dqLse dqPanic dqLibc dq1 dq2 lseFlag origStdin e1 e2
                  (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ P_user))
                (langStartMainUninitPost pl tp .full dqLse dqPanic dqLibc lseFlag
                  (StdoutPayloadZero pl)
                  (lineWriterPost ∗
                    (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ postUserRest)))) := by
            refine AbiCallOk.conseq (Nat.le_refl (32 + rmNeed)) (fun _ => ?_) (fun _ _ => ?_) hclos
            · dsimp only [langStartMainCallbackSpec, langStartMainEnvPre, fnPre, fnFrame]
              sep_cancel
            · dsimp only [langStartMainCallbackSpec, langStartMainUninitPost, fnPost, retCode]
              sep_cancel
          exact lang_start_internal_uninit_ready_sym_ok tp auxvPtr mainDataPtr
            (pl.atomAddr langStartVtableDataAtom.id) (pl.atomAddr langStartClosureAtom.id) retCode
            .full dqLse dqThr dqLibc dqAuxv .discarded .discarded dqPanic dqRoot dqPoison
            dq1 dq2 lseFlag thrByte auxPairs origStdin e1 e2
            (32 + rmNeed) (48 + Nat.max 144 rs.deallocStackNeed)
            (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ P_user)
            lineWriterPost
            (ptsToU64 mainDataPtr .full (pl.symAddr rustMainSym) ∗ postUserRest)
            hpl_rs hrs_code hmusl hclos')
    refine AbiCallOk.conseq (Nat.le_refl (hashbrownCMainStackNeed m ta rs))
      (fun _ => ?_) (fun _ _ => ?_) hc
    · dsimp only [hashbrownMainSpec, P_user]
      rw [ta.initHeap_eq_errno_sep 0 physInit slotsInit]
      apply pure_sepConj_elim_left
      rintro ⟨h1, h2, h3, h4, h5, h6, _, _, _⟩
      refine pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ ?_
      sep_cancel
    · dsimp only [hashbrownMainSpec, lineWriterPost, postUserRest,
        netBudget, outAfter, errAfter, retCode, retByte]
      apply sepExists_mono; intro base
      rw [cliExitByte_zeroExtend32_signExtend64 origStdin,
        m.heap_eq_errno_sep (Pure.hashbrownNetBudget origStdin.length) 64]
      sep_cancel
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [hashbrownMainSpec]
  apply Reaches.assert_pure
    (φ := (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      origStdin.length ≤ HashbrownCliMaxStdin ∧
      hashbrownMainPhysNeed origStdin.length ≤ physInit ∧
      hashbrownMainSlotsNeed ≤ slotsInit)
    (by sep_frame)
  rintro ⟨htp_al, hstdin_len, hphys_in, hslots_in⟩
  exact hbase_call hstdin_len hphys_in hslots_in htp_al rb _ hsp (Nat.le_refl _)

end CaseStudies.Hashbrown

end
