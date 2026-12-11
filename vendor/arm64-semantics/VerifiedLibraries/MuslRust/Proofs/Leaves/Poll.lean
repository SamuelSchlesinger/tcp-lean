/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallCp
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet

/-!
# Musl `poll` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Poll`)

Verifies `pollAtom` (`poll(fds, nfds, 0)` with zero timeout, used by Rust's
`sanitize_standard_fds` in `lang_start_internal` on `{0, 1, 2}`):
1. `pollZeroSpec` (`nfds = 0`, `timeout = 0`): returns `0#64`.
2. `pollStdioSpec` (`0 < nfds ≤ FsState.maxOpenFds`, `ValidPpollStdioBuf nfds ufdsBs`, `timeout = 0`):
   clears `revents` in `ufdsBs` via `ppollClearRevents` and returns `0#64`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## 1. `poll` Contracts (`nfds = 0` & Standard Descriptors `{0, 1, 2}`) -/

/-- Contract for `poll(fds, 0, 0)` (`nfds = 0`, `timeout = 0`, `stackNeed := 64`). -/
def pollZeroSpec : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜(rb.x1.truncate 32).toNat = 0 ∧ rb.x2.truncate 32 = 0#32 ∧ rb.x0.toNat ≤ USER_VA_LIMIT⌝
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝

#derive_abi_frames pollZeroSpec

/-- Contract for `poll(fds, nfds, 0)` (`0 < nfds ≤ FsState.maxOpenFds`, `timeout = 0`,
    `ValidPpollStdioBuf nfds ufdsBs`, `stackNeed := 64`, e.g. `poll(fds, 3, 0)` on `{0, 1, 2}`). -/
def pollStdioSpec (ufdsBs rem : List (BitVec 8))
    (dq1 dq2 : Dfrac) (e1 e2 : FdEntry) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜0 < (rb.x1.truncate 32).toNat ∧
      (rb.x1.truncate 32).toNat ≤ FsState.maxOpenFds ∧
      rb.x0.toNat + (rb.x1.truncate 32).toNat * 8 ≤ 2 ^ 64 ∧
      ValidPpollStdioBuf (rb.x1.truncate 32).toNat ufdsBs ∧
      rb.x2.truncate 32 = 0#32 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
      (e2.kind = .stdio ∨ e2.kind = .localFile)⌝ ∗
    ptsTo rb.x0 .full ufdsBs ∗
    stdinStream rem ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo rb.x0 .full (ppollClearRevents ufdsBs) ∗
    stdinStream rem ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2

#derive_abi_frames pollStdioSpec

/-! ## 2. Stack `timespec` Bounds & Callee Context Projection -/

private theorem poll_tsp_bounds {sp : BitVec 64} (hcap : 64 ≤ sp.toNat) :
    (sp - 32#64) + 16#64 ≠ 0#64 ∧ ((sp - 32#64) + 16#64).toNat + 16 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 32#64).toNat = sp.toNat - 32 := by
    rw [BitVec.toNat_sub_of_le]
    · rfl
    · rw [BitVec.le_def]
      change 32 ≤ sp.toNat
      omega
  have hadd : ((sp - 32#64) + 16#64).toNat = sp.toNat - 16 := by
    rw [BitVec.toNat_add, hsub]
    change (sp.toNat - 32 + 16) % 2 ^ 64 = sp.toNat - 16
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, by omega⟩
  intro hzero
  have hz : ((sp - 32#64) + 16#64).toNat = 0 := by rw [hzero]; rfl
  omega

private theorem extract_pre_pure {ctx : SepProp} {rb : MachineRegs} {cap : Nat} {φ : Prop}
    {rest : SepProp} :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜φ⌝ ∗ rest)) ⊢
    (⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest)) := by
  sep_perm

private theorem pollCtx_entails_cp (pl : LinkPlacement) :
    (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
    (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl) :=
  Entails.trans (sepConj_elim_right _ _)
    (sepConj_mono_right _ (sepConj_elim_left _ _))

private theorem pollCtx_entails_ret (pl : LinkPlacement) :
    (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
    CodeAtomLoaded syscall_retAtom pl :=
  Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))

/-! ## 3. `pollAtom` Proofs -/

private theorem poll_zero_atom_ok_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded pollAtom pl ∗ calleeCtx)
      (sccpPpollZeroSpec .full (leBytes64 0#64 ++ leBytes64 0#64)))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded pollAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven_cp : pl.veneerAt pollAtom.id 0x64 = none)
    (hven_ret : pl.veneerAt pollAtom.id 0x68 = none)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hnfds0 : (rb.x1.truncate 32).toNat = 0)
    (htmo : rb.x2.truncate 32 = 0#32)
    (hufds_va : rb.x0.toNat ≤ USER_VA_LIMIT) :
    Reaches onExit (pl.atomAddr pollAtom.id)
      ((CodeAtomLoaded pollAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 64 ∗ emp)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 64 ∗ pollZeroSpec.post rb rb') := by
  dsimp only [pollZeroSpec]
  apply Reaches.assert_pure (φ := 64 ≤ rb.sp.toNat) (by
    dsimp only [StackBelow]; sep_frame)
  intro hcap64
  have ⟨htsp_ne, htsp_nowrap⟩ := poll_tsp_bounds hcap64
  have hpre_cp :
      (73#64 : BitVec 64) = SYS_PPOLL ∧
      (BitVec.truncate 32 rb.x1).toNat = 0 ∧
      rb.sp - 32#64 + 16#64 ≠ 0#64 ∧
      (rb.sp - 32#64 + 16#64).toNat ≤ 18446744073709551600 ∧
      True ∧ True ∧ True ∧ True ∧
      rb.x0.toNat ≤ USER_VA_LIMIT :=
    ⟨rfl, hnfds0, htsp_ne, by omega, trivial, trivial, trivial, trivial, hufds_va⟩
  sym_stack_alloc 32
  sym_steps 5
  rw [htmo]
  sym_steps
  sym_call hcp
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0
  rw [hx0]
  have h0_lt : (0#64 : BitVec 64) < syscallErrThreshold := by decide
  sym_call hret
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0'
  rw [hx0']
  sym_steps
  sym_stack_free
  sym_ret

/-- `pollAtom` satisfies `pollZeroSpec`. -/
theorem poll_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt pollAtom.id 0x64 = none)
    (hven_ret : pl.veneerAt pollAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.atomAddr pollAtom.id)
      (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      pollZeroSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [pollZeroSpec]
  apply Reaches.mono_pre
    (P' := ⌜(rb.x1.truncate 32).toNat = 0 ∧ rb.x2.truncate 32 = 0#32 ∧
        rb.x0.toNat ≤ USER_VA_LIMIT⌝ ∗
      ((CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
          CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ∗
        regsOwn rb ∗ StackBelow rb.sp 64 ∗ emp))
    (by sep_perm)
  apply Reaches.pure_left
  rintro ⟨hnfds0, htmo, hufds_va⟩
  exact poll_zero_atom_ok_aux onExit pl
    (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl ∗
      CodeAtomLoaded syscall_retAtom pl)
    (AbiCallOk.mono_ctx (pollCtx_entails_cp pl)
      (syscall_cp_ppoll_zero_sym_ok .full (leBytes64 0#64 ++ leBytes64 0#64)
        hsym_cp hsym_cp_c hndef_cp_c hven_cp_c))
    (AbiCallOk.mono_ctx (pollCtx_entails_ret pl)
      (syscall_ret_sym_fast_ok hsym_ret))
    hven_cp hven_ret rb hsp hnfds0 htmo hufds_va

@[fn_spec "poll"]
theorem poll_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "poll" = pl.atomAddr pollAtom.id)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt pollAtom.id 0x64 = none)
    (hven_ret : pl.veneerAt pollAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.symAddr "poll")
      (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      pollZeroSpec := by
  rw [hsym]
  exact poll_zero_atom_ok onExit pl hsym_cp hsym_cp_c hndef_cp_c hsym_ret
    hven_cp_c hven_cp hven_ret

private theorem poll_stdio_atom_ok_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ufdsBs rem : List (BitVec 8))
    (dq1 dq2 : Dfrac) (e1 e2 : FdEntry)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded pollAtom pl ∗ calleeCtx)
      (sccpPpollStdioSpec ufdsBs (leBytes64 0#64 ++ leBytes64 0#64) rem .full dq1 dq2 e1 e2))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded pollAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven_cp : pl.veneerAt pollAtom.id 0x64 = none)
    (hven_ret : pl.veneerAt pollAtom.id 0x68 = none)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hnfds_pos : 0 < (rb.x1.truncate 32).toNat)
    (hnfds_max : (rb.x1.truncate 32).toNat ≤ FsState.maxOpenFds)
    (hufds_nowrap : rb.x0.toNat + (rb.x1.truncate 32).toNat * 8 ≤ 2 ^ 64)
    (hufds_valid : ValidPpollStdioBuf (rb.x1.truncate 32).toNat ufdsBs)
    (htmo : rb.x2.truncate 32 = 0#32)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile)
    (he2 : e2.kind = .stdio ∨ e2.kind = .localFile) :
    Reaches onExit (pl.atomAddr pollAtom.id)
      ((CodeAtomLoaded pollAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 64 ∗
        (ptsTo rb.x0 .full ufdsBs ∗ stdinStream rem ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 64 ∗
          (pollStdioSpec ufdsBs rem dq1 dq2 e1 e2).post rb rb') := by
  dsimp only [pollStdioSpec]
  apply Reaches.assert_pure (φ := 64 ≤ rb.sp.toNat) (by
    dsimp only [StackBelow]; sep_frame)
  intro hcap64
  have ⟨htsp_ne, htsp_nowrap⟩ := poll_tsp_bounds hcap64
  have hpre_cp :
      (73#64 : BitVec 64) = SYS_PPOLL ∧
      0 < (BitVec.truncate 32 rb.x1).toNat ∧
      (BitVec.truncate 32 rb.x1).toNat ≤ FsState.maxOpenFds ∧
      rb.x0.toNat + (BitVec.truncate 32 rb.x1).toNat * 8 ≤ 18446744073709551616 ∧
      ValidPpollStdioBuf (BitVec.truncate 32 rb.x1).toNat ufdsBs ∧
      rb.sp - 32#64 + 16#64 ≠ 0#64 ∧
      (rb.sp - 32#64 + 16#64).toNat ≤ 18446744073709551600 ∧
      True ∧ True ∧ True ∧ True ∧
      (e1.kind = FdKind.stdio ∨ e1.kind = FdKind.localFile) ∧
      (e2.kind = FdKind.stdio ∨ e2.kind = FdKind.localFile) :=
    ⟨rfl, hnfds_pos, hnfds_max, hufds_nowrap, hufds_valid,
     htsp_ne, by omega, trivial, trivial, trivial, trivial, he1, he2⟩
  sym_stack_alloc 32
  sym_steps 5
  rw [htmo]
  sym_steps
  sym_call hcp
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0
  rw [hx0]
  have h0_lt : (0#64 : BitVec 64) < syscallErrThreshold := by decide
  sym_call hret
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0'
  rw [hx0']
  sym_steps
  sym_stack_free
  sym_ret

/-- `pollAtom` satisfies `pollStdioSpec`. -/
theorem poll_stdio_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ufdsBs rem : List (BitVec 8))
    (dq1 dq2 : Dfrac) (e1 e2 : FdEntry)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt pollAtom.id 0x64 = none)
    (hven_ret : pl.veneerAt pollAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.atomAddr pollAtom.id)
      (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (pollStdioSpec ufdsBs rem dq1 dq2 e1 e2) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [pollStdioSpec]
  apply Reaches.mono_pre extract_pre_pure
  apply Reaches.pure_left
  rintro ⟨hnfds_pos, hnfds_max, hufds_nowrap, hufds_valid, htmo, he1, he2⟩
  exact poll_stdio_atom_ok_aux onExit pl ufdsBs rem dq1 dq2 e1 e2
    (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl ∗
      CodeAtomLoaded syscall_retAtom pl)
    (AbiCallOk.mono_ctx (pollCtx_entails_cp pl)
      (syscall_cp_ppoll_stdio_sym_ok ufdsBs (leBytes64 0#64 ++ leBytes64 0#64) rem
        .full dq1 dq2 e1 e2 hsym_cp hsym_cp_c hndef_cp_c hven_cp_c))
    (AbiCallOk.mono_ctx (pollCtx_entails_ret pl)
      (syscall_ret_sym_fast_ok hsym_ret))
    hven_cp hven_ret rb hsp
    hnfds_pos hnfds_max hufds_nowrap hufds_valid htmo he1 he2

@[fn_spec "poll"]
theorem poll_stdio_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ufdsBs rem : List (BitVec 8))
    (dq1 dq2 : Dfrac) (e1 e2 : FdEntry)
    (hsym : pl.symAddr "poll" = pl.atomAddr pollAtom.id)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt pollAtom.id 0x64 = none)
    (hven_ret : pl.veneerAt pollAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.symAddr "poll")
      (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (pollStdioSpec ufdsBs rem dq1 dq2 e1 e2) := by
  rw [hsym]
  exact poll_stdio_atom_ok onExit pl ufdsBs rem dq1 dq2 e1 e2
    hsym_cp hsym_cp_c hndef_cp_c hsym_ret hven_cp_c hven_cp hven_ret

end VerifiedLibraries.MuslRust
end
