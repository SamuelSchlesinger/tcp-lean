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
# Musl `write` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Write`)

Verifies `writeAtom` (`write(1, buf, count)` on standard output) against
`muslStdoutWriteSpec dq bs outBytes`, composing `syscall_cp_write_sym_ok` (`bl __syscall_cp` at
`+0x28`) and `syscall_ret_sym_fast_ok` (`b __syscall_ret` tail-call at `+0x30`, `stackNeed := 32`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

private theorem extract_pre_pure {ctx : SepProp} {rb : MachineRegs} {cap : Nat} {φ : Prop}
    {rest : SepProp} :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜φ⌝ ∗ rest)) ⊢
    (⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest)) := by
  sep_perm

private theorem writeCtx_entails_cp (pl : LinkPlacement) :
    (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
    (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl) :=
  Entails.trans (sepConj_elim_right _ _)
    (sepConj_mono_right _ (sepConj_elim_left _ _))

private theorem writeCtx_entails_ret (pl : LinkPlacement) :
    (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
    CodeAtomLoaded syscall_retAtom pl :=
  Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))

private theorem write_atom_ok_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded writeAtom pl ∗ calleeCtx) (sccpWriteSpec dq bs outBytes))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded writeAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven_cp : pl.veneerAt writeAtom.id 0x28 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x30 = none)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (_hcnt : rb.x2 < syscallErrThreshold)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT) :
    Reaches onExit (pl.atomAddr writeAtom.id)
      ((CodeAtomLoaded writeAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 32 ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 32 ∗ (muslStdoutWriteSpec dq bs outBytes).post rb rb') := by
  dsimp only [muslStdoutWriteSpec]
  let n := min bs.length MAX_RW_COUNT
  sym_stack_alloc 16
  sym_steps
  have hsxtw :
      rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      (rb.x0.truncate 32).signExtend 64 := sbfm64_sxtw rb.x0
  have hfd64 : (rb.x0.truncate 32).signExtend 64 = 1#64 := by rw [hfd]; rfl
  rw [hsxtw, hfd64]
  sym_call hcp
  apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 n) (by sep_frame)
  intro hx0
  rw [hx0]
  sym_steps
  sym_stack_free
  have hlt_ret : BitVec.ofNat 64 n < syscallErrThreshold := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) (Nat.min_le_right _ _)) (by decide)
  sym_call hret

/-- `writeAtom` satisfies `muslStdoutWriteSpec dq bs outBytes`. -/
theorem write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt writeAtom.id 0x28 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.atomAddr writeAtom.id)
      (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdoutWriteSpec dq bs outBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [muslStdoutWriteSpec]
  apply Reaches.mono_pre extract_pre_pure
  apply Reaches.pure_left
  rintro ⟨hfd, hlen, hcnt, hzero⟩
  exact write_atom_ok_aux onExit pl dq bs outBytes
    (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl ∗
      CodeAtomLoaded syscall_retAtom pl)
    (AbiCallOk.mono_ctx (writeCtx_entails_cp pl)
      (syscall_cp_write_sym_ok dq bs outBytes hsym_cp hsym_cp_c hndef_cp_c hven_cp_c))
    (AbiCallOk.mono_ctx (writeCtx_entails_ret pl)
      (syscall_ret_sym_fast_ok hsym_ret))
    hven_cp hven_ret rb hsp hfd hlen hcnt hzero

@[fn_spec "write"]
theorem write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym : pl.symAddr "write" = pl.atomAddr writeAtom.id)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt writeAtom.id 0x28 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "write")
      (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdoutWriteSpec dq bs outBytes) := by
  rw [hsym]
  exact write_atom_ok onExit pl dq bs outBytes hsym_cp hsym_cp_c hndef_cp_c hsym_ret
    hven_cp_c hven_cp hven_ret

end VerifiedLibraries.MuslRust
end
