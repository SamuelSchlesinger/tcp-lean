/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallCp
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet

/-!
# Musl `read` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Read`)

Verifies `readAtom` (`read(0, buf, count)` on standard input) against `muslStdinReadSpec rem`,
composing `syscall_cp_read_sym_ok` (`bl __syscall_cp` at `+0x28`) and `syscall_ret_sym_fast_ok`
(`b __syscall_ret` tail-call at `+0x30`, `stackNeed := 32`).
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

private theorem readCtx_entails_cp (pl : LinkPlacement) :
    (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
    (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl) :=
  Entails.trans (sepConj_elim_right _ _)
    (sepConj_mono_right _ (sepConj_elim_left _ _))

private theorem readCtx_entails_ret (pl : LinkPlacement) :
    (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
    CodeAtomLoaded syscall_retAtom pl :=
  Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))

private theorem read_atom_ok_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rem : List (BitVec 8))
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded readAtom pl ∗ calleeCtx) (sccpReadSpec rem))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded readAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven_cp : pl.veneerAt readAtom.id 0x28 = none)
    (hven_ret : pl.veneerAt readAtom.id 0x30 = none)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hfd : rb.x0.truncate 32 = 0#32)
    (_hcnt : rb.x2 < syscallErrThreshold)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT) :
    Reaches onExit (pl.atomAddr readAtom.id)
      ((CodeAtomLoaded readAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 32 ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 32 ∗ (muslStdinReadSpec rem).post rb rb') := by
  dsimp only [muslStdinReadSpec]
  let n := min rb.x2.toNat MAX_RW_COUNT
  let chunk := rem.take n
  sym_stack_alloc 16
  sym_steps
  have hsxtw :
      rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      (rb.x0.truncate 32).signExtend 64 := sbfm64_sxtw rb.x0
  have hfd64 : (rb.x0.truncate 32).signExtend 64 = 0#64 := by rw [hfd]; rfl
  rw [hsxtw, hfd64]
  sym_call hcp
  apply Reaches.assert_pure
    (φ := rb_ret.x0 = BitVec.ofNat 64 chunk.length) (by sep_frame)
  intro hx0
  rw [hx0]
  sym_steps
  sym_stack_free
  have hchunk_le : chunk.length ≤ MAX_RW_COUNT := by
    dsimp only [chunk, n]
    rw [List.length_take]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  have hlt_ret : BitVec.ofNat 64 chunk.length < syscallErrThreshold := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) hchunk_le) (by decide)
  sym_call hret

/-- `readAtom` satisfies `muslStdinReadSpec rem`. -/
theorem read_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rem : List (BitVec 8))
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt readAtom.id 0x28 = none)
    (hven_ret : pl.veneerAt readAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.atomAddr readAtom.id)
      (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdinReadSpec rem) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [muslStdinReadSpec]
  apply Reaches.mono_pre extract_pre_pure
  apply Reaches.pure_left
  rintro ⟨hfd, hcnt, hzero⟩
  exact read_atom_ok_aux onExit pl rem
    (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl ∗
      CodeAtomLoaded syscall_retAtom pl)
    (AbiCallOk.mono_ctx (readCtx_entails_cp pl)
      (syscall_cp_read_sym_ok rem hsym_cp hsym_cp_c hndef_cp_c hven_cp_c))
    (AbiCallOk.mono_ctx (readCtx_entails_ret pl)
      (syscall_ret_sym_fast_ok hsym_ret))
    hven_cp hven_ret rb hsp hfd hcnt hzero

@[fn_spec "read"]
theorem read_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rem : List (BitVec 8))
    (hsym : pl.symAddr "read" = pl.atomAddr readAtom.id)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt readAtom.id 0x28 = none)
    (hven_ret : pl.veneerAt readAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "read")
      (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdinReadSpec rem) := by
  rw [hsym]
  exact read_atom_ok onExit pl rem hsym_cp hsym_cp_c hndef_cp_c hsym_ret
    hven_cp_c hven_cp hven_ret

end VerifiedLibraries.MuslRust
end
