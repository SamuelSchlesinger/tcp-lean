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
import VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation

/-!
# MuslRust `__syscall_ret` Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet`)

Verifies GCC-compiled `syscall_retAtom` (`__syscall_ret`, `32`-byte stack frame) against both:
1. `syscallRetOkSpec`: non-error path (`rb.x0 < syscallErrThreshold`), requiring `0` callees and
   no `ErrnoOwn` resource.
2. `syscallRetSpec`: general contract across both non-error (`rb.x0 < syscallErrThreshold`) and
   negative-errno (`¬ rb.x0 < syscallErrThreshold`) returns, updating thread-local `ErrnoOwn` via
   `___errno_location` and returning `-1#64` on error.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

private theorem errnoOwn_intro (tp : BitVec 64) (val : BitVec 32) :
    (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full val) ⊢ ErrnoOwn := by
  unfold ErrnoOwn
  exact Entails.trans
    (sepExists_intro (fun v => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v) val)
    (sepExists_intro (fun tp' => ∃ₛ v, tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full v) tp)

private theorem errnoOwn_intro_ptsTo (tp : BitVec 64) (val : BitVec 32) :
    (tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 val)) ⊢ ErrnoOwn :=
  errnoOwn_intro tp val

private theorem cmn_0x1000_hi_cond_iff (r : BitVec 64) :
    ConditionHolds CondCode.HI (addPState r 4096#64) = true ↔
      ¬ r < syscallErrThreshold := by
  change (ConditionHolds .CS (addPState r 4096#64) &&
    ConditionHolds .NE (addPState r 4096#64)) = true ↔ ¬ r < syscallErrThreshold
  rw [conditionHolds_CS_addPState, conditionHolds_NE_addPState,
    Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  exact Pure.cmn_0x1000_hi_iff r

private theorem cmn_0x1000_hi_cond_false_iff (r : BitVec 64) :
    ConditionHolds CondCode.HI (addPState r 4096#64) = false ↔
      r < syscallErrThreshold := by
  rw [← Bool.not_eq_true, cmn_0x1000_hi_cond_iff]
  exact Classical.not_not

/-! ## 1. Fast Non-Error Path (`syscall_ret_ok_fast`) -/

/-- `syscall_retAtom` satisfies `syscallRetOkSpec` (`rb.x0 < syscallErrThreshold`, `32` B stack). -/
theorem syscall_ret_ok_fast (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr syscall_retAtom.id)
      (CodeAtomLoaded syscall_retAtom pl) syscallRetOkSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [syscallRetOkSpec]
  apply Reaches.mono_pre (P' := ⌜rb.x0 < syscallErrThreshold⌝ ∗
    (CodeAtomLoaded syscall_retAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 32))
  · sep_perm
  apply Reaches.pure_left
  intro hlt
  sym_stack_alloc 32
  sym_steps
  sym_branch hhi
  · exact absurd hlt ((cmn_0x1000_hi_cond_iff rb.x0).mp hhi)
  · sym_steps
    sym_stack_free
    sym_ret

@[fn_spec "__syscall_ret"]
theorem syscall_ret_sym_fast_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded syscall_retAtom pl) syscallRetOkSpec := by
  rw [hsym]
  exact syscall_ret_ok_fast onExit pl

/-! ## 2. General Success + Error Path (`syscall_ret_ok_full`) -/

private def errnoLocationCtxSpec (tp : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = tp - 0xa4#64⌝

private theorem errno_location_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id) :
    AbiCallOk onExit (pl.symAddr "___errno_location")
      (CodeAtomLoaded errno_locationAtom pl ∗ tpidrOwn .discarded tp)
      (errnoLocationCtxSpec tp) := by
  rw [hsym_errno]
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [errnoLocationCtxSpec]
  sym_steps
  sym_ret

private theorem syscall_ret_ok_full_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (tp : BitVec 64) (errnoVal : BitVec 32) :
    Reaches onExit (pl.atomAddr syscall_retAtom.id)
      ((tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) ∗
        ((CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl) ∗
          regsOwn rb ∗ StackBelow rb.sp 32))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 32 ∗ syscallRetSpec.post rb rb') := by
  dsimp only [syscallRetSpec]
  sym_stack_alloc 32
  sym_steps
  sym_branch hhi
  · have hnlt : ¬ rb.x0 < syscallErrThreshold := (cmn_0x1000_hi_cond_iff rb.x0).mp hhi
    simp only [hnlt, ↓reduceIte]
    sym_call (errno_location_ctx_ok tp hsym_errno)
    apply Reaches.assert_pure (φ := rb_ret.x0 = tp - 0xa4#64) (by sep_frame)
    intro hx0
    dsimp only [ptsToU32]
    rw [hx0]
    sym_steps
    sep_rw [errnoOwn_intro_ptsTo tp (BitVec.truncate 32 0#64 - BitVec.truncate 32 rb.x0)]
    sym_stack_free
    sym_ret
  · have hlt : rb.x0 < syscallErrThreshold := (cmn_0x1000_hi_cond_false_iff rb.x0).mp hhi
    simp only [hlt, ↓reduceIte]
    sep_rw [errnoOwn_intro tp errnoVal]
    sym_steps
    sym_stack_free
    sym_ret

/-- `syscall_retAtom` satisfies `syscallRetSpec` across both non-error and negative-errno inputs. -/
theorem syscall_ret_ok_full (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_retAtom.id)
      (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      syscallRetSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [syscallRetSpec]
  apply Reaches.mono_pre (P' :=
    (∃ₛ (tp : BitVec 64) (errnoVal : BitVec 32),
      tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) ∗
    ((CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl) ∗
      regsOwn rb ∗ StackBelow rb.sp 32))
  · unfold ErrnoOwn; sep_perm
  simp only [sepExists_sepConj_left]
  apply Reaches.exists_left
  intro tp
  apply Reaches.exists_left
  intro errnoVal
  exact syscall_ret_ok_full_aux onExit pl hsym_errno hven_errno rb hsp tp errnoVal

@[fn_spec "__syscall_ret"]
theorem syscall_ret_sym_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      syscallRetSpec := by
  rw [hsym]
  exact syscall_ret_ok_full onExit pl hsym_errno hven_errno

end VerifiedLibraries.MuslRust
end
