/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.VDec.V2
import VerifiedLibraries.Musl.Proofs.ErrnoLocation
import VerifiedLibraries.Musl.Generated.SyscallRetDecomp

/-!
# Musl `__syscall_ret` Proofs (`VerifiedLibraries.Musl.Proofs.SyscallRet`)

Verifies `syscall_retAtom` (`__syscall_ret`) via ProofLib V2 (`ProofLib.VDec.V2` + `CallSpec` +
`ProofLib.IPM`) against both:
1. `syscallRetOkSpec`: fast non-error path (`rb.x0 < Pure.syscallErrThreshold`), requiring `0` stack
   bytes, `0` callees, and no `ErrnoOwn` resource.
2. `syscallRetSpec`: general contract across both non-error (`rb.x0 < Pure.syscallErrThreshold`) and
   negative-errno (`rb.x0 ≥ Pure.syscallErrThreshold`) returns, updating thread-local `ErrnoOwn` via
   `___errno_location` and returning `-1#64` on error.
-/

public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open AtomSep.IPM
open VDec.V2
open VerifiedLibraries.Musl.Generated.SyscallRetDecomp

/-! ## 1. Fast Non-Error Path (`syscall_ret_ok_fast`) -/

private def fastMachCFG : VDec.Lift.FnMachCFG :=
  { entry := 0
    symSigs := []
    blocks := [
      muslSyscallRet_blk_0,
      { startOff := 8, insts := [], term := none, isUnreachable := true },
      muslSyscallRet_blk_2
    ] }

private def fastHints : VDec.Lift.FnHints :=
  { muslSyscallRetHints with layout := { frameSize := 0, maxCalleeStack := 0, regions := [] } }

private def fastIR : VDec.IR.IRFn :=
  muslSyscallRetIR.markDeadBlocks [1]

private theorem fast_decompiled :
    VDec.Lift.checkFnDecompiled syscall_retAtom fastMachCFG fastHints fastIR = true := by
  decide +kernel

private theorem fast_all64 : fastHints.allBlockIn64 = true := by
  decide +kernel

/-- `syscall_retAtom` satisfies `syscallRetOkSpec` (`rb.x0 < Pure.syscallErrThreshold`, `0` stack). -/
theorem syscall_ret_ok_fast (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr syscall_retAtom.id)
      (CodeAtomLoaded syscall_retAtom pl) syscallRetOkSpec := by
  let cfg := CallCfg.ofFn pl fastMachCFG fastHints 0 .sysv
  let callees := v2CalleeEnv onExit cfg
  let irSpec : VDec.IR.IRCallSpec :=
    { pre := fun args => ⌜∃ x0 : BitVec 64, args = [.i64 x0] ∧ x0 < Pure.syscallErrThreshold⌝
      post := fun args rv => if cfg.validRets rv then ⌜rv = args⌝ else ∃ₛ R : SepProp, R }
  have hcallees :
      VDec.Lift.CalleeAbiEnv onExit syscall_retAtom pl (CodeAtomLoaded syscall_retAtom pl) 0
        fastMachCFG.symSigs callees fastMachCFG.sretSyms .sysv :=
    { call26_ok := by intro _ _ _ _ _ _ _ _ _ hsig; simp [fastMachCFG] at hsig
      symAddr_ok := by intro _ _ _ _ hsig; simp [fastMachCFG] at hsig
      selfCall_ok := by intro _ _ _ _ _ _ hsig; simp [fastMachCFG] at hsig }
  have hbridge : VDec.Lift.FnAbiBridge fastHints muslSyscallRetHints.blockIns[0] irSpec syscallRetOkSpec .sysv :=
    { stackEq := rfl
      pre_ok := fun rb0 => by
        dsimp only [syscallRetOkSpec, irSpec]
        iStart as %hlt
        iExists [.i64 rb0.x0]
        iFrame!
        simp [VDec.Lift.valsMatchEntryLocs, muslSyscallRetHints, MachineRegs.readReg64, MachineRegs.readGpr]
      post_ok := fun rb0 rb' args retVals _ hvm hret => by
        rcases args with _ | ⟨_ | x0 | _ | _, _ | _⟩ <;>
          try (simp [VDec.Lift.valsMatchEntryLocs, muslSyscallRetHints] at hvm; done)
        rcases retVals with _ | ⟨_ | rv | _ | _, _ | _⟩ <;>
          try (simp [VDec.Lift.valsMatchRetRegs, fastHints, muslSyscallRetHints] at hret; done)
        simp only [VDec.Lift.valsMatchEntryLocs, VDec.Lift.valsMatchRetRegs, fastHints,
          muslSyscallRetHints, MachineRegs.readReg64, MachineRegs.readGpr,
          List.getElem_cons_zero, and_true] at hvm hret
        have hv : cfg.validRets [.i64 rv] = true := rfl
        simp only [irSpec, syscallRetOkSpec, hv, ↓reduceIte]
        iStart as %heq
        iFrame!
        cases heq
        exact hret.trans hvm.symm }
  have hok : VDec.IR.IRFnOk fastIR callees irSpec := by
    intro allocaBase args
    refine VDec.IR.IRReaches.pure_left fun ⟨a0, hargs, hlt⟩ => ?_
    subst hargs
    have hall : fastIR.allocas = [] := rfl
    have hwp : VDec.IR.allocasUninit allocaBase [] 0 ⊢
        wpBlock onExit cfg fastIR allocaBase
          (fun rv => irSpec.post [.i64 a0] rv ∗ VDec.IR.allocasUninit allocaBase [] 0)
          fastIR.entry [.i64 a0] := by
      iStart as hall
      wp_steps
      wp_branch hlo
      · wp_steps
        wp_ret
        have hv : cfg.validRets [.i64 a0] = true := rfl
        simp only [irSpec, hv, ↓reduceIte]
        iFrame!
      · exfalso
        simp only [conditionHolds_CC_addPState, decide_eq_false_iff_not] at hlo
        exact hlo ((Pure.cmn_0xfff_no_carry_iff a0).mpr hlt)
    have hir := wpBlock_sound hwp
    rw [hall] at hir ⊢
    refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun rv => ?_) hir
    · cases hvr : cfg.validRets rv <;>
        simp only [irSpec, hvr, List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true,
          VDec.IR.allocasUninit, sepConj_emp] <;>
        exact Entails.rfl
    · cases hvr : cfg.validRets rv <;>
        simp only [irSpec, hvr, ↓reduceIte, Bool.false_eq_true,
          VDec.IR.allocasUninit, sepConj_emp] <;>
        exact Entails.rfl
  exact VDec.Lift.liftFnAtom_sound syscall_retAtom fastMachCFG fastHints fastIR
    callees irSpec syscallRetOkSpec muslSyscallRetHints.blockIns[0]
    Entails.rfl fast_decompiled fast_all64 rfl hcallees hbridge hok v2CalleeEnv_calleeAddrOk

@[fn_spec "__syscall_ret"]
theorem syscall_ret_sym_fast_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded syscall_retAtom pl) syscallRetOkSpec := by
  rw [hsym]
  exact syscall_ret_ok_fast onExit pl

/-! ## 2. General Success + Error Path (`syscall_ret_ok_full`) -/

private def errnoLocationCallSpec (tp : BitVec 64) : CallSpec :=
  .fn0 (stackNeed := 0)
    (pre := tpidrOwn .discarded tp)
    (post := fun r => tpidrOwn .discarded tp ∗ ⌜r = tp - 0xa4#64⌝)

private theorem errno_location_v2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id) :
    CodeAtomLoaded errno_locationAtom pl ⊢
      FnSpecAt onExit (pl.symAddr "___errno_location") (errnoLocationCallSpec tp) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl 0)
    (fun _ => Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (errno_location_alias_sym_ok tp hsym_errno)

private abbrev syscallRetCallSpec : CallSpec :=
  .fn1 (stackNeed := 16)
    (pre := fun _ => ErrnoOwn)
    (post := fun x0 r =>
      ErrnoOwn ∗ ⌜r = if x0 < Pure.syscallErrThreshold then x0 else -1#64⌝)

private theorem errnoOwn_open :
    ErrnoOwn ⊢ ∃ₛ (tp : BitVec 64) (errnoVal : BitVec 32),
      tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 errnoVal) := by
  unfold ErrnoOwn
  exact Entails.rfl

private theorem errnoOwn_pack (tp : BitVec 64) (val : BitVec 32) :
    (tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 val)) ⊢ ErrnoOwn := by
  unfold ErrnoOwn ptsToU32
  iStart as [htp hmem]
  iExists tp
  iExists val
  iFrame!

/-- `syscall_retAtom` satisfies `syscallRetSpec` across both non-error and negative-errno inputs. -/
theorem syscall_ret_ok_full (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x10 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_retAtom.id)
      (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      syscallRetSpec := by
  refine abiCallOk_of_fnSpecAt_conseq (spec := syscallRetCallSpec) (Nat.le_refl 16)
    (fun _ => Entails.rfl)
    (fun _ _ _ => Entails.rfl) ?_
  have hven : (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl) ⊢
      AtomVeneersLoaded syscall_retAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs (by
      simp [muslSyscallRet_relocs_eq, hven_errno]))
  refine liftFn_sound_decompiled syscall_retAtom muslSyscallRetMachCFG muslSyscallRetHints
    muslSyscallRetIR syscallRetCallSpec
    (sepConj_elim_left _ _) hven muslSyscallRet_decompiled ?_
  v2_start
  wp_steps
  wp_branch hlo
  · simp only [conditionHolds_CC_addPState, decide_eq_true_eq] at hlo
    have hlt : a0 < Pure.syscallErrThreshold := (Pure.cmn_0xfff_no_carry_iff a0).mp hlo
    wp_steps
    wp_ret_raw
    simp only [sepConj_emp, hlt, ↓reduceIte]
    iFrame!
  · simp only [conditionHolds_CC_addPState, decide_eq_false_iff_not] at hlo
    have hnlt : ¬ a0 < Pure.syscallErrThreshold :=
      fun h => hlo ((Pure.cmn_0xfff_no_carry_iff a0).mpr h)
    iDestruct (errnoOwn_open) as ⟨tp, ⟨errnoVal, [htpidr herrno]⟩⟩
    iDestruct (errno_location_v2_ok (onExit := onExit) tp hsym_errno) as #hspecErrno
    wp_steps
    wp_call (errnoLocationCallSpec tp)
    iFrame
    dsimp only [errnoLocationCallSpec, CallSpec.fn0]
    iFrame
    iIntros r0 [htpidr %hx0]
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64] at hx0
    subst r0
    wp_steps
    wp_jump
    wp_steps
    wp_ret_raw
    simp only [sepConj_emp, hnlt, ↓reduceIte]
    iSplitL [htpidr herrno]
    · iApply (errnoOwn_pack tp (0#32 - a0.truncate 32))
      iFrame!
    · iFrame!

@[fn_spec "__syscall_ret"]
theorem syscall_ret_sym_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x10 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      syscallRetSpec := by
  rw [hsym]
  exact syscall_ret_ok_full onExit pl hsym_errno hven_errno

end VerifiedLibraries.Musl
end
