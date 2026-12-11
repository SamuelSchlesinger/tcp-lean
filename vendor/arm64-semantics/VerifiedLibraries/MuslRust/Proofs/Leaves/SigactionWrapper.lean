/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionBase
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionLibcSpecs
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy

/-!
# `__get_handler_set` and `sigaction` / `__sigaction` (`VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionWrapper`)

Verifies:
- `get_handler_setAtom` (`@[fn_spec "__get_handler_set"]`, `16` bytes, `.jump26` to `memcpy`), and
- `sigactionAtom` (`@[fn_spec "sigaction"]` and `@[fn_spec "__sigaction"]`, `180` bytes,
  `stackNeed := 224`, covering `QueryNull`, `QueryOldUninit`, `QueryOld`, `SetNull`,
  `SetOldUninit`, and `SetOld`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Reaches
open AtomSep.ObjLink

/-! ## 1. `__get_handler_set` (`get_handler_setAtom`, `stackNeed := 0`) -/

/-- Persistent code context required by `__get_handler_set`. -/
def getHandlerSetCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded get_handler_setAtom pl ∗ CodeAtomLoaded memcpyAtom pl

instance instSepPersistentGetHandlerSetCodeCtx (pl : LinkPlacement) :
    SepPersistent (getHandlerSetCodeCtx pl) :=
  inferInstanceAs (SepPersistent (_ ∗ _))

/-- Contract for `__get_handler_set(set)` writing into `ptsToUninit set 8`. -/
def getHandlerSetUninitSpec (pl : LinkPlacement) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 8 ∗
    MuslSigactionGlobals pl
  post := fun rb rb' =>
    ∃ₛ setBytes : List (BitVec 8),
      ⌜setBytes.length = 8 ∧ rb'.x0 = rb.x0⌝ ∗
      ptsTo rb.x0 .full setBytes ∗
      MuslSigactionGlobals pl

#derive_abi_frames getHandlerSetUninitSpec

/-- Contract for `__get_handler_set(set)` overwriting `ptsTo set .full dstBs` (`dstBs.length = 8`). -/
def getHandlerSetSpec (pl : LinkPlacement) (dstBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜dstBs.length = 8 ∧ rb.x0.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full dstBs ∗
    MuslSigactionGlobals pl
  post := fun rb rb' =>
    ∃ₛ setBytes : List (BitVec 8),
      ⌜setBytes.length = 8 ∧ rb'.x0 = rb.x0⌝ ∗
      ptsTo rb.x0 .full setBytes ∗
      MuslSigactionGlobals pl

#derive_abi_frames getHandlerSetSpec

/-- `get_handler_setAtom` satisfies `getHandlerSetUninitSpec pl`. -/
theorem get_handler_set_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (_hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_0c : pl.veneerAt get_handler_setAtom.id 0x0c = none) :
    AbiCallOk onExit (pl.atomAddr get_handler_setAtom.id)
      (getHandlerSetCodeCtx pl) (getHandlerSetUninitSpec pl) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [getHandlerSetUninitSpec, MuslSigactionGlobals]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0.toNat + 8 ≤ 2 ^ 64⌝ ∗
      ((∃ₛ hs0 : BitVec 32, ∃ₛ hs1 : BitVec 32, ∃ₛ unmask : BitVec 32, ∃ₛ eintr : BitVec 32,
          ⌜MuslSigactionGlobalsInv hs0 hs1 unmask eintr ∧
            (pl.atomAddr handler_setAtom.id).toNat % 8 = 0 ∧
            (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64 ∧
            (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0 ∧
            (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0⌝ ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
          ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
          ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr) ∗
        (getHandlerSetCodeCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗ ptsToUninit rb.x0 8)))
  · sep_perm
  apply Reaches.pure_left
  intro hdst_nw
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro hs0
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro hs1
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro unmask
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro eintr
  apply Reaches.mono_pre (P' :=
    ⌜MuslSigactionGlobalsInv hs0 hs1 unmask eintr ∧
      (pl.atomAddr handler_setAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64 ∧
      (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0 ∧
      (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0⌝ ∗
      (getHandlerSetCodeCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
        ptsToUninit rb.x0 8 ∗
        (ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
         ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1) ∗
        ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
        ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hinv, hhs_al, hhs_nw, hun_al, hei_al⟩
  have hmerge_hs :
      (ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
       ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1) =
        ptsTo (pl.atomAddr handler_setAtom.id) .full (leBytes32 hs0 ++ leBytes32 hs1) := by
    dsimp only [ptsToU32]
    rw [ptsTo_append (by simp only [leBytes32, List.length_cons, List.length_nil]; omega)]
    rfl
  rw [hmerge_hs]
  sym_steps 3
  norm_regs
  have hpage :
      Add.add (Obj.pageOf (pl.atomAddr handler_setAtomId))
        (Obj.lo12Of (pl.atomAddr handler_setAtomId)) =
        pl.atomAddr handler_setAtom.id :=
    pageOf_add_lo12Of (pl.atomAddr handler_setAtomId)
  rw [hpage]
  sym_jump
  rw [hsym_memcpy]
  let srcBs : List (BitVec 8) := leBytes32 hs0 ++ leBytes32 hs1
  have hsrc_len : srcBs.length = 8 := rfl
  let globRest : SepProp :=
    ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
    ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr
  let rb1 : MachineRegs :=
    { rb with x1 := pl.atomAddr handler_setAtom.id, x2 := 8#64 }
  have hframed :=
    AbiCallOk.frame globRest
      (memcpy_uninit_atom_ok onExit pl .full srcBs)
      rb1 0 hsp (Nat.le_refl 0)
  dsimp only [AbiSpec.frame, memcpyUninitSpec] at hframed
  refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hframed)
  · intro pc'
    apply sepConj_mono Entails.rfl
    apply sepExists_mono
    intro rb'
    have hcs : (⌜CalleeSavedPreserved rb1 rb'⌝ : SepProp) ⊢ ⌜CalleeSavedPreserved rb rb'⌝ :=
      pure_elim (fun h => pure_intro (CalleeSavedPreserved.trans {} h))
    dsimp only [rb1, srcBs, globRest]
    refine sepConj_mono hcs (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    rw [← hmerge_hs]
    refine Entails.trans ?_
      (sepExists_intro
        (fun sb => ⌜sb.length = 8 ∧ rb'.x0 = rb.x0⌝ ∗
          ptsTo rb.x0 .full sb ∗
          (∃ₛ a0 : BitVec 32, ∃ₛ a1 : BitVec 32, ∃ₛ u0 : BitVec 32, ∃ₛ e0 : BitVec 32,
            ⌜MuslSigactionGlobalsInv a0 a1 u0 e0 ∧
              (pl.atomAddr handler_setAtom.id).toNat % 8 = 0 ∧
              (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64 ∧
              (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0 ∧
              (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0⌝ ∗
            ptsToU32 (pl.atomAddr handler_setAtom.id) .full a0 ∗
            ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full a1 ∗
            ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full u0 ∗
            ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full e0))
        (leBytes32 hs0 ++ leBytes32 hs1))
    rw [← pure_sepConj_pure]
    have hglob :
        (ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
          ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
          ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr) ⊢
        (∃ₛ a0 : BitVec 32, ∃ₛ a1 : BitVec 32, ∃ₛ u0 : BitVec 32, ∃ₛ e0 : BitVec 32,
          ⌜MuslSigactionGlobalsInv a0 a1 u0 e0 ∧
            (pl.atomAddr handler_setAtom.id).toNat % 8 = 0 ∧
            (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64 ∧
            (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0 ∧
            (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0⌝ ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id) .full a0 ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full a1 ∗
          ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full u0 ∗
          ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full e0) := by
      refine Entails.trans ?_ (sepExists_intro _ hs0)
      refine Entails.trans ?_ (sepExists_intro _ hs1)
      refine Entails.trans ?_ (sepExists_intro _ unmask)
      refine Entails.trans ?_ (sepExists_intro _ eintr)
      have hp : MuslSigactionGlobalsInv hs0 hs1 unmask eintr ∧
          (pl.atomAddr handler_setAtom.id).toNat % 8 = 0 ∧
          (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64 ∧
          (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0 ∧
          (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0 :=
        ⟨hinv, hhs_al, hhs_nw, hun_al, hei_al⟩
      sep_cancel
    refine Entails.trans ?_
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hglob))
    sep_cancel
  · have hpure : srcBs.length = (8#64 : BitVec 64).toNat ∧
        rb.x0.toNat + (8#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
        (pl.atomAddr handler_setAtom.id).toNat + (8#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
      refine ⟨hsrc_len, ?_, ?_⟩
      · change rb.x0.toNat + 8 ≤ 2 ^ 64; exact hdst_nw
      · change (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64; exact hhs_nw
    dsimp only [getHandlerSetCodeCtx, rb1, srcBs, globRest]
    change (CodeAtomLoaded get_handler_setAtom pl ∗ CodeAtomLoaded memcpyAtom pl) ∗
        regsOwn rb1 ∗ StackBelow rb.sp 0 ∗ ptsToUninit rb.x0 8 ∗
        ptsTo (pl.atomAddr handler_setAtomId) .full (leBytes32 hs0 ++ leBytes32 hs1) ∗
        ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
        ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ⊢ _
    sep_cancel

/-- `get_handler_setAtom` satisfies `getHandlerSetSpec pl dstBs`. -/
theorem get_handler_set_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dstBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_0c : pl.veneerAt get_handler_setAtom.id 0x0c = none) :
    AbiCallOk onExit (pl.atomAddr get_handler_setAtom.id)
      (getHandlerSetCodeCtx pl) (getHandlerSetSpec pl dstBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [getHandlerSetSpec]
  apply Reaches.mono_pre (P' :=
    ⌜dstBs.length = 8 ∧ rb.x0.toNat + 8 ≤ 2 ^ 64⌝ ∗
      (ptsTo rb.x0 .full dstBs ∗
        (getHandlerSetCodeCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗ MuslSigactionGlobals pl)))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hdst_len, hdst_nw⟩
  have huninit : ptsTo rb.x0 .full dstBs ⊢ |==> ptsToUninit rb.x0 8 := by
    rw [← hdst_len]
    exact ptsTo_uninit_of_full rb.x0 dstBs
  refine Reaches.bupd_left
    (Entails.trans (sepConj_mono huninit Entails.rfl) (bupd_frame_r _ _)) ?_
  have hcall :=
    get_handler_set_uninit_atom_ok onExit pl hsym_memcpy hndef_memcpy hven_0c
      rb 0 hsp (Nat.le_refl 0)
  dsimp only [getHandlerSetUninitSpec] at hcall
  refine Reaches.mono_pre ?_ hcall
  sep_cancel

@[fn_spec "__get_handler_set"]
theorem get_handler_set_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__get_handler_set" = pl.atomAddr get_handler_setAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_0c : pl.veneerAt get_handler_setAtom.id 0x0c = none) :
    AbiCallOk onExit (pl.symAddr "__get_handler_set")
      (getHandlerSetCodeCtx pl) (getHandlerSetUninitSpec pl) := by
  rw [hsym]
  exact get_handler_set_uninit_atom_ok onExit pl hsym_memcpy hndef_memcpy hven_0c

@[fn_spec "__get_handler_set"]
theorem get_handler_set_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dstBs : List (BitVec 8))
    (hsym : pl.symAddr "__get_handler_set" = pl.atomAddr get_handler_setAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_0c : pl.veneerAt get_handler_setAtom.id 0x0c = none) :
    AbiCallOk onExit (pl.symAddr "__get_handler_set")
      (getHandlerSetCodeCtx pl) (getHandlerSetSpec pl dstBs) := by
  rw [hsym]
  exact get_handler_set_atom_ok onExit pl dstBs hsym_memcpy hndef_memcpy hven_0c

/-! ## 2. `sigaction` & `__sigaction` (`sigactionAtom`, `stackNeed := 224`) -/

/-- Persistent code context required by `sigaction` / `__sigaction`. -/
def sigactionCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded sigactionAtom pl ∗ libcSigactionCodeCtx pl

instance instSepPersistentSigactionCodeCtx (pl : LinkPlacement) :
    SepPersistent (sigactionCodeCtx pl) :=
  inferInstanceAs (SepPersistent (_ ∗ _))

/-- Contract for `sigaction(sig, NULL, NULL)` (`stackNeed := 224`). -/
def sigactionQueryNullSpec : AbiSpec where
  stackNeed := 224
  pre := libcSigactionQueryNullSpec.pre
  post := libcSigactionQueryNullSpec.post

#derive_abi_frames sigactionQueryNullSpec

/-- Contract for `sigaction(sig, NULL, oldact)` into uninitialized `oldact` slices (`stackNeed := 224`). -/
def sigactionQueryOldUninitSpec : AbiSpec where
  stackNeed := 224
  pre := libcSigactionQueryOldUninitSpec.pre
  post := libcSigactionQueryOldUninitSpec.post

#derive_abi_frames sigactionQueryOldUninitSpec

/-- Contract for `sigaction(sig, NULL, oldact)` into uninitialized `oldact` slices
    under exclusive `sigActionsOwn acts` (`stackNeed := 224`). -/
def sigactionQueryOldOwnUninitSpec (acts : BitVec 32 → SigAction) : AbiSpec where
  stackNeed := 224
  pre := (libcSigactionQueryOldOwnUninitSpec acts).pre
  post := (libcSigactionQueryOldOwnUninitSpec acts).post

#derive_abi_frames sigactionQueryOldOwnUninitSpec

/-- Contract for `sigaction(sig, NULL, oldact)` overwriting 152-byte `oldBs` (`stackNeed := 224`). -/
def sigactionQueryOldSpec (oldBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 224
  pre := (libcSigactionQueryOldSpec oldBs).pre
  post := (libcSigactionQueryOldSpec oldBs).post

#derive_abi_frames sigactionQueryOldSpec

/-- Contract for `sigaction(sig, act, NULL)` (`stackNeed := 224`). -/
def sigactionSetNullSpec (pl : LinkPlacement) (dqThr dqAct : Dfrac)
    (thrByte : BitVec 8) (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 224
  pre := (libcSigactionSetNullSpec pl dqThr dqAct thrByte acts actBs).pre
  post := (libcSigactionSetNullSpec pl dqThr dqAct thrByte acts actBs).post

#derive_abi_frames sigactionSetNullSpec

/-- Contract for `sigaction(sig, act, oldact)` into uninitialized `oldact` slices (`stackNeed := 224`). -/
def sigactionSetOldUninitSpec (pl : LinkPlacement) (dqThr dqAct : Dfrac)
    (thrByte : BitVec 8) (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 224
  pre := (libcSigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs).pre
  post := (libcSigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs).post

#derive_abi_frames sigactionSetOldUninitSpec

/-- Contract for `sigaction(sig, act, oldact)` overwriting 152-byte `oldBs` (`stackNeed := 224`). -/
def sigactionSetOldSpec (pl : LinkPlacement) (dqThr dqAct : Dfrac)
    (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 224
  pre := (libcSigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs).pre
  post := (libcSigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs).post

#derive_abi_frames sigactionSetOldSpec

private theorem ValidMuslSignum.sigaction_range {sig : BitVec 32} (h : ValidMuslSignum sig) :
    ConditionHolds .LS (subPState (sig - 1#32) 63#32) = true ∧
    ConditionHolds .LS (subPState (sig - 32#32) 2#32) = false ∧
    (sig == 6#32) = false := by
  obtain ⟨hlo, hhi, hne_abrt, _, _, hnon_internal⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [conditionHolds_LS_subPState, decide_eq_true_eq, BitVec.le_def,
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ sig.toNat; omega)]
    change sig.toNat - 1 ≤ 63
    omega
  · rw [conditionHolds_LS_subPState, decide_eq_false_iff_not, BitVec.le_def]
    rcases hnon_internal with hlt32 | hge35
    · rw [BitVec.toNat_sub]
      change ¬ ((4294967296 - 32 + sig.toNat) % 4294967296 ≤ 2)
      omega
    · rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 32 ≤ sig.toNat; omega)]
      change ¬ (sig.toNat - 32 ≤ 2)
      omega
  · rw [beq_eq_false_iff_ne]
    exact hne_abrt

set_option maxRecDepth 2048 in
private theorem step_sigaction_ccmp_18 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hls : ConditionHolds .LS rb.pstate = true)
    (hcont : Reaches onExit (pl.atomAddr sigactionAtom.id + 28#64)
      (sigactionCodeCtx pl ∗
        regsOwn (rb.setPState
          (subPState
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (rb.readReg64 (.gpr 3#5)))))
            (BitVec.truncate 32 (BitVec.zeroExtend 64 2#5)))) ∗ R) post) :
    Reaches onExit (pl.atomAddr sigactionAtom.id + 24#64)
      (sigactionCodeCtx pl ∗ regsOwn rb ∗ R) post := by
  have hlen : sigactionAtom.bytes.length = 180 := rfl
  have hw : word32OfBytesLE sigactionAtom.bytes 24 = 0x7a429860#32 := rfl
  refine step_atom_pure_noReloc (ctx := sigactionCodeCtx pl) (atom := sigactionAtom) (off := 24)
    (inst := .condCompareImm .W32 true (.gpr 3#5) 2#5 0#4 .LS)
    (by dsimp only [sigactionCodeCtx]; exact sepConj_elim_left _ _)
    (hoff_align := by decide) (hoff_bound := by omega)
    (hnone := by decide) (halign_atom := by decide)
    (hdec := by rw [hw]; rfl) (heval := ?_) (hcont := hcont)
  dsimp only [evalPureInstr?, evalCondComparePure]
  rw [hls, BitVec.add_assoc]
  rfl

private def mkDelegatedNullSpec (Pre : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (Post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : AbiSpec where
  stackNeed := 144
  pre := fun rb => Pre rb.x0 rb.x1 rb.x2
  post := fun rb rb' => ⌜rb'.x0 = 0#64⌝ ∗ Post rb.x0 rb.x1 rb.x2

private #derive_abi_frames mkDelegatedNullSpec

private theorem sigaction_delegates_null {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Pre : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (Post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hcallee : AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl) (mkDelegatedNullSpec Pre Post))
    (hvalid_pre : ∀ x0 x1 x2, Pre x0 x1 x2 ⊢ ⌜ValidMuslSignum (x0.truncate 32)⌝) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl)
      { stackNeed := 224
        pre := fun rb => Pre rb.x0 rb.x1 rb.x2
        post := fun rb rb' => ⌜rb'.x0 = 0#64⌝ ∗ Post rb.x0 rb.x1 rb.x2 } := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only
  apply Reaches.assert_pure (φ := ValidMuslSignum (rb.x0.truncate 32))
    (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (hvalid_pre rb.x0 rb.x1 rb.x2))))
  intro hvalid
  obtain ⟨hls63, hls2, hne6⟩ := hvalid.sigaction_range
  sym_stack_alloc 80
  sym_steps 6
  have ha32 : (rb.sp - 80#64) + 16#64 + 16#64 = (rb.sp - 80#64) + 32#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha32]
  norm_regs
  refine step_sigaction_ccmp_18 (by dsimp only; exact hls63) ?_
  norm_regs
  sym_branch hbls
  · exfalso
    rw [conditionHolds_LS_subPState] at hls2
    exact Bool.false_ne_true (hls2.symm.trans hbls)
  · sym_steps 2
    norm_regs
    sym_branch hbeq
    · exact False.elim (Bool.false_ne_true (hne6.symm.trans hbeq))
    · norm_regs
      sym_call hcallee
      apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
      intro hx0_ret
      sym_steps 4
      norm_regs
      rw [hx0_ret]
      sym_stack_free
      sym_ret

private def mkDelegatedOldSpec (Pre : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (Post : SigAction → BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : AbiSpec where
  stackNeed := 144
  pre := fun rb => Pre rb.x0 rb.x1 rb.x2
  post := fun rb rb' => ∃ₛ oldSa : SigAction, ⌜rb'.x0 = 0#64⌝ ∗ Post oldSa rb.x0 rb.x1 rb.x2

private #derive_abi_frames mkDelegatedOldSpec

private theorem sigaction_delegates_old {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Pre : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (Post : SigAction → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hcallee : AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl) (mkDelegatedOldSpec Pre Post))
    (hvalid_pre : ∀ x0 x1 x2, Pre x0 x1 x2 ⊢ ⌜ValidMuslSignum (x0.truncate 32)⌝) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl)
      { stackNeed := 224
        pre := fun rb => Pre rb.x0 rb.x1 rb.x2
        post := fun rb rb' => ∃ₛ oldSa : SigAction, ⌜rb'.x0 = 0#64⌝ ∗ Post oldSa rb.x0 rb.x1 rb.x2 } := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only
  apply Reaches.assert_pure (φ := ValidMuslSignum (rb.x0.truncate 32))
    (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (hvalid_pre rb.x0 rb.x1 rb.x2))))
  intro hvalid
  obtain ⟨hls63, hls2, hne6⟩ := hvalid.sigaction_range
  sym_stack_alloc 80
  sym_steps 6
  have ha32 : (rb.sp - 80#64) + 16#64 + 16#64 = (rb.sp - 80#64) + 32#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha32]
  norm_regs
  refine step_sigaction_ccmp_18 (by dsimp only; exact hls63) ?_
  norm_regs
  sym_branch hbls
  · exfalso
    rw [conditionHolds_LS_subPState] at hls2
    exact Bool.false_ne_true (hls2.symm.trans hbls)
  · sym_steps 2
    norm_regs
    sym_branch hbeq
    · exact False.elim (Bool.false_ne_true (hne6.symm.trans hbeq))
    · norm_regs
      sym_call hcallee
      apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64)
        (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _)
            (Entails.trans (sepConj_elim_right _ _)
              (Entails.trans (sepConj_elim_left _ _)
                (sepExists_elim (fun _ => sepConj_elim_left _ _))))))
      intro hx0_ret
      sym_steps 4
      norm_regs
      rw [hx0_ret]
      sym_stack_free
      sym_ret

/-- `sigactionAtom` satisfies `sigactionQueryNullSpec`. -/
theorem sigaction_query_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) sigactionQueryNullSpec := by
  have hcall : AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl)
      (mkDelegatedNullSpec
        (fun x0 x1 x2 => ⌜ValidMuslSignum (x0.truncate 32) ∧ x1 = 0#64 ∧ x2 = 0#64⌝)
        (fun _ _ _ => emp)) := by
    intro rb cap hsp hcap
    have h0 := libc_sigaction_query_null_sym_ok (onExit := onExit)
      hsym_libc hsym_ret hven_170 rb cap hsp hcap
    dsimp only [libcSigactionQueryNullSpec, mkDelegatedNullSpec] at h0 ⊢
    refine Reaches.mono_post ?_ h0
    intro pc'
    simp only [sepConj_emp]
    exact Entails.rfl
  have hdel := sigaction_delegates_null
    (fun x0 x1 x2 => ⌜ValidMuslSignum (x0.truncate 32) ∧ x1 = 0#64 ∧ x2 = 0#64⌝)
    (fun _ _ _ => emp) hven_2c hcall
    (by
      intro x0 x1 x2
      apply pure_elim
      rintro ⟨hv, _, _⟩
      exact pure_intro hv)
  intro rb cap hsp hcap
  have h1 := hdel rb cap hsp hcap
  dsimp only [sigactionQueryNullSpec, libcSigactionQueryNullSpec] at h1 ⊢
  refine Reaches.mono_post ?_ h1
  intro pc'
  simp only [sepConj_emp]
  exact Entails.rfl

/-- `sigactionAtom` satisfies `sigactionQueryOldUninitSpec`. -/
theorem sigaction_query_old_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) sigactionQueryOldUninitSpec := by
  exact sigaction_delegates_old
    (fun x0 x1 x2 =>
      ⌜ValidMuslSignum (x0.truncate 32) ∧ x1 = 0#64 ∧ x2 ≠ 0#64 ∧ x2.toNat + 152 ≤ 2 ^ 64⌝ ∗
      ptsToUninit x2 16 ∗ ptsToUninit (x2 + 0x88#64) 4)
    (fun oldSa _ _ x2 =>
      ptsTo x2 .full (leBytes64 oldSa.handler ++ leBytes64 oldSa.mask) ∗
      ptsTo (x2 + 0x88#64) .full (leBytes32 (oldSa.flags.truncate 32)))
    hven_2c
    (libc_sigaction_query_old_uninit_sym_ok hsym_libc hsym_memcpy hsym_ret hven_170 hven_1a0)
    (by
      intro x0 x1 x2
      refine Entails.trans (sepConj_elim_left _ _) ?_
      apply pure_elim
      rintro ⟨hv, _⟩
      exact pure_intro hv)

/-- `sigactionAtom` satisfies `sigactionQueryOldOwnUninitSpec acts`. -/
theorem sigaction_query_old_own_uninit_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (acts : BitVec 32 → SigAction)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (sigactionQueryOldOwnUninitSpec acts) := by
  exact sigaction_delegates_null
    (fun x0 x1 x2 =>
      ⌜ValidMuslSignum (x0.truncate 32) ∧ x1 = 0#64 ∧ x2 ≠ 0#64 ∧ x2.toNat + 152 ≤ 2 ^ 64⌝ ∗
      sigActionsOwn acts ∗
      ptsToUninit x2 16 ∗ ptsToUninit (x2 + 0x88#64) 4)
    (fun x0 _ x2 =>
      sigActionsOwn acts ∗
      ptsTo x2 .full (leBytes64 (acts (x0.truncate 32)).handler ++
        leBytes64 (acts (x0.truncate 32)).mask) ∗
      ptsTo (x2 + 0x88#64) .full (leBytes32 ((acts (x0.truncate 32)).flags.truncate 32)))
    hven_2c
    (libc_sigaction_query_old_own_uninit_sym_ok acts
      hsym_libc hsym_memcpy hsym_ret hven_170 hven_1a0)
    (by
      intro x0 x1 x2
      refine Entails.trans (sepConj_elim_left _ _) ?_
      apply pure_elim
      rintro ⟨hv, _⟩
      exact pure_intro hv)

/-- `sigactionAtom` satisfies `sigactionQueryOldSpec oldBs`. -/
theorem sigaction_query_old_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldBs : List (BitVec 8))
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (sigactionQueryOldSpec oldBs) := by
  exact sigaction_delegates_old
    (fun x0 x1 x2 =>
      ⌜ValidMuslSignum (x0.truncate 32) ∧ x1 = 0#64 ∧ x2 ≠ 0#64 ∧
        x2.toNat + 152 ≤ 2 ^ 64 ∧ oldBs.length = 152⌝ ∗
      ptsTo x2 .full oldBs)
    (fun oldSa _ _ x2 => ptsTo x2 .full (muslWriteOldSigaction oldBs oldSa))
    hven_2c
    (libc_sigaction_query_old_sym_ok oldBs hsym_libc hsym_memcpy hsym_ret hven_170 hven_1a0)
    (by
      intro x0 x1 x2
      refine Entails.trans (sepConj_elim_left _ _) ?_
      apply pure_elim
      rintro ⟨hv, _⟩
      exact pure_intro hv)

/-- `sigactionAtom` satisfies `sigactionSetNullSpec`. -/
theorem sigaction_set_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (sigactionSetNullSpec pl dqThr dqAct thrByte acts actBs) := by
  exact sigaction_delegates_null
    (fun x0 x1 x2 =>
      ⌜x1 ≠ 0#64 ∧ x1.toNat + 152 ≤ 2 ^ 64 ∧ x2 = 0#64 ∧
        ValidMuslSigactionSet (x0.truncate 32) actBs⌝ ∗
      sigActionsOwn acts ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo x1 dqAct actBs)
    (fun x0 x1 _ =>
      (∃ₛ newSa : SigAction, sigActionsOwn (updateSigActions acts (x0.truncate 32) newSa)) ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo x1 dqAct actBs)
    hven_2c
    (libc_sigaction_set_null_sym_ok dqThr dqAct thrByte acts actBs
      hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170)
    (by
      intro x0 x1 x2
      refine Entails.trans (sepConj_elim_left _ _) ?_
      apply pure_elim
      rintro ⟨_, _, _, hv⟩
      exact pure_intro hv.2.1)

/-- `sigactionAtom` satisfies `sigactionSetOldUninitSpec`. -/
theorem sigaction_set_old_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (sigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs) := by
  exact sigaction_delegates_old
    (fun x0 x1 x2 =>
      ⌜x1 ≠ 0#64 ∧ x1.toNat + 152 ≤ 2 ^ 64 ∧ x2 ≠ 0#64 ∧ x2.toNat + 152 ≤ 2 ^ 64 ∧
        ValidMuslSigactionSet (x0.truncate 32) actBs⌝ ∗
      sigActionsOwn acts ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo x1 dqAct actBs ∗
      ptsToUninit x2 16 ∗
      ptsToUninit (x2 + 0x88#64) 4)
    (fun newSa x0 x1 x2 =>
      sigActionsOwn (updateSigActions acts (x0.truncate 32) newSa) ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo x1 dqAct actBs ∗
      ptsTo x2 .full (leBytes64 (acts (x0.truncate 32)).handler ++
        leBytes64 (acts (x0.truncate 32)).mask) ∗
      ptsTo (x2 + 0x88#64) .full (leBytes32 ((acts (x0.truncate 32)).flags.truncate 32)))
    hven_2c
    (libc_sigaction_set_old_uninit_sym_ok dqThr dqAct thrByte acts actBs
      hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170 hven_1a0)
    (by
      intro x0 x1 x2
      refine Entails.trans (sepConj_elim_left _ _) ?_
      apply pure_elim
      rintro ⟨_, _, _, _, hv⟩
      exact pure_intro hv.2.1)

/-- `sigactionAtom` satisfies `sigactionSetOldSpec`. -/
theorem sigaction_set_old_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8))
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (sigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs) := by
  exact sigaction_delegates_old
    (fun x0 x1 x2 =>
      ⌜x1 ≠ 0#64 ∧ x1.toNat + 152 ≤ 2 ^ 64 ∧ x2 ≠ 0#64 ∧ x2.toNat + 152 ≤ 2 ^ 64 ∧
        oldBs.length = 152 ∧
        ValidMuslSigactionSet (x0.truncate 32) actBs⌝ ∗
      sigActionsOwn acts ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo x1 dqAct actBs ∗
      ptsTo x2 .full oldBs)
    (fun newSa x0 x1 x2 =>
      sigActionsOwn (updateSigActions acts (x0.truncate 32) newSa) ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo x1 dqAct actBs ∗
      ptsTo x2 .full (muslWriteOldSigaction oldBs (acts (x0.truncate 32))))
    hven_2c
    (libc_sigaction_set_old_sym_ok dqThr dqAct thrByte acts actBs oldBs
      hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170 hven_1a0)
    (by
      intro x0 x1 x2
      refine Entails.trans (sepConj_elim_left _ _) ?_
      apply pure_elim
      rintro ⟨_, _, _, _, _, hv⟩
      exact pure_intro hv.2.1)

@[fn_spec "sigaction"]
theorem sigaction_query_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) sigactionQueryNullSpec := by
  rw [hsym]
  exact sigaction_query_null_atom_ok onExit pl hsym_libc hsym_ret hven_2c hven_170

@[fn_spec "__sigaction"]
theorem dunder_sigaction_query_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) sigactionQueryNullSpec := by
  rw [hsym]
  exact sigaction_query_null_atom_ok onExit pl hsym_libc hsym_ret hven_2c hven_170

@[fn_spec "sigaction"]
theorem sigaction_query_old_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) sigactionQueryOldUninitSpec := by
  rw [hsym]
  exact sigaction_query_old_uninit_atom_ok onExit pl
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "__sigaction"]
theorem dunder_sigaction_query_old_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) sigactionQueryOldUninitSpec := by
  rw [hsym]
  exact sigaction_query_old_uninit_atom_ok onExit pl
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "sigaction"]
theorem sigaction_query_old_own_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (acts : BitVec 32 → SigAction)
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) (sigactionQueryOldOwnUninitSpec acts) := by
  rw [hsym]
  exact sigaction_query_old_own_uninit_atom_ok onExit pl acts
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "__sigaction"]
theorem dunder_sigaction_query_old_own_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (acts : BitVec 32 → SigAction)
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) (sigactionQueryOldOwnUninitSpec acts) := by
  rw [hsym]
  exact sigaction_query_old_own_uninit_atom_ok onExit pl acts
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "sigaction"]
theorem sigaction_query_old_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldBs : List (BitVec 8))
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) (sigactionQueryOldSpec oldBs) := by
  rw [hsym]
  exact sigaction_query_old_atom_ok onExit pl oldBs
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "__sigaction"]
theorem dunder_sigaction_query_old_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldBs : List (BitVec 8))
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) (sigactionQueryOldSpec oldBs) := by
  rw [hsym]
  exact sigaction_query_old_atom_ok onExit pl oldBs
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "sigaction"]
theorem sigaction_set_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) (sigactionSetNullSpec pl dqThr dqAct thrByte acts actBs) := by
  rw [hsym]
  exact sigaction_set_null_atom_ok onExit pl dqThr dqAct thrByte acts actBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170

@[fn_spec "__sigaction"]
theorem dunder_sigaction_set_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) (sigactionSetNullSpec pl dqThr dqAct thrByte acts actBs) := by
  rw [hsym]
  exact sigaction_set_null_atom_ok onExit pl dqThr dqAct thrByte acts actBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170

@[fn_spec "sigaction"]
theorem sigaction_set_old_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) (sigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs) := by
  rw [hsym]
  exact sigaction_set_old_uninit_atom_ok onExit pl dqThr dqAct thrByte acts actBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170 hven_1a0

@[fn_spec "__sigaction"]
theorem dunder_sigaction_set_old_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) (sigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs) := by
  rw [hsym]
  exact sigaction_set_old_uninit_atom_ok onExit pl dqThr dqAct thrByte acts actBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170 hven_1a0

@[fn_spec "sigaction"]
theorem sigaction_set_old_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8))
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) (sigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs) := by
  rw [hsym]
  exact sigaction_set_old_atom_ok onExit pl dqThr dqAct thrByte acts actBs oldBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170 hven_1a0

@[fn_spec "__sigaction"]
theorem dunder_sigaction_set_old_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8))
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) (sigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs) := by
  rw [hsym]
  exact sigaction_set_old_atom_ok onExit pl dqThr dqAct thrByte acts actBs oldBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170 hven_1a0

end VerifiedLibraries.MuslRust

end
