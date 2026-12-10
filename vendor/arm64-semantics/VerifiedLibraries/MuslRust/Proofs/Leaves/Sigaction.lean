/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionBase
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionLibcSpecs
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionWrapper

/-!
# `signal`, `__sysv_signal`, and `bsd_signal` (`VerifiedLibraries.MuslRust.Proofs.Leaves.Sigaction`)

Top-level umbrella module for musl signal handling (`MuslSigactionGlobals` +
`MuslSigactionGlobalsInv_init` + `muslSigactionGlobals_init`, `@[fn_spec "__libc_sigaction"]`,
`@[fn_spec "__get_handler_set"]`, `@[fn_spec "sigaction"]`, and `@[fn_spec "__sigaction"]`),
and proof of `sysv_signalAtom` (`@[fn_spec "signal"]`, `@[fn_spec "__sysv_signal"]`, and
`@[fn_spec "bsd_signal"]`, `92` bytes, `stackNeed := 544`, covering `signal(SIGPIPE, SIG_IGN)`
in `reset_sigpipe` as well as `SIG_DFL` and `SIGSEGV`/`SIGBUS` handlers).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Reaches
open AtomSep.ObjLink

/-! ## `signal`, `__sysv_signal`, and `bsd_signal` (`sysv_signalAtom`, `stackNeed := 544`) -/

/-- Persistent code context required by `signal` / `__sysv_signal` / `bsd_signal`. -/
def signalCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded sysv_signalAtom pl ∗ sigactionCodeCtx pl

instance instSepPersistentSignalCodeCtx (pl : LinkPlacement) :
    SepPersistent (signalCodeCtx pl) :=
  inferInstanceAs (SepPersistent (_ ∗ _))

/-- Contract for `signal(signum, handler)` (`stackNeed := 544`), returning the previous
    disposition `(acts (rb.x0.truncate 32)).handler` in `x0` and updating `sigActionsOwn`.
    Covers `signal(SIGPIPE, SIG_IGN)` (`reset_sigpipe`), `SIG_DFL`, and `SIGSEGV`/`SIGBUS` handlers. -/
def signalSpec (pl : LinkPlacement) (dqThr : Dfrac) (thrByte : BitVec 8)
    (acts : BitVec 32 → SigAction) : AbiSpec where
  stackNeed := 544
  pre := fun rb =>
    ⌜ValidMuslSignum (rb.x0.truncate 32) ∧
      (rb.x1 = SIG_DFL ∨
       rb.x1 = SIG_IGN ∨
       rb.x0.truncate 32 = LINUX_SIGSEGV ∨
       rb.x0.truncate 32 = LINUX_SIGBUS)⌝ ∗
    sigActionsOwn acts ∗
    sigMaskOwn 0#64 ∗
    MuslSigactionGlobals pl ∗
    ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
  post := fun rb rb' =>
    ⌜rb'.x0 = (acts (rb.x0.truncate 32)).handler⌝ ∗
    (∃ₛ newSa : SigAction,
      sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) newSa)) ∗
    sigMaskOwn 0#64 ∗
    MuslSigactionGlobals pl ∗
    ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]

#derive_abi_frames signalSpec

private def signalZero16 : List (BitVec 8) := leBytes64 0#64 ++ leBytes64 0#64
private def signalTail12 : List (BitVec 8) := leBytes32 0#32 ++ leBytes64 0#64

private def signalActBytes (handler : BitVec 64) : List (BitVec 8) :=
  leBytes64 handler ++
    (signalZero16 ++ (signalZero16 ++ (signalZero16 ++ (signalZero16 ++
      (signalZero16 ++ (signalZero16 ++ (signalZero16 ++ (signalZero16 ++
        (leBytes32 0x10000000#32 ++ signalTail12)))))))))

@[simp] private theorem length_signalActBytes (handler : BitVec 64) :
    (signalActBytes handler).length = 152 := by
  unfold signalActBytes
  have h64 : (leBytes64 handler).length = 8 := rfl
  have h16 : signalZero16.length = 16 := rfl
  have h4 : (leBytes32 0x10000000#32).length = 4 := rfl
  have h12 : signalTail12.length = 12 := rfl
  simp only [List.length_append, h64, h16, h4, h12]

private theorem ValidMuslSigactionSet.of_signal {signum : BitVec 32} {handler : BitVec 64}
    (hsig : ValidMuslSignum signum)
    (hdisp : handler = SIG_DFL ∨ handler = SIG_IGN ∨
      signum = LINUX_SIGSEGV ∨ signum = LINUX_SIGBUS) :
    ValidMuslSigactionSet signum (signalActBytes handler) := by
  refine ⟨length_signalActBytes handler, hsig, ?_⟩
  have hw0 : word64OfBytesLE (signalActBytes handler) 0 = handler := by
    unfold signalActBytes
    exact word64OfBytesLE_append_leBytes64_zero handler _
  rw [hw0]
  exact hdisp

private theorem merge_signal_act (sp' handler : BitVec 64) :
    (ptsTo (sp' + 168#64) .full (leBytes64 handler) ∗
     ptsTo (sp' + 176#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 192#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 208#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 224#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 240#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 256#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 272#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 288#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 304#64) .full (leBytes32 0x10000000#32) ∗
     ptsTo (sp' + 308#64) .full (leBytes32 0#32 ++ leBytes64 0#64)) =
      ptsTo (sp' + 168#64) .full (signalActBytes handler) := by
  symm
  unfold signalActBytes
  have h64 : (leBytes64 handler).length = 8 := rfl
  have h16 : signalZero16.length = 16 := rfl
  have h4 : (leBytes32 0x10000000#32).length = 4 := rfl
  have h12 : signalTail12.length = 12 := rfl
  have hz_def : signalZero16 = leBytes64 0#64 ++ leBytes64 0#64 := rfl
  have ht_def : signalTail12 = leBytes32 0#32 ++ leBytes64 0#64 := rfl
  -- Split the 11 top-level chunks without splitting `signalZero16` or `signalTail12`:
  rw [ptsTo_append (by simp only [List.length_append, h64, h16, h4, h12]; decide), h64]
  rw [ptsTo_append (by simp only [List.length_append, h16, h4, h12]; decide), h16]
  rw [ptsTo_append (by simp only [List.length_append, h16, h4, h12]; decide), h16]
  rw [ptsTo_append (by simp only [List.length_append, h16, h4, h12]; decide), h16]
  rw [ptsTo_append (by simp only [List.length_append, h16, h4, h12]; decide), h16]
  rw [ptsTo_append (by simp only [List.length_append, h16, h4, h12]; decide), h16]
  rw [ptsTo_append (by simp only [List.length_append, h16, h4, h12]; decide), h16]
  rw [ptsTo_append (by simp only [List.length_append, h16, h4, h12]; decide), h16]
  rw [ptsTo_append (by simp only [List.length_append, h16, h4, h12]; decide), h16]
  rw [ptsTo_append (by simp only [h4, h12]; decide), h4]
  rw [hz_def, ht_def]
  simp only [BitVec.add_assoc]
  rfl

attribute [local irreducible] signalActBytes

private theorem signal_sp_bounds {sp : BitVec 64} (hcap : 544 ≤ sp.toNat) :
    ((sp - 320#64) + 16#64) ≠ 0#64 ∧
    ((sp - 320#64) + 16#64).toNat + 152 ≤ 2 ^ 64 ∧
    ((sp - 320#64) + 168#64) ≠ 0#64 ∧
    ((sp - 320#64) + 168#64).toNat + 152 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 320#64).toNat = sp.toNat - 320 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 320 ≤ sp.toNat; omega)]
    rfl
  have h16 : ((sp - 320#64) + 16#64).toNat = sp.toNat - 304 := by
    rw [BitVec.toNat_add, hsub]
    change (sp.toNat - 320 + 16) % 2 ^ 64 = sp.toNat - 304
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have h168 : ((sp - 320#64) + 168#64).toNat = sp.toNat - 152 := by
    rw [BitVec.toNat_add, hsub]
    change (sp.toNat - 320 + 168) % 2 ^ 64 = sp.toNat - 152
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, by omega, ?_, by omega⟩
  · intro heq
    have h0 : ((sp - 320#64) + 16#64).toNat = 0 := by rw [heq]; rfl
    omega
  · intro heq
    have h0 : ((sp - 320#64) + 168#64).toNat = 0 := by rw [heq]; rfl
    omega

private theorem split_signal_frame (sp' : BitVec 64) :
    ptsToUninit (sp' + 16#64) 304 =
      (ptsToUninit (sp' + 16#64) 16 ∗
       ptsToUninit (sp' + 32#64) 120 ∗
       ptsToUninit (sp' + 152#64) 4 ∗
       ptsToUninit (sp' + 156#64) 12 ∗
       ptsToUninit (sp' + 168#64) 8 ∗
       ptsToUninit (sp' + 176#64) 16 ∗
       ptsToUninit (sp' + 192#64) 16 ∗
       ptsToUninit (sp' + 208#64) 16 ∗
       ptsToUninit (sp' + 224#64) 16 ∗
       ptsToUninit (sp' + 240#64) 16 ∗
       ptsToUninit (sp' + 256#64) 16 ∗
       ptsToUninit (sp' + 272#64) 16 ∗
       ptsToUninit (sp' + 288#64) 16 ∗
       ptsToUninit (sp' + 304#64) 16) := by
  have h304 : (304 : Nat) =
      16 + (120 + (4 + (12 + (8 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))))))))) := rfl
  rw [h304]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]
  rfl

private theorem merge_signal_act_rev (sp' handler : BitVec 64) (Rest : SepProp) :
    (ptsTo (sp' + 304#64) .full (leBytes32 0x10000000#32) ∗
     ptsTo (sp' + 288#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 272#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 256#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 240#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 224#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 208#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 192#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 176#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (sp' + 168#64) .full (leBytes64 handler) ∗
     ptsTo (sp' + 308#64) .full (leBytes32 0#32 ++ leBytes64 0#64) ∗
     Rest) ⊢
      (ptsTo (sp' + 168#64) .full (signalActBytes handler) ∗ Rest) := by
  rw [← merge_signal_act sp' handler]
  sep_perm

private theorem lift_bupd_right {P Q R : SepProp} (h : Q ⊢ |==> R) :
    (P ∗ Q) ⊢ |==> (P ∗ R) :=
  Entails.trans (sepConj_mono Entails.rfl h) (bupd_frame_l P R)

private theorem forget_act152 (addr handler : BitVec 64) (Rest : SepProp) :
    (ptsTo addr .full (signalActBytes handler) ∗ Rest) ⊢ |==> (ptsToUninit addr 152 ∗ Rest) := by
  have h1 : ptsTo addr .full (signalActBytes handler) ⊢ |==> ptsToUninit addr 152 := by
    rw [← length_signalActBytes handler]
    exact ptsTo_uninit_of_full addr (signalActBytes handler)
  exact Entails.trans (sepConj_mono h1 Entails.rfl) (bupd_frame_r _ Rest)

set_option maxRecDepth 2048 in
private theorem step_signal_csinv_54 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hge : ConditionHolds .GE rb.pstate = true)
    (hcont : Reaches onExit (pl.atomAddr sysv_signalAtom.id + 88#64)
      (signalCodeCtx pl ∗ regsOwn { rb with x0 := rb.x1 } ∗ R) post) :
    Reaches onExit (pl.atomAddr sysv_signalAtom.id + 84#64)
      (signalCodeCtx pl ∗ regsOwn rb ∗ R) post := by
  have hlen : sysv_signalAtom.bytes.length = 92 := rfl
  have hw : word32OfBytesLE sysv_signalAtom.bytes 84 = 0xda9fa020#32 := rfl
  refine step_atom_pure_noReloc (ctx := signalCodeCtx pl) (atom := sysv_signalAtom) (off := 84)
    (inst := .condSelect .W64 .CSINV (.gpr 0#5) (.gpr 1#5) .xzr .GE)
    (by dsimp only [signalCodeCtx]; exact sepConj_elim_left _ _)
    (hoff_align := by decide) (hoff_bound := by omega)
    (hnone := by decide) (halign_atom := by decide)
    (hdec := by rw [hw]; rfl) (heval := ?_) (hcont := hcont)
  dsimp only [evalPureInstr?, evalCondSelectPure]
  rw [hge, BitVec.add_assoc]
  rfl

/-- `sysv_signalAtom` satisfies `signalSpec pl dqThr thrByte acts`. -/
theorem signal_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (hsym_dunder : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_44 : pl.veneerAt sysv_signalAtom.id 0x44 = none)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sysv_signalAtom.id)
      (signalCodeCtx pl) (signalSpec pl dqThr thrByte acts) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [signalSpec]
  apply Reaches.assert_pure (φ := 544 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hcap
  obtain ⟨hold_ne, hold_nw, hact_ne, hact_nw⟩ := signal_sp_bounds hcap
  apply Reaches.mono_pre (P' :=
    ⌜ValidMuslSignum (rb.x0.truncate 32) ∧
      (rb.x1 = SIG_DFL ∨ rb.x1 = SIG_IGN ∨
        rb.x0.truncate 32 = LINUX_SIGSEGV ∨ rb.x0.truncate 32 = LINUX_SIGBUS)⌝ ∗
      (signalCodeCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 544 ∗
        sigActionsOwn acts ∗
        sigMaskOwn 0#64 ∗
        MuslSigactionGlobals pl ∗
        ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hvalid_sig, hdisp⟩
  have hvalid_act : ValidMuslSigactionSet (rb.x0.truncate 32) (signalActBytes rb.x1) :=
    ValidMuslSigactionSet.of_signal hvalid_sig hdisp
  sym_stack_alloc 320
  sym_steps 4
  norm_regs
  rw [split_signal_frame (rb.sp - 320#64)]
  sym_steps 12
  have hsplit_304 :
      ptsTo ((rb.sp - 320#64) + 304#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
        (ptsTo ((rb.sp - 320#64) + 304#64) .full (leBytes32 0#32) ∗
         ptsTo ((rb.sp - 320#64) + 308#64) .full (leBytes32 0#32 ++ leBytes64 0#64)) := by
    have hbytes : (leBytes64 0#64 ++ leBytes64 0#64) =
        leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes64 0#64) := rfl
    rw [hbytes, ptsTo_append (by decide), BitVec.add_assoc]
    rfl
  rw [hsplit_304]
  sym_steps 1
  norm_regs
  have htrunc_sa_restart : BitVec.truncate 32 (268435456#64 : BitVec 64) = 0x10000000#32 := rfl
  rw [htrunc_sa_restart]
  refine Reaches.mono_pre
    (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl
        (merge_signal_act_rev (rb.sp - 320#64) rb.x1 _))) ?_
  have hpure_call :
      (rb.sp - 320#64) + 168#64 ≠ 0#64 ∧
      ((rb.sp - 320#64) + 168#64).toNat ≤ 18446744073709551464 ∧
      (rb.sp - 320#64) + 16#64 ≠ 0#64 ∧
      ((rb.sp - 320#64) + 16#64).toNat ≤ 18446744073709551464 ∧
      ValidMuslSigactionSet (rb.x0.truncate 32) (signalActBytes rb.x1) :=
    ⟨hact_ne, by omega, hold_ne, by omega, hvalid_act⟩
  have hcallee :=
    dunder_sigaction_set_old_uninit_sym_ok (onExit := onExit) (pl := pl)
      dqThr .full thrByte acts (signalActBytes rb.x1)
      hsym_dunder hsym_libc hsym_memcpy hsym_eintr hsym_ret
      hven_2c hven_138 hven_170 hven_1a0
  dsimp only [sigactionSetOldUninitSpec, libcSigactionSetOldUninitSpec] at hcallee
  sym_call hcallee
  conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Reaches.exists_left
  intro newSa
  simp only [sepConj_assoc]
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0_ret
  refine Reaches.bupd_left
    (lift_bupd_right (lift_bupd_right (lift_bupd_right (lift_bupd_right
      (lift_bupd_right (lift_bupd_right (lift_bupd_right (lift_bupd_right
        (forget_act152 ((rb.sp - 320#64) + 168#64) rb.x1 _))))))))) ?_
  have hsplit_old16 :
      ptsTo ((rb.sp - 320#64) + 16#64) .full
          (leBytes64 (acts (rb.x0.truncate 32)).handler ++
            leBytes64 (acts (rb.x0.truncate 32)).mask) =
        (ptsTo ((rb.sp - 320#64) + 16#64) .full (leBytes64 (acts (rb.x0.truncate 32)).handler) ∗
         ptsTo ((rb.sp - 320#64) + 24#64) .full (leBytes64 (acts (rb.x0.truncate 32)).mask)) := by
    rw [ptsTo_append (by simp only [leBytes64, List.length_cons, List.length_nil]; omega),
      BitVec.add_assoc]
    rfl
  rw [hsplit_old16]
  sym_steps 3
  norm_regs
  rw [hx0_ret]
  refine step_signal_csinv_54 (by rfl) ?_
  norm_regs
  sym_stack_free
  have hpack_sa :
      sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) newSa) ⊢
        (∃ₛ sa : SigAction, sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) sa)) :=
    sepExists_intro (fun sa => sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) sa)) newSa
  refine Reaches.mono_pre
    (P' := (∃ₛ sa : SigAction, sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) sa)) ∗ ?_)
    (by refine Entails.trans ?_ (sepConj_mono_left _ hpack_sa); sep_frame; exact Entails.rfl) ?_
  sym_ret

@[fn_spec "signal"]
theorem signal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (hsym : pl.symAddr "signal" = pl.atomAddr sysv_signalAtom.id)
    (hsym_dunder : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_44 : pl.veneerAt sysv_signalAtom.id 0x44 = none)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "signal")
      (signalCodeCtx pl) (signalSpec pl dqThr thrByte acts) := by
  rw [hsym]
  exact signal_atom_ok onExit pl dqThr thrByte acts
    hsym_dunder hsym_libc hsym_memcpy hsym_eintr hsym_ret
    hven_44 hven_2c hven_138 hven_170 hven_1a0

@[fn_spec "__sysv_signal"]
theorem sysv_signal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (hsym : pl.symAddr "__sysv_signal" = pl.atomAddr sysv_signalAtom.id)
    (hsym_dunder : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_44 : pl.veneerAt sysv_signalAtom.id 0x44 = none)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sysv_signal")
      (signalCodeCtx pl) (signalSpec pl dqThr thrByte acts) := by
  rw [hsym]
  exact signal_atom_ok onExit pl dqThr thrByte acts
    hsym_dunder hsym_libc hsym_memcpy hsym_eintr hsym_ret
    hven_44 hven_2c hven_138 hven_170 hven_1a0

@[fn_spec "bsd_signal"]
theorem bsd_signal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (hsym : pl.symAddr "bsd_signal" = pl.atomAddr sysv_signalAtom.id)
    (hsym_dunder : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_44 : pl.veneerAt sysv_signalAtom.id 0x44 = none)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "bsd_signal")
      (signalCodeCtx pl) (signalSpec pl dqThr thrByte acts) := by
  rw [hsym]
  exact signal_atom_ok onExit pl dqThr thrByte acts
    hsym_dunder hsym_libc hsym_memcpy hsym_eintr hsym_ret
    hven_44 hven_2c hven_138 hven_170 hven_1a0

end VerifiedLibraries.MuslRust

end
