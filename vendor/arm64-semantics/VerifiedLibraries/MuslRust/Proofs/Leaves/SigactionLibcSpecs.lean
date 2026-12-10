/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionBase
import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionLibc

/-!
# `__libc_sigaction` Public Specifications (`VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionLibcSpecs`)

Assembles `libc_sigaction_prepare_ksa`, `libc_sigaction_epilogue_null`, and
`libc_sigaction_epilogue_old_uninit` into the six `AbiCallOk` contracts on `libc_sigactionAtom`
and registers all six `@[fn_spec "__libc_sigaction"]` entrypoints.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Reaches
open AtomSep.ObjLink

private theorem split_stack72 (sp' : BitVec 64) :
    ptsToUninit (sp' + 40#64) 72 =
      (ptsToUninit (sp' + 40#64) 8 ∗
       ptsToUninit (sp' + 48#64) 32 ∗
       ptsToUninit (sp' + 80#64) 32) := by
  rw [show (72 : Nat) = 8 + (32 + 32) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  have ha48 : sp' + 40#64 + BitVec.ofNat 64 8 = sp' + 48#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha80 : sp' + 48#64 + BitVec.ofNat 64 32 = sp' + 80#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha48, ha80]

private theorem forget_ksa32 (addr : BitVec 64) {ksaBs : List (BitVec 8)} (hlen : ksaBs.length = 32)
    (Rest : SepProp) :
    (ptsTo addr .full ksaBs ∗ Rest) ⊢ |==> (ptsToUninit addr 32 ∗ Rest) := by
  have h1 : ptsTo addr .full ksaBs ⊢ |==> ptsToUninit addr 32 := by
    rw [← hlen]
    exact ptsTo_uninit_of_full addr ksaBs
  exact Entails.trans (sepConj_mono h1 Entails.rfl) (bupd_frame_r _ Rest)

/-! ## 1. `QueryNull` (`act = 0`, `oldact = 0`) -/

/-- `libc_sigactionAtom` satisfies `libcSigactionQueryNullSpec`. -/
theorem libc_sigaction_query_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.atomAddr libc_sigactionAtom.id)
      (libcSigactionCodeCtx pl) libcSigactionQueryNullSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcSigactionQueryNullSpec]
  apply Reaches.assert_pure (φ := 144 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hcap
  apply Reaches.mono_pre (P' :=
    ⌜ValidMuslSignum (rb.x0.truncate 32) ∧ rb.x1 = 0#64 ∧ rb.x2 = 0#64⌝ ∗
      (libcSigactionCodeCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 144))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hvalid, hx1, hx2⟩
  sym_stack_alloc 112
  sym_steps 8
  have ha32 : (rb.sp - 112#64) + 16#64 + 16#64 = (rb.sp - 112#64) + 32#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha40 : (rb.sp - 112#64) + 32#64 + 8#64 = (rb.sp - 112#64) + 40#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha32, ha40, hx1]
  sym_branch hcbz
  sym_steps 6
  rw [hx2, split_stack72 (rb.sp - 112#64)]
  norm_regs
  refine with_libc_sigaction_svc_158 fun hcode halign => ?_
  apply Reaches.mono_pre (P' :=
    libcSigactionCodeCtx pl ∗
      regsOwn
        { rb with
          x0 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
            (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
          x1 := 0#64,
          x2 := if (0#64 != 0#64) = true then rb.sp - 112#64 + 80#64 else 0#64,
          x3 := 8#64,
          x4 := rb.sp - 112#64 + 80#64,
          x8 := 134#64,
          x20 := 0#64,
          x21 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
            (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
          x29 := rb.sp - 112#64,
          sp := rb.sp - 112#64,
          pstate := subPState 0#64 0#64 } ∗
      (StackBelow (rb.sp - 112#64) 32 ∗
        ptsTo (rb.sp - 112#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 112#64) + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
        ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 rb.x21) ∗
        ptsToUninit ((rb.sp - 112#64) + 40#64) 8 ∗
        ptsToUninit ((rb.sp - 112#64) + 48#64) 32 ∗
        ptsToUninit ((rb.sp - 112#64) + 80#64) 32 ∗ emp))
  · sep_perm
  refine step_sys_rt_sigaction_query_null_in_ctx hcode halign rfl
    (by dsimp only; rw [truncate32_sxtw_expand]; exact hvalid.sle_zero_false)
    (by dsimp only; rw [truncate32_sxtw_expand]; exact hvalid.2.1)
    rfl rfl rfl ?_
  rw [show pl.atomAddr libc_sigactionAtom.id + 344#64 + 4#64 =
    pl.atomAddr libc_sigactionAtom.id + 348#64 by rw [BitVec.add_assoc]; rfl]
  dsimp only
  refine Reaches.mono_post ?_
    (libc_sigaction_epilogue_null (PostR := emp)
      hsym_ret hven_170 hcap hsp rfl rfl rfl (KeepX22To28.refl rb))
  intro pc'
  simp only [sepConj_emp]
  exact Entails.rfl

@[fn_spec "__libc_sigaction"]
theorem libc_sigaction_query_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl) libcSigactionQueryNullSpec := by
  rw [hsym]
  exact libc_sigaction_query_null_atom_ok onExit pl hsym_ret hven_170

/-! ## 2. `QueryOldUninit` & `QueryOld` (`act = 0`, `oldact ≠ 0`) -/

/-- `libc_sigactionAtom` satisfies `libcSigactionQueryOldUninitSpec`. -/
theorem libc_sigaction_query_old_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr libc_sigactionAtom.id)
      (libcSigactionCodeCtx pl) libcSigactionQueryOldUninitSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcSigactionQueryOldUninitSpec]
  apply Reaches.assert_pure (φ := 144 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hcap
  obtain ⟨_, _, _, hsp80_ne, hsp80_nw, _⟩ := libc_sigaction_sp_bounds hcap
  apply Reaches.mono_pre (P' :=
    ⌜ValidMuslSignum (rb.x0.truncate 32) ∧ rb.x1 = 0#64 ∧
      rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64⌝ ∗
      (libcSigactionCodeCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗
       ptsToUninit rb.x2 16 ∗ ptsToUninit (rb.x2 + 0x88#64) 4))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hvalid, hx1, hold_ne, hold_nw⟩
  have hne_old : (rb.x2 != 0#64) = true := bne_iff_ne.mpr hold_ne
  sym_stack_alloc 112
  sym_steps 8
  have ha32 : (rb.sp - 112#64) + 16#64 + 16#64 = (rb.sp - 112#64) + 32#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha40 : (rb.sp - 112#64) + 32#64 + 8#64 = (rb.sp - 112#64) + 40#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha32, ha40, hx1]
  sym_branch hcbz
  sym_steps 6
  rw [split_stack72 (rb.sp - 112#64)]
  norm_regs
  refine with_libc_sigaction_svc_158 fun hcode halign => ?_
  apply Reaches.mono_pre (P' :=
    libcSigactionCodeCtx pl ∗
      regsOwn
        { rb with
          x0 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
            (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
          x1 := 0#64,
          x2 := rb.sp - 112#64 + 80#64,
          x3 := 8#64,
          x4 := rb.sp - 112#64 + 80#64,
          x8 := 134#64,
          x20 := rb.x2,
          x21 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
            (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
          x29 := rb.sp - 112#64,
          sp := rb.sp - 112#64,
          pstate := subPState rb.x2 0#64 } ∗
      ptsToUninit ((rb.sp - 112#64) + 80#64) 32 ∗
      (StackBelow (rb.sp - 112#64) 32 ∗
        ptsTo (rb.sp - 112#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 112#64) + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
        ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 rb.x21) ∗
        ptsToUninit ((rb.sp - 112#64) + 40#64) 8 ∗
        ptsToUninit ((rb.sp - 112#64) + 48#64) 32 ∗
        ptsToUninit rb.x2 16 ∗
        ptsToUninit (rb.x2 + 136#64) 4 ∗ emp))
  · sep_perm
  refine step_sys_rt_sigaction_query_old_in_ctx hcode halign rfl
    (by dsimp only; rw [truncate32_sxtw_expand]; exact hvalid.sle_zero_false)
    (by dsimp only; rw [truncate32_sxtw_expand]; exact hvalid.2.1)
    rfl hsp80_ne hsp80_nw rfl ?_
  intro oldSa
  rw [show pl.atomAddr libc_sigactionAtom.id + 344#64 + 4#64 =
    pl.atomAddr libc_sigactionAtom.id + 348#64 by rw [BitVec.add_assoc]; rfl]
  dsimp only
  apply Reaches.mono_pre (P' :=
    libcSigactionCodeCtx pl ∗
      regsOwn
        { rb with
          x0 := 0#64,
          x1 := 0#64,
          x2 := rb.sp - 112#64 + 80#64,
          x3 := 8#64,
          x4 := rb.sp - 112#64 + 80#64,
          x8 := 134#64,
          x20 := rb.x2,
          x21 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
            (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
          x29 := rb.sp - 112#64,
          sp := rb.sp - 112#64,
          pstate := subPState rb.x2 0#64 } ∗
      StackBelow (rb.sp - 112#64) 32 ∗
      ptsTo (rb.sp - 112#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo ((rb.sp - 112#64) + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
      ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 rb.x21) ∗
      ptsToUninit ((rb.sp - 112#64) + 40#64) 8 ∗
      ptsToUninit ((rb.sp - 112#64) + 48#64) 32 ∗
      ptsTo ((rb.sp - 112#64) + 80#64) .full (SigAction.toBytes oldSa) ∗
      ptsToUninit rb.x2 16 ∗
      ptsToUninit (rb.x2 + 136#64) 4 ∗ emp)
  · sep_perm
  refine Reaches.mono_post ?_
    (libc_sigaction_epilogue_old_uninit (oldSa := oldSa) (PostR := emp)
      hsym_memcpy hsym_ret hven_170 hven_1a0 hcap hsp hold_ne hold_nw
      rfl rfl rfl rfl rfl (KeepX22To28.refl rb))
  intro pc'
  apply sepConj_mono Entails.rfl
  apply sepExists_mono
  intro rb'
  simp only [sepConj_emp]
  refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
  exact sepExists_intro
    (fun sa => ⌜rb'.x0 = 0#64⌝ ∗
      ptsTo rb.x2 .full (leBytes64 sa.handler ++ leBytes64 sa.mask) ∗
      ptsTo (rb.x2 + 136#64) .full (leBytes32 (sa.flags.truncate 32))) oldSa

@[fn_spec "__libc_sigaction"]
theorem libc_sigaction_query_old_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl) libcSigactionQueryOldUninitSpec := by
  rw [hsym]
  exact libc_sigaction_query_old_uninit_atom_ok onExit pl hsym_memcpy hsym_ret hven_170 hven_1a0

/-- `libc_sigactionAtom` satisfies `libcSigactionQueryOldOwnUninitSpec acts`. -/
theorem libc_sigaction_query_old_own_uninit_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (acts : BitVec 32 → SigAction)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr libc_sigactionAtom.id)
      (libcSigactionCodeCtx pl) (libcSigactionQueryOldOwnUninitSpec acts) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcSigactionQueryOldOwnUninitSpec]
  apply Reaches.assert_pure (φ := 144 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hcap
  obtain ⟨_, _, _, hsp80_ne, hsp80_nw, _⟩ := libc_sigaction_sp_bounds hcap
  apply Reaches.mono_pre (P' :=
    ⌜ValidMuslSignum (rb.x0.truncate 32) ∧ rb.x1 = 0#64 ∧
      rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64⌝ ∗
      (libcSigactionCodeCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗
       sigActionsOwn acts ∗
       ptsToUninit rb.x2 16 ∗ ptsToUninit (rb.x2 + 0x88#64) 4))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hvalid, hx1, hold_ne, hold_nw⟩
  have hne_old : (rb.x2 != 0#64) = true := bne_iff_ne.mpr hold_ne
  sym_stack_alloc 112
  sym_steps 8
  have ha32 : (rb.sp - 112#64) + 16#64 + 16#64 = (rb.sp - 112#64) + 32#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha40 : (rb.sp - 112#64) + 32#64 + 8#64 = (rb.sp - 112#64) + 40#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha32, ha40, hx1]
  sym_branch hcbz
  sym_steps 6
  rw [split_stack72 (rb.sp - 112#64)]
  norm_regs
  refine with_libc_sigaction_svc_158 fun hcode halign => ?_
  apply Reaches.mono_pre (P' :=
    libcSigactionCodeCtx pl ∗
      regsOwn
        { rb with
          x0 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
            (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
          x1 := 0#64,
          x2 := rb.sp - 112#64 + 80#64,
          x3 := 8#64,
          x4 := rb.sp - 112#64 + 80#64,
          x8 := 134#64,
          x20 := rb.x2,
          x21 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
            (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
          x29 := rb.sp - 112#64,
          sp := rb.sp - 112#64,
          pstate := subPState rb.x2 0#64 } ∗
      sigActionsOwn acts ∗
      ptsToUninit ((rb.sp - 112#64) + 80#64) 32 ∗
      (StackBelow (rb.sp - 112#64) 32 ∗
        ptsTo (rb.sp - 112#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 112#64) + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
        ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 rb.x21) ∗
        ptsToUninit ((rb.sp - 112#64) + 40#64) 8 ∗
        ptsToUninit ((rb.sp - 112#64) + 48#64) 32 ∗
        ptsToUninit rb.x2 16 ∗
        ptsToUninit (rb.x2 + 136#64) 4))
  · sep_perm
  refine step_sys_rt_sigaction_query_old_own_in_ctx hcode halign rfl
    (by dsimp only; rw [truncate32_sxtw_expand]; exact hvalid.sle_zero_false)
    (by dsimp only; rw [truncate32_sxtw_expand]; exact hvalid.2.1)
    rfl hsp80_ne hsp80_nw rfl ?_
  rw [show pl.atomAddr libc_sigactionAtom.id + 344#64 + 4#64 =
    pl.atomAddr libc_sigactionAtom.id + 348#64 by rw [BitVec.add_assoc]; rfl]
  dsimp only
  rw [truncate32_sxtw_expand]
  apply Reaches.mono_pre (P' :=
    libcSigactionCodeCtx pl ∗
      regsOwn
        { rb with
          x0 := 0#64,
          x1 := 0#64,
          x2 := rb.sp - 112#64 + 80#64,
          x3 := 8#64,
          x4 := rb.sp - 112#64 + 80#64,
          x8 := 134#64,
          x20 := rb.x2,
          x21 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
            (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
          x29 := rb.sp - 112#64,
          sp := rb.sp - 112#64,
          pstate := subPState rb.x2 0#64 } ∗
      StackBelow (rb.sp - 112#64) 32 ∗
      ptsTo (rb.sp - 112#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo ((rb.sp - 112#64) + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
      ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 rb.x21) ∗
      ptsToUninit ((rb.sp - 112#64) + 40#64) 8 ∗
      ptsToUninit ((rb.sp - 112#64) + 48#64) 32 ∗
      ptsTo ((rb.sp - 112#64) + 80#64) .full (SigAction.toBytes (acts (rb.x0.truncate 32))) ∗
      ptsToUninit rb.x2 16 ∗
      ptsToUninit (rb.x2 + 136#64) 4 ∗
      sigActionsOwn acts)
  · sep_perm
  refine Reaches.mono_post ?_
    (libc_sigaction_epilogue_old_uninit (oldSa := acts (rb.x0.truncate 32))
      (PostR := sigActionsOwn acts)
      hsym_memcpy hsym_ret hven_170 hven_1a0 hcap hsp hold_ne hold_nw
      rfl rfl rfl rfl rfl (KeepX22To28.refl rb))
  intro pc'
  apply sepConj_mono Entails.rfl
  apply sepExists_mono
  intro rb'
  refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
  sep_perm

@[fn_spec "__libc_sigaction"]
theorem libc_sigaction_query_old_own_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (acts : BitVec 32 → SigAction)
    (hsym : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl) (libcSigactionQueryOldOwnUninitSpec acts) := by
  rw [hsym]
  exact libc_sigaction_query_old_own_uninit_atom_ok onExit pl acts
    hsym_memcpy hsym_ret hven_170 hven_1a0

/-- `libc_sigactionAtom` satisfies `libcSigactionQueryOldSpec oldBs`. -/
theorem libc_sigaction_query_old_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr libc_sigactionAtom.id)
      (libcSigactionCodeCtx pl) (libcSigactionQueryOldSpec oldBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcSigactionQueryOldSpec]
  apply Reaches.mono_pre (P' :=
    ⌜ValidMuslSignum (rb.x0.truncate 32) ∧ rb.x1 = 0#64 ∧
      rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64 ∧ oldBs.length = 152⌝ ∗
      (ptsTo rb.x2 .full oldBs ∗ (libcSigactionCodeCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 144)))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hvalid, hx1, hold_ne, hold_nw, hold_len⟩
  refine Reaches.bupd_left
    (Entails.trans
      (sepConj_mono (split_old_sigaction_buf rb.x2 oldBs hold_len) Entails.rfl)
      (bupd_frame_r _ _)) ?_
  let remSlice : SepProp :=
    ptsTo (rb.x2 + 16#64) .full ((oldBs.drop 16).take 120) ∗
    ptsTo (rb.x2 + 140#64) .full (oldBs.drop 140)
  have hframed :=
    AbiCallOk.frame remSlice
      (libc_sigaction_query_old_uninit_atom_ok onExit pl hsym_memcpy hsym_ret hven_170 hven_1a0)
      rb 144 hsp (Nat.le_refl 144)
  dsimp only [AbiSpec.frame, libcSigactionQueryOldUninitSpec] at hframed
  refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hframed)
  · intro pc'
    apply sepConj_mono Entails.rfl
    apply sepExists_mono
    intro rb'
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    rw [sepExists_sepConj_left]
    apply sepExists_mono
    intro oldSa
    refine Entails.trans ?_
      (sepConj_mono Entails.rfl (merge_old_sigaction_buf rb.x2 oldBs oldSa hold_len))
    dsimp only [remSlice]
    sep_perm
  · have hpure : ValidMuslSignum (rb.x0.truncate 32) ∧ rb.x1 = 0#64 ∧
        rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64 := ⟨hvalid, hx1, hold_ne, hold_nw⟩
    dsimp only [remSlice]
    sep_cancel

@[fn_spec "__libc_sigaction"]
theorem libc_sigaction_query_old_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldBs : List (BitVec 8))
    (hsym : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl) (libcSigactionQueryOldSpec oldBs) := by
  rw [hsym]
  exact libc_sigaction_query_old_atom_ok onExit pl oldBs hsym_memcpy hsym_ret hven_170 hven_1a0

/-! ## 3. `SetNull` (`act ≠ 0`, `oldact = 0`) -/

/-- `libc_sigactionAtom` satisfies `libcSigactionSetNullSpec`. -/
theorem libc_sigaction_set_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.atomAddr libc_sigactionAtom.id)
      (libcSigactionCodeCtx pl)
      (libcSigactionSetNullSpec pl dqThr dqAct thrByte acts actBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcSigactionSetNullSpec]
  apply Reaches.assert_pure (φ := 144 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hcap
  obtain ⟨hsp48_ne, hsp48_nw, hsp72_nw, hsp80_ne, _, _⟩ := libc_sigaction_sp_bounds hcap
  apply Reaches.mono_pre (P' :=
    ⌜rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 152 ≤ 2 ^ 64 ∧ rb.x2 = 0#64 ∧
      ValidMuslSigactionSet (rb.x0.truncate 32) actBs⌝ ∗
      (libcSigactionCodeCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗
       sigActionsOwn acts ∗
       sigMaskOwn 0#64 ∗
       MuslSigactionGlobals pl ∗
       ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
       ptsTo rb.x1 dqAct actBs))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hact_ne, hact_nw, hx2, hvalid⟩
  have hsp1_al : (rb.sp - 112#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 112 ≤ rb.sp.toNat; omega)]
    change (rb.sp.toNat - 112) % 16 = 0
    omega
  sym_stack_alloc 112
  sym_steps 8
  have ha32 : (rb.sp - 112#64) + 16#64 + 16#64 = (rb.sp - 112#64) + 32#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha40 : (rb.sp - 112#64) + 32#64 + 8#64 = (rb.sp - 112#64) + 40#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha32, ha40, split_stack72 (rb.sp - 112#64)]
  sym_branch hcbz
  · exact False.elim (hact_ne (beq_iff_eq.mp hcbz))
  · norm_regs
    refine Reaches.mono_pre ?_
      (libc_sigaction_prepare_ksa
        (rb := { rb with
          x1 := 0#64,
          x4 := rb.x1,
          x20 := rb.x2,
          x21 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
            (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
          x29 := rb.sp - 112#64,
          sp := rb.sp - 112#64 })
        (dqThr := dqThr) (dqAct := dqAct) (thrByte := thrByte)
        (R := sigActionsOwn acts ∗
              ptsTo (rb.sp - 112#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
              ptsTo ((rb.sp - 112#64) + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
              ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 rb.x21) ∗
              ptsToUninit ((rb.sp - 112#64) + 40#64) 8)
        hsym_memcpy hsym_eintr hven_138 hsp1_al hsp72_nw hsp80_ne hact_nw hvalid ?_)
    · sep_perm
    · intro ksaBs rb1 hvalid_ksa hx1_rb1 hx20_rb1 hx21_rb1 hsp1 hk22
      dsimp only at hx1_rb1 hx20_rb1 hx21_rb1 hsp1
      sym_steps 6
      rw [hx20_rb1, hx2, hx1_rb1, hsp1, hx21_rb1]
      norm_regs
      refine with_libc_sigaction_svc_158 fun hcode halign => ?_
      apply Reaches.mono_pre (P' :=
        libcSigactionCodeCtx pl ∗
          regsOwn
            { rb1 with
              x0 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
                (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
                ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
              x1 := (rb.sp - 112#64) + 48#64,
              x2 := if (0#64 != 0#64) = true then (rb.sp - 112#64) + 80#64 else 0#64,
              x3 := 8#64,
              x4 := (rb.sp - 112#64) + 80#64,
              x8 := 134#64,
              x20 := 0#64,
              x21 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
                (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
                ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
              sp := rb.sp - 112#64,
              pstate := subPState 0#64 0#64 } ∗
          sigActionsOwn acts ∗
          ptsTo ((rb.sp - 112#64) + 48#64) .full ksaBs ∗
          (StackBelow (rb.sp - 112#64) 32 ∗
            ptsTo (rb.sp - 112#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
            ptsTo ((rb.sp - 112#64) + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
            ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 rb.x21) ∗
            ptsToUninit ((rb.sp - 112#64) + 40#64) 8 ∗
            ptsToUninit ((rb.sp - 112#64) + 80#64) 32 ∗
            sigMaskOwn 0#64 ∗
            MuslSigactionGlobals pl ∗
            ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
            ptsTo rb.x1 dqAct actBs))
      · dsimp only
        sep_perm
      refine step_sys_rt_sigaction_set_null_in_ctx hcode halign rfl
        hsp48_ne hsp48_nw
        (by dsimp only; rw [truncate32_sxtw_expand]; exact hvalid_ksa)
        rfl rfl ?_
        (hnoflush := Or.inl (by dsimp only; rw [truncate32_sxtw_expand]; exact hvalid.2.1.2.2.1))
      rw [show pl.atomAddr libc_sigactionAtom.id + 344#64 + 4#64 =
        pl.atomAddr libc_sigactionAtom.id + 348#64 by rw [BitVec.add_assoc]; rfl]
      dsimp only
      rw [truncate32_sxtw_expand]
      apply Reaches.mono_pre (P' :=
        ptsTo ((rb.sp - 112#64) + 48#64) .full ksaBs ∗
          (libcSigactionCodeCtx pl ∗
            regsOwn
              { rb1 with
                x0 := 0#64,
                x1 := (rb.sp - 112#64) + 48#64,
                x2 := if (0#64 != 0#64) = true then (rb.sp - 112#64) + 80#64 else 0#64,
                x3 := 8#64,
                x4 := (rb.sp - 112#64) + 80#64,
                x8 := 134#64,
                x20 := 0#64,
                x21 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
                  (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
                  ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
                sp := rb.sp - 112#64,
                pstate := subPState 0#64 0#64 } ∗
            StackBelow (rb.sp - 112#64) 32 ∗
            ptsTo (rb.sp - 112#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
            ptsTo ((rb.sp - 112#64) + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
            ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 rb.x21) ∗
            ptsToUninit ((rb.sp - 112#64) + 40#64) 8 ∗
            ptsToUninit ((rb.sp - 112#64) + 80#64) 32 ∗
            sigActionsOwn (updateSigActions acts (rb.x0.truncate 32)
              (evalRtSigactionUpdate ksaBs)) ∗
            sigMaskOwn 0#64 ∗
            MuslSigactionGlobals pl ∗
            ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
            ptsTo rb.x1 dqAct actBs))
      · sep_perm
      refine Reaches.bupd_left (forget_ksa32 _ hvalid_ksa.1 _) ?_
      refine Reaches.mono_post ?_
        (Reaches.mono_pre ?_
          (libc_sigaction_epilogue_null (rb := rb)
            (rb1 := { rb1 with
              x0 := 0#64,
              x1 := (rb.sp - 112#64) + 48#64,
              x2 := if (0#64 != 0#64) = true then (rb.sp - 112#64) + 80#64 else 0#64,
              x3 := 8#64,
              x4 := (rb.sp - 112#64) + 80#64,
              x8 := 134#64,
              x20 := 0#64,
              x21 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
                (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
                ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
              sp := rb.sp - 112#64,
              pstate := subPState 0#64 0#64 })
            (PostR := sigActionsOwn (updateSigActions acts (rb.x0.truncate 32)
                        (evalRtSigactionUpdate ksaBs)) ∗
                      sigMaskOwn 0#64 ∗
                      MuslSigactionGlobals pl ∗
                      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
                      ptsTo rb.x1 dqAct actBs)
            hsym_ret hven_170 hcap hsp rfl rfl rfl hk22))
      · intro pc'
        apply sepConj_mono Entails.rfl
        apply sepExists_mono
        intro rb'
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        refine sepConj_mono Entails.rfl (sepConj_mono ?_ Entails.rfl)
        exact sepExists_intro
          (fun newSa => sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) newSa))
          (evalRtSigactionUpdate ksaBs)
      · sep_perm

@[fn_spec "__libc_sigaction"]
theorem libc_sigaction_set_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl)
      (libcSigactionSetNullSpec pl dqThr dqAct thrByte acts actBs) := by
  rw [hsym]
  exact libc_sigaction_set_null_atom_ok onExit pl dqThr dqAct thrByte acts actBs
    hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170

/-! ## 4. `SetOldUninit` & `SetOld` (`act ≠ 0`, `oldact ≠ 0`) -/

/-- `libc_sigactionAtom` satisfies `libcSigactionSetOldUninitSpec`. -/
theorem libc_sigaction_set_old_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr libc_sigactionAtom.id)
      (libcSigactionCodeCtx pl)
      (libcSigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcSigactionSetOldUninitSpec]
  apply Reaches.assert_pure (φ := 144 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hcap
  obtain ⟨hsp48_ne, hsp48_nw, hsp72_nw, hsp80_ne, hsp80_nw, _⟩ := libc_sigaction_sp_bounds hcap
  apply Reaches.mono_pre (P' :=
    ⌜rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 152 ≤ 2 ^ 64 ∧
      rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64 ∧
      ValidMuslSigactionSet (rb.x0.truncate 32) actBs⌝ ∗
      (libcSigactionCodeCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗
       sigActionsOwn acts ∗
       sigMaskOwn 0#64 ∗
       MuslSigactionGlobals pl ∗
       ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
       ptsTo rb.x1 dqAct actBs ∗
       ptsToUninit rb.x2 16 ∗
       ptsToUninit (rb.x2 + 0x88#64) 4))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hact_ne, hact_nw, hold_ne, hold_nw, hvalid⟩
  have hne_old : (rb.x2 != 0#64) = true := bne_iff_ne.mpr hold_ne
  have hsp1_al : (rb.sp - 112#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 112 ≤ rb.sp.toNat; omega)]
    change (rb.sp.toNat - 112) % 16 = 0
    omega
  sym_stack_alloc 112
  sym_steps 8
  have ha32 : (rb.sp - 112#64) + 16#64 + 16#64 = (rb.sp - 112#64) + 32#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha40 : (rb.sp - 112#64) + 32#64 + 8#64 = (rb.sp - 112#64) + 40#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha32, ha40, split_stack72 (rb.sp - 112#64)]
  sym_branch hcbz
  · exact False.elim (hact_ne (beq_iff_eq.mp hcbz))
  · norm_regs
    refine Reaches.mono_pre ?_
      (libc_sigaction_prepare_ksa
        (rb := { rb with
          x1 := 0#64,
          x4 := rb.x1,
          x20 := rb.x2,
          x21 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
            (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
          x29 := rb.sp - 112#64,
          sp := rb.sp - 112#64 })
        (dqThr := dqThr) (dqAct := dqAct) (thrByte := thrByte)
        (R := sigActionsOwn acts ∗
              ptsTo (rb.sp - 112#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
              ptsTo ((rb.sp - 112#64) + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
              ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 rb.x21) ∗
              ptsToUninit ((rb.sp - 112#64) + 40#64) 8 ∗
              ptsToUninit rb.x2 16 ∗
              ptsToUninit (rb.x2 + 136#64) 4)
        hsym_memcpy hsym_eintr hven_138 hsp1_al hsp72_nw hsp80_ne hact_nw hvalid ?_)
    · sep_perm
    · intro ksaBs rb1 hvalid_ksa hx1_rb1 hx20_rb1 hx21_rb1 hsp1 hk22
      dsimp only at hx1_rb1 hx20_rb1 hx21_rb1 hsp1
      sym_steps 6
      rw [hx20_rb1, hx1_rb1, hsp1, hx21_rb1]
      norm_regs
      refine with_libc_sigaction_svc_158 fun hcode halign => ?_
      apply Reaches.mono_pre (P' :=
        libcSigactionCodeCtx pl ∗
          regsOwn
            { rb1 with
              x0 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
                (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
                ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
              x1 := (rb.sp - 112#64) + 48#64,
              x2 := (rb.sp - 112#64) + 80#64,
              x3 := 8#64,
              x4 := (rb.sp - 112#64) + 80#64,
              x8 := 134#64,
              x20 := rb.x2,
              x21 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
                (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
                ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
              sp := rb.sp - 112#64,
              pstate := subPState rb.x2 0#64 } ∗
          sigActionsOwn acts ∗
          ptsTo ((rb.sp - 112#64) + 48#64) .full ksaBs ∗
          ptsToUninit ((rb.sp - 112#64) + 80#64) 32 ∗
          (StackBelow (rb.sp - 112#64) 32 ∗
            ptsTo (rb.sp - 112#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
            ptsTo ((rb.sp - 112#64) + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
            ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 rb.x21) ∗
            ptsToUninit ((rb.sp - 112#64) + 40#64) 8 ∗
            sigMaskOwn 0#64 ∗
            MuslSigactionGlobals pl ∗
            ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
            ptsTo rb.x1 dqAct actBs ∗
            ptsToUninit rb.x2 16 ∗
            ptsToUninit (rb.x2 + 136#64) 4))
      · sep_perm
      refine step_sys_rt_sigaction_set_old_in_ctx hcode halign rfl
        hsp48_ne hsp48_nw
        (by dsimp only; rw [truncate32_sxtw_expand]; exact hvalid_ksa)
        hsp80_ne hsp80_nw rfl ?_
        (hnoflush := Or.inl (by dsimp only; rw [truncate32_sxtw_expand]; exact hvalid.2.1.2.2.1))
      rw [show pl.atomAddr libc_sigactionAtom.id + 344#64 + 4#64 =
        pl.atomAddr libc_sigactionAtom.id + 348#64 by rw [BitVec.add_assoc]; rfl]
      dsimp only
      rw [truncate32_sxtw_expand]
      apply Reaches.mono_pre (P' :=
        ptsTo ((rb.sp - 112#64) + 48#64) .full ksaBs ∗
          (libcSigactionCodeCtx pl ∗
            regsOwn
              { rb1 with
                x0 := 0#64,
                x1 := (rb.sp - 112#64) + 48#64,
                x2 := (rb.sp - 112#64) + 80#64,
                x3 := 8#64,
                x4 := (rb.sp - 112#64) + 80#64,
                x8 := 134#64,
                x20 := rb.x2,
                x21 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
                  (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
                  ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
                sp := rb.sp - 112#64,
                pstate := subPState rb.x2 0#64 } ∗
            StackBelow (rb.sp - 112#64) 32 ∗
            ptsTo (rb.sp - 112#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
            ptsTo ((rb.sp - 112#64) + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
            ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 rb.x21) ∗
            ptsToUninit ((rb.sp - 112#64) + 40#64) 8 ∗
            ptsTo ((rb.sp - 112#64) + 80#64) .full
              (SigAction.toBytes (acts (rb.x0.truncate 32))) ∗
            ptsToUninit rb.x2 16 ∗
            ptsToUninit (rb.x2 + 136#64) 4 ∗
            sigActionsOwn (updateSigActions acts (rb.x0.truncate 32)
              (evalRtSigactionUpdate ksaBs)) ∗
            sigMaskOwn 0#64 ∗
            MuslSigactionGlobals pl ∗
            ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
            ptsTo rb.x1 dqAct actBs))
      · sep_perm
      refine Reaches.bupd_left (forget_ksa32 _ hvalid_ksa.1 _) ?_
      refine Reaches.mono_post ?_
        (Reaches.mono_pre ?_
          (libc_sigaction_epilogue_old_uninit (rb := rb)
            (rb1 := { rb1 with
              x0 := 0#64,
              x1 := (rb.sp - 112#64) + 48#64,
              x2 := (rb.sp - 112#64) + 80#64,
              x3 := 8#64,
              x4 := (rb.sp - 112#64) + 80#64,
              x8 := 134#64,
              x20 := rb.x2,
              x21 := rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
                (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
                ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
              sp := rb.sp - 112#64,
              pstate := subPState rb.x2 0#64 })
            (oldSa := acts (rb.x0.truncate 32))
            (PostR := sigActionsOwn (updateSigActions acts (rb.x0.truncate 32)
                        (evalRtSigactionUpdate ksaBs)) ∗
                      sigMaskOwn 0#64 ∗
                      MuslSigactionGlobals pl ∗
                      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
                      ptsTo rb.x1 dqAct actBs)
            hsym_memcpy hsym_ret hven_170 hven_1a0 hcap hsp hold_ne hold_nw
            rfl rfl rfl rfl rfl hk22))
      · intro pc'
        apply sepConj_mono Entails.rfl
        apply sepExists_mono
        intro rb'
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        refine Entails.trans ?_
          (sepExists_intro
            (fun newSa => ⌜rb'.x0 = 0#64⌝ ∗
              (sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) newSa) ∗
                sigMaskOwn 0#64 ∗
                MuslSigactionGlobals pl ∗
                ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
                ptsTo rb.x1 dqAct actBs ∗
                ptsTo rb.x2 .full (leBytes64 (acts (rb.x0.truncate 32)).handler ++
                  leBytes64 (acts (rb.x0.truncate 32)).mask) ∗
                ptsTo (rb.x2 + 136#64) .full
                  (leBytes32 ((acts (rb.x0.truncate 32)).flags.truncate 32))))
            (evalRtSigactionUpdate ksaBs))
        sep_perm
      · sep_perm

@[fn_spec "__libc_sigaction"]
theorem libc_sigaction_set_old_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl)
      (libcSigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs) := by
  rw [hsym]
  exact libc_sigaction_set_old_uninit_atom_ok onExit pl dqThr dqAct thrByte acts actBs
    hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170 hven_1a0

/-- `libc_sigactionAtom` satisfies `libcSigactionSetOldSpec`. -/
theorem libc_sigaction_set_old_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr libc_sigactionAtom.id)
      (libcSigactionCodeCtx pl)
      (libcSigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcSigactionSetOldSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 152 ≤ 2 ^ 64 ∧
      rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64 ∧
      oldBs.length = 152 ∧
      ValidMuslSigactionSet (rb.x0.truncate 32) actBs⌝ ∗
      (ptsTo rb.x2 .full oldBs ∗
        (libcSigactionCodeCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗
         sigActionsOwn acts ∗
         sigMaskOwn 0#64 ∗
         MuslSigactionGlobals pl ∗
         ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
         ptsTo rb.x1 dqAct actBs)))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hact_ne, hact_nw, hold_ne, hold_nw, hold_len, hvalid⟩
  refine Reaches.bupd_left
    (Entails.trans
      (sepConj_mono (split_old_sigaction_buf rb.x2 oldBs hold_len) Entails.rfl)
      (bupd_frame_r _ _)) ?_
  let remSlice : SepProp :=
    ptsTo (rb.x2 + 16#64) .full ((oldBs.drop 16).take 120) ∗
    ptsTo (rb.x2 + 140#64) .full (oldBs.drop 140)
  have hframed :=
    AbiCallOk.frame remSlice
      (libc_sigaction_set_old_uninit_atom_ok onExit pl dqThr dqAct thrByte acts actBs
        hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170 hven_1a0)
      rb 144 hsp (Nat.le_refl 144)
  dsimp only [AbiSpec.frame, libcSigactionSetOldUninitSpec] at hframed
  refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hframed)
  · intro pc'
    apply sepConj_mono Entails.rfl
    apply sepExists_mono
    intro rb'
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    rw [sepExists_sepConj_left]
    apply sepExists_mono
    intro newSa
    refine Entails.trans ?_
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (merge_old_sigaction_buf rb.x2 oldBs (acts (rb.x0.truncate 32)) hold_len)))))))
    dsimp only [remSlice]
    sep_perm
  · have hpure : rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 152 ≤ 2 ^ 64 ∧
        rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64 ∧
        ValidMuslSigactionSet (rb.x0.truncate 32) actBs :=
      ⟨hact_ne, hact_nw, hold_ne, hold_nw, hvalid⟩
    dsimp only [remSlice]
    sep_cancel

@[fn_spec "__libc_sigaction"]
theorem libc_sigaction_set_old_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8))
    (hsym : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl)
      (libcSigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs) := by
  rw [hsym]
  exact libc_sigaction_set_old_atom_ok onExit pl dqThr dqAct thrByte acts actBs oldBs
    hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170 hven_1a0

end VerifiedLibraries.MuslRust

end
