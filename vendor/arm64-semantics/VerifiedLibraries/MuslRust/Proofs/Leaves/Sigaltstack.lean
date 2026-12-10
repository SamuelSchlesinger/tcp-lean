/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet

/-!
# `sigaltstack` (`MuslRust` GCC Leaf Proof)

Verifies `sigaltstackAtom` (`108` B, `16`-byte local stack frame + `32`-byte `__syscall_ret`
frame = `stackNeed := 48`) against layout-generic `AbiSpec` contracts covering:
1. `sigaltstackQueryNullSpec`: `sigaltstack(NULL, NULL)` query (`ss = 0`, `oss = 0`).
2. `sigaltstackQueryUossSpec`: `sigaltstack(NULL, oss)` query (`ss = 0`, `oss ≠ 0`).
3. `sigaltstackSetNullSpec`: `sigaltstack(ss, NULL)` install (`SS_ONSTACK = 0`, `ss_size ≥ 0x1800`)
   or disable (`SS_DISABLE = 2`).
4. `sigaltstackSetUossSpec`: `sigaltstack(ss, oss)` install or disable writing previous `stack_t`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Reaches
open AtomSep.ObjLink

/-- User-space and kernel validity for `musl`'s `sigaltstack(uss, uoss)` (`uss ≠ 0`) on AArch64:
    - `ussBs` is 24 bytes and `sp - 16#64` (`sp` inside `sigaltstack`'s 16-byte frame) is not on
      the active alternate signal stack;
    - either `(ssFlags &&& ~~~SS_AUTODISARM) = SS_DISABLE` (`2#32`, disable mode), or
      `(ssFlags &&& ~~~SS_AUTODISARM) = 0#32 ∧ 0x1800 ≤ ssSize.toNat` (`6144`, musl's AArch64
      `MINSIGSTKSZ` check `cmp x4, #0x17ff; b.ls ENOMEM`, install mode). -/
def ValidMuslSigAltStackSet (sas : SigAltStack) (sp : BitVec 64) (ussBs : List (BitVec 8)) : Prop :=
  ussBs.length = 24 ∧
  sas.onSigStack (sp - 16#64) = false ∧
  let ssFlags := word32OfBytesLE ussBs 8
  let ssSize  := word64OfBytesLE ussBs 16
  let ssMode  := ssFlags &&& ~~~SS_AUTODISARM
  ssMode = SS_DISABLE ∨ (ssMode = 0#32 ∧ 0x1800 ≤ ssSize.toNat)

theorem ValidMuslSigAltStackSet.toKernel {sas : SigAltStack} {sp : BitVec 64}
    {ussBs : List (BitVec 8)} (h : ValidMuslSigAltStackSet sas sp ussBs) :
    ValidSigAltStackSet sas (sp - 16#64) ussBs := by
  obtain ⟨hlen, hon, hmode⟩ := h
  refine ⟨hlen, hon, ?_⟩
  rcases hmode with hdis | ⟨hzero, hsz⟩
  · exact Or.inl hdis
  · refine Or.inr ⟨Or.inr hzero, Or.inl ?_⟩
    change 5120 ≤ (word64OfBytesLE ussBs 16).toNat
    omega

/-- `sigaltstack(NULL, NULL)` (`ss = 0`, `oss = 0`). -/
def sigaltstackQueryNullSpec (sas : SigAltStack) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧ rb.x1 = 0#64⌝ ∗ sigAltStackOwn sas
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ sigAltStackOwn sas

#derive_abi_frames sigaltstackQueryNullSpec

/-- `sigaltstack(NULL, oss)` (`ss = 0`, `oss ≠ 0`). -/
def sigaltstackQueryUossSpec (sas : SigAltStack) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧ rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 24 ≤ 2 ^ 64⌝ ∗
      sigAltStackOwn sas ∗ ptsToUninit rb.x1 24
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
      sigAltStackOwn sas ∗ ptsTo rb.x1 .full (sas.toBytes (rb.sp - 16#64))

#derive_abi_frames sigaltstackQueryUossSpec

/-- `sigaltstack(ss, NULL)` (`ss ≠ 0`, `oss = 0`). -/
def sigaltstackSetNullSpec (sas : SigAltStack) (dq : Dfrac) (ussBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
      ValidMuslSigAltStackSet sas rb.sp ussBs⌝ ∗
      sigAltStackOwn sas ∗ ptsTo rb.x0 dq ussBs
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
      sigAltStackOwn (evalSigAltStackUpdate ussBs) ∗ ptsTo rb.x0 dq ussBs

#derive_abi_frames sigaltstackSetNullSpec

/-- `sigaltstack(ss, oss)` (`ss ≠ 0`, `oss ≠ 0`). -/
def sigaltstackSetUossSpec (sas : SigAltStack) (dq : Dfrac) (ussBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 24 ≤ 2 ^ 64 ∧
      ValidMuslSigAltStackSet sas rb.sp ussBs⌝ ∗
      sigAltStackOwn sas ∗ ptsTo rb.x0 dq ussBs ∗ ptsToUninit rb.x1 24
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
      sigAltStackOwn (evalSigAltStackUpdate ussBs) ∗
      ptsTo rb.x0 dq ussBs ∗ ptsTo rb.x1 .full (sas.toBytes (rb.sp - 16#64))

#derive_abi_frames sigaltstackSetUossSpec

/-- Contract for `sigaltstack(&{0, SS_DISABLE, pad4, stackSz}, NULL)` where the 4-byte C struct
    padding at `+12..+16` remains `ptsToUninit` on the caller's stack frame (as emitted by
    `drop_handler` at `x29 - 0x48`). -/
def sigaltstackDisablePadSpec (sas : SigAltStack) (stackSz : BitVec 64) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
      sas.onSigStack (rb.sp - 16#64) = false⌝ ∗
    sigAltStackOwn sas ∗
    ptsTo rb.x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
    ptsToUninit (rb.x0 + 12#64) 4 ∗
    ptsTo (rb.x0 + 16#64) .full (leBytes64 stackSz)
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
    ptsTo rb.x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
    ptsToUninit (rb.x0 + 12#64) 4 ∗
    ptsTo (rb.x0 + 16#64) .full (leBytes64 stackSz)

#derive_abi_frames sigaltstackDisablePadSpec

private theorem with_sigaltstack_svc {onExit : ProcessOutcome → Prop}
    {Q : SepProp} {pl : LinkPlacement} {post : BitVec 64 → SepProp}
    (hk :
      (CodeAtomLoaded sigaltstackAtom pl ⊢
        codeAt (pl.atomAddr sigaltstackAtom.id + 44#64) (leBytes32 svc0InstrWord)) →
      (pl.atomAddr sigaltstackAtom.id + 44#64).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr sigaltstackAtom.id + 44#64)
        (CodeAtomLoaded sigaltstackAtom pl ∗ Q) post) :
    Reaches onExit (pl.atomAddr sigaltstackAtom.id + 44#64)
      (CodeAtomLoaded sigaltstackAtom pl ∗ Q) post := by
  have hlen : sigaltstackAtom.bytes.length = 108 := rfl
  have hw0 := codeAtomLoaded_word_noReloc (atom := sigaltstackAtom) (pl := pl)
    (off := 44) rfl (by omega) rfl rfl
  have hpure : (CodeAtomLoaded sigaltstackAtom pl ∗ Q) ⊢
      ⌜(pl.atomAddr sigaltstackAtom.id + 44#64).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ Q) (Entails.trans hw0 (sepConj_elim_left _ _))
  have hw : word32OfBytesLE sigaltstackAtom.bytes 44 = svc0InstrWord := rfl
  have hcode :
      CodeAtomLoaded sigaltstackAtom pl ⊢
        codeAt (pl.atomAddr sigaltstackAtom.id + 44#64) (leBytes32 svc0InstrWord) := by
    rw [← hw]
    exact Entails.trans hw0 (sepConj_elim_right _ _)
  exact Reaches.assert_pure hpure (hk hcode)

private theorem getLsbD_zeroExtend64_of_lt32 (f : BitVec 32) {i : Nat} (hi : i < 32) :
    (f.zeroExtend 64).getLsbD i = f.getLsbD i := by
  change (f.setWidth 64).getLsbD i = f.getLsbD i
  rw [BitVec.getLsbD_setWidth]
  simp [show i < 64 by omega]

private theorem getLsbD_of_mask_disable_1 {f : BitVec 32}
    (h : f &&& ~~~SS_AUTODISARM = SS_DISABLE) :
    (f.zeroExtend 64).getLsbD 1 = true := by
  rw [getLsbD_zeroExtend64_of_lt32 f (by omega)]
  have hbit := congrArg (fun x : BitVec 32 => x.getLsbD 1) h
  rw [BitVec.getLsbD_and] at hbit
  have hm : (~~~SS_AUTODISARM).getLsbD 1 = true := by decide
  have hd : SS_DISABLE.getLsbD 1 = true := by decide
  rw [hm, Bool.and_true, hd] at hbit
  exact hbit

private theorem getLsbD_of_mask_disable_0 {f : BitVec 32}
    (h : f &&& ~~~SS_AUTODISARM = SS_DISABLE) :
    f.getLsbD 0 = false := by
  have hbit := congrArg (fun x : BitVec 32 => x.getLsbD 0) h
  rw [BitVec.getLsbD_and] at hbit
  have hm : (~~~SS_AUTODISARM).getLsbD 0 = true := by decide
  have hd : SS_DISABLE.getLsbD 0 = false := by decide
  rw [hm, Bool.and_true, hd] at hbit
  exact hbit

private theorem getLsbD_of_mask_zero_1 {f : BitVec 32}
    (h : f &&& ~~~SS_AUTODISARM = 0#32) :
    (f.zeroExtend 64).getLsbD 1 = false := by
  rw [getLsbD_zeroExtend64_of_lt32 f (by omega)]
  have hbit := congrArg (fun x : BitVec 32 => x.getLsbD 1) h
  rw [BitVec.getLsbD_and] at hbit
  have hm : (~~~SS_AUTODISARM).getLsbD 1 = true := by decide
  have hd : (0#32 : BitVec 32).getLsbD 1 = false := by decide
  rw [hm, Bool.and_true, hd] at hbit
  exact hbit

private theorem getLsbD_of_mask_zero_0 {f : BitVec 32}
    (h : f &&& ~~~SS_AUTODISARM = 0#32) :
    f.getLsbD 0 = false := by
  have hbit := congrArg (fun x : BitVec 32 => x.getLsbD 0) h
  rw [BitVec.getLsbD_and] at hbit
  have hm : (~~~SS_AUTODISARM).getLsbD 0 = true := by decide
  have hd : (0#32 : BitVec 32).getLsbD 0 = false := by decide
  rw [hm, Bool.and_true, hd] at hbit
  exact hbit

private theorem word32_readSlice_8 {bs : List (BitVec 8)} (hlen : bs.length = 24) :
    word32OfBytesLE (AtomSep.Pure.readSlice bs 8 4) 0 = word32OfBytesLE bs 8 := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hlen; done)
  rfl

private theorem word64_readSlice_16 {bs : List (BitVec 8)} (hlen : bs.length = 24) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs 16 8) 0 = word64OfBytesLE bs 16 := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hlen; done)
  rfl

private theorem not_le_0x17ff_of_ge_0x1800 {sz : BitVec 64} (hsz : 0x1800 ≤ sz.toNat) :
    ¬ (sz ≤ 0x17ff#64) := by
  rw [BitVec.le_def]
  have h17ff : (0x17ff#64 : BitVec 64).toNat = 6143 := by decide
  omega

/-- Helper stepping `sigaltstack` from `+0x0c` (`uss ≠ 0`) up to `svc #0` at `+0x2c`, proving
    user-space validation passes under `ValidMuslSigAltStackSet`. -/
private theorem sigaltstack_validate_uss {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sas : SigAltStack} {dq : Dfrac} {ussBs : List (BitVec 8)}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    {R : SepProp}
    (huss_nowrap : rb.x0.toNat + 24 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigAltStackSet sas rb.sp ussBs)
    (hcont : ∀ (x2' x3' x4' : BitVec 64) (ps' : PState),
      Reaches onExit (pl.atomAddr sigaltstackAtom.id + 44#64)
        (CodeAtomLoaded sigaltstackAtom pl ∗
          regsOwn { rb with x2 := x2', x3 := x3', x4 := x4', x8 := 132#64,
                            x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := ps' } ∗
          ptsTo rb.x0 dq ussBs ∗ R)
        post) :
    Reaches onExit (pl.atomAddr sigaltstackAtom.id + 12#64)
      (CodeAtomLoaded sigaltstackAtom pl ∗
        regsOwn { rb with x29 := rb.sp - 16#64, sp := rb.sp - 16#64 } ∗
        ptsTo rb.x0 dq ussBs ∗ R)
      post := by
  have _ := huss_nowrap
  obtain ⟨hlen24, _hon, hmode⟩ := hvalid
  sym_steps 1
  rw [word32_readSlice_8 hlen24]
  rcases hmode with hdis | ⟨hzero, hsz⟩
  · sym_branch hbit1
    · sym_branch hbit0
      · exfalso
        rw [getLsbD_of_mask_disable_0 hdis] at hbit0
        simp at hbit0
      · sym_steps 1
        norm_regs
        refine Reaches.mono_pre ?_
          (hcont ((word32OfBytesLE ussBs 8).zeroExtend 64) rb.x3 rb.x4 rb.pstate)
        sep_perm
    · exfalso
      rw [getLsbD_of_mask_disable_1 hdis] at hbit1
      simp at hbit1
  · sym_branch hbit1
    · exfalso
      rw [getLsbD_of_mask_zero_1 hzero] at hbit1
      simp at hbit1
    · sym_steps 3
      rw [word64_readSlice_16 hlen24]
      sym_branch hls
      · exfalso
        exact not_le_0x17ff_of_ge_0x1800 hsz (of_decide_eq_true hls)
      · sym_branch hbit0
        · exfalso
          rw [getLsbD_of_mask_zero_0 hzero] at hbit0
          simp at hbit0
        · sym_steps 1
          norm_regs
          refine Reaches.mono_pre ?_
            (hcont ((word32OfBytesLE ussBs 8).zeroExtend 64) 0x17ff#64
              (word64OfBytesLE ussBs 16) (subPState (word64OfBytesLE ussBs 16) 0x17ff#64))
          sep_perm

/-- `sigaltstackAtom` satisfies `sigaltstackQueryNullSpec sas`. -/
theorem sigaltstack_query_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sas : SigAltStack)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.atomAddr sigaltstackAtom.id)
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackQueryNullSpec sas) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [sigaltstackQueryNullSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = 0#64 ∧ rb.x1 = 0#64⌝ ∗
      ((CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ∗
        regsOwn rb ∗ StackBelow rb.sp 48 ∗ sigAltStackOwn sas))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0, hx1⟩
  sym_stack_alloc 16
  sym_steps 2
  sym_branch hcbz
  · sym_steps 1
    norm_regs
    refine with_sigaltstack_svc fun hcode halign => ?_
    refine Reaches.mono_pre ?_
      (step_sys_sigaltstack_query_null_in_ctx
        (ctx := CodeAtomLoaded sigaltstackAtom pl)
        (rb := { rb with x8 := 132#64, x29 := rb.sp - 16#64, sp := rb.sp - 16#64 })
        (sas := sas)
        (R := ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
              StackBelow (rb.sp - 16#64) 32 ∗ CodeAtomLoaded syscall_retAtom pl)
        hcode halign rfl hx0 hx1 ?_)
    · sep_perm
    rw [show pl.atomAddr sigaltstackAtom.id + 44#64 + 4#64 =
      pl.atomAddr sigaltstackAtom.id + 48#64 by rw [BitVec.add_assoc]; rfl]
    have hlt_err : (0#64 : BitVec 64) < syscallErrThreshold := by decide
    sym_call (syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret)
    apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
    intro hx0_ret
    sym_steps
    sym_stack_free
    sym_ret
  · exfalso
    rw [hx0] at hcbz
    simp at hcbz

@[fn_spec "sigaltstack"]
theorem sigaltstack_query_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sas : SigAltStack)
    (hsym : pl.symAddr "sigaltstack" = pl.atomAddr sigaltstackAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "sigaltstack")
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackQueryNullSpec sas) := by
  rw [hsym]
  exact sigaltstack_query_null_atom_ok onExit pl sas hsym_ret hven_ret

/-- `sigaltstackAtom` satisfies `sigaltstackQueryUossSpec sas`. -/
theorem sigaltstack_query_uoss_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sas : SigAltStack)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.atomAddr sigaltstackAtom.id)
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackQueryUossSpec sas) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [sigaltstackQueryUossSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = 0#64 ∧ rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ((CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ∗
        regsOwn rb ∗ StackBelow rb.sp 48 ∗ sigAltStackOwn sas ∗ ptsToUninit rb.x1 24))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0, hx1_ne, hx1_nowrap⟩
  sym_stack_alloc 16
  sym_steps 2
  sym_branch hcbz
  · sym_steps 1
    norm_regs
    refine with_sigaltstack_svc fun hcode halign => ?_
    refine Reaches.mono_pre ?_
      (step_sys_sigaltstack_query_uoss_in_ctx
        (ctx := CodeAtomLoaded sigaltstackAtom pl)
        (rb := { rb with x8 := 132#64, x29 := rb.sp - 16#64, sp := rb.sp - 16#64 })
        (sas := sas)
        (R := ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
              StackBelow (rb.sp - 16#64) 32 ∗ CodeAtomLoaded syscall_retAtom pl)
        hcode halign rfl hx0 hx1_ne hx1_nowrap ?_)
    · sep_perm
    rw [show pl.atomAddr sigaltstackAtom.id + 44#64 + 4#64 =
      pl.atomAddr sigaltstackAtom.id + 48#64 by rw [BitVec.add_assoc]; rfl]
    have hlt_err : (0#64 : BitVec 64) < syscallErrThreshold := by decide
    sym_call (syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret)
    apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
    intro hx0_ret
    sym_steps
    sym_stack_free
    sym_ret
  · exfalso
    rw [hx0] at hcbz
    simp at hcbz

@[fn_spec "sigaltstack"]
theorem sigaltstack_query_uoss_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sas : SigAltStack)
    (hsym : pl.symAddr "sigaltstack" = pl.atomAddr sigaltstackAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "sigaltstack")
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackQueryUossSpec sas) := by
  rw [hsym]
  exact sigaltstack_query_uoss_atom_ok onExit pl sas hsym_ret hven_ret

/-- `sigaltstackAtom` satisfies `sigaltstackSetNullSpec sas dq ussBs`. -/
theorem sigaltstack_set_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sas : SigAltStack) (dq : Dfrac) (ussBs : List (BitVec 8))
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.atomAddr sigaltstackAtom.id)
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackSetNullSpec sas dq ussBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [sigaltstackSetNullSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
      ValidMuslSigAltStackSet sas rb.sp ussBs⌝ ∗
      ((CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ∗
        regsOwn rb ∗ StackBelow rb.sp 48 ∗ sigAltStackOwn sas ∗ ptsTo rb.x0 dq ussBs))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0_ne, hx0_nowrap, hx1, hvalid⟩
  sym_stack_alloc 16
  sym_steps 2
  sym_branch hcbz
  · exfalso
    exact hx0_ne (LawfulBEq.eq_of_beq hcbz)
  · norm_regs
    refine Reaches.mono_pre ?_
      (sigaltstack_validate_uss (dq := dq)
        (R := ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
              StackBelow (rb.sp - 16#64) 32 ∗ CodeAtomLoaded syscall_retAtom pl ∗
              sigAltStackOwn sas)
        hx0_nowrap hvalid fun x2' x3' x4' ps' => ?_)
    · sep_perm
    refine with_sigaltstack_svc fun hcode halign => ?_
    refine Reaches.mono_pre ?_
      (step_sys_sigaltstack_set_null_in_ctx
        (ctx := CodeAtomLoaded sigaltstackAtom pl)
        (rb := { rb with x2 := x2', x3 := x3', x4 := x4', x8 := 132#64,
                         x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := ps' })
        (sas := sas) (dq := dq) (ussBs := ussBs)
        (R := ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
              StackBelow (rb.sp - 16#64) 32 ∗ CodeAtomLoaded syscall_retAtom pl)
        hcode halign rfl hx0_ne hx0_nowrap hvalid.toKernel hx1 ?_)
    · sep_perm
    rw [show pl.atomAddr sigaltstackAtom.id + 44#64 + 4#64 =
      pl.atomAddr sigaltstackAtom.id + 48#64 by rw [BitVec.add_assoc]; rfl]
    have hlt_err : (0#64 : BitVec 64) < syscallErrThreshold := by decide
    sym_call (syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret)
    apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
    intro hx0_ret
    sym_steps
    sym_stack_free
    sym_ret

@[fn_spec "sigaltstack"]
theorem sigaltstack_set_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sas : SigAltStack) (dq : Dfrac) (ussBs : List (BitVec 8))
    (hsym : pl.symAddr "sigaltstack" = pl.atomAddr sigaltstackAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "sigaltstack")
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackSetNullSpec sas dq ussBs) := by
  rw [hsym]
  exact sigaltstack_set_null_atom_ok onExit pl sas dq ussBs hsym_ret hven_ret

/-- `sigaltstackAtom` satisfies `sigaltstackSetUossSpec sas dq ussBs`. -/
theorem sigaltstack_set_uoss_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sas : SigAltStack) (dq : Dfrac) (ussBs : List (BitVec 8))
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.atomAddr sigaltstackAtom.id)
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackSetUossSpec sas dq ussBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [sigaltstackSetUossSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 24 ≤ 2 ^ 64 ∧
      ValidMuslSigAltStackSet sas rb.sp ussBs⌝ ∗
      ((CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ∗
        regsOwn rb ∗ StackBelow rb.sp 48 ∗
        sigAltStackOwn sas ∗ ptsTo rb.x0 dq ussBs ∗ ptsToUninit rb.x1 24))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0_ne, hx0_nowrap, hx1_ne, hx1_nowrap, hvalid⟩
  sym_stack_alloc 16
  sym_steps 2
  sym_branch hcbz
  · exfalso
    exact hx0_ne (LawfulBEq.eq_of_beq hcbz)
  · norm_regs
    refine Reaches.mono_pre ?_
      (sigaltstack_validate_uss (dq := dq)
        (R := ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
              StackBelow (rb.sp - 16#64) 32 ∗ CodeAtomLoaded syscall_retAtom pl ∗
              sigAltStackOwn sas ∗ ptsToUninit rb.x1 24)
        hx0_nowrap hvalid fun x2' x3' x4' ps' => ?_)
    · sep_perm
    refine with_sigaltstack_svc fun hcode halign => ?_
    refine Reaches.mono_pre ?_
      (step_sys_sigaltstack_set_uoss_in_ctx
        (ctx := CodeAtomLoaded sigaltstackAtom pl)
        (rb := { rb with x2 := x2', x3 := x3', x4 := x4', x8 := 132#64,
                         x29 := rb.sp - 16#64, sp := rb.sp - 16#64, pstate := ps' })
        (sas := sas) (dq := dq) (ussBs := ussBs)
        (R := ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
              StackBelow (rb.sp - 16#64) 32 ∗ CodeAtomLoaded syscall_retAtom pl)
        hcode halign rfl hx0_ne hx0_nowrap hvalid.toKernel hx1_ne hx1_nowrap ?_)
    · sep_perm
    rw [show pl.atomAddr sigaltstackAtom.id + 44#64 + 4#64 =
      pl.atomAddr sigaltstackAtom.id + 48#64 by rw [BitVec.add_assoc]; rfl]
    have hlt_err : (0#64 : BitVec 64) < syscallErrThreshold := by decide
    sym_call (syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret)
    apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
    intro hx0_ret
    sym_steps
    sym_stack_free
    sym_ret

@[fn_spec "sigaltstack"]
theorem sigaltstack_set_uoss_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sas : SigAltStack) (dq : Dfrac) (ussBs : List (BitVec 8))
    (hsym : pl.symAddr "sigaltstack" = pl.atomAddr sigaltstackAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "sigaltstack")
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackSetUossSpec sas dq ussBs) := by
  rw [hsym]
  exact sigaltstack_set_uoss_atom_ok onExit pl sas dq ussBs hsym_ret hven_ret

/-- `sigaltstackAtom` satisfies `sigaltstackDisablePadSpec sas stackSz`. -/
theorem sigaltstack_disable_pad_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sas : SigAltStack) (stackSz : BitVec 64)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.atomAddr sigaltstackAtom.id)
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackDisablePadSpec sas stackSz) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [sigaltstackDisablePadSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
      sas.onSigStack (rb.sp - 16#64) = false⌝ ∗
      (ptsToUninit (rb.x0 + 12#64) 4 ∗
        ((CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ∗
          regsOwn rb ∗ StackBelow rb.sp 48 ∗
          sigAltStackOwn sas ∗
          ptsTo rb.x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
          ptsTo (rb.x0 + 16#64) .full (leBytes64 stackSz))))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0_ne, hx0_nw, hx1, hon⟩
  refine Reaches.materialize_uninit (rb.x0 + 12#64) 4 fun pad4 hpad4 => ?_
  rcases pad4 with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩⟩ <;> try (simp at hpad4; done)
  let ussBs : List (BitVec 8) :=
    (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ++ [p0, p1, p2, p3] ++ leBytes64 stackSz
  have hmerge_uss :
      ptsTo rb.x0 .full ussBs =
        (ptsTo rb.x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
         ptsTo (rb.x0 + 12#64) .full [p0, p1, p2, p3] ∗
         ptsTo (rb.x0 + 16#64) .full (leBytes64 stackSz)) := by
    dsimp only [ussBs]
    have h12 : (leBytes64 0#64 ++ leBytes32 SS_DISABLE).length = 12 := rfl
    have h16 : ((leBytes64 0#64 ++ leBytes32 SS_DISABLE) ++ [p0, p1, p2, p3]).length = 16 := rfl
    have h8 : (leBytes64 stackSz).length = 8 := rfl
    rw [ptsTo_append (by rw [h16, h8]; change 16 + 8 ≤ 2 ^ 64; decide), h16,
        ptsTo_append (by rw [h12]; change 12 + 4 ≤ 2 ^ 64; decide), h12]
    ac_rfl
  have hw8 : word32OfBytesLE ussBs 8 = SS_DISABLE := by
    have h0 : ussBs.getD 8 0#8 = 2#8 := rfl
    have h1 : ussBs.getD 9 0#8 = 0#8 := rfl
    have h2 : ussBs.getD 10 0#8 = 0#8 := rfl
    have h3 : ussBs.getD 11 0#8 = 0#8 := rfl
    change (ussBs.getD 11 0#8) ++ (ussBs.getD 10 0#8) ++
      (ussBs.getD 9 0#8) ++ (ussBs.getD 8 0#8) = SS_DISABLE
    rw [h3, h2, h1, h0]
    decide
  have heval : evalSigAltStackUpdate ussBs =
      { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } := by
    have hcond : ((SS_DISABLE &&& ~~~SS_AUTODISARM) == SS_DISABLE) = true := by decide
    unfold evalSigAltStackUpdate
    dsimp only
    rw [hw8, hcond]
    rfl
  have hvalid : ValidMuslSigAltStackSet sas rb.sp ussBs :=
    ⟨rfl, hon, Or.inl (by rw [hw8]; decide)⟩
  have hcall :=
    sigaltstack_set_null_atom_ok onExit pl sas .full ussBs hsym_ret hven_ret
      rb 48 hsp (Nat.le_refl 48)
  dsimp only [sigaltstackSetNullSpec] at hcall
  rw [hmerge_uss, heval] at hcall
  refine Reaches.bupd_post (Reaches.mono_post ?_ (Reaches.mono_pre ?_ hcall))
  · intro pc'
    rw [sepExists_sepConj_right]
    apply sepExists_elim
    intro rb'
    have hpad_u : ptsTo (rb.x0 + 12#64) .full [p0, p1, p2, p3] ⊢
        |==> ptsToUninit (rb.x0 + 12#64) 4 :=
      ptsTo_uninit_of_full (rb.x0 + 12#64) [p0, p1, p2, p3]
    let restF : SepProp :=
      ⌜pc' = rb.x30⌝ ∗ ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 48 ∗
      ⌜rb'.x0 = 0#64⌝ ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
      ptsTo rb.x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
      ptsTo (rb.x0 + 16#64) .full (leBytes64 stackSz)
    have hstep1 :
        (⌜pc' = rb.x30⌝ ∗ (⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 48 ∗
          (⌜rb'.x0 = 0#64⌝ ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
            (ptsTo rb.x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
             ptsTo (rb.x0 + 12#64) .full [p0, p1, p2, p3] ∗
             ptsTo (rb.x0 + 16#64) .full (leBytes64 stackSz))))) ⊢
        (ptsTo (rb.x0 + 12#64) .full [p0, p1, p2, p3] ∗ restF) := by
      dsimp only [restF]
      sep_perm
    refine Entails.trans hstep1
      (Entails.trans (Entails.trans (sepConj_mono hpad_u Entails.rfl) (bupd_frame_r _ restF))
        (bupd_mono ?_))
    refine Entails.trans ?_
      (sepConj_mono Entails.rfl
        (sepExists_intro
          (fun r => ⌜CalleeSavedPreserved rb r⌝ ∗ regsOwn r ∗ StackBelow rb.sp 48 ∗
            (⌜r.x0 = 0#64⌝ ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
             ptsTo rb.x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
             ptsToUninit (rb.x0 + 12#64) 4 ∗
             ptsTo (rb.x0 + 16#64) .full (leBytes64 stackSz))) rb'))
    dsimp only [restF]
    sep_perm
  · have hpure : rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
        ValidMuslSigAltStackSet sas rb.sp ussBs :=
      ⟨hx0_ne, hx0_nw, hx1, hvalid⟩
    sep_cancel

@[fn_spec "sigaltstack"]
theorem sigaltstack_disable_pad_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sas : SigAltStack) (stackSz : BitVec 64)
    (hsym : pl.symAddr "sigaltstack" = pl.atomAddr sigaltstackAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "sigaltstack")
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackDisablePadSpec sas stackSz) := by
  rw [hsym]
  exact sigaltstack_disable_pad_atom_ok onExit pl sas stackSz hsym_ret hven_ret

end VerifiedLibraries.MuslRust
