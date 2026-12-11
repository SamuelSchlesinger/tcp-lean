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
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet

/-!
# MuslRust `mprotect` Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.Mprotect`)

Verifies `mprotectAtom` against:
- `mprotectUninitToProtNoneSpec` (`PROT_NONE = 0` over `ptsToUninit`)
- `mprotectProtNoneToUninitSpec` (`PROT_READ | PROT_WRITE = 3` promoting `protNoneRange` + `physMem`)
- `mprotectZeroSpec` (`len = 0`, no-op `SYS_mprotect`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

private theorem with_atom_svc_word {onExit : ProcessOutcome → Prop}
    {Q : SepProp} (atom : CodeAtom) {pl : LinkPlacement} (off : Nat)
    {post : BitVec 64 → SepProp}
    (hk :
      (CodeAtomLoaded atom pl ⊢
        codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (Arm64.leBytes32 svc0InstrWord)) →
      (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ Q) post)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hw : Arm64.word32OfBytesLE atom.bytes off = svc0InstrWord := by decide) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ Q) post := by
  have hw0 :=
    codeAtomLoaded_word_noReloc (atom := atom) (pl := pl) hoff_align hoff_bound hnone halign_atom
  have hpure : (CodeAtomLoaded atom pl ∗ Q) ⊢ ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ Q) (Entails.trans hw0 (sepConj_elim_left _ _))
  have hcode :
      CodeAtomLoaded atom pl ⊢
        codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (Arm64.leBytes32 svc0InstrWord) := by
    rw [← hw]
    exact Entails.trans hw0 (sepConj_elim_right _ _)
  exact Reaches.assert_pure hpure (hk hcode)

private theorem reaches_perm_svc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P R rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hperm : ctx ∗ regsOwn rb ∗ rest ⊢ ctx ∗ regsOwn rb ∗ P ∗ R)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post :=
  Reaches.mono_pre hperm h

private theorem reaches_perm_svc2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P1 P2 R rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hperm : ctx ∗ regsOwn rb ∗ rest ⊢ ctx ∗ regsOwn rb ∗ P1 ∗ P2 ∗ R)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P1 ∗ P2 ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post :=
  Reaches.mono_pre hperm h

private theorem extract_pre_pure {ctx : SepProp} {rb : MachineRegs} {cap : Nat} {φ : Prop}
    {rest : SepProp} :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜φ⌝ ∗ rest)) ⊢
    (⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest)) := by
  sep_perm

private theorem atomAddr_add_off_add4 (pl : LinkPlacement) (id : AtomId) (off : BitVec 64) :
    pl.atomAddr id + off + 4#64 = pl.atomAddr id + (off + 4#64) :=
  BitVec.add_assoc _ _ _

private theorem pgLen_toNat_eq {addr len : BitVec 64}
    (hlim : addr.toNat + Arm64.pageAlignUp len.toNat ≤ USER_VA_LIMIT) :
    (BitVec.ofNat 64 (Arm64.pageAlignUp len.toNat)).toNat = Arm64.pageAlignUp len.toNat := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem pgLen_idem (n : Nat) :
    Arm64.pageAlignUp (Arm64.pageAlignUp n) = Arm64.pageAlignUp n :=
  Pure.pageAlignUp_idem n

private theorem pgLen_pos {n : Nat} (hn : 0 < n) : 0 < Arm64.pageAlignUp n :=
  Nat.lt_of_lt_of_le hn (AtomSep.Pure.le_pageAlignUp n)

/-! ### 1. `mprotectUninitToProtNoneSpec` -/

private theorem mprotect_uninit_to_protNone_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac) {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mprotectAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.atomAddr mprotectAtom.id)
      (CodeAtomLoaded mprotectAtom pl ∗ calleeCtx)
      (mprotectUninitToProtNoneSpec (pl.symAddr "__libc") dqLibc) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  refine Reaches.mono_pre extract_pre_pure ?_
  apply Reaches.pure_left
  rintro ⟨hpg, hlen_pos, hlim, hprot32⟩
  change Reaches onExit (pl.atomAddr mprotectAtom.id)
      ((CodeAtomLoaded mprotectAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 48 ∗
        (ptsTo (pl.symAddr "__libc" + 0x30#64) dqLibc (leBytes64 4096#64) ∗
          ptsToUninit rb.x0 (Arm64.pageAlignUp rb.x1.toNat)))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 48 ∗
          (mprotectUninitToProtNoneSpec (pl.symAddr "__libc") dqLibc).post rb rb')
  dsimp only [mprotectUninitToProtNoneSpec, ptsToU64]
  sym_stack_alloc 16
  sym_steps
  rw [Pure.mprotect_aligned_len_eq' hpg hlim, Pure.and_negPageMask_eq_self hpg]
  have hx2_ext :
      (rb.x2 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) |||
        ((if rb.x2.getLsbD 31 = true then BitVec.ofNat 64 (2 ^ 64 - 1) else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = MMAP_PROT_NONE := by
    rw [Pure.sbfm_sxtw32_of_truncate hprot32]; decide
  have hpg_tonat : (BitVec.ofNat 64 (Arm64.pageAlignUp rb.x1.toNat)).toNat =
      Arm64.pageAlignUp rb.x1.toNat := pgLen_toNat_eq hlim
  have hpg_idem :
      Arm64.pageAlignUp (BitVec.ofNat 64 (Arm64.pageAlignUp rb.x1.toNat)).toNat =
        Arm64.pageAlignUp rb.x1.toNat := by
    rw [hpg_tonat]; exact pgLen_idem rb.x1.toNat
  refine with_atom_svc_word mprotectAtom 0x38 fun hcode halign => ?_
  refine reaches_perm_svc
    (P := ptsToUninit rb.x0 (Arm64.pageAlignUp (BitVec.ofNat 64 (Arm64.pageAlignUp rb.x1.toNat)).toNat))
    (R := calleeCtx ∗ StackBelow (rb.sp - 16#64) 32 ∗
      ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo (pl.symAddr "__libc" + 0x30#64) dqLibc (leBytes64 4096#64))
    (by rw [hpg_idem]; sep_perm) ?_
  apply Reaches.step_sys_mprotect_uninit_to_protNone_in_ctx hcode halign
  · rfl
  · exact hx2_ext
  · exact hpg
  · change 0 < (BitVec.ofNat 64 (Arm64.pageAlignUp rb.x1.toNat)).toNat
    rw [hpg_tonat]; exact pgLen_pos hlen_pos
  · change rb.x0.toNat + Arm64.pageAlignUp (BitVec.ofNat 64 (Arm64.pageAlignUp rb.x1.toNat)).toNat ≤ USER_VA_LIMIT
    rw [hpg_idem]; exact hlim
  dsimp only
  have hpg_idem' :
      Arm64.pageAlignUp (BitVec.ofNat 64 (Process.pageAlignUp rb.x1.toNat)).toNat =
        Arm64.pageAlignUp rb.x1.toNat := hpg_idem
  rw [hpg_idem', atomAddr_add_off_add4]
  have h0_lt : (0#64 : BitVec 64) < syscallErrThreshold := by decide
  sym_call hret
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0
  rw [hx0]
  sym_steps
  sym_stack_free
  sym_ret

/-- `mprotectAtom` satisfies `mprotectUninitToProtNoneSpec`. -/
theorem mprotect_uninit_to_protNone_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.atomAddr mprotectAtom.id)
      (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mprotectUninitToProtNoneSpec (pl.symAddr "__libc") dqLibc) := by
  have hret0 := syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret
  have hret := AbiCallOk.mono_ctx
    (ctx' := CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
    (sepConj_elim_right _ _) hret0
  exact mprotect_uninit_to_protNone_aux onExit pl dqLibc hret hven

@[fn_spec "mprotect"]
theorem mprotect_uninit_to_protNone_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLibc : Dfrac)
    (hsym : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.symAddr "mprotect")
      (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mprotectUninitToProtNoneSpec (pl.symAddr "__libc") dqLibc) := by
  rw [hsym]
  exact mprotect_uninit_to_protNone_atom_ok onExit pl dqLibc hsym_ret hven

/-! ### 2. `mprotectProtNoneToUninitSpec` -/

private theorem mprotect_protNone_to_uninit_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac) {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mprotectAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.atomAddr mprotectAtom.id)
      (CodeAtomLoaded mprotectAtom pl ∗ calleeCtx)
      (mprotectProtNoneToUninitSpec (pl.symAddr "__libc") dqLibc) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  refine Reaches.mono_pre extract_pre_pure ?_
  apply Reaches.pure_left
  rintro ⟨hpg, hlen_pos, hlim, hprot32⟩
  change Reaches onExit (pl.atomAddr mprotectAtom.id)
      ((CodeAtomLoaded mprotectAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 48 ∗
        (ptsTo (pl.symAddr "__libc" + 0x30#64) dqLibc (leBytes64 4096#64) ∗
          protNoneRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗
          physMem (Arm64.pageAlignUp rb.x1.toNat)))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 48 ∗
          (mprotectProtNoneToUninitSpec (pl.symAddr "__libc") dqLibc).post rb rb')
  dsimp only [mprotectProtNoneToUninitSpec, ptsToU64]
  sym_stack_alloc 16
  sym_steps
  rw [Pure.mprotect_aligned_len_eq' hpg hlim, Pure.and_negPageMask_eq_self hpg]
  have hx2_ext :
      (rb.x2 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) |||
        ((if rb.x2.getLsbD 31 = true then BitVec.ofNat 64 (2 ^ 64 - 1) else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = MMAP_PROT_RW := by
    rw [Pure.sbfm_sxtw32_of_truncate hprot32]; decide
  have hpg_tonat : (BitVec.ofNat 64 (Arm64.pageAlignUp rb.x1.toNat)).toNat =
      Arm64.pageAlignUp rb.x1.toNat := pgLen_toNat_eq hlim
  have hpg_idem :
      Arm64.pageAlignUp (BitVec.ofNat 64 (Arm64.pageAlignUp rb.x1.toNat)).toNat =
        Arm64.pageAlignUp rb.x1.toNat := by
    rw [hpg_tonat]; exact pgLen_idem rb.x1.toNat
  refine with_atom_svc_word mprotectAtom 0x38 fun hcode halign => ?_
  refine reaches_perm_svc2
    (P1 := protNoneRange rb.x0 (Arm64.pageAlignUp (BitVec.ofNat 64 (Arm64.pageAlignUp rb.x1.toNat)).toNat))
    (P2 := physMem (Arm64.pageAlignUp (BitVec.ofNat 64 (Arm64.pageAlignUp rb.x1.toNat)).toNat))
    (R := calleeCtx ∗ StackBelow (rb.sp - 16#64) 32 ∗
      ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo (pl.symAddr "__libc" + 0x30#64) dqLibc (leBytes64 4096#64))
    (by rw [hpg_idem]; sep_perm) ?_
  apply Reaches.step_sys_mprotect_protNone_to_uninit_in_ctx hcode halign
  · rfl
  · exact hx2_ext
  · exact hpg
  · change 0 < (BitVec.ofNat 64 (Arm64.pageAlignUp rb.x1.toNat)).toNat
    rw [hpg_tonat]; exact pgLen_pos hlen_pos
  · change rb.x0.toNat + Arm64.pageAlignUp (BitVec.ofNat 64 (Arm64.pageAlignUp rb.x1.toNat)).toNat ≤ USER_VA_LIMIT
    rw [hpg_idem]; exact hlim
  dsimp only
  have hpg_idem' :
      Arm64.pageAlignUp (BitVec.ofNat 64 (Process.pageAlignUp rb.x1.toNat)).toNat =
        Arm64.pageAlignUp rb.x1.toNat := hpg_idem
  rw [hpg_idem', atomAddr_add_off_add4]
  have h0_lt : (0#64 : BitVec 64) < syscallErrThreshold := by decide
  sym_call hret
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0
  rw [hx0]
  sym_steps
  sym_stack_free
  sym_ret

/-- `mprotectAtom` satisfies `mprotectProtNoneToUninitSpec`. -/
theorem mprotect_protNone_to_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.atomAddr mprotectAtom.id)
      (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mprotectProtNoneToUninitSpec (pl.symAddr "__libc") dqLibc) := by
  have hret0 := syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret
  have hret := AbiCallOk.mono_ctx
    (ctx' := CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
    (sepConj_elim_right _ _) hret0
  exact mprotect_protNone_to_uninit_aux onExit pl dqLibc hret hven

@[fn_spec "mprotect"]
theorem mprotect_protNone_to_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLibc : Dfrac)
    (hsym : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.symAddr "mprotect")
      (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mprotectProtNoneToUninitSpec (pl.symAddr "__libc") dqLibc) := by
  rw [hsym]
  exact mprotect_protNone_to_uninit_atom_ok onExit pl dqLibc hsym_ret hven

/-! ### 3. Zero-Length `mprotect(addr, 0, prot)` (`mprotectZeroSpec`) -/

/-- Page-aligned zero-length `mprotect(addr, 0, prot)` (`prot ∈ {0, 3}`, `stackNeed := 48`). -/
def mprotectZeroSpec (libcAddr : BitVec 64) (dqLibc : Dfrac) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧
      rb.x1 = 0#64 ∧
      rb.x0.toNat ≤ USER_VA_LIMIT ∧
      (rb.x2.truncate 32 = 0#32 ∨ rb.x2.truncate 32 = 3#32)⌝ ∗
    ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64

#derive_abi_frames mprotectZeroSpec

/-- `mprotectAtom` satisfies `mprotectZeroSpec`. -/
theorem mprotect_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.atomAddr mprotectAtom.id)
      (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mprotectZeroSpec (pl.symAddr "__libc") dqLibc) := by
  have hret0 := syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret
  have hret := AbiCallOk.mono_ctx
    (ctx' := CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
    (sepConj_elim_right _ _) hret0
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  refine Reaches.mono_pre extract_pre_pure ?_
  apply Reaches.pure_left
  rintro ⟨hpg, hlen0, hlim, hprot32⟩
  change Reaches onExit (pl.atomAddr mprotectAtom.id)
      ((CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ∗
        regsOwn rb ∗ StackBelow rb.sp 48 ∗
        ptsTo (pl.symAddr "__libc" + 0x30#64) dqLibc (leBytes64 4096#64))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 48 ∗
          (mprotectZeroSpec (pl.symAddr "__libc") dqLibc).post rb rb')
  dsimp only [mprotectZeroSpec, ptsToU64]
  sym_stack_alloc 16
  sym_steps
  have hlim0 : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT := by
    rw [hlen0]; change rb.x0.toNat + 0 ≤ USER_VA_LIMIT; omega
  rw [Pure.mprotect_aligned_len_eq' hpg hlim0, Pure.and_negPageMask_eq_self hpg]
  have hx1_zero : BitVec.ofNat 64 (Arm64.pageAlignUp rb.x1.toNat) = 0#64 := by
    rw [hlen0]; rfl
  have hx2_ext :
      (rb.x2 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) |||
        ((if rb.x2.getLsbD 31 = true then BitVec.ofNat 64 (2 ^ 64 - 1) else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = MMAP_PROT_NONE ∨
      (rb.x2 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) |||
        ((if rb.x2.getLsbD 31 = true then BitVec.ofNat 64 (2 ^ 64 - 1) else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = MMAP_PROT_RW := by
    rcases hprot32 with h0 | h3
    · left; rw [Pure.sbfm_sxtw32_of_truncate h0]; decide
    · right; rw [Pure.sbfm_sxtw32_of_truncate h3]; decide
  refine with_atom_svc_word mprotectAtom 0x38 fun hcode halign => ?_
  apply Reaches.step_sys_mprotect_zero_in_ctx hcode halign
  · rfl
  · exact hx2_ext
  · exact hpg
  · exact hx1_zero
  · exact hlim
  rw [atomAddr_add_off_add4]
  have h0_lt : (0#64 : BitVec 64) < syscallErrThreshold := by decide
  sym_call hret
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0
  rw [hx0]
  sym_steps
  sym_stack_free
  sym_ret

@[fn_spec "mprotect"]
theorem mprotect_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLibc : Dfrac)
    (hsym : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.symAddr "mprotect")
      (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mprotectZeroSpec (pl.symAddr "__libc") dqLibc) := by
  rw [hsym]
  exact mprotect_zero_atom_ok onExit pl dqLibc hsym_ret hven

end VerifiedLibraries.MuslRust
end
