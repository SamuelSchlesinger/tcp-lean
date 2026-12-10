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
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet

/-!
# MuslRust `mremap` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Mremap`)

Verifies `mremapAtom` against `mremapMaymoveSpec bs` (`MREMAP_MAYMOVE = 1`, growing anonymous
mapping with non-deterministic success or `-ENOMEM -> MAP_FAILED = -1#64` preserving the original
mapping and budget intact).
-/

set_option autoImplicit false
set_option maxRecDepth 8192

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

private theorem reaches_frame_svc5 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P1 P2 P3 P4 P5 R rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hframe : ctx ∗ regsOwn rb ∗ rest ⊢ (ctx ∗ regsOwn rb ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5) ∗ R)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := by
  refine Reaches.mono_pre (Entails.trans hframe ?_) h
  sep_perm

private theorem mono_ret_post {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {rb : MachineRegs} {cap : Nat} {Q Q' : MachineRegs → SepProp}
    (hq : ∀ rb', Q rb' ⊢ Q' rb')
    (h : Reaches onExit pc P
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ Q rb')) :
    Reaches onExit pc P
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ Q' rb') := by
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) h
  apply sepExists_elim
  intro rb'
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hq rb')))

private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_zero, List.take_of_length_le (by simp)]

private theorem extract_pre_pure {ctx : SepProp} {rb : MachineRegs} {cap : Nat} {φ : Prop}
    {rest : SepProp} :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜φ⌝ ∗ rest)) ⊢
    (⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest)) := by
  sep_perm

private theorem atomAddr_add_off_add4 (pl : LinkPlacement) (id : AtomId) (off : BitVec 64) :
    pl.atomAddr id + off + 4#64 = pl.atomAddr id + (off + 4#64) :=
  BitVec.add_assoc _ _ _

private theorem not_gt_off_max_of_size36 {len : BitVec 64}
    (hsize36 : Arm64.pageAlignUp len.toNat ≤ 2 ^ 36) :
    ¬ (0x7ffffffffffffffe#64 < len) := by
  have hle_pg : len.toNat ≤ Arm64.pageAlignUp len.toNat := AtomSep.Pure.le_pageAlignUp len.toNat
  have hpow : (2 : Nat) ^ 36 ≤ 2 ^ 48 := by decide
  have hle := Pure.le_off_max_of_le_user_va (len := len) (by omega)
  rw [BitVec.lt_def]
  omega

private theorem ne_neg1_of_add_one_ne_zero {x : BitVec 64} (h : x + 1#64 ≠ 0#64) :
    x ≠ -1#64 := by
  intro hx
  rw [hx] at h
  exact h (by decide)

private theorem mremap_maymove_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (bs : List (BitVec 8)) {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mremapAtom pl ∗ calleeCtx) syscallRetSpec)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗ calleeCtx) (mremapMaymoveSpec bs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  refine Reaches.mono_pre extract_pre_pure ?_
  apply Reaches.pure_left
  rintro ⟨hpg, hold_pos, hnew_pos, hgrow, hnew36, hold_lim, hbs_le, hflags32⟩
  change Reaches onExit (pl.atomAddr mremapAtom.id)
      ((CodeAtomLoaded mremapAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 144 ∗
        (ptsTo rb.x0 .full bs ∗
          ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (Arm64.pageAlignUp rb.x1.toNat - bs.length) ∗
          anonRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗
          physMem (Arm64.pageAlignUp rb.x2.toNat - Arm64.pageAlignUp rb.x1.toNat) ∗
          vaSlots 2 ∗ ErrnoOwn))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 144 ∗ (mremapMaymoveSpec bs).post rb rb')
  dsimp only [mremapMaymoveSpec]
  sym_stack_alloc 112
  sym_steps 4
  rw [hflags32]
  sym_steps 3
  sym_branch hcond
  · exfalso
    simp only [decide_eq_true_eq] at hcond
    exact not_gt_off_max_of_size36 hnew36 hcond
  sym_steps
  refine with_atom_svc_word mremapAtom 0x30 fun hcode halign => ?_
  refine reaches_frame_svc5
    (P1 := ptsTo rb.x0 .full bs)
    (P2 := ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (Arm64.pageAlignUp rb.x1.toNat - bs.length))
    (P3 := anonRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (P4 := physMem (Arm64.pageAlignUp rb.x2.toNat - Arm64.pageAlignUp rb.x1.toNat))
    (P5 := vaSlots 2)
    (by sep_frame; exact Entails.refl _) ?_
  apply Reaches.step_sys_mremap_maymove_in_ctx (bs := bs) hcode halign
  · rfl
  · dsimp only; decide
  · exact hpg
  · exact hold_pos
  · exact hnew_pos
  · exact hgrow
  · exact hnew36
  · exact hold_lim
  · exact hbs_le
  · intro newBase hmin hnew_pg hnew_lim
    dsimp only
    rw [atomAddr_add_off_add4]
    have ⟨hlt_err0, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin
      (Nat.le_trans (Nat.le_add_right _ _) hnew_lim)
    have hlt_err : newBase < syscallErrThreshold := hlt_err0
    have hne_m1 : newBase ≠ -1#64 := ne_neg1_of_add_one_ne_zero hne_neg1
    sym_call hret
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = if newBase < syscallErrThreshold then newBase else -1#64)
      (by sep_frame)
    intro hx0_ret
    simp only [hlt_err, ↓reduceIte] at hx0_ret
    rw [hx0_ret]
    sym_steps
    sym_stack_free
    refine mono_ret_post (fun _ => sepConj_mono_right ErrnoOwn (sepOr_intro_left _ _)) ?_
    sym_ret
  · intro errRet herr
    dsimp only
    rw [atomAddr_add_off_add4]
    have hnot_lt : ¬ (errRet < syscallErrThreshold) := by rcases herr with rfl | rfl <;> decide
    sym_call hret
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = if errRet < syscallErrThreshold then errRet else -1#64)
      (by sep_frame)
    intro hx0_ret
    simp only [hnot_lt, ↓reduceIte] at hx0_ret
    rw [hx0_ret]
    sym_steps
    sym_stack_free
    refine mono_ret_post (fun _ => sepConj_mono_right ErrnoOwn (sepOr_intro_right _ _)) ?_
    sym_ret

/-- `mremapAtom` satisfies `mremapMaymoveSpec bs`. -/
theorem mremap_maymove_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (bs : List (BitVec 8))
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveSpec bs) := by
  let calleeCtx := CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl
  have hret0 := syscall_ret_sym_full_ok (onExit := onExit) (pl := pl) hsym_ret hsym_errno hven_errno
  have hret := AbiCallOk.mono_ctx
    (ctx' := CodeAtomLoaded mremapAtom pl ∗ calleeCtx)
    (sepConj_elim_right _ _) hret0
  exact mremap_maymove_aux onExit pl bs hret hven_ret

@[fn_spec "mremap"]
theorem mremap_maymove_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (bs : List (BitVec 8))
    (hsym : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "mremap")
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveSpec bs) := by
  rw [hsym]
  exact mremap_maymove_atom_ok onExit pl bs hsym_ret hsym_errno hven_ret hven_errno

end VerifiedLibraries.MuslRust
end
