/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.VmaContracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem
import VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.Leaves.VmWaitDummy

/-!
# MuslRust Redeemable-`vmaToken` VM Leaf Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.VmaSyscalls`)

Verifies `mmapAtom`, `munmapAtom`, and `mremapAtom` against the redeemable-`vmaToken` contracts in
`VerifiedLibraries.MuslRust.Proofs.VmaContracts`:
- `mmap_anon_rw_vma_sym_ok` (`mmapAnonRwVmaSpec`)
- `mmap_anon_rw_zero_vma_sym_ok` (`mmapAnonRwZeroVmaSpec`)
- `munmap_vma_sym_ok` (`munmapVmaSpec P_mem refund`)
- `mremap_maymove_vma_sym_ok` (`mremapMaymoveVmaSpec bs`)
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

private theorem reaches_frame_svc2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P1 P2 R rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hframe : ctx ∗ regsOwn rb ∗ rest ⊢ (ctx ∗ regsOwn rb ∗ P1 ∗ P2) ∗ R)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P1 ∗ P2 ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := by
  refine Reaches.mono_pre (Entails.trans hframe ?_) h
  sep_perm

private theorem reaches_perm_svc2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P V R rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hperm : ctx ∗ regsOwn rb ∗ rest ⊢ ctx ∗ regsOwn rb ∗ P ∗ V ∗ R)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P ∗ V ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post :=
  Reaches.mono_pre hperm h

private theorem reaches_frame_svc6 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P1 P2 P3 P4 P5 P6 R rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hframe : ctx ∗ regsOwn rb ∗ rest ⊢ (ctx ∗ regsOwn rb ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6) ∗ R)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ∗ R) post) :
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

private theorem step_mmap_ccmn_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (heq : ConditionHolds .EQ rb.pstate = true)
    (hcont : Reaches onExit (pl.atomAddr mmapAtom.id + 88#64)
      (CodeAtomLoaded mmapAtom pl ∗ regsOwn { rb with pstate := addPState rb.x0 1#64 } ∗ R) post) :
    Reaches onExit (pl.atomAddr mmapAtom.id + 84#64)
      (CodeAtomLoaded mmapAtom pl ∗ regsOwn rb ∗ R) post := by
  have hlen : mmapAtom.bytes.length = 184 := rfl
  have hw : word32OfBytesLE mmapAtom.bytes 84 = 0xba410800#32 := rfl
  refine step_atom_pure_noReloc (ctx := CodeAtomLoaded mmapAtom pl) (atom := mmapAtom) (off := 84)
    (inst := .condCompareImm .W64 false (.gpr 0#5) 1#5 0#4 .EQ) (Entails.refl _)
    (hoff_align := by decide) (hoff_bound := by omega) (hnone := rfl) (halign_atom := by decide)
    (hdec := by rw [hw]; rfl) (heval := ?_) (hcont := hcont)
  dsimp only [evalPureInstr?, evalCondComparePure]
  rw [heq]
  simp only [↓reduceIte, evalAddSubNoCarry, applyOptPState, MachineRegs.readReg,
    MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.setPState, atomAddr_add_off_add4]
  rfl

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

private theorem reaches_keep_pers_ret_post {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} (Q : SepProp) [SepPersistent Q] {rb : MachineRegs} {spCap : Nat}
    {post : MachineRegs → SepProp} (post' : MachineRegs → SepProp)
    (hq : P ⊢ Q)
    (hpost : ∀ rb', (post' rb' ∗ Q) ⊢ post rb')
    (h : Reaches onExit pc P (fun pc' => ⌜pc' = rb.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp spCap ∗ post' rb')) :
    Reaches onExit pc P (fun pc' => ⌜pc' = rb.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp spCap ∗ post rb') := by
  have hpq : P ⊢ (P ∗ Q) := by
    rw [sepConj_comm, ← pers_and_eq_sepConj]
    exact sepAnd_intro hq Entails.rfl
  refine Reaches.mono_pre hpq (Reaches.mono_post (fun _ => ?_) (Reaches.frame Q h))
  rw [sepConj_assoc, sepExists_sepConj_left]
  refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
  refine Entails.trans ?_
    (sepExists_intro
      (fun y => ⌜CalleeSavedPreserved rb y⌝ ∗ regsOwn y ∗ StackBelow rb.sp spCap ∗ post y) rb')
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb')))

private theorem mmap_anon_vma_post_of_eq (φ : BitVec 64 → Prop) (S : BitVec 64 → SepProp)
    {base : BitVec 64} {pgLen : Nat} (hφ : φ base) (rb' : MachineRegs) :
    ((⌜rb'.x0 = base⌝ ∗ (S base ∗ vmaToken base pgLen)) ∗ anonRange base pgLen) ⊢
      (⌜φ rb'.x0⌝ ∗ S rb'.x0 ∗ anonRange rb'.x0 pgLen ∗ vmaToken rb'.x0 pgLen) := by
  rw [sepConj_assoc]
  exact pure_sepConj_elim_left fun heq => by
    rw [heq]
    refine pure_sepConj_intro_left hφ ?_
    sep_perm

/-! ### 1. `mmapAnonRwVmaSpec` -/

private theorem mmap_anon_rw_vma_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) mmapAnonRwVmaSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  refine Reaches.mono_pre extract_pre_pure ?_
  apply Reaches.pure_left
  rintro ⟨hx0_0, hlen_pos, hsize36, hprot32, hflags32, hfd32, hoff0⟩
  change Reaches onExit (pl.atomAddr mmapAtom.id)
      ((CodeAtomLoaded mmapAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 64 ∗
        (physMem (Arm64.pageAlignUp rb.x1.toNat) ∗ vaSlots 2))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 64 ∗ mmapAnonRwVmaSpec.post rb rb')
  dsimp only [mmapAnonRwVmaSpec]
  sym_stack_alloc 64
  sym_steps 3
  rw [hoff0]
  sym_steps 5
  sym_branch hcond
  · exfalso
    simp only [decide_eq_true_eq] at hcond
    exact not_gt_off_max_of_size36 hsize36 hcond
  rcases hflags32 with hf | hf
  · sym_steps 4
    rw [hx0_0, hprot32, hf, hfd32]
    sym_steps
    refine with_atom_svc_word mmapAtom 0x4c fun hcode halign => ?_
    refine reaches_frame_svc2
      (P1 := physMem (Arm64.pageAlignUp rb.x1.toNat))
      (P2 := vaSlots 2)
      (by sep_frame; exact Entails.refl _) ?_
    apply Reaches.step_sys_mmap_anon_rw_vma_in_ctx hcode halign
    · rfl
    · exact hlen_pos
    · exact hsize36
    · dsimp only; decide
    · left; dsimp only; decide
    · rfl
    intro base hmin hpg hlim
    dsimp only
    rw [atomAddr_add_off_add4]
    have ⟨hlt_err0, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin
      (Nat.le_trans (Nat.le_add_right _ _) hlim)
    have hlt_err : base < syscallErrThreshold := hlt_err0
    sym_step
    apply step_mmap_ccmn_eq rfl
    sym_branch hcond2
    · sym_steps 3
      sym_stack_free
      simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
        word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
      refine reaches_keep_pers_ret_post (anonRange base (Arm64.pageAlignUp rb.x1.toNat))
        (fun rb' => ⌜rb'.x0 = base⌝ ∗
          (ptsToUninit base (Arm64.pageAlignUp rb.x1.toNat) ∗
            vmaToken base (Arm64.pageAlignUp rb.x1.toNat)))
        (by sep_cancel)
        (mmap_anon_vma_post_of_eq
          (fun x => MMAP_MIN_ADDR ≤ x.toNat ∧ x.toNat % PAGE_SIZE = 0 ∧
            x.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
          (fun x => ptsToUninit x (Arm64.pageAlignUp rb.x1.toNat)) ⟨hmin, hpg, hlim⟩) ?_
      sym_call hret
    · exfalso
      simp only [bne_eq_false_iff_eq] at hcond2
      exact hne_neg1 hcond2
  · sym_steps 4
    rw [hx0_0, hprot32, hf, hfd32]
    sym_steps
    refine with_atom_svc_word mmapAtom 0x4c fun hcode halign => ?_
    refine reaches_frame_svc2
      (P1 := physMem (Arm64.pageAlignUp rb.x1.toNat))
      (P2 := vaSlots 2)
      (by sep_frame; exact Entails.refl _) ?_
    apply Reaches.step_sys_mmap_anon_rw_vma_in_ctx hcode halign
    · rfl
    · exact hlen_pos
    · exact hsize36
    · dsimp only; decide
    · right; dsimp only; decide
    · rfl
    intro base hmin hpg hlim
    dsimp only
    rw [atomAddr_add_off_add4]
    have ⟨hlt_err0, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin
      (Nat.le_trans (Nat.le_add_right _ _) hlim)
    have hlt_err : base < syscallErrThreshold := hlt_err0
    sym_step
    apply step_mmap_ccmn_eq rfl
    sym_branch hcond2
    · sym_steps 3
      sym_stack_free
      simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
        word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
      refine reaches_keep_pers_ret_post (anonRange base (Arm64.pageAlignUp rb.x1.toNat))
        (fun rb' => ⌜rb'.x0 = base⌝ ∗
          (ptsToUninit base (Arm64.pageAlignUp rb.x1.toNat) ∗
            vmaToken base (Arm64.pageAlignUp rb.x1.toNat)))
        (by sep_cancel)
        (mmap_anon_vma_post_of_eq
          (fun x => MMAP_MIN_ADDR ≤ x.toNat ∧ x.toNat % PAGE_SIZE = 0 ∧
            x.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
          (fun x => ptsToUninit x (Arm64.pageAlignUp rb.x1.toNat)) ⟨hmin, hpg, hlim⟩) ?_
      sym_call hret
    · exfalso
      simp only [bne_eq_false_iff_eq] at hcond2
      exact hne_neg1 hcond2

theorem mmap_anon_rw_vma_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) mmapAnonRwVmaSpec := by
  have hret0 := syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret
  have hret := AbiCallOk.mono_ctx
    (ctx' := CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
    (sepConj_elim_right _ _) hret0
  exact mmap_anon_rw_vma_aux onExit pl hret hven_ret

@[fn_spec "mmap"]
theorem mmap_anon_rw_vma_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) mmapAnonRwVmaSpec := by
  rw [hsym]
  exact mmap_anon_rw_vma_atom_ok onExit pl hsym_ret hven_ret

/-! ### 2. `mmapAnonRwZeroVmaSpec` -/

private theorem mmap_anon_rw_zero_vma_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) mmapAnonRwZeroVmaSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  refine Reaches.mono_pre extract_pre_pure ?_
  apply Reaches.pure_left
  rintro ⟨hx0_0, hlen_pos, hsize36, hprot32, hflags32, hfd32, hoff0⟩
  change Reaches onExit (pl.atomAddr mmapAtom.id)
      ((CodeAtomLoaded mmapAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 64 ∗
        (physMem (Arm64.pageAlignUp rb.x1.toNat) ∗ vaSlots 2))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 64 ∗ mmapAnonRwZeroVmaSpec.post rb rb')
  dsimp only [mmapAnonRwZeroVmaSpec]
  sym_stack_alloc 64
  sym_steps 3
  rw [hoff0]
  sym_steps 5
  sym_branch hcond
  · exfalso
    simp only [decide_eq_true_eq] at hcond
    exact not_gt_off_max_of_size36 hsize36 hcond
  rcases hflags32 with hf | hf
  · sym_steps 4
    rw [hx0_0, hprot32, hf, hfd32]
    sym_steps
    refine with_atom_svc_word mmapAtom 0x4c fun hcode halign => ?_
    refine reaches_frame_svc2
      (P1 := physMem (Arm64.pageAlignUp rb.x1.toNat))
      (P2 := vaSlots 2)
      (by sep_frame; exact Entails.refl _) ?_
    apply Reaches.step_sys_mmap_anon_rw_zero_vma_in_ctx hcode halign
    · rfl
    · exact hlen_pos
    · exact hsize36
    · dsimp only; decide
    · left; dsimp only; decide
    · rfl
    intro base hmin hpg hlim
    dsimp only
    rw [atomAddr_add_off_add4]
    have ⟨hlt_err0, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin
      (Nat.le_trans (Nat.le_add_right _ _) hlim)
    have hlt_err : base < syscallErrThreshold := hlt_err0
    sym_step
    apply step_mmap_ccmn_eq rfl
    sym_branch hcond2
    · sym_steps 3
      sym_stack_free
      simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
        word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
      refine reaches_keep_pers_ret_post (anonRange base (Arm64.pageAlignUp rb.x1.toNat))
        (fun rb' => ⌜rb'.x0 = base⌝ ∗
          (ptsTo base .full (List.replicate (Arm64.pageAlignUp rb.x1.toNat) 0#8) ∗
            vmaToken base (Arm64.pageAlignUp rb.x1.toNat)))
        (by sep_cancel)
        (mmap_anon_vma_post_of_eq
          (fun x => MMAP_MIN_ADDR ≤ x.toNat ∧ x.toNat % PAGE_SIZE = 0 ∧
            x.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
          (fun x => ptsTo x .full (List.replicate (Arm64.pageAlignUp rb.x1.toNat) 0#8))
          ⟨hmin, hpg, hlim⟩) ?_
      sym_call hret
    · exfalso
      simp only [bne_eq_false_iff_eq] at hcond2
      exact hne_neg1 hcond2
  · sym_steps 4
    rw [hx0_0, hprot32, hf, hfd32]
    sym_steps
    refine with_atom_svc_word mmapAtom 0x4c fun hcode halign => ?_
    refine reaches_frame_svc2
      (P1 := physMem (Arm64.pageAlignUp rb.x1.toNat))
      (P2 := vaSlots 2)
      (by sep_frame; exact Entails.refl _) ?_
    apply Reaches.step_sys_mmap_anon_rw_zero_vma_in_ctx hcode halign
    · rfl
    · exact hlen_pos
    · exact hsize36
    · dsimp only; decide
    · right; dsimp only; decide
    · rfl
    intro base hmin hpg hlim
    dsimp only
    rw [atomAddr_add_off_add4]
    have ⟨hlt_err0, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin
      (Nat.le_trans (Nat.le_add_right _ _) hlim)
    have hlt_err : base < syscallErrThreshold := hlt_err0
    sym_step
    apply step_mmap_ccmn_eq rfl
    sym_branch hcond2
    · sym_steps 3
      sym_stack_free
      simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
        word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
      refine reaches_keep_pers_ret_post (anonRange base (Arm64.pageAlignUp rb.x1.toNat))
        (fun rb' => ⌜rb'.x0 = base⌝ ∗
          (ptsTo base .full (List.replicate (Arm64.pageAlignUp rb.x1.toNat) 0#8) ∗
            vmaToken base (Arm64.pageAlignUp rb.x1.toNat)))
        (by sep_cancel)
        (mmap_anon_vma_post_of_eq
          (fun x => MMAP_MIN_ADDR ≤ x.toNat ∧ x.toNat % PAGE_SIZE = 0 ∧
            x.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
          (fun x => ptsTo x .full (List.replicate (Arm64.pageAlignUp rb.x1.toNat) 0#8))
          ⟨hmin, hpg, hlim⟩) ?_
      sym_call hret
    · exfalso
      simp only [bne_eq_false_iff_eq] at hcond2
      exact hne_neg1 hcond2

theorem mmap_anon_rw_zero_vma_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) mmapAnonRwZeroVmaSpec := by
  have hret0 := syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret
  have hret := AbiCallOk.mono_ctx
    (ctx' := CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
    (sepConj_elim_right _ _) hret0
  exact mmap_anon_rw_zero_vma_aux onExit pl hret hven_ret

@[fn_spec "mmap"]
theorem mmap_anon_rw_zero_vma_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) mmapAnonRwZeroVmaSpec := by
  rw [hsym]
  exact mmap_anon_rw_zero_vma_atom_ok onExit pl hsym_ret hven_ret

/-! ### 3. `munmapVmaSpec` -/

private theorem munmapCtx_entails_vm_wait (pl : LinkPlacement) :
    (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
      CodeAtomLoaded syscall_retAtom pl) ⊢
    CodeAtomLoaded vm_waitAtom pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

private theorem munmapCtx_entails_ret (pl : LinkPlacement) :
    (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
      CodeAtomLoaded syscall_retAtom pl) ⊢
    CodeAtomLoaded syscall_retAtom pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)

private theorem munmap_vma_atom_ok_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (P_mem : SepProp) (refund : Nat)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (hvw : AbiCallOk onExit (pl.symAddr "__vm_wait")
      (CodeAtomLoaded munmapAtom pl ∗ calleeCtx) dummyNoopSpec)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded munmapAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P_mem rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    Reaches onExit (pl.atomAddr munmapAtom.id)
      ((CodeAtomLoaded munmapAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 64 ∗
        (P_mem ∗ vmaToken rb.x0 (Arm64.pageAlignUp rb.x1.toNat)))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 64 ∗ (munmapVmaSpec P_mem refund).post rb rb') := by
  dsimp only [munmapVmaSpec]
  sym_stack_alloc 32
  sym_steps
  sym_call hvw
  sym_steps
  refine with_atom_svc_word munmapAtom 0x24 fun hcode halign => ?_
  refine reaches_perm_svc2 (P := P_mem) (V := vmaToken rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (R := calleeCtx ∗ StackBelow (rb.sp - 32#64) 32 ∗
      ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
      ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30))
    (by sep_perm) ?_
  apply Reaches.step_sys_munmap_vma_in_ctx (P := P_mem) (refund := refund) hcode halign
  · rfl
  · exact hpg
  · exact hlen_pos
  · exact hlim
  · exact hreg
  rw [atomAddr_add_off_add4]
  have h0_lt : (0#64 : BitVec 64) < syscallErrThreshold := by decide
  sym_call hret
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0
  rw [hx0]
  sym_steps
  sym_stack_free
  sym_ret

theorem munmap_vma_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (P_mem : SepProp) (refund : Nat)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.atomAddr munmapAtom.id)
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl)
      (munmapVmaSpec P_mem refund) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [munmapVmaSpec]
  apply Reaches.mono_pre extract_pre_pure
  apply Reaches.pure_left
  rintro ⟨hpg, hlen_pos, hlim, hreg⟩
  exact munmap_vma_atom_ok_aux onExit pl P_mem refund
    (CodeAtomLoaded vm_waitAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
    (AbiCallOk.mono_ctx (munmapCtx_entails_vm_wait pl)
      (vm_wait_sym_ok hsym_vw))
    (AbiCallOk.mono_ctx (munmapCtx_entails_ret pl)
      (syscall_ret_sym_fast_ok hsym_ret))
    hndef_vw hven_vw hven_ret rb hsp hpg hlen_pos hlim hreg

@[fn_spec "munmap"]
theorem munmap_vma_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (P_mem : SepProp) (refund : Nat)
    (hsym : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.symAddr "munmap")
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl)
      (munmapVmaSpec P_mem refund) := by
  rw [hsym]
  exact munmap_vma_atom_ok onExit pl P_mem refund hsym_vw hndef_vw hsym_ret hven_vw hven_ret

/-! ### 4. `mremapMaymoveVmaSpec` -/

private theorem mremap_maymove_vma_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (bs : List (BitVec 8)) {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mremapAtom pl ∗ calleeCtx) syscallRetSpec)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗ calleeCtx) (mremapMaymoveVmaSpec bs) := by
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
          vmaToken rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗
          physMem (Arm64.pageAlignUp rb.x2.toNat - Arm64.pageAlignUp rb.x1.toNat) ∗
          vaSlots 2 ∗ ErrnoOwn))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 144 ∗ (mremapMaymoveVmaSpec bs).post rb rb')
  dsimp only [mremapMaymoveVmaSpec]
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
  refine reaches_frame_svc6
    (P1 := ptsTo rb.x0 .full bs)
    (P2 := ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (Arm64.pageAlignUp rb.x1.toNat - bs.length))
    (P3 := anonRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (P4 := vmaToken rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (P5 := physMem (Arm64.pageAlignUp rb.x2.toNat - Arm64.pageAlignUp rb.x1.toNat))
    (P6 := vaSlots 2)
    (by sep_frame; exact Entails.refl _) ?_
  apply Reaches.step_sys_mremap_maymove_vma_in_ctx (bs := bs) hcode halign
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

theorem mremap_maymove_vma_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (bs : List (BitVec 8))
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveVmaSpec bs) := by
  let calleeCtx := CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl
  have hret0 := syscall_ret_sym_full_ok (onExit := onExit) (pl := pl) hsym_ret hsym_errno hven_errno
  have hret := AbiCallOk.mono_ctx
    (ctx' := CodeAtomLoaded mremapAtom pl ∗ calleeCtx)
    (sepConj_elim_right _ _) hret0
  exact mremap_maymove_vma_aux onExit pl bs hret hven_ret

@[fn_spec "mremap"]
theorem mremap_maymove_vma_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (bs : List (BitVec 8))
    (hsym : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "mremap")
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveVmaSpec bs) := by
  rw [hsym]
  exact mremap_maymove_vma_atom_ok onExit pl bs hsym_ret hsym_errno hven_ret hven_errno

end VerifiedLibraries.MuslRust

end
