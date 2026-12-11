/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.VmaContracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Leaves.AllocDeps
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem
import VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation
import VerifiedLibraries.MuslRust.Proofs.Leaves.Lock
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import VerifiedLibraries.MuslRust.Proofs.Leaves.VmWaitDummy
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.Leaves.Mmap
import VerifiedLibraries.MuslRust.Proofs.Leaves.Mprotect
import VerifiedLibraries.MuslRust.Proofs.Leaves.Munmap

/-!
# Granularity-Parameterized `AllocDepsAt` (`VerifiedLibraries.MuslRust.Proofs.Leaves.AllocDepsAt`)

Verifies `vg : VaGranularity` generalizations of the `MuslRust` virtual-memory leaf contracts
(`mmapAnonRwSpecAt`, `mmapAnonRwZeroSpecAt`, `mmapAnonProtNoneSpecAt`, `mremapMaymoveSpecAt`,
`mmapAnonRwVmaSpecAt`, `mmapAnonRwZeroVmaSpecAt`, `munmapVmaSpecAt`, `mremapMaymoveVmaSpecAt`)
and packages them into `MuslAllocDepsIfaceAt vg onExit pl` and
`MuslAllocVmaDepsIfaceAt vg onExit pl` over `MuslAllocDepsCtx pl`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## Shared Private Helpers -/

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

private theorem reaches_frame_svc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P R rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hframe : ctx ∗ regsOwn rb ∗ rest ⊢ (ctx ∗ regsOwn rb ∗ P) ∗ R)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := by
  refine Reaches.mono_pre (Entails.trans hframe ?_) h; sep_perm

private theorem reaches_frame_svc2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P1 P2 R rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hframe : ctx ∗ regsOwn rb ∗ rest ⊢ (ctx ∗ regsOwn rb ∗ P1 ∗ P2) ∗ R)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P1 ∗ P2 ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := by
  refine Reaches.mono_pre (Entails.trans hframe ?_) h; sep_perm

private theorem reaches_perm_svc2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P V R rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hperm : ctx ∗ regsOwn rb ∗ rest ⊢ ctx ∗ regsOwn rb ∗ P ∗ V ∗ R)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P ∗ V ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := Reaches.mono_pre hperm h

private theorem reaches_frame_svc5 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P1 P2 P3 P4 P5 R rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hframe : ctx ∗ regsOwn rb ∗ rest ⊢ (ctx ∗ regsOwn rb ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5) ∗ R)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := by
  refine Reaches.mono_pre (Entails.trans hframe ?_) h; sep_perm

private theorem reaches_frame_svc6 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P1 P2 P3 P4 P5 P6 R rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hframe : ctx ∗ regsOwn rb ∗ rest ⊢ (ctx ∗ regsOwn rb ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6) ∗ R)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := by
  refine Reaches.mono_pre (Entails.trans hframe ?_) h; sep_perm

private theorem mono_ret_post {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {rb : MachineRegs} {cap : Nat} {Q Q' : MachineRegs → SepProp}
    (hq : ∀ rb', Q rb' ⊢ Q' rb')
    (h : Reaches onExit pc P (fun pc' => ⌜pc' = rb.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ Q rb')) :
    Reaches onExit pc P (fun pc' => ⌜pc' = rb.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ Q' rb') := by
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) h
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hq rb')))

private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice; rw [List.drop_zero, List.take_of_length_le (by simp)]

private theorem extract_pre_pure {ctx : SepProp} {rb : MachineRegs} {cap : Nat} {φ : Prop}
    {rest : SepProp} :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜φ⌝ ∗ rest)) ⊢
    (⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest)) := by sep_perm

private theorem atomAddr_add_off_add4 (pl : LinkPlacement) (id : AtomId) (off : BitVec 64) :
    pl.atomAddr id + off + 4#64 = pl.atomAddr id + (off + 4#64) := BitVec.add_assoc _ _ _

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
  dsimp only [evalPureInstr?, evalCondComparePure]; rw [heq]
  simp only [↓reduceIte, evalAddSubNoCarry, applyOptPState, MachineRegs.readReg,
    MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.setPState, atomAddr_add_off_add4]; rfl

private theorem slotBytes_le_2_36 (vg : VaGranularity) : vg.slotBytes ≤ 2 ^ 36 := by
  cases vg <;> decide

private theorem not_gt_off_max_of_maxLargeVmaBytes {vg : VaGranularity} {len : BitVec 64}
    (hsize : Arm64.pageAlignUp len.toNat ≤ vg.maxLargeVmaBytes) :
    ¬ (0x7ffffffffffffffe#64 < len) := by
  have hle_pg : len.toNat ≤ Arm64.pageAlignUp len.toNat := AtomSep.Pure.le_pageAlignUp len.toNat
  have hslot := vg.maxLargeVmaBytes_le_2_36; have hpow : (2 : Nat) ^ 36 ≤ 2 ^ 48 := by decide
  have hle := Pure.le_off_max_of_le_user_va (len := len) (by omega)
  rw [BitVec.lt_def]; omega

private theorem not_gt_off_max_of_maxVmaBytes {vg : VaGranularity} {len : BitVec 64}
    (hsize : Arm64.pageAlignUp len.toNat ≤ vg.maxVmaBytes) :
    ¬ (0x7ffffffffffffffe#64 < len) :=
  not_gt_off_max_of_maxLargeVmaBytes (Nat.le_trans hsize vg.maxVmaBytes_le_maxLargeVmaBytes)

private theorem not_gt_off_max_of_slotBytes {vg : VaGranularity} {len : BitVec 64}
    (hsize : Arm64.pageAlignUp len.toNat ≤ vg.slotBytes) :
    ¬ (0x7ffffffffffffffe#64 < len) :=
  not_gt_off_max_of_maxVmaBytes (Nat.le_trans hsize vg.slotBytes_le_maxVmaBytes)

private theorem ne_neg1_of_add_one_ne_zero {x : BitVec 64} (h : x + 1#64 ≠ 0#64) :
    x ≠ -1#64 := fun hx => by rw [hx] at h; exact h (by decide)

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

private theorem mmap_anon_post_of_eq (φ : BitVec 64 → Prop) (S : BitVec 64 → SepProp)
    {base : BitVec 64} {pgLen : Nat} (hφ : φ base) (rb' : MachineRegs) :
    ((⌜rb'.x0 = base⌝ ∗ S base) ∗ anonRange base pgLen) ⊢
      (⌜φ rb'.x0⌝ ∗ S rb'.x0 ∗ anonRange rb'.x0 pgLen) := by
  rw [sepConj_assoc]
  exact pure_sepConj_elim_left fun heq => by
    rw [heq]
    exact pure_sepConj_intro_left hφ Entails.rfl

private theorem mmap_anon_vma_at_post_of_eq (vg : VaGranularity) (φ : BitVec 64 → Prop)
    (S : BitVec 64 → SepProp) {base : BitVec 64} {pgLen : Nat} (hφ : φ base)
    (rb' : MachineRegs) :
    ((⌜rb'.x0 = base⌝ ∗ (S base ∗ vmaTokenAt vg base pgLen)) ∗ anonRange base pgLen) ⊢
      (⌜φ rb'.x0⌝ ∗ S rb'.x0 ∗ anonRange rb'.x0 pgLen ∗ vmaTokenAt vg rb'.x0 pgLen) := by
  rw [sepConj_assoc]
  exact pure_sepConj_elim_left fun heq => by
    rw [heq]
    refine pure_sepConj_intro_left hφ ?_
    sep_perm

/-! ## 1. `mmapAnonRwVmaSpecAt` & `mmapAnonRwSpecAt` -/

private theorem mmap_anon_rw_vma_at_aux (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) (mmapAnonRwVmaSpecAt vg) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  refine Reaches.mono_pre extract_pre_pure ?_
  apply Reaches.pure_left
  rintro ⟨hx0_0, hlen_pos, hsize_slot, hprot32, hflags32, hfd32, hoff0⟩
  change Reaches onExit (pl.atomAddr mmapAtom.id)
      ((CodeAtomLoaded mmapAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 64 ∗
        (physMem (Arm64.pageAlignUp rb.x1.toNat) ∗ vaSlotsAt vg 2))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 64 ∗ (mmapAnonRwVmaSpecAt vg).post rb rb')
  dsimp only [mmapAnonRwVmaSpecAt]
  sym_stack_alloc 64; sym_steps 3; rw [hoff0]; sym_steps 5
  sym_branch hcond
  · exfalso; simp only [decide_eq_true_eq] at hcond; exact not_gt_off_max_of_maxVmaBytes hsize_slot hcond
  rcases hflags32 with hf | hf
  · sym_steps 4; rw [hx0_0, hprot32, hf, hfd32]; sym_steps
    refine with_atom_svc_word mmapAtom 0x4c fun hcode halign => ?_
    refine reaches_frame_svc2 (P1 := physMem (Arm64.pageAlignUp rb.x1.toNat))
      (P2 := vaSlotsAt vg 2) (by sep_frame; exact Entails.refl _) ?_
    apply Reaches.step_sys_mmap_anon_rw_vma_max_at_in_ctx vg hcode halign
    · rfl
    · exact hlen_pos
    · exact hsize_slot
    · dsimp only; decide
    · left; dsimp only; decide
    · rfl
    intro base hmin hpg hlim; dsimp only; rw [atomAddr_add_off_add4]
    have ⟨hlt_err, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin (Nat.le_trans (Nat.le_add_right _ _) hlim)
    sym_step; apply step_mmap_ccmn_eq rfl; sym_branch hcond2
    · sym_steps 3; sym_stack_free
      simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
        word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
      refine reaches_keep_pers_ret_post (anonRange base (Arm64.pageAlignUp rb.x1.toNat))
        (fun rb' => ⌜rb'.x0 = base⌝ ∗ (ptsToUninit base (Arm64.pageAlignUp rb.x1.toNat) ∗
          vmaTokenAt vg base (Arm64.pageAlignUp rb.x1.toNat))) (by sep_cancel)
        (mmap_anon_vma_at_post_of_eq vg (fun x => MMAP_MIN_ADDR ≤ x.toNat ∧ x.toNat % PAGE_SIZE = 0 ∧
          x.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
          (fun x => ptsToUninit x (Arm64.pageAlignUp rb.x1.toNat)) ⟨hmin, hpg, hlim⟩) ?_
      sym_call hret
    · exfalso; simp only [bne_eq_false_iff_eq] at hcond2; exact hne_neg1 hcond2
  · sym_steps 4; rw [hx0_0, hprot32, hf, hfd32]; sym_steps
    refine with_atom_svc_word mmapAtom 0x4c fun hcode halign => ?_
    refine reaches_frame_svc2 (P1 := physMem (Arm64.pageAlignUp rb.x1.toNat))
      (P2 := vaSlotsAt vg 2) (by sep_frame; exact Entails.refl _) ?_
    apply Reaches.step_sys_mmap_anon_rw_vma_max_at_in_ctx vg hcode halign
    · rfl
    · exact hlen_pos
    · exact hsize_slot
    · dsimp only; decide
    · right; dsimp only; decide
    · rfl
    intro base hmin hpg hlim; dsimp only; rw [atomAddr_add_off_add4]
    have ⟨hlt_err, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin (Nat.le_trans (Nat.le_add_right _ _) hlim)
    sym_step; apply step_mmap_ccmn_eq rfl; sym_branch hcond2
    · sym_steps 3; sym_stack_free
      simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
        word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
      refine reaches_keep_pers_ret_post (anonRange base (Arm64.pageAlignUp rb.x1.toNat))
        (fun rb' => ⌜rb'.x0 = base⌝ ∗ (ptsToUninit base (Arm64.pageAlignUp rb.x1.toNat) ∗
          vmaTokenAt vg base (Arm64.pageAlignUp rb.x1.toNat))) (by sep_cancel)
        (mmap_anon_vma_at_post_of_eq vg (fun x => MMAP_MIN_ADDR ≤ x.toNat ∧ x.toNat % PAGE_SIZE = 0 ∧
          x.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
          (fun x => ptsToUninit x (Arm64.pageAlignUp rb.x1.toNat)) ⟨hmin, hpg, hlim⟩) ?_
      sym_call hret
    · exfalso; simp only [bne_eq_false_iff_eq] at hcond2; exact hne_neg1 hcond2

/-- `mmapAtom` satisfies `mmapAnonRwVmaSpecAt vg`. -/
theorem mmap_anon_rw_vma_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwVmaSpecAt vg) := by
  have hret0 := syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret
  have hret := AbiCallOk.mono_ctx
    (ctx' := CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
    (sepConj_elim_right _ _) hret0
  exact mmap_anon_rw_vma_at_aux vg onExit pl hret hven_ret

@[fn_spec "mmap"]
theorem mmap_anon_rw_vma_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwVmaSpecAt vg) := by
  rw [hsym]
  exact mmap_anon_rw_vma_at_atom_ok vg onExit pl hsym_ret hven_ret

/-- `mmapAtom` satisfies `mmapAnonRwSpecAt vg`. -/
theorem mmap_anon_rw_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwSpecAt vg) := by
  refine AbiCallOk.conseq (spec := mmapAnonRwVmaSpecAt vg) (Nat.le_refl 64)
    (fun rb => by
      dsimp only [mmapAnonRwVmaSpecAt, mmapAnonRwSpecAt]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, Nat.le_trans h2 vg.slotBytes_le_maxVmaBytes, h3, h4, h5, h6⟩ Entails.rfl)
    (fun _ _ => ?_)
    (mmap_anon_rw_vma_at_atom_ok vg onExit pl hsym_ret hven_ret)
  dsimp only [mmapAnonRwVmaSpecAt, mmapAnonRwSpecAt]; sep_cancel

@[fn_spec "mmap"]
theorem mmap_anon_rw_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwSpecAt vg) := by
  rw [hsym]
  exact mmap_anon_rw_at_atom_ok vg onExit pl hsym_ret hven_ret

/-! ## 2. `mmapAnonRwZeroVmaSpecAt` & `mmapAnonRwZeroSpecAt` -/

private theorem mmap_anon_rw_zero_vma_at_aux (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) (mmapAnonRwZeroVmaSpecAt vg) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  refine Reaches.mono_pre extract_pre_pure ?_
  apply Reaches.pure_left
  rintro ⟨hx0_0, hlen_pos, hsize_slot, hprot32, hflags32, hfd32, hoff0⟩
  change Reaches onExit (pl.atomAddr mmapAtom.id)
      ((CodeAtomLoaded mmapAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 64 ∗
        (physMem (Arm64.pageAlignUp rb.x1.toNat) ∗ vaSlotsAt vg 2))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 64 ∗ (mmapAnonRwZeroVmaSpecAt vg).post rb rb')
  dsimp only [mmapAnonRwZeroVmaSpecAt]
  sym_stack_alloc 64; sym_steps 3; rw [hoff0]; sym_steps 5
  sym_branch hcond
  · exfalso; simp only [decide_eq_true_eq] at hcond; exact not_gt_off_max_of_maxVmaBytes hsize_slot hcond
  rcases hflags32 with hf | hf
  · sym_steps 4; rw [hx0_0, hprot32, hf, hfd32]; sym_steps
    refine with_atom_svc_word mmapAtom 0x4c fun hcode halign => ?_
    refine reaches_frame_svc2 (P1 := physMem (Arm64.pageAlignUp rb.x1.toNat))
      (P2 := vaSlotsAt vg 2) (by sep_frame; exact Entails.refl _) ?_
    apply Reaches.step_sys_mmap_anon_rw_zero_vma_max_at_in_ctx vg hcode halign
    · rfl
    · exact hlen_pos
    · exact hsize_slot
    · dsimp only; decide
    · left; dsimp only; decide
    · rfl
    intro base hmin hpg hlim; dsimp only; rw [atomAddr_add_off_add4]
    have ⟨hlt_err, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin (Nat.le_trans (Nat.le_add_right _ _) hlim)
    sym_step; apply step_mmap_ccmn_eq rfl; sym_branch hcond2
    · sym_steps 3; sym_stack_free
      simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
        word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
      refine reaches_keep_pers_ret_post (anonRange base (Arm64.pageAlignUp rb.x1.toNat))
        (fun rb' => ⌜rb'.x0 = base⌝ ∗
          (ptsTo base .full (List.replicate (Arm64.pageAlignUp rb.x1.toNat) 0#8) ∗
            vmaTokenAt vg base (Arm64.pageAlignUp rb.x1.toNat))) (by sep_cancel)
        (mmap_anon_vma_at_post_of_eq vg (fun x => MMAP_MIN_ADDR ≤ x.toNat ∧ x.toNat % PAGE_SIZE = 0 ∧
          x.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
          (fun x => ptsTo x .full (List.replicate (Arm64.pageAlignUp rb.x1.toNat) 0#8))
          ⟨hmin, hpg, hlim⟩) ?_
      sym_call hret
    · exfalso; simp only [bne_eq_false_iff_eq] at hcond2; exact hne_neg1 hcond2
  · sym_steps 4; rw [hx0_0, hprot32, hf, hfd32]; sym_steps
    refine with_atom_svc_word mmapAtom 0x4c fun hcode halign => ?_
    refine reaches_frame_svc2 (P1 := physMem (Arm64.pageAlignUp rb.x1.toNat))
      (P2 := vaSlotsAt vg 2) (by sep_frame; exact Entails.refl _) ?_
    apply Reaches.step_sys_mmap_anon_rw_zero_vma_max_at_in_ctx vg hcode halign
    · rfl
    · exact hlen_pos
    · exact hsize_slot
    · dsimp only; decide
    · right; dsimp only; decide
    · rfl
    intro base hmin hpg hlim; dsimp only; rw [atomAddr_add_off_add4]
    have ⟨hlt_err, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin (Nat.le_trans (Nat.le_add_right _ _) hlim)
    sym_step; apply step_mmap_ccmn_eq rfl; sym_branch hcond2
    · sym_steps 3; sym_stack_free
      simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
        word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
      refine reaches_keep_pers_ret_post (anonRange base (Arm64.pageAlignUp rb.x1.toNat))
        (fun rb' => ⌜rb'.x0 = base⌝ ∗
          (ptsTo base .full (List.replicate (Arm64.pageAlignUp rb.x1.toNat) 0#8) ∗
            vmaTokenAt vg base (Arm64.pageAlignUp rb.x1.toNat))) (by sep_cancel)
        (mmap_anon_vma_at_post_of_eq vg (fun x => MMAP_MIN_ADDR ≤ x.toNat ∧ x.toNat % PAGE_SIZE = 0 ∧
          x.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
          (fun x => ptsTo x .full (List.replicate (Arm64.pageAlignUp rb.x1.toNat) 0#8))
          ⟨hmin, hpg, hlim⟩) ?_
      sym_call hret
    · exfalso; simp only [bne_eq_false_iff_eq] at hcond2; exact hne_neg1 hcond2

/-- `mmapAtom` satisfies `mmapAnonRwZeroVmaSpecAt vg`. -/
theorem mmap_anon_rw_zero_vma_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwZeroVmaSpecAt vg) := by
  have hret0 := syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret
  have hret := AbiCallOk.mono_ctx
    (ctx' := CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
    (sepConj_elim_right _ _) hret0
  exact mmap_anon_rw_zero_vma_at_aux vg onExit pl hret hven_ret

@[fn_spec "mmap"]
theorem mmap_anon_rw_zero_vma_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwZeroVmaSpecAt vg) := by
  rw [hsym]
  exact mmap_anon_rw_zero_vma_at_atom_ok vg onExit pl hsym_ret hven_ret

/-- `mmapAtom` satisfies `mmapAnonRwZeroSpecAt vg`. -/
theorem mmap_anon_rw_zero_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwZeroSpecAt vg) := by
  refine AbiCallOk.conseq (spec := mmapAnonRwZeroVmaSpecAt vg) (Nat.le_refl 64)
    (fun rb => by
      dsimp only [mmapAnonRwZeroVmaSpecAt, mmapAnonRwZeroSpecAt]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, Nat.le_trans h2 vg.slotBytes_le_maxVmaBytes, h3, h4, h5, h6⟩ Entails.rfl)
    (fun _ _ => ?_)
    (mmap_anon_rw_zero_vma_at_atom_ok vg onExit pl hsym_ret hven_ret)
  dsimp only [mmapAnonRwZeroVmaSpecAt, mmapAnonRwZeroSpecAt]; sep_cancel

@[fn_spec "mmap"]
theorem mmap_anon_rw_zero_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwZeroSpecAt vg) := by
  rw [hsym]
  exact mmap_anon_rw_zero_at_atom_ok vg onExit pl hsym_ret hven_ret

private theorem mmap_anon_vma_large_at_post_of_eq (vg : VaGranularity) (k : Nat) (φ : BitVec 64 → Prop)
    (S : BitVec 64 → SepProp) {base : BitVec 64} {pgLen : Nat} (hφ : φ base)
    (rb' : MachineRegs) :
    ((⌜rb'.x0 = base⌝ ∗ (S base ∗ vmaTokenAt vg base pgLen ∗ vaSlotsAt vg k)) ∗ anonRange base pgLen) ⊢
      (⌜φ rb'.x0⌝ ∗ S rb'.x0 ∗ anonRange rb'.x0 pgLen ∗ vmaTokenAt vg rb'.x0 pgLen ∗ vaSlotsAt vg k) := by
  rw [sepConj_assoc]
  exact pure_sepConj_elim_left fun heq => by
    rw [heq]
    refine pure_sepConj_intro_left hφ ?_
    sep_perm

private theorem mmap_anon_rw_zero_vma_large_at_aux (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (k : Nat) {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) (mmapAnonRwZeroVmaLargeSpecAt vg k) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  refine Reaches.mono_pre extract_pre_pure ?_
  apply Reaches.pure_left
  rintro ⟨hx0_0, hlen_pos, hsize_large, hk_res, hprot32, hflags32, hfd32, hoff0⟩
  let pgLen := Arm64.pageAlignUp rb.x1.toNat
  change Reaches onExit (pl.atomAddr mmapAtom.id)
      ((CodeAtomLoaded mmapAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 64 ∗
        (physMem pgLen ∗ vaSlotsAt vg (k + vmaTokenSlotCost vg pgLen)))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 64 ∗ (mmapAnonRwZeroVmaLargeSpecAt vg k).post rb rb')
  dsimp only [mmapAnonRwZeroVmaLargeSpecAt]
  sym_stack_alloc 64; sym_steps 3; rw [hoff0]; sym_steps 5
  sym_branch hcond
  · exfalso; simp only [decide_eq_true_eq] at hcond; exact not_gt_off_max_of_maxLargeVmaBytes hsize_large hcond
  rcases hflags32 with hf | hf
  · sym_steps 4; rw [hx0_0, hprot32, hf, hfd32]; sym_steps
    refine with_atom_svc_word mmapAtom 0x4c fun hcode halign => ?_
    refine reaches_frame_svc2 (P1 := physMem pgLen)
      (P2 := vaSlotsAt vg (k + vmaTokenSlotCost vg pgLen)) (by sep_frame; exact Entails.refl _) ?_
    apply Reaches.step_sys_mmap_anon_rw_zero_vma_large_at_in_ctx vg hcode halign
    · rfl
    · exact hlen_pos
    · exact hsize_large
    · dsimp only; decide
    · left; dsimp only; decide
    · rfl
    · exact hk_res
    intro base hmin hpg hlim; dsimp only; rw [atomAddr_add_off_add4]
    have ⟨hlt_err, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin (Nat.le_trans (Nat.le_add_right _ _) hlim)
    sym_step; apply step_mmap_ccmn_eq rfl; sym_branch hcond2
    · sym_steps 3; sym_stack_free
      simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
        word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
      refine reaches_keep_pers_ret_post (anonRange base pgLen)
        (fun rb' => ⌜rb'.x0 = base⌝ ∗
          (ptsTo base .full (List.replicate pgLen 0#8) ∗
            vmaTokenAt vg base pgLen ∗ vaSlotsAt vg k)) (by sep_cancel)
        (mmap_anon_vma_large_at_post_of_eq vg k (fun x => MMAP_MIN_ADDR ≤ x.toNat ∧ x.toNat % PAGE_SIZE = 0 ∧
          x.toNat + pgLen ≤ USER_VA_LIMIT)
          (fun x => ptsTo x .full (List.replicate pgLen 0#8)) ⟨hmin, hpg, hlim⟩) ?_
      sym_call hret
    · exfalso; simp only [bne_eq_false_iff_eq] at hcond2; exact hne_neg1 hcond2
  · sym_steps 4; rw [hx0_0, hprot32, hf, hfd32]; sym_steps
    refine with_atom_svc_word mmapAtom 0x4c fun hcode halign => ?_
    refine reaches_frame_svc2 (P1 := physMem pgLen)
      (P2 := vaSlotsAt vg (k + vmaTokenSlotCost vg pgLen)) (by sep_frame; exact Entails.refl _) ?_
    apply Reaches.step_sys_mmap_anon_rw_zero_vma_large_at_in_ctx vg hcode halign
    · rfl
    · exact hlen_pos
    · exact hsize_large
    · dsimp only; decide
    · right; dsimp only; decide
    · rfl
    · exact hk_res
    intro base hmin hpg hlim; dsimp only; rw [atomAddr_add_off_add4]
    have ⟨hlt_err, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin (Nat.le_trans (Nat.le_add_right _ _) hlim)
    sym_step; apply step_mmap_ccmn_eq rfl; sym_branch hcond2
    · sym_steps 3; sym_stack_free
      simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
        word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
      refine reaches_keep_pers_ret_post (anonRange base pgLen)
        (fun rb' => ⌜rb'.x0 = base⌝ ∗
          (ptsTo base .full (List.replicate pgLen 0#8) ∗
            vmaTokenAt vg base pgLen ∗ vaSlotsAt vg k)) (by sep_cancel)
        (mmap_anon_vma_large_at_post_of_eq vg k (fun x => MMAP_MIN_ADDR ≤ x.toNat ∧ x.toNat % PAGE_SIZE = 0 ∧
          x.toNat + pgLen ≤ USER_VA_LIMIT)
          (fun x => ptsTo x .full (List.replicate pgLen 0#8)) ⟨hmin, hpg, hlim⟩) ?_
      sym_call hret
    · exfalso; simp only [bne_eq_false_iff_eq] at hcond2; exact hne_neg1 hcond2

theorem mmap_anon_rw_zero_vma_large_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (k : Nat)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwZeroVmaLargeSpecAt vg k) := by
  have hret0 := syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret
  have hret := AbiCallOk.mono_ctx
    (ctx' := CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
    (sepConj_elim_right _ _) hret0
  exact mmap_anon_rw_zero_vma_large_at_aux vg onExit pl k hret hven_ret

@[fn_spec "mmap"]
theorem mmap_anon_rw_zero_vma_large_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (k : Nat)
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonRwZeroVmaLargeSpecAt vg k) := by
  rw [hsym]
  exact mmap_anon_rw_zero_vma_large_at_atom_ok vg onExit pl k hsym_ret hven_ret

/-! ## 3. `mmapAnonProtNoneSpecAt` -/

private theorem mmap_anon_protNone_at_aux (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) (mmapAnonProtNoneSpecAt vg) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  refine Reaches.mono_pre extract_pre_pure ?_
  apply Reaches.pure_left
  rintro ⟨hx0_0, hlen_pos, hsize_slot, hprot32, hflags32, hfd32, hoff0⟩
  change Reaches onExit (pl.atomAddr mmapAtom.id)
      ((CodeAtomLoaded mmapAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 64 ∗ vaSlotsAt vg 2)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 64 ∗ (mmapAnonProtNoneSpecAt vg).post rb rb')
  dsimp only [mmapAnonProtNoneSpecAt]
  sym_stack_alloc 64; sym_steps 3; rw [hoff0]; sym_steps 5
  sym_branch hcond
  · exfalso; simp only [decide_eq_true_eq] at hcond; exact not_gt_off_max_of_slotBytes hsize_slot hcond
  rcases hflags32 with hf | hf
  · sym_steps 4; rw [hx0_0, hprot32, hf, hfd32]; sym_steps
    refine with_atom_svc_word mmapAtom 0x4c fun hcode halign => ?_
    refine reaches_frame_svc (P := vaSlotsAt vg 2) (by sep_frame; exact Entails.refl _) ?_
    apply Reaches.step_sys_mmap_anon_protNone_at_in_ctx vg hcode halign
    · rfl
    · exact hlen_pos
    · exact hsize_slot
    · dsimp only; decide
    · left; dsimp only; decide
    · rfl
    intro base hmin hpg hlim; dsimp only; rw [atomAddr_add_off_add4]
    have ⟨hlt_err, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin (Nat.le_trans (Nat.le_add_right _ _) hlim)
    sym_step; apply step_mmap_ccmn_eq rfl; sym_branch hcond2
    · sym_steps 3; sym_stack_free
      simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
        word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
      refine reaches_keep_pers_ret_post (anonRange base (Arm64.pageAlignUp rb.x1.toNat))
        (fun rb' => ⌜rb'.x0 = base⌝ ∗ protNoneRange base (Arm64.pageAlignUp rb.x1.toNat)) (by sep_cancel)
        (mmap_anon_post_of_eq (fun x => MMAP_MIN_ADDR ≤ x.toNat ∧ x.toNat % PAGE_SIZE = 0 ∧
          x.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
          (fun x => protNoneRange x (Arm64.pageAlignUp rb.x1.toNat)) ⟨hmin, hpg, hlim⟩) ?_
      sym_call hret
    · exfalso; simp only [bne_eq_false_iff_eq] at hcond2; exact hne_neg1 hcond2
  · sym_steps 4; rw [hx0_0, hprot32, hf, hfd32]; sym_steps
    refine with_atom_svc_word mmapAtom 0x4c fun hcode halign => ?_
    refine reaches_frame_svc (P := vaSlotsAt vg 2) (by sep_frame; exact Entails.refl _) ?_
    apply Reaches.step_sys_mmap_anon_protNone_at_in_ctx vg hcode halign
    · rfl
    · exact hlen_pos
    · exact hsize_slot
    · dsimp only; decide
    · right; dsimp only; decide
    · rfl
    intro base hmin hpg hlim; dsimp only; rw [atomAddr_add_off_add4]
    have ⟨hlt_err, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin (Nat.le_trans (Nat.le_add_right _ _) hlim)
    sym_step; apply step_mmap_ccmn_eq rfl; sym_branch hcond2
    · sym_steps 3; sym_stack_free
      simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
        word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
      refine reaches_keep_pers_ret_post (anonRange base (Arm64.pageAlignUp rb.x1.toNat))
        (fun rb' => ⌜rb'.x0 = base⌝ ∗ protNoneRange base (Arm64.pageAlignUp rb.x1.toNat)) (by sep_cancel)
        (mmap_anon_post_of_eq (fun x => MMAP_MIN_ADDR ≤ x.toNat ∧ x.toNat % PAGE_SIZE = 0 ∧
          x.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
          (fun x => protNoneRange x (Arm64.pageAlignUp rb.x1.toNat)) ⟨hmin, hpg, hlim⟩) ?_
      sym_call hret
    · exfalso; simp only [bne_eq_false_iff_eq] at hcond2; exact hne_neg1 hcond2

/-- `mmapAtom` satisfies `mmapAnonProtNoneSpecAt vg`. -/
theorem mmap_anon_protNone_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonProtNoneSpecAt vg) := by
  have hret0 := syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret
  have hret := AbiCallOk.mono_ctx
    (ctx' := CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
    (sepConj_elim_right _ _) hret0
  exact mmap_anon_protNone_at_aux vg onExit pl hret hven_ret

@[fn_spec "mmap"]
theorem mmap_anon_protNone_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mmapAnonProtNoneSpecAt vg) := by
  rw [hsym]
  exact mmap_anon_protNone_at_atom_ok vg onExit pl hsym_ret hven_ret

/-! ## 4. `munmapVmaSpecAt` -/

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

private theorem munmap_vma_at_atom_ok_aux (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (P_mem : SepProp) (refund : Nat)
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
        (P_mem ∗ vmaTokenAt vg rb.x0 (Arm64.pageAlignUp rb.x1.toNat)))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 64 ∗ (munmapVmaSpecAt vg P_mem refund).post rb rb') := by
  dsimp only [munmapVmaSpecAt]
  sym_stack_alloc 32
  sym_steps
  sym_call hvw
  sym_steps
  refine with_atom_svc_word munmapAtom 0x24 fun hcode halign => ?_
  refine reaches_perm_svc2 (P := P_mem) (V := vmaTokenAt vg rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (R := calleeCtx ∗ StackBelow (rb.sp - 32#64) 32 ∗
      ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
      ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30))
    (by sep_perm) ?_
  apply Reaches.step_sys_munmap_vma_at_in_ctx vg (P := P_mem) (refund := refund) hcode halign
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

/-- `munmapAtom` satisfies `munmapVmaSpecAt vg P_mem refund`. -/
theorem munmap_vma_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (P_mem : SepProp) (refund : Nat)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.atomAddr munmapAtom.id)
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl)
      (munmapVmaSpecAt vg P_mem refund) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [munmapVmaSpecAt]
  apply Reaches.mono_pre extract_pre_pure
  apply Reaches.pure_left
  rintro ⟨hpg, hlen_pos, hlim, hreg⟩
  exact munmap_vma_at_atom_ok_aux vg onExit pl P_mem refund
    (CodeAtomLoaded vm_waitAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
    (AbiCallOk.mono_ctx (munmapCtx_entails_vm_wait pl)
      (vm_wait_sym_ok hsym_vw))
    (AbiCallOk.mono_ctx (munmapCtx_entails_ret pl)
      (syscall_ret_sym_fast_ok hsym_ret))
    hndef_vw hven_vw hven_ret rb hsp hpg hlen_pos hlim hreg

@[fn_spec "munmap"]
theorem munmap_vma_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (P_mem : SepProp) (refund : Nat)
    (hsym : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.symAddr "munmap")
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl)
      (munmapVmaSpecAt vg P_mem refund) := by
  rw [hsym]
  exact munmap_vma_at_atom_ok vg onExit pl P_mem refund hsym_vw hndef_vw hsym_ret hven_vw hven_ret

private theorem munmap_vma_exact_at_atom_ok_aux (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (P_mem : SepProp) (refund : Nat)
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
        (P_mem ∗ vmaTokenAt vg rb.x0 (Arm64.pageAlignUp rb.x1.toNat)))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 64 ∗ (munmapVmaExactSpecAt vg P_mem refund).post rb rb') := by
  dsimp only [munmapVmaExactSpecAt]
  sym_stack_alloc 32
  sym_steps
  sym_call hvw
  sym_steps
  refine with_atom_svc_word munmapAtom 0x24 fun hcode halign => ?_
  refine reaches_perm_svc2 (P := P_mem) (V := vmaTokenAt vg rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (R := calleeCtx ∗ StackBelow (rb.sp - 32#64) 32 ∗
      ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
      ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30))
    (by sep_perm) ?_
  apply Reaches.step_sys_munmap_vma_exact_at_in_ctx vg (P := P_mem) (refund := refund) hcode halign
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

theorem munmap_vma_exact_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (P_mem : SepProp) (refund : Nat)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.atomAddr munmapAtom.id)
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl)
      (munmapVmaExactSpecAt vg P_mem refund) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [munmapVmaExactSpecAt]
  apply Reaches.mono_pre extract_pre_pure
  apply Reaches.pure_left
  rintro ⟨hpg, hlen_pos, hlim, hreg⟩
  exact munmap_vma_exact_at_atom_ok_aux vg onExit pl P_mem refund
    (CodeAtomLoaded vm_waitAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
    (AbiCallOk.mono_ctx (munmapCtx_entails_vm_wait pl) (vm_wait_sym_ok hsym_vw))
    (AbiCallOk.mono_ctx (munmapCtx_entails_ret pl) (syscall_ret_sym_fast_ok hsym_ret))
    hndef_vw hven_vw hven_ret rb hsp hpg hlen_pos hlim hreg

@[fn_spec "munmap"]
theorem munmap_vma_exact_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (P_mem : SepProp) (refund : Nat)
    (hsym : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.symAddr "munmap")
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl)
      (munmapVmaExactSpecAt vg P_mem refund) := by
  rw [hsym]
  exact munmap_vma_exact_at_atom_ok vg onExit pl P_mem refund hsym_vw hndef_vw hsym_ret hven_vw hven_ret

/-! ## 5. `mremapMaymoveSpecAt` & `mremapMaymoveVmaSpecAt` -/

private theorem mremap_maymove_at_aux (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (bs : List (BitVec 8)) {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mremapAtom pl ∗ calleeCtx) syscallRetSpec)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗ calleeCtx) (mremapMaymoveSpecAt vg bs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  refine Reaches.mono_pre extract_pre_pure ?_
  apply Reaches.pure_left
  rintro ⟨hpg, hold_pos, hnew_pos, hgrow, hnew_slot, hold_lim, hbs_le, hflags32⟩
  change Reaches onExit (pl.atomAddr mremapAtom.id)
      ((CodeAtomLoaded mremapAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 144 ∗
        (ptsTo rb.x0 .full bs ∗
          ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (Arm64.pageAlignUp rb.x1.toNat - bs.length) ∗
          anonRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗
          physMem (Arm64.pageAlignUp rb.x2.toNat - Arm64.pageAlignUp rb.x1.toNat) ∗
          vaSlotsAt vg 2 ∗ ErrnoOwn))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 144 ∗ (mremapMaymoveSpecAt vg bs).post rb rb')
  dsimp only [mremapMaymoveSpecAt]
  sym_stack_alloc 112; sym_steps 4; rw [hflags32]; sym_steps 3
  sym_branch hcond
  · exfalso; simp only [decide_eq_true_eq] at hcond; exact not_gt_off_max_of_slotBytes hnew_slot hcond
  sym_steps
  refine with_atom_svc_word mremapAtom 0x30 fun hcode halign => ?_
  refine reaches_frame_svc5 (P1 := ptsTo rb.x0 .full bs)
    (P2 := ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (Arm64.pageAlignUp rb.x1.toNat - bs.length))
    (P3 := anonRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (P4 := physMem (Arm64.pageAlignUp rb.x2.toNat - Arm64.pageAlignUp rb.x1.toNat))
    (P5 := vaSlotsAt vg 2) (by sep_frame; exact Entails.refl _) ?_
  apply Reaches.step_sys_mremap_maymove_at_in_ctx vg (bs := bs) hcode halign
  · rfl
  · dsimp only; decide
  · exact hpg
  · exact hold_pos
  · exact hnew_pos
  · exact hgrow
  · exact hnew_slot
  · exact hold_lim
  · exact hbs_le
  · intro newBase hmin hnew_pg hnew_lim; dsimp only; rw [atomAddr_add_off_add4]
    have ⟨hlt_err0, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin (Nat.le_trans (Nat.le_add_right _ _) hnew_lim)
    have hlt_err : newBase < syscallErrThreshold := hlt_err0
    have hne_m1 : newBase ≠ -1#64 := ne_neg1_of_add_one_ne_zero hne_neg1; sym_call hret
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = if newBase < syscallErrThreshold then newBase else -1#64) (by sep_frame)
    intro hx0_ret; simp only [hlt_err, ↓reduceIte] at hx0_ret; rw [hx0_ret]
    sym_steps; sym_stack_free
    refine mono_ret_post (fun _ => sepConj_mono_right ErrnoOwn (sepOr_intro_left _ _)) ?_; sym_ret
  · intro errRet herr; dsimp only; rw [atomAddr_add_off_add4]
    have hnot_lt : ¬ (errRet < syscallErrThreshold) := by rcases herr with rfl | rfl <;> decide
    sym_call hret
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = if errRet < syscallErrThreshold then errRet else -1#64) (by sep_frame)
    intro hx0_ret; simp only [hnot_lt, ↓reduceIte] at hx0_ret; rw [hx0_ret]
    sym_steps; sym_stack_free
    refine mono_ret_post (fun _ => sepConj_mono_right ErrnoOwn (sepOr_intro_right _ _)) ?_; sym_ret

/-- `mremapAtom` satisfies `mremapMaymoveSpecAt vg bs`. -/
theorem mremap_maymove_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (bs : List (BitVec 8))
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveSpecAt vg bs) :=
  mremap_maymove_at_aux vg onExit pl bs
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (syscall_ret_sym_full_ok (onExit := onExit) (pl := pl) hsym_ret hsym_errno hven_errno))
    hven_ret

@[fn_spec "mremap"]
theorem mremap_maymove_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (bs : List (BitVec 8))
    (hsym : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "mremap")
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveSpecAt vg bs) := by
  rw [hsym]; exact mremap_maymove_at_atom_ok vg onExit pl bs hsym_ret hsym_errno hven_ret hven_errno

private theorem mremap_maymove_vma_at_aux (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (bs : List (BitVec 8)) {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mremapAtom pl ∗ calleeCtx) syscallRetSpec)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗ calleeCtx) (mremapMaymoveVmaSpecAt vg bs) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre extract_pre_pure (Reaches.pure_left ?_)
  rintro ⟨hpg, hold_pos, hnew_pos, hgrow, hnew_slot, hold_lim, hbs_le, hflags32⟩
  change Reaches onExit (pl.atomAddr mremapAtom.id)
      ((CodeAtomLoaded mremapAtom pl ∗ calleeCtx) ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗
        (ptsTo rb.x0 .full bs ∗
          ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (Arm64.pageAlignUp rb.x1.toNat - bs.length) ∗
          anonRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗ vmaTokenAt vg rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗
          physMem (Arm64.pageAlignUp rb.x2.toNat - Arm64.pageAlignUp rb.x1.toNat) ∗ vaSlotsAt vg 2 ∗ ErrnoOwn))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp 144 ∗ (mremapMaymoveVmaSpecAt vg bs).post rb rb')
  dsimp only [mremapMaymoveVmaSpecAt]
  sym_stack_alloc 112; sym_steps 4; rw [hflags32]; sym_steps 3
  sym_branch hcond
  · exfalso; simp only [decide_eq_true_eq] at hcond; exact not_gt_off_max_of_maxVmaBytes hnew_slot hcond
  sym_steps
  refine with_atom_svc_word mremapAtom 0x30 fun hcode halign => ?_
  refine reaches_frame_svc6 (P1 := ptsTo rb.x0 .full bs)
    (P2 := ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (Arm64.pageAlignUp rb.x1.toNat - bs.length))
    (P3 := anonRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (P4 := vmaTokenAt vg rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (P5 := physMem (Arm64.pageAlignUp rb.x2.toNat - Arm64.pageAlignUp rb.x1.toNat))
    (P6 := vaSlotsAt vg 2) (by sep_frame; exact Entails.refl _) ?_
  apply Reaches.step_sys_mremap_maymove_vma_max_at_in_ctx vg (bs := bs) hcode halign
  · rfl
  · dsimp only; decide
  · exact hpg
  · exact hold_pos
  · exact hnew_pos
  · exact hgrow
  · exact hnew_slot
  · exact hold_lim
  · exact hbs_le
  · intro newBase hmin hnew_pg hnew_lim; dsimp only; rw [atomAddr_add_off_add4]
    have ⟨hlt_err0, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin (Nat.le_trans (Nat.le_add_right _ _) hnew_lim)
    have hlt_err : newBase < syscallErrThreshold := hlt_err0
    have hne_m1 : newBase ≠ -1#64 := ne_neg1_of_add_one_ne_zero hne_neg1; sym_call hret
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = if newBase < syscallErrThreshold then newBase else -1#64) (by sep_frame)
    intro hx0_ret; simp only [hlt_err, ↓reduceIte] at hx0_ret; rw [hx0_ret]
    sym_steps; sym_stack_free
    refine mono_ret_post (fun _ => sepConj_mono_right ErrnoOwn (sepOr_intro_left _ _)) ?_; sym_ret
  · intro errRet herr; dsimp only; rw [atomAddr_add_off_add4]
    have hnot_lt : ¬ (errRet < syscallErrThreshold) := by rcases herr with rfl | rfl <;> decide
    sym_call hret
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = if errRet < syscallErrThreshold then errRet else -1#64) (by sep_frame)
    intro hx0_ret; simp only [hnot_lt, ↓reduceIte] at hx0_ret; rw [hx0_ret]
    sym_steps; sym_stack_free
    refine mono_ret_post (fun _ => sepConj_mono_right ErrnoOwn (sepOr_intro_right _ _)) ?_; sym_ret

/-- `mremapAtom` satisfies `mremapMaymoveVmaSpecAt vg bs`. -/
theorem mremap_maymove_vma_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (bs : List (BitVec 8))
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveVmaSpecAt vg bs) :=
  mremap_maymove_vma_at_aux vg onExit pl bs
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (syscall_ret_sym_full_ok (onExit := onExit) (pl := pl) hsym_ret hsym_errno hven_errno))
    hven_ret

@[fn_spec "mremap"]
theorem mremap_maymove_vma_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (bs : List (BitVec 8))
    (hsym : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "mremap")
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveVmaSpecAt vg bs) := by
  rw [hsym]
  exact mremap_maymove_vma_at_atom_ok vg onExit pl bs hsym_ret hsym_errno hven_ret hven_errno

private theorem mremap_maymove_vma_large_at_aux (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (bs : List (BitVec 8)) (k : Nat) {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mremapAtom pl ∗ calleeCtx) syscallRetSpec)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗ calleeCtx) (mremapMaymoveVmaLargeSpecAt vg bs k) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre extract_pre_pure (Reaches.pure_left ?_)
  rintro ⟨hpg, hold_pos, hnew_pos, hgrow, hnew_large, hk_pos, hk_res, hold_lim, hbs_le, hflags32⟩
  let oldPg := Arm64.pageAlignUp rb.x1.toNat
  let newPg := Arm64.pageAlignUp rb.x2.toNat
  let delta := vmaTokenSlotCost vg newPg - vmaTokenSlotCost vg oldPg
  change Reaches onExit (pl.atomAddr mremapAtom.id)
      ((CodeAtomLoaded mremapAtom pl ∗ calleeCtx) ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗
        (ptsTo rb.x0 .full bs ∗
          ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldPg - bs.length) ∗
          anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗
          physMem (newPg - oldPg) ∗ vaSlotsAt vg (k + delta) ∗ ErrnoOwn))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp 144 ∗ (mremapMaymoveVmaLargeSpecAt vg bs k).post rb rb')
  dsimp only [mremapMaymoveVmaLargeSpecAt]
  sym_stack_alloc 112; sym_steps 4; rw [hflags32]; sym_steps 3
  sym_branch hcond
  · exfalso; simp only [decide_eq_true_eq] at hcond; exact not_gt_off_max_of_maxLargeVmaBytes hnew_large hcond
  sym_steps
  refine with_atom_svc_word mremapAtom 0x30 fun hcode halign => ?_
  refine reaches_frame_svc6 (P1 := ptsTo rb.x0 .full bs)
    (P2 := ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldPg - bs.length))
    (P3 := anonRange rb.x0 oldPg)
    (P4 := vmaTokenAt vg rb.x0 oldPg)
    (P5 := physMem (newPg - oldPg))
    (P6 := vaSlotsAt vg (k + delta))
    (by sep_frame; exact Entails.refl _) ?_
  apply Reaches.step_sys_mremap_maymove_vma_large_at_in_ctx vg (bs := bs) (k := k) hcode halign
  · rfl
  · dsimp only; decide
  · exact hpg
  · exact hold_pos
  · exact hnew_pos
  · exact hgrow
  · exact hnew_large
  · exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hk_pos
  · exact hk_res
  · exact hold_lim
  · exact hbs_le
  · intro newBase hmin hnew_pg hnew_lim; dsimp only; rw [atomAddr_add_off_add4]
    have ⟨hlt_err0, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin (Nat.le_trans (Nat.le_add_right _ _) hnew_lim)
    have hlt_err : newBase < syscallErrThreshold := hlt_err0
    have hne_m1 : newBase ≠ -1#64 := ne_neg1_of_add_one_ne_zero hne_neg1; sym_call hret
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = if newBase < syscallErrThreshold then newBase else -1#64) (by sep_frame)
    intro hx0_ret; simp only [hlt_err, ↓reduceIte] at hx0_ret; rw [hx0_ret]
    sym_steps; sym_stack_free
    refine mono_ret_post (fun _ => sepConj_mono_right ErrnoOwn (sepOr_intro_left _ _)) ?_; sym_ret
  · intro errRet herr; dsimp only; rw [atomAddr_add_off_add4]
    have hnot_lt : ¬ (errRet < syscallErrThreshold) := by rcases herr with rfl | rfl <;> decide
    sym_call hret
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = if errRet < syscallErrThreshold then errRet else -1#64) (by sep_frame)
    intro hx0_ret; simp only [hnot_lt, ↓reduceIte] at hx0_ret; rw [hx0_ret]
    sym_steps; sym_stack_free
    refine mono_ret_post (fun _ => sepConj_mono_right ErrnoOwn (sepOr_intro_right _ _)) ?_; sym_ret

theorem mremap_maymove_vma_large_at_atom_ok (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (bs : List (BitVec 8)) (k : Nat)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveVmaLargeSpecAt vg bs k) :=
  mremap_maymove_vma_large_at_aux vg onExit pl bs k
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (syscall_ret_sym_full_ok (onExit := onExit) (pl := pl) hsym_ret hsym_errno hven_errno))
    hven_ret

@[fn_spec "mremap"]
theorem mremap_maymove_vma_large_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (bs : List (BitVec 8)) (k : Nat)
    (hsym : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "mremap")
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapMaymoveVmaLargeSpecAt vg bs k) := by
  rw [hsym]
  exact mremap_maymove_vma_large_at_atom_ok vg onExit pl bs k hsym_ret hsym_errno hven_ret hven_errno

/-! ## 6. `MuslAllocDepsIfaceAt` & `MuslAllocVmaDepsIfaceAt` Instantiations -/

/-- Instantiate `MuslAllocDepsIfaceAt vg onExit pl` over `MuslAllocDepsCtx pl`. -/
def muslAllocDepsIfaceAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by rfl)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by rfl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by rfl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by rfl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by rfl)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by rfl)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by rfl)
    (hsym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id := by rfl)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by rfl)
    (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by rfl)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by rfl)
    (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by rfl)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by rfl)
    (hven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none := by rfl)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by rfl) :
    MuslAllocDepsIfaceAt vg onExit pl where
  Ctx := MuslAllocDepsCtx pl
  errno_location_ok tp := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (errno_location_sym_ok tp hsym_errno)
  lock_ok dqLibc := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (lock_sym_ok dqLibc hsym_lock)
  unlock_ok dqLock := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (unlock_sym_ok dqLock hsym_unlock)
  memcpy_uninit_ok dq srcBs := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (memcpy_uninit_sym_ok dq srcBs hsym_memcpy)
  memcpy_ok dq dstBs srcBs := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (memcpy_sym_ok dq dstBs srcBs hsym_memcpy)
  mmap_anon_rw_ok := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (mmap_anon_rw_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
  mmap_anon_rw_zero_ok := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (mmap_anon_rw_zero_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
  mmap_anon_protNone_ok := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel) (mmap_anon_protNone_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
  mmap_fixed_protNone_ok P refund := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
    (mmap_fixed_protNone_sym_ok P refund hsym_mmap hsym_vw hndef_vw hsym_ret hven_mmap_vw hven_mmap_ret)
  mprotect_uninit_to_protNone_ok dqLibc := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
    (mprotect_uninit_to_protNone_sym_ok dqLibc hsym_mprotect hsym_ret hven_mprotect_ret)
  mprotect_protNone_to_uninit_ok dqLibc := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
    (mprotect_protNone_to_uninit_sym_ok dqLibc hsym_mprotect hsym_ret hven_mprotect_ret)
  munmap_ok P refund := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
    (munmap_sym_ok P refund hsym_munmap hsym_vw hndef_vw hsym_ret hven_munmap_vw hven_munmap_ret)
  mremap_maymove_ok bs := AbiCallOk.mono_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
    (mremap_maymove_at_sym_ok vg bs hsym_mremap hsym_ret hsym_errno_alias hven_mremap_ret hven_syscall_ret_errno)

@[simp] theorem muslAllocDepsIfaceAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {e1 e2 lk ul mc vw nvw rt mm mp mu mr v1 v2 v3 v4 v5 v6 v7} :
    (muslAllocDepsIfaceAt vg onExit pl e1 e2 lk ul mc vw nvw rt mm mp mu mr v1 v2 v3 v4 v5 v6 v7).Ctx =
      MuslAllocDepsCtx pl := by unfold muslAllocDepsIfaceAt; rfl

/-- Alias of `muslAllocDepsIfaceAt` matching `mkMuslAllocDeps` naming. -/
def mkMuslAllocDepsAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by rfl)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by rfl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by rfl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by rfl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by rfl)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by rfl)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by rfl)
    (hsym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id := by rfl)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by rfl)
    (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by rfl)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by rfl)
    (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by rfl)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by rfl)
    (hven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none := by rfl)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by rfl) :
    MuslAllocDepsIfaceAt vg onExit pl :=
  muslAllocDepsIfaceAt vg onExit pl hsym_errno hsym_errno_alias hsym_lock hsym_unlock hsym_memcpy
    hsym_vw hndef_vw hsym_ret hsym_mmap hsym_mprotect hsym_munmap hsym_mremap hven_mmap_ret
    hven_mmap_vw hven_mprotect_ret hven_munmap_vw hven_munmap_ret hven_mremap_ret hven_syscall_ret_errno

@[simp] theorem mkMuslAllocDepsAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {e1 e2 lk ul mc vw nvw rt mm mp mu mr v1 v2 v3 v4 v5 v6 v7} :
    (mkMuslAllocDepsAt vg onExit pl e1 e2 lk ul mc vw nvw rt mm mp mu mr v1 v2 v3 v4 v5 v6 v7).Ctx =
      MuslAllocDepsCtx pl := by unfold mkMuslAllocDepsAt muslAllocDepsIfaceAt; rfl

/-- Instantiate `MuslAllocVmaDepsIfaceAt vg onExit pl` over `MuslAllocDepsCtx pl`. -/
def muslAllocVmaDepsIfaceAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by rfl)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by rfl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by rfl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by rfl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by rfl)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by rfl)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by rfl)
    (hsym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id := by rfl)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by rfl)
    (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by rfl)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by rfl)
    (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by rfl)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by rfl)
    (hven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none := by rfl)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by rfl) :
    MuslAllocVmaDepsIfaceAt vg onExit pl where
  toMuslAllocDepsIfaceAt := muslAllocDepsIfaceAt vg onExit pl hsym_errno hsym_errno_alias hsym_lock
    hsym_unlock hsym_memcpy hsym_vw hndef_vw hsym_ret hsym_mmap hsym_mprotect hsym_munmap hsym_mremap
    hven_mmap_ret hven_mmap_vw hven_mprotect_ret hven_munmap_vw hven_munmap_ret hven_mremap_ret hven_syscall_ret_errno
  mmap_anon_rw_vma_ok := AbiCallOk.mono_ctx (by rw [muslAllocDepsIfaceAt_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
    (mmap_anon_rw_vma_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
  mmap_anon_rw_zero_vma_ok := AbiCallOk.mono_ctx (by rw [muslAllocDepsIfaceAt_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
    (mmap_anon_rw_zero_vma_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
  munmap_vma_ok P_mem refund := AbiCallOk.mono_ctx (by rw [muslAllocDepsIfaceAt_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
    (munmap_vma_at_sym_ok vg P_mem refund hsym_munmap hsym_vw hndef_vw hsym_ret hven_munmap_vw hven_munmap_ret)
  mremap_maymove_vma_ok bs := AbiCallOk.mono_ctx (by rw [muslAllocDepsIfaceAt_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
    (mremap_maymove_vma_at_sym_ok vg bs hsym_mremap hsym_ret hsym_errno_alias hven_mremap_ret hven_syscall_ret_errno)
  mmap_anon_rw_zero_vma_large_ok k := AbiCallOk.mono_ctx (by rw [muslAllocDepsIfaceAt_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
    (mmap_anon_rw_zero_vma_large_at_sym_ok vg k hsym_mmap hsym_ret hven_mmap_ret)
  munmap_vma_exact_ok P_mem refund := AbiCallOk.mono_ctx (by rw [muslAllocDepsIfaceAt_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
    (munmap_vma_exact_at_sym_ok vg P_mem refund hsym_munmap hsym_vw hndef_vw hsym_ret hven_munmap_vw hven_munmap_ret)
  mremap_maymove_vma_large_ok bs k := AbiCallOk.mono_ctx (by rw [muslAllocDepsIfaceAt_ctx]; unfold MuslAllocDepsCtx; sep_cancel)
    (mremap_maymove_vma_large_at_sym_ok vg bs k hsym_mremap hsym_ret hsym_errno_alias hven_mremap_ret hven_syscall_ret_errno)

@[simp] theorem muslAllocVmaDepsIfaceAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {e1 e2 lk ul mc vw nvw rt mm mp mu mr v1 v2 v3 v4 v5 v6 v7} :
    (muslAllocVmaDepsIfaceAt vg onExit pl e1 e2 lk ul mc vw nvw rt mm mp mu mr v1 v2 v3 v4 v5 v6 v7).Ctx =
      MuslAllocDepsCtx pl := by unfold muslAllocVmaDepsIfaceAt muslAllocDepsIfaceAt; rfl

/-- Alias of `muslAllocVmaDepsIfaceAt` matching `mkMuslAllocVmaDeps` naming. -/
def mkMuslAllocVmaDepsAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by rfl)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by rfl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by rfl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by rfl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by rfl)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by rfl)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by rfl)
    (hsym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id := by rfl)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by rfl) (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by rfl)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by rfl) (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by rfl)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by rfl) (hven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none := by rfl)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by rfl) :
    MuslAllocVmaDepsIfaceAt vg onExit pl :=
  muslAllocVmaDepsIfaceAt vg onExit pl hsym_errno hsym_errno_alias hsym_lock hsym_unlock hsym_memcpy
    hsym_vw hndef_vw hsym_ret hsym_mmap hsym_mprotect hsym_munmap hsym_mremap hven_mmap_ret
    hven_mmap_vw hven_mprotect_ret hven_munmap_vw hven_munmap_ret hven_mremap_ret hven_syscall_ret_errno

@[simp] theorem mkMuslAllocVmaDepsAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {e1 e2 lk ul mc vw nvw rt mm mp mu mr v1 v2 v3 v4 v5 v6 v7} :
    (mkMuslAllocVmaDepsAt vg onExit pl e1 e2 lk ul mc vw nvw rt mm mp mu mr v1 v2 v3 v4 v5 v6 v7).Ctx =
      MuslAllocDepsCtx pl := by unfold mkMuslAllocVmaDepsAt muslAllocVmaDepsIfaceAt muslAllocDepsIfaceAt; rfl

/-! ## 7. Non-`mremap` Core `MuslAllocCoreDepsCtx` & `mkMuslAllocCoreVmaDepsAt` -/

/-- Persistent code-loading context for the non-`mremap` core `MuslRust` leaf atoms required by
    `MuslAllocCoreDepsIfaceAt` / `MuslAllocCoreVmaDepsIfaceAt`. -/
@[expose] def MuslAllocCoreDepsCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded errno_locationAtom pl ∗
  CodeAtomLoaded lockAtom pl ∗
  CodeAtomLoaded unlockAtom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded vm_waitAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl ∗
  CodeAtomLoaded mmapAtom pl ∗
  CodeAtomLoaded mprotectAtom pl ∗
  CodeAtomLoaded munmapAtom pl

instance instSepPersistentMuslAllocCoreDepsCtx (pl : LinkPlacement) :
    SepPersistent (MuslAllocCoreDepsCtx pl) := by
  unfold MuslAllocCoreDepsCtx
  infer_instance

theorem MuslAllocDepsCtx_to_core (pl : LinkPlacement) :
    MuslAllocDepsCtx pl ⊢ MuslAllocCoreDepsCtx pl := by
  unfold MuslAllocDepsCtx MuslAllocCoreDepsCtx
  sep_cancel

/-- Instantiate `MuslAllocCoreDepsIfaceAt vg onExit pl` over `MuslAllocCoreDepsCtx pl`. -/
def muslAllocCoreDepsIfaceAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by rfl)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by rfl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by rfl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by rfl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by rfl)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by rfl)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by rfl)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by rfl)
    (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by rfl)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by rfl)
    (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by rfl)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by rfl)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by rfl) :
    MuslAllocCoreDepsIfaceAt vg onExit pl :=
  let _ : True := by
    have _ := hsym_errno_alias
    have _ := hven_syscall_ret_errno
    trivial
  { Ctx := MuslAllocCoreDepsCtx pl
    errno_location_ok := fun tp =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (errno_location_sym_ok tp hsym_errno)
    lock_ok := fun dqLibc =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (lock_sym_ok dqLibc hsym_lock)
    unlock_ok := fun dqLock =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (unlock_sym_ok dqLock hsym_unlock)
    memcpy_uninit_ok := fun dq srcBs =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (memcpy_uninit_sym_ok dq srcBs hsym_memcpy)
    memcpy_ok := fun dq dstBs srcBs =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (memcpy_sym_ok dq dstBs srcBs hsym_memcpy)
    mmap_anon_rw_ok :=
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (mmap_anon_rw_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
    mmap_anon_rw_zero_ok :=
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (mmap_anon_rw_zero_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
    mmap_anon_protNone_ok :=
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel) (mmap_anon_protNone_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
    mmap_fixed_protNone_ok := fun P refund =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel)
        (mmap_fixed_protNone_sym_ok P refund hsym_mmap hsym_vw hndef_vw hsym_ret hven_mmap_vw hven_mmap_ret)
    mprotect_uninit_to_protNone_ok := fun dqLibc =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel)
        (mprotect_uninit_to_protNone_sym_ok dqLibc hsym_mprotect hsym_ret hven_mprotect_ret)
    mprotect_protNone_to_uninit_ok := fun dqLibc =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel)
        (mprotect_protNone_to_uninit_sym_ok dqLibc hsym_mprotect hsym_ret hven_mprotect_ret)
    munmap_ok := fun P refund =>
      AbiCallOk.mono_ctx (by unfold MuslAllocCoreDepsCtx; sep_cancel)
        (munmap_sym_ok P refund hsym_munmap hsym_vw hndef_vw hsym_ret hven_munmap_vw hven_munmap_ret) }

@[simp] theorem muslAllocCoreDepsIfaceAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) {e1 e2 lk ul mc vw nvw rt mm mp mu v1 v2 v3 v4 v5 v7} :
    (muslAllocCoreDepsIfaceAt vg onExit pl e1 e2 lk ul mc vw nvw rt mm mp mu v1 v2 v3 v4 v5 v7).Ctx =
      MuslAllocCoreDepsCtx pl := by unfold muslAllocCoreDepsIfaceAt; rfl

/-- Instantiate `MuslAllocCoreVmaDepsIfaceAt vg onExit pl` over `MuslAllocCoreDepsCtx pl`. -/
def muslAllocCoreVmaDepsIfaceAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by rfl)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by rfl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by rfl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by rfl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by rfl)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by rfl)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by rfl)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by rfl)
    (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by rfl)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by rfl)
    (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by rfl)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by rfl)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by rfl) :
    MuslAllocCoreVmaDepsIfaceAt vg onExit pl where
  toMuslAllocCoreDepsIfaceAt := muslAllocCoreDepsIfaceAt vg onExit pl hsym_errno hsym_errno_alias hsym_lock
    hsym_unlock hsym_memcpy hsym_vw hndef_vw hsym_ret hsym_mmap hsym_mprotect hsym_munmap
    hven_mmap_ret hven_mmap_vw hven_mprotect_ret hven_munmap_vw hven_munmap_ret hven_syscall_ret_errno
  mmap_anon_rw_vma_ok := AbiCallOk.mono_ctx (by rw [muslAllocCoreDepsIfaceAt_ctx]; unfold MuslAllocCoreDepsCtx; sep_cancel)
    (mmap_anon_rw_vma_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
  mmap_anon_rw_zero_vma_ok := AbiCallOk.mono_ctx (by rw [muslAllocCoreDepsIfaceAt_ctx]; unfold MuslAllocCoreDepsCtx; sep_cancel)
    (mmap_anon_rw_zero_vma_at_sym_ok vg hsym_mmap hsym_ret hven_mmap_ret)
  munmap_vma_ok P_mem refund := AbiCallOk.mono_ctx (by rw [muslAllocCoreDepsIfaceAt_ctx]; unfold MuslAllocCoreDepsCtx; sep_cancel)
    (munmap_vma_at_sym_ok vg P_mem refund hsym_munmap hsym_vw hndef_vw hsym_ret hven_munmap_vw hven_munmap_ret)
  mmap_anon_rw_zero_vma_large_ok k := AbiCallOk.mono_ctx (by rw [muslAllocCoreDepsIfaceAt_ctx]; unfold MuslAllocCoreDepsCtx; sep_cancel)
    (mmap_anon_rw_zero_vma_large_at_sym_ok vg k hsym_mmap hsym_ret hven_mmap_ret)
  munmap_vma_exact_ok P_mem refund := AbiCallOk.mono_ctx (by rw [muslAllocCoreDepsIfaceAt_ctx]; unfold MuslAllocCoreDepsCtx; sep_cancel)
    (munmap_vma_exact_at_sym_ok vg P_mem refund hsym_munmap hsym_vw hndef_vw hsym_ret hven_munmap_vw hven_munmap_ret)

@[simp] theorem muslAllocCoreVmaDepsIfaceAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) {e1 e2 lk ul mc vw nvw rt mm mp mu v1 v2 v3 v4 v5 v7} :
    (muslAllocCoreVmaDepsIfaceAt vg onExit pl e1 e2 lk ul mc vw nvw rt mm mp mu v1 v2 v3 v4 v5 v7).Ctx =
      MuslAllocCoreDepsCtx pl := by unfold muslAllocCoreVmaDepsIfaceAt muslAllocCoreDepsIfaceAt; rfl

/-- Alias of `muslAllocCoreVmaDepsIfaceAt` matching `mkMuslAllocVmaDepsAt` naming. -/
def mkMuslAllocCoreVmaDepsAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by rfl)
    (hsym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by rfl)
    (hsym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by rfl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by rfl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by rfl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hsym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by rfl)
    (hsym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by rfl)
    (hsym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by rfl)
    (hven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by rfl)
    (hven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by rfl)
    (hven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by rfl)
    (hven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by rfl)
    (hven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by rfl)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by rfl) :
    MuslAllocCoreVmaDepsIfaceAt vg onExit pl :=
  muslAllocCoreVmaDepsIfaceAt vg onExit pl hsym_errno hsym_errno_alias hsym_lock hsym_unlock hsym_memcpy
    hsym_vw hndef_vw hsym_ret hsym_mmap hsym_mprotect hsym_munmap hven_mmap_ret
    hven_mmap_vw hven_mprotect_ret hven_munmap_vw hven_munmap_ret hven_syscall_ret_errno

@[simp] theorem mkMuslAllocCoreVmaDepsAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) {e1 e2 lk ul mc vw nvw rt mm mp mu v1 v2 v3 v4 v5 v7} :
    (mkMuslAllocCoreVmaDepsAt vg onExit pl e1 e2 lk ul mc vw nvw rt mm mp mu v1 v2 v3 v4 v5 v7).Ctx =
      MuslAllocCoreDepsCtx pl := by unfold mkMuslAllocCoreVmaDepsAt muslAllocCoreVmaDepsIfaceAt muslAllocCoreDepsIfaceAt; rfl
end VerifiedLibraries.MuslRust
end
