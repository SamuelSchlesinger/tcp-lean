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
import VerifiedLibraries.MuslRust.Proofs.Leaves.VmWaitDummy

/-!
# MuslRust `mmap` Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.Mmap`)

Verifies `mmapAtom` against:
- `mmapAnonRwSpec` (`mmap(NULL, len, PROT_READ|PROT_WRITE, 0x22|0x20022, -1, 0)`)
- `mmapAnonProtNoneSpec` (`mmap(NULL, len, PROT_NONE, 0x22|0x20022, -1, 0)`)
- `mmapFixedProtNoneSpec` (`mmap(addr, len, PROT_NONE, 0x32, -1, 0)` calling `__vm_wait`)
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

private theorem reaches_frame_svc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P R rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hframe : ctx ∗ regsOwn rb ∗ rest ⊢ (ctx ∗ regsOwn rb ∗ P) ∗ R)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := by
  refine Reaches.mono_pre (Entails.trans hframe ?_) h
  sep_perm

private theorem reaches_frame_svc2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P1 P2 R rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hframe : ctx ∗ regsOwn rb ∗ rest ⊢ (ctx ∗ regsOwn rb ∗ P1 ∗ P2) ∗ R)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P1 ∗ P2 ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := by
  refine Reaches.mono_pre (Entails.trans hframe ?_) h
  sep_perm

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

private theorem step_mmap_ccmn_ne {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hne : ConditionHolds .EQ rb.pstate = false)
    (hcont : Reaches onExit (pl.atomAddr mmapAtom.id + 88#64)
      (CodeAtomLoaded mmapAtom pl ∗ regsOwn { rb with pstate := PState.ofBits4 0#4 } ∗ R) post) :
    Reaches onExit (pl.atomAddr mmapAtom.id + 84#64)
      (CodeAtomLoaded mmapAtom pl ∗ regsOwn rb ∗ R) post := by
  have hlen : mmapAtom.bytes.length = 184 := rfl
  have hw : word32OfBytesLE mmapAtom.bytes 84 = 0xba410800#32 := rfl
  refine step_atom_pure_noReloc (ctx := CodeAtomLoaded mmapAtom pl) (atom := mmapAtom) (off := 84)
    (inst := .condCompareImm .W64 false (.gpr 0#5) 1#5 0#4 .EQ) (Entails.refl _)
    (hoff_align := by decide) (hoff_bound := by omega) (hnone := rfl) (halign_atom := by decide)
    (hdec := by rw [hw]; rfl) (heval := ?_) (hcont := hcont)
  dsimp only [evalPureInstr?, evalCondComparePure]
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte, MachineRegs.setPState, atomAddr_add_off_add4]
  rfl

private theorem not_gt_off_max_of_size36 {len : BitVec 64}
    (hsize36 : Arm64.pageAlignUp len.toNat ≤ 2 ^ 36) :
    ¬ (0x7ffffffffffffffe#64 < len) := by
  have hle_pg : len.toNat ≤ Arm64.pageAlignUp len.toNat := AtomSep.Pure.le_pageAlignUp len.toNat
  have hpow : (2 : Nat) ^ 36 ≤ 2 ^ 48 := by decide
  have hle := Pure.le_off_max_of_le_user_va (len := len) (by omega)
  rw [BitVec.lt_def]
  omega

private theorem not_gt_off_max_of_lim {addr len : BitVec 64}
    (hlim : addr.toNat + Arm64.pageAlignUp len.toNat ≤ USER_VA_LIMIT) :
    ¬ (0x7ffffffffffffffe#64 < len) := by
  have hle_pg : len.toNat ≤ Arm64.pageAlignUp len.toNat := AtomSep.Pure.le_pageAlignUp len.toNat
  have hlim' : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hle := Pure.le_off_max_of_le_user_va (len := len) (by omega)
  rw [BitVec.lt_def]
  omega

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

/-! ### 1. `mmapAnonRwSpec` -/

private theorem mmap_anon_rw_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) mmapAnonRwSpec := by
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
          regsOwn rb' ∗ StackBelow rb.sp 64 ∗ mmapAnonRwSpec.post rb rb')
  dsimp only [mmapAnonRwSpec]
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
    apply Reaches.step_sys_mmap_anon_rw_in_ctx hcode halign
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
        (fun rb' => ⌜rb'.x0 = base⌝ ∗ ptsToUninit base (Arm64.pageAlignUp rb.x1.toNat))
        (by sep_cancel)
        (mmap_anon_post_of_eq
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
    apply Reaches.step_sys_mmap_anon_rw_in_ctx hcode halign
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
        (fun rb' => ⌜rb'.x0 = base⌝ ∗ ptsToUninit base (Arm64.pageAlignUp rb.x1.toNat))
        (by sep_cancel)
        (mmap_anon_post_of_eq
          (fun x => MMAP_MIN_ADDR ≤ x.toNat ∧ x.toNat % PAGE_SIZE = 0 ∧
            x.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
          (fun x => ptsToUninit x (Arm64.pageAlignUp rb.x1.toNat)) ⟨hmin, hpg, hlim⟩) ?_
      sym_call hret
    · exfalso
      simp only [bne_eq_false_iff_eq] at hcond2
      exact hne_neg1 hcond2

/-- `mmapAtom` satisfies `mmapAnonRwSpec`. -/
theorem mmap_anon_rw_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) mmapAnonRwSpec := by
  have hret0 := syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret
  have hret := AbiCallOk.mono_ctx
    (ctx' := CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
    (sepConj_elim_right _ _) hret0
  exact mmap_anon_rw_aux onExit pl hret hven_ret

@[fn_spec "mmap"]
theorem mmap_anon_rw_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) mmapAnonRwSpec := by
  rw [hsym]
  exact mmap_anon_rw_atom_ok onExit pl hsym_ret hven_ret

/-! ### 1b. `mmapAnonRwZeroSpec` -/

private theorem mmap_anon_rw_zero_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) mmapAnonRwZeroSpec := by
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
          regsOwn rb' ∗ StackBelow rb.sp 64 ∗ mmapAnonRwZeroSpec.post rb rb')
  dsimp only [mmapAnonRwZeroSpec]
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
    apply Reaches.step_sys_mmap_anon_rw_zero_in_ctx hcode halign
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
          ptsTo base .full (List.replicate (Arm64.pageAlignUp rb.x1.toNat) 0#8))
        (by sep_cancel)
        (mmap_anon_post_of_eq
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
    apply Reaches.step_sys_mmap_anon_rw_zero_in_ctx hcode halign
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
          ptsTo base .full (List.replicate (Arm64.pageAlignUp rb.x1.toNat) 0#8))
        (by sep_cancel)
        (mmap_anon_post_of_eq
          (fun x => MMAP_MIN_ADDR ≤ x.toNat ∧ x.toNat % PAGE_SIZE = 0 ∧
            x.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
          (fun x => ptsTo x .full (List.replicate (Arm64.pageAlignUp rb.x1.toNat) 0#8))
          ⟨hmin, hpg, hlim⟩) ?_
      sym_call hret
    · exfalso
      simp only [bne_eq_false_iff_eq] at hcond2
      exact hne_neg1 hcond2

/-- `mmapAtom` satisfies `mmapAnonRwZeroSpec`. -/
theorem mmap_anon_rw_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) mmapAnonRwZeroSpec := by
  have hret0 := syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret
  have hret := AbiCallOk.mono_ctx
    (ctx' := CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
    (sepConj_elim_right _ _) hret0
  exact mmap_anon_rw_zero_aux onExit pl hret hven_ret

@[fn_spec "mmap"]
theorem mmap_anon_rw_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) mmapAnonRwZeroSpec := by
  rw [hsym]
  exact mmap_anon_rw_zero_atom_ok onExit pl hsym_ret hven_ret

/-! ### 2. `mmapAnonProtNoneSpec` -/

private theorem mmap_anon_protNone_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) mmapAnonProtNoneSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  refine Reaches.mono_pre extract_pre_pure ?_
  apply Reaches.pure_left
  rintro ⟨hx0_0, hlen_pos, hsize36, hprot32, hflags32, hfd32, hoff0⟩
  change Reaches onExit (pl.atomAddr mmapAtom.id)
      ((CodeAtomLoaded mmapAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 64 ∗ vaSlots 2)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 64 ∗ mmapAnonProtNoneSpec.post rb rb')
  dsimp only [mmapAnonProtNoneSpec]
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
    refine reaches_frame_svc
      (P := vaSlots 2)
      (by sep_frame; exact Entails.refl _) ?_
    apply Reaches.step_sys_mmap_anon_protNone_in_ctx hcode halign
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
        (fun rb' => ⌜rb'.x0 = base⌝ ∗ protNoneRange base (Arm64.pageAlignUp rb.x1.toNat))
        (by sep_cancel)
        (mmap_anon_post_of_eq
          (fun x => MMAP_MIN_ADDR ≤ x.toNat ∧ x.toNat % PAGE_SIZE = 0 ∧
            x.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
          (fun x => protNoneRange x (Arm64.pageAlignUp rb.x1.toNat)) ⟨hmin, hpg, hlim⟩) ?_
      sym_call hret
    · exfalso
      simp only [bne_eq_false_iff_eq] at hcond2
      exact hne_neg1 hcond2
  · sym_steps 4
    rw [hx0_0, hprot32, hf, hfd32]
    sym_steps
    refine with_atom_svc_word mmapAtom 0x4c fun hcode halign => ?_
    refine reaches_frame_svc
      (P := vaSlots 2)
      (by sep_frame; exact Entails.refl _) ?_
    apply Reaches.step_sys_mmap_anon_protNone_in_ctx hcode halign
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
        (fun rb' => ⌜rb'.x0 = base⌝ ∗ protNoneRange base (Arm64.pageAlignUp rb.x1.toNat))
        (by sep_cancel)
        (mmap_anon_post_of_eq
          (fun x => MMAP_MIN_ADDR ≤ x.toNat ∧ x.toNat % PAGE_SIZE = 0 ∧
            x.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
          (fun x => protNoneRange x (Arm64.pageAlignUp rb.x1.toNat)) ⟨hmin, hpg, hlim⟩) ?_
      sym_call hret
    · exfalso
      simp only [bne_eq_false_iff_eq] at hcond2
      exact hne_neg1 hcond2

/-- `mmapAtom` satisfies `mmapAnonProtNoneSpec`. -/
theorem mmap_anon_protNone_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) mmapAnonProtNoneSpec := by
  have hret0 := syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret
  have hret := AbiCallOk.mono_ctx
    (ctx' := CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
    (sepConj_elim_right _ _) hret0
  exact mmap_anon_protNone_aux onExit pl hret hven_ret

@[fn_spec "mmap"]
theorem mmap_anon_protNone_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) mmapAnonProtNoneSpec := by
  rw [hsym]
  exact mmap_anon_protNone_atom_ok onExit pl hsym_ret hven_ret

/-! ### 3. `mmapFixedProtNoneSpec` -/

private theorem mmap_fixed_protNone_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (P : SepProp) (refund : Nat) {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hvw : AbiCallOk onExit (pl.symAddr "__vm_wait")
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) dummyNoopSpec)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hven_vw : pl.veneerAt mmapAtom.id 0xac = none)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ calleeCtx) (mmapFixedProtNoneSpec P refund) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  refine Reaches.mono_pre extract_pre_pure ?_
  apply Reaches.pure_left
  rintro ⟨hpg, hmin, hlen_pos, hlim, hprot32, hflags32, hfd32, hoff0, hreg⟩
  change Reaches onExit (pl.atomAddr mmapAtom.id)
      ((CodeAtomLoaded mmapAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 64 ∗ P)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 64 ∗ (mmapFixedProtNoneSpec P refund).post rb rb')
  dsimp only [mmapFixedProtNoneSpec]
  sym_stack_alloc 64
  sym_steps 3
  rw [hoff0]
  sym_steps 5
  sym_branch hcond
  · exfalso
    simp only [decide_eq_true_eq] at hcond
    exact not_gt_off_max_of_lim hlim hcond
  sym_steps 4
  rw [hprot32, hflags32, hfd32]
  sym_steps
  sym_call hvw
  sym_steps
  rw [readSlice_zero_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
    word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
  refine with_atom_svc_word mmapAtom 0x4c fun hcode halign => ?_
  refine reaches_frame_svc
    (P := P)
    (by sep_frame; exact Entails.refl _) ?_
  apply Reaches.step_sys_mmap_fixed_protNone_in_ctx (P := P) (refund := refund) hcode halign
  · rfl
  · dsimp only; decide
  · dsimp only; decide
  · rfl
  · exact hpg
  · exact hmin
  · exact hlen_pos
  · exact hlim
  · exact hreg
  dsimp only
  rw [atomAddr_add_off_add4]
  have ⟨hlt_err0, hne0, _⟩ := Pure.user_va_mmap_facts hmin
    (Nat.le_trans (Nat.le_add_right _ _) hlim)
  have hlt_err : rb.x0 < syscallErrThreshold := hlt_err0
  sym_step
  apply step_mmap_ccmn_ne
  · dsimp only
    rw [conditionHolds_EQ_subPState]
    exact beq_false_of_ne hne0
  sym_steps 4
  sym_stack_free
  simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
    word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
  refine reaches_keep_pers_ret_post (anonRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (fun rb' => ⌜rb'.x0 = rb.x0⌝ ∗ protNoneRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗
      physMem refund)
    (by sep_cancel) (fun _ => by sep_perm) ?_
  sym_call hret

/-- `mmapAtom` satisfies `mmapFixedProtNoneSpec P refund`. -/
theorem mmap_fixed_protNone_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (P : SepProp) (refund : Nat)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt mmapAtom.id 0xac = none)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗
        (CodeAtomLoaded vm_waitAtom pl ∗ CodeAtomLoaded syscall_retAtom pl))
      (mmapFixedProtNoneSpec P refund) := by
  let calleeCtx := CodeAtomLoaded vm_waitAtom pl ∗ CodeAtomLoaded syscall_retAtom pl
  have hvw0 := vm_wait_sym_ok (onExit := onExit) (pl := pl) hsym_vw
  have hvw := AbiCallOk.mono_ctx
    (ctx' := CodeAtomLoaded mmapAtom pl ∗ calleeCtx)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)) hvw0
  have hret0 := syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret
  have hret := AbiCallOk.mono_ctx
    (ctx' := CodeAtomLoaded mmapAtom pl ∗ calleeCtx)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)) hret0
  exact mmap_fixed_protNone_aux onExit pl P refund hvw hret hndef_vw hven_vw hven_ret

@[fn_spec "mmap"]
theorem mmap_fixed_protNone_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (P : SepProp) (refund : Nat)
    (hsym : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt mmapAtom.id 0xac = none)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    AbiCallOk onExit (pl.symAddr "mmap")
      (CodeAtomLoaded mmapAtom pl ∗
        (CodeAtomLoaded vm_waitAtom pl ∗ CodeAtomLoaded syscall_retAtom pl))
      (mmapFixedProtNoneSpec P refund) := by
  rw [hsym]
  exact mmap_fixed_protNone_atom_ok onExit pl P refund hsym_vw hndef_vw hsym_ret hven_vw hven_ret

end VerifiedLibraries.MuslRust
end
