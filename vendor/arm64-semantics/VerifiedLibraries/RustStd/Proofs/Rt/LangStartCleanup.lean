/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartInit
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas8Acq
public import VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation

/-! # Rust `std::rt::lang_start_internal` Cleanup & Epilogue Segment (`+0x394 .. +0x3ec`) -/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

attribute [local simp]
  onceCallIncompleteSpec_frameX16 onceCallIncompleteSpec_frameX30
  errnoLocationSpec_frameX16 errnoLocationSpec_frameX30
  aarch64Cas8AcqSpec_frameX16 aarch64Cas8AcqSpec_frameX30

abbrev cleanupVtableAtomId : AtomId := lanon_1699e6c0cf99637dfdb5a66151c647f0_10AtomId
abbrev cleanupPanicLocAtomId : AtomId := lanon_1699e6c0cf99637dfdb5a66151c647f0_343AtomId
abbrev cleanupVtableAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr cleanupVtableAtomId
abbrev onceCallSym : String :=
  "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call"

/-- Halves an owned fractional permission while leaving `.discarded` idempotent. -/
def dfracHalf : Dfrac → Dfrac | .own q => .own q.div2 | .discarded => .discarded

theorem ptsToU8_dfracHalf_eq (addr : BitVec 64) (dq : Dfrac) (v : BitVec 8) :
    ptsToU8 addr dq v = (ptsToU8 addr (dfracHalf dq) v ∗ ptsToU8 addr (dfracHalf dq) v) := by
  cases dq with | own q => exact ptsTo_halve addr q [v] | discarded => exact pers_dup _

theorem ptsTo_dfracHalf_eq (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs = (ptsTo addr (dfracHalf dq) bs ∗ ptsTo addr (dfracHalf dq) bs) := by
  cases dq with | own q => exact ptsTo_halve addr q bs | discarded => exact pers_dup _

private theorem resolve_unixGlobals (pl : LinkPlacement) (off : Int) :
    pl.resolveTarget (.atom rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId 0) off =
      unixGlobalsAddr pl + BitVec.ofInt 64 off := by simp [LinkPlacement.resolveTarget, unixGlobalsAddr]

private theorem uninit_of_ptsTo_left {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans
    (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ R))) h

private theorem split_cleanup_scratch (sp0 : BitVec 64) :
    ptsToUninit sp0 160 = (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 148 ∗
      ptsToUninit (sp0 + 156#64) 1 ∗ ptsToUninit (sp0 + 157#64) 3) := by
  have h1 := ptsToUninit_add (addr := sp0) (m := 8) (n := 152) (by decide)
  have h2 : ptsToUninit (sp0 + 8#64) 152 =
      (ptsToUninit (sp0 + 8#64) 148 ∗ ptsToUninit (sp0 + 156#64) 4) := by
    rw [ptsToUninit_add (m := 148) (n := 4) (by decide),
        show (sp0 + 8#64) + 148#64 = sp0 + 156#64 from by rw [BitVec.add_assoc]; rfl]
  have h3 : ptsToUninit (sp0 + 156#64) 4 =
      (ptsToUninit (sp0 + 156#64) 1 ∗ ptsToUninit (sp0 + 157#64) 3) := by
    rw [ptsToUninit_add (m := 1) (n := 3) (by decide),
        show (sp0 + 156#64) + 1#64 = sp0 + 157#64 from by rw [BitVec.add_assoc]; rfl]
  rw [h1, h2, h3]

private theorem sp0_cleanup_facts {sp : BitVec 64} {stackTail : Nat}
    (hsp : sp.toNat % 16 = 0) (hcap : 256 + stackTail ≤ sp.toNat) :
    let sp0 := sp - 256#64
    sp0.toNat % 16 = 0 ∧ sp0.toNat % 8 = 0 ∧ (sp0 + 160#64).toNat % 8 = 0 ∧
    (sp0 + 176#64).toNat % 8 = 0 ∧ (sp0 + 192#64).toNat % 8 = 0 ∧ (sp0 + 208#64).toNat % 8 = 0 ∧
    (sp0 + 224#64).toNat % 8 = 0 ∧ (sp0 + 240#64).toNat % 8 = 0 ∧
    (sp0 + 160#64) - 4#64 = sp0 + 156#64 ∧ (sp0 + 160#64) + (-4#64) = sp0 + 156#64 := by
  intro sp0; let M := 2 ^ 64; have _ : sp.toNat < M := sp.isLt
  have hsub : sp0.toNat = sp.toNat - 256 := by
    dsimp only [sp0]; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 256 ≤ sp.toNat; omega))]; rfl
  have ha (k : Nat) (hk : (BitVec.ofNat 64 k).toNat = k) (hle : k ≤ 240) :
      (sp0 + BitVec.ofNat 64 k).toNat = sp0.toNat + k := by
    rw [BitVec.toNat_add, hk]; exact Nat.mod_eq_of_lt (by omega)
  rw [ha 160 rfl (by decide), ha 176 rfl (by decide), ha 192 rfl (by decide),
      ha 208 rfl (by decide), ha 224 rfl (by decide), ha 240 rfl (by decide)]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl, by rw [BitVec.add_assoc]; rfl⟩

private theorem unix_cas8_align {u : BitVec 64} (hal : u.toNat % 8 = 0) (hbnd : u.toNat + 112 ≤ 2 ^ 64) :
    (u + 104#64).toNat % 8 = 0 := by
  let M := 2 ^ 64; have _ : u.toNat + 112 ≤ M := hbnd
  rw [show (u + 104#64).toNat = u.toNat + 104 from by
    rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl]; exact Nat.mod_eq_of_lt (by omega)]; omega

private theorem with_regs_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {rb : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ regsOwn rb ∗ rest)
    (k : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (regsOwn rb' ∗ rest) post) :
    Reaches onExit pc P post := Reaches.mono_pre hperm (k rb rfl)

set_option maxHeartbeats 400000 in
private theorem lang_start_cleanup_segA (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (rb rbM : MachineRegs) (stackTail cleanupBodyStack : Nat)
    (cleanupFnPtr : BitVec 64) (dqLse dqCleanupVtab : Dfrac) (lseFlag : BitVec 8)
    (cleanupPre cleanupPost rest : SepProp)
    (hsp_al : rb.sp.toNat % 16 = 0) (hsp_cap : 256 + stackTail ≤ rb.sp.toNat)
    (hst_once : 96 + cleanupBodyStack ≤ stackTail) (hcl_al : (cleanupGlobalAddr pl).toNat % 4 = 0)
    (hrbM_sp : rbM.sp = rb.sp - 256#64) (hrbM_fp : rbM.x29 = (rb.sp - 256#64) + 160#64)
    (hrbM_simd : RtSimdCalleeSaved rb rbM)
    (honce : AbiCallOk onExit (pl.symAddr onceCallSym) calleeCtx
      (onceCallIncompleteSpec (pl.symAddr "__aarch64_have_lse_atomics")
        (cleanupGlobalAddr pl) (rb.sp - 256#64) (cleanupVtableAddr pl) cleanupFnPtr
        (dfracHalf dqLse) dqCleanupVtab lseFlag cleanupBodyStack
        (ptsToU64 (rb.sp - 256#64) .full ((rb.sp - 256#64) + 156#64) ∗
          ptsToU8 ((rb.sp - 256#64) + 156#64) .full 1#8 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ cleanupPre)
        (ptsToU64 (rb.sp - 256#64) .full ((rb.sp - 256#64) + 156#64) ∗
          ptsToU8 ((rb.sp - 256#64) + 156#64) .full 0#8 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ cleanupPost)))
    (hven_560 : pl.veneerAt langStartInternalAtom.id 0x560 = none) :
    let sp0 := rb.sp - 256#64
    Reaches onExit (pl.atomAddr langStartInternalAtom.id + 0x394#64)
      (CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ regsOwn rbM ∗
        StackBelow sp0 stackTail ∗ ptsToUninit sp0 160 ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
        ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab cleanupFnPtr ∗ cleanupPre ∗ rest)
      (fun pc' => ⌜pc' = pl.atomAddr langStartInternalAtom.id + 0x3a8#64⌝ ∗
        ∃ₛ rbA : MachineRegs,
          ⌜rbA.sp = sp0 ∧ rbA.x19 = (rbM.x0.truncate 32).signExtend 64 ∧ RtSimdCalleeSaved rb rbA⌝ ∗
          CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ regsOwn rbA ∗
          StackBelow sp0 stackTail ∗ ptsToUninit sp0 160 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
          ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab cleanupFnPtr ∗ cleanupPost ∗ rest) := by
  intro sp0
  obtain ⟨hsp0_al16, hsp0_al8, _, _, _, _, _, _, hfp_sub4, _⟩ := sp0_cleanup_facts hsp_al hsp_cap
  have hrbM_eq : rbM = { rbM with sp := rb.sp - 256#64, x29 := (rb.sp - 256#64) + 160#64 } := by
    cases rbM; dsimp only at hrbM_sp hrbM_fp; subst hrbM_sp hrbM_fp; rfl
  dsimp only [sp0]
  conv => arg 3; rw [hrbM_eq, split_cleanup_scratch (rb.sp - 256#64),
    ptsToU8_dfracHalf_eq (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag]
  sym_steps 3
  have hsxtw : rbM.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if rbM.x0.getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      (rbM.x0.truncate 32).signExtend 64 := sbfm64_sxtw rbM.x0
  rw [hsxtw]; sym_branch hcbnz_cleanup; sym_steps 9; simp only [hfp_sub4]; norm_regs
  sym_call honce; have hcs1 := hcs; dsimp only [Pure.ONCE_COMPLETE]; sym_steps 1
  refine uninit_of_ptsTo_left (addr := rb.sp - 256#64) (n := 8)
    (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
  refine uninit_of_ptsTo_left (addr := (rb.sp - 256#64) + 156#64) (n := 1)
    (by sep_frame; exact Entails.rfl) rfl ?_
  have hmerge160 := (split_cleanup_scratch (rb.sp - 256#64)).symm
  refine Reaches.mono_pre (P' := ptsToUninit (rb.sp - 256#64) 160 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ ?_)
    (by rw [← hmerge160, ptsToU8_dfracHalf_eq (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag]
        sep_frame; exact Entails.rfl) ?_
  norm_regs; refine with_regs_front (by sep_frame; exact Entails.rfl) fun rbA hrbA => ?_
  have hpure : rbA.sp = rb.sp - 256#64 ∧ rbA.x19 = (rbM.x0.truncate 32).signExtend 64 ∧
      RtSimdCalleeSaved rb rbA := by
    subst hrbA; exact ⟨rfl, rfl, RtSimdCalleeSaved.step_cs (hrbM_simd.trans {}) hcs1 {}⟩
  refine Reaches.mono_pre ?_ (Reaches.refl onExit (pl.atomAddr langStartInternalAtom.id + 0x3a8#64) _)
  refine Entails.trans ?_ (sepExists_intro _ rbA); sep_frame

set_option maxHeartbeats 400000 in
private theorem lang_start_cleanup_segB (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (rb rbA : MachineRegs) (stackTail : Nat) (tp retVal : BitVec 64)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (rest : SepProp)
    (hsp_al : rb.sp.toNat % 16 = 0) (hsp_cap : 256 + stackTail ≤ rb.sp.toNat)
    (hunix_al : (unixGlobalsAddr pl).toNat % 8 = 0) (hunix_bnd : (unixGlobalsAddr pl).toNat + 112 ≤ 2 ^ 64)
    (hrbA_sp : rbA.sp = rb.sp - 256#64) (hrbA_x19 : rbA.x19 = retVal) (hrbA_simd : RtSimdCalleeSaved rb rbA)
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp))
    (hcas8_acq : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq") calleeCtx
      (aarch64Cas8AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hven_3a8 : pl.veneerAt langStartInternalAtom.id 0x3a8 = none)
    (hven_3c0 : pl.veneerAt langStartInternalAtom.id 0x3c0 = none) :
    let sp0 := rb.sp - 256#64
    Reaches onExit (pl.atomAddr langStartInternalAtom.id + 0x3a8#64)
      (CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ regsOwn rbA ∗
        StackBelow sp0 stackTail ∗ ptsToUninit sp0 160 ∗ langStartSavedRegs sp0 rb ∗
        tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (256 + stackTail) ∗
          (⌜rb'.x0 = retVal⌝ ∗ CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗
            tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU64 (unixGlobalsAddr pl + 104#64) .full (tp - 0xa4#64) ∗ rest)) := by
  dsimp only [langStartSavedRegs]
  obtain ⟨hsp0_al16, _, h160_al, h176_al, h192_al, h208_al, h224_al, h240_al, _, _⟩ :=
    sp0_cleanup_facts hsp_al hsp_cap
  have hunix104_al := unix_cas8_align hunix_al hunix_bnd
  have hrbA_eq : rbA = { rbA with sp := rb.sp - 256#64, x19 := retVal } := by
    cases rbA; dsimp only at hrbA_sp hrbA_x19; subst hrbA_sp hrbA_x19; rfl
  rw [hrbA_eq]; sym_call herrno; have hcs2 := hcs
  apply Reaches.assert_pure (φ := rb_ret.x0 = tp - 0xa4#64) (by sep_frame); intro hx0_err; rw [hx0_err]
  sym_steps 2; simp only [resolve_unixGlobals, show (BitVec.ofInt 64 104) = 104#64 from rfl]
  sym_steps 2; norm_regs; sym_call hcas8_acq; have hcs3 := hcs; simp only [← pure_sepConj_pure]
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_cas; rw [hx0_cas]
  sym_steps 1; sym_branch hbne_exit; sym_steps 9; sym_stack_free
  rw [Nat.add_comm stackTail 256]; norm_regs
  refine with_regs_front (by sep_frame; exact Entails.rfl) fun rb_fin hrb_fin => ?_
  have hsimd_fin : RtSimdCalleeSaved rb rb_fin :=
    RtSimdCalleeSaved.step_cs (RtSimdCalleeSaved.step_cs (hrbA_simd.trans {}) hcs2 {}) hcs3
      (by subst hrb_fin; exact {})
  have hcs_fin : CalleeSavedPreserved rb rb_fin := by
    rcases hsimd_fin with ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩; subst hrb_fin
    exact { sp_eq := rfl, d8_eq := hd8, d9_eq := hd9, d10_eq := hd10, d11_eq := hd11,
            d12_eq := hd12, d13_eq := hd13, d14_eq := hd14, d15_eq := hd15 }
  have hx0_fin : rb_fin.x0 = retVal := by subst hrb_fin; rfl
  exact Reaches.ret rfl hcs_fin (Entails.trans (by sep_frame) (bupd_intro _))

/-- Cleanup & epilogue segment (`+0x394 .. +0x3ec` via `+0x530 .. +0x564`) of
    `std::rt::lang_start_internal`, parameterized over the `Once::call` contract on `CLEANUP`. -/
theorem lang_start_cleanup_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (rb rbM : MachineRegs) (stackTail cleanupBodyStack : Nat)
    (tp cleanupFnPtr : BitVec 64) (dqLse dqCleanupVtab : Dfrac) (lseFlag : BitVec 8)
    (cleanupPre cleanupPost rest : SepProp)
    (hsp_al : rb.sp.toNat % 16 = 0) (hsp_cap : 256 + stackTail ≤ rb.sp.toNat)
    (hst_once : 96 + cleanupBodyStack ≤ stackTail) (hcl_al : (cleanupGlobalAddr pl).toNat % 4 = 0)
    (hunix_al : (unixGlobalsAddr pl).toNat % 8 = 0) (hunix_bnd : (unixGlobalsAddr pl).toNat + 112 ≤ 2 ^ 64)
    (hrbM_sp : rbM.sp = rb.sp - 256#64) (hrbM_fp : rbM.x29 = (rb.sp - 256#64) + 160#64)
    (hrbM_simd : RtSimdCalleeSaved rb rbM)
    (honce : AbiCallOk onExit (pl.symAddr onceCallSym) calleeCtx
      (onceCallIncompleteSpec (pl.symAddr "__aarch64_have_lse_atomics")
        (cleanupGlobalAddr pl) (rb.sp - 256#64) (cleanupVtableAddr pl) cleanupFnPtr
        (dfracHalf dqLse) dqCleanupVtab lseFlag cleanupBodyStack
        (ptsToU64 (rb.sp - 256#64) .full ((rb.sp - 256#64) + 156#64) ∗
          ptsToU8 ((rb.sp - 256#64) + 156#64) .full 1#8 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ cleanupPre)
        (ptsToU64 (rb.sp - 256#64) .full ((rb.sp - 256#64) + 156#64) ∗
          ptsToU8 ((rb.sp - 256#64) + 156#64) .full 0#8 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ cleanupPost)))
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp))
    (hcas8_acq : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq") calleeCtx
      (aarch64Cas8AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hven_560 : pl.veneerAt langStartInternalAtom.id 0x560 = none)
    (hven_3a8 : pl.veneerAt langStartInternalAtom.id 0x3a8 = none)
    (hven_3c0 : pl.veneerAt langStartInternalAtom.id 0x3c0 = none) :
    let sp0 := rb.sp - 256#64
    Reaches onExit (pl.atomAddr langStartInternalAtom.id + 0x394#64)
      (CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ regsOwn rbM ∗
        StackBelow sp0 stackTail ∗ ptsToUninit sp0 160 ∗ langStartSavedRegs sp0 rb ∗
        tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
        ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab cleanupFnPtr ∗
        ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗ cleanupPre ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (256 + stackTail) ∗
          (⌜rb'.x0 = (rbM.x0.truncate 32).signExtend 64⌝ ∗ CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗
            tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
            ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab cleanupFnPtr ∗
            ptsToU64 (unixGlobalsAddr pl + 104#64) .full (tp - 0xa4#64) ∗ cleanupPost ∗ rest)) := by
  intro sp0
  refine Reaches.trans (Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (lang_start_cleanup_segA onExit pl calleeCtx rb rbM stackTail cleanupBodyStack
      cleanupFnPtr dqLse dqCleanupVtab lseFlag cleanupPre cleanupPost _
      hsp_al hsp_cap hst_once hcl_al hrbM_sp hrbM_fp hrbM_simd honce hven_560)) fun _ => ?_
  apply Reaches.pure_left; rintro rfl; apply Reaches.exists_left; intro rbA
  apply Reaches.pure_left; rintro ⟨hrbA_sp, hrbA_x19, hrbA_simd⟩
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) (Reaches.mono_post ?_
    (lang_start_cleanup_segB onExit pl calleeCtx rb rbA stackTail tp
      ((rbM.x0.truncate 32).signExtend 64) dqLse lseFlag _
      hsp_al hsp_cap hunix_al hunix_bnd hrbA_sp hrbA_x19 hrbA_simd
      herrno hcas8_acq hven_3a8 hven_3c0))
  intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_); sep_frame

/-! ## Instantiated Cleanup & Epilogue Contracts (`STDOUT` Uninitialized & Initialized) -/

/-- Persistent `CodeAtomLoaded` + `GotSlotFrozen` bundle for `lang_start_internal`'s cleanup path
    (`Once::call`, `rt::cleanup` closure, `drop_handler`, and outline LSE atomic builtins). -/
def langStartCleanupCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded langStartInternalAtom pl ∗
  CodeAtomLoaded rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl ∗
  CodeAtomLoaded rtCleanupClosureAtom pl ∗ CodeAtomLoaded dropHandlerAtom pl ∗
  CodeAtomLoaded aarch64_cas4_acqAtom pl ∗ CodeAtomLoaded aarch64_cas8_acqAtom pl ∗
  CodeAtomLoaded aarch64_swp4_relAtom pl ∗ GotSlotFrozen pl (.sym globalPanicCountSym false)

instance instSepPersistentLangStartCleanupCodeCtx (pl : LinkPlacement) :
    SepPersistent (langStartCleanupCodeCtx pl) := by
  unfold langStartCleanupCodeCtx; infer_instance

/-- Static symbol, alignment, and non-veneer placement invariants for `lang_start_internal` cleanup. -/
structure LangStartCleanupLinked (pl : LinkPlacement) : Prop where
  sym_once_call : pl.symAddr onceCallSym =
    pl.atomAddr rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id
  sym_cas4_acq : pl.symAddr "__aarch64_cas4_acq" = pl.atomAddr aarch64_cas4_acqAtom.id
  sym_cas8_acq : pl.symAddr "__aarch64_cas8_acq" = pl.atomAddr aarch64_cas8_acqAtom.id
  sym_swp4_rel : pl.symAddr "__aarch64_swp4_rel" = pl.atomAddr aarch64_swp4_relAtom.id
  cleanup_align : (cleanupGlobalAddr pl).toNat % 4 = 0
  stdout_align : (stdoutGlobalAddr pl).toNat % 8 = 0
  stdout_bound : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64
  unix_align : (unixGlobalsAddr pl).toNat % 8 = 0
  unix_bound : (unixGlobalsAddr pl).toNat + 112 ≤ 2 ^ 64
  ven_ls_560 : pl.veneerAt langStartInternalAtom.id 0x560 = none
  ven_ls_3a8 : pl.veneerAt langStartInternalAtom.id 0x3a8 = none
  ven_ls_3c0 : pl.veneerAt langStartInternalAtom.id 0x3c0 = none
  ven_once_60 :
    pl.veneerAt rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x60 = none
  ven_once_1f4 :
    pl.veneerAt rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x1f4 = none
  ven_once_124 :
    pl.veneerAt rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x124 = none
  ven_drop_28 : pl.veneerAt dropHandlerAtom.id 0x28 = none
  ven_drop_58 : pl.veneerAt dropHandlerAtom.id 0x58 = none
  ven_drop_64 : pl.veneerAt dropHandlerAtom.id 0x64 = none
  ven_drop_68 : pl.veneerAt dropHandlerAtom.id 0x68 = none
  ven_drop_84 : pl.veneerAt dropHandlerAtom.id 0x84 = none
  ven_drop_c8 : pl.veneerAt dropHandlerAtom.id 0xc8 = none
  ven_drop_2d4 : pl.veneerAt dropHandlerAtom.id 0x2d4 = none
  ven_cl_ec : pl.veneerAt rtCleanupClosureAtom.id 0xec = none
  ven_cl_138 : pl.veneerAt rtCleanupClosureAtom.id 0x138 = none
  ven_cl_178 : pl.veneerAt rtCleanupClosureAtom.id 0x178 = none
  ven_cl_18c : pl.veneerAt rtCleanupClosureAtom.id 0x18c = none
  ven_cl_1bc : pl.veneerAt rtCleanupClosureAtom.id 0x1bc = none

/-- `GLOBAL_PANIC_COUNT` and empty `THREAD_INFO` mutex/`BTreeMap` globals preserved across cleanup. -/
def langStartThreadInfoGlobals (pl : LinkPlacement) (dqPanic dqRoot dqPoison : Dfrac) : SepProp :=
  ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 40#64) dqRoot 0#64 ∗ ptsToU32 (unixGlobalsAddr pl + 64#64) .full 0#32 ∗
  ptsToU8 (unixGlobalsAddr pl + 68#64) dqPoison 0#8 ∗ ptsToU64 (unixGlobalsAddr pl + 72#64) .full 0#64

/-- Unlocked `STDOUT` `ReentrantLock` header at `stdoutGlobalAddr pl + 0 .. + 24`. -/
def stdoutReentrantLockUnlocked (pl : LinkPlacement) : SepProp :=
  ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗ ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
  ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ ptsToU64 (stdoutGlobalAddr pl + 16#64) .full 0#64

/-- Post-cleanup `STDOUT` `RefCell<LineWriter<StdoutRaw>>` bytes at `stdoutGlobalAddr pl + 24#64`. -/
def stdoutLineWriterCleaned (pl : LinkPlacement) : SepProp :=
  ∃ₛ padBs : List (BitVec 8), ⌜padBs.length = 7⌝ ∗
    ptsTo (stdoutGlobalAddr pl + 24#64) .full
      (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64 ++ [0#8] ++ padBs)

/-- Shared pre-cleanup runtime state at `+0x394` (before `STDOUT`-specific resources). -/
def langStartCleanupPreCommon (pl : LinkPlacement) (tp auxvPtr base : BitVec 64)
    (dqLse dqCleanupVtab dqHandler dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) : SepProp :=
  tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler (base + 4096#64) ∗
  ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗
  langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison ∗
  ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
  ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
  ErrnoOwn ∗ altStackInstalled base auxPairs

/-- Shared post-cleanup runtime state after `rt::cleanup` and epilogue (`+0x3ec`). -/
def langStartCleanupPostCommon (pl : LinkPlacement) (tp auxvPtr base : BitVec 64)
    (dqLse dqCleanupVtab dqHandler dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) : SepProp :=
  tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler (base + 4096#64) ∗
  ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 104#64) .full (tp - 0xa4#64) ∗
  langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison ∗
  ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
  ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
  ErrnoOwn ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
  physMem (altStackTotalPgLen auxPairs - 4096)

private theorem altStackInstalled_def (base : BitVec 64)
    (auxPairs : List (BitVec 64 × BitVec 64)) :
    altStackInstalled base auxPairs =
      (sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
        protNoneRange base 4096 ∗
        ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096) ∗
        anonRange base (altStackTotalPgLen auxPairs)) := rfl

attribute [local irreducible] altStackInstalled

private theorem base_add_4096_ne_zero {base : BitVec 64} {pgLen : Nat}
    (hmin : MMAP_MIN_ADDR ≤ base.toNat) (hlim : base.toNat + pgLen ≤ USER_VA_LIMIT) :
    base + 4096#64 ≠ 0#64 := by
  intro heq
  have h0 : (base + 4096#64).toNat = 0 := by rw [heq]; rfl
  have hmin' : 0x10000 ≤ base.toNat := hmin
  have hlim' : base.toNat + pgLen ≤ 2 ^ 48 := hlim
  have hM : 2 ^ 48 + 4096 < 2 ^ 64 := by decide
  rw [BitVec.toNat_add, show (4096#64 : BitVec 64).toNat = 4096 from rfl,
      Nat.mod_eq_of_lt (by omega)] at h0
  omega

private theorem drop_anon_left {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {len : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ anonRange addr len ∗ R)
    (h : Reaches onExit pc R post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm
    (Entails.trans (sepConj_mono_left R (anonRange_drop addr len))
      (Entails.trans (bupd_frame_r emp R) (by rw [emp_sepConj]; exact Entails.rfl)))) h

private def dropActiveCorePre (pl : LinkPlacement) (auxvPtr base : BitVec 64)
    (dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64)) : SepProp :=
  let pgLen := altStackTotalPgLen auxPairs
  ⌜base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
    base.toNat + pgLen ≤ USER_VA_LIMIT ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
    (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧ (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
    (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
  sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
  protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (pgLen - 4096) ∗
  langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison

private def dropActiveCorePost (pl : LinkPlacement) (auxvPtr : BitVec 64)
    (dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64)) : SepProp :=
  ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
  sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
  physMem (altStackTotalPgLen auxPairs - 4096) ∗
  langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison

private theorem drop_handler_active_cleanup_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx] (tp auxvPtr base : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (hlk : LangStartCleanupLinked pl)
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv auxPairs))
    (hsas_disable : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackDisablePadSpec
        { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
        (altStackDataSize auxPairs)))
    (hmunmap : AbiCallOk onExit (pl.symAddr "munmap") calleeCtx
      (munmapSpec (protNoneRange base 4096 ∗
        ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
        (altStackTotalPgLen auxPairs - 4096)))
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp)) :
    AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) (langStartCleanupCodeCtx pl ∗ calleeCtx)
      (dropHandlerCallSpec (base + 4096#64) 304
        (tpidrOwn .discarded tp ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
          ErrnoOwn ∗
          dropActiveCorePre pl auxvPtr base dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv auxPairs)
        (tpidrOwn .discarded tp ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
          ErrnoOwn ∗
          dropActiveCorePost pl auxvPtr dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv auxPairs)) := by
  let ctxFull := langStartCleanupCodeCtx pl ∗ calleeCtx
  have hsub : ctxFull ⊢ calleeCtx := by dsimp [ctxFull]; sep_frame
  have hcas4 := AbiCallOk.mono_ctx (ctx' := ctxFull)
    (by dsimp [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (aarch64_cas4_acq_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 0#32 hlk.sym_cas4_acq)
  have hcas8 := AbiCallOk.mono_ctx (ctx' := ctxFull)
    (by dsimp [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (aarch64_cas8_acq_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 0#64 hlk.sym_cas8_acq)
  have hswp4 := AbiCallOk.mono_ctx (ctx' := ctxFull)
    (by dsimp [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (aarch64_swp4_rel_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 1#32 hlk.sym_swp4_rel)
  have hraw := drop_handler_active_ok_of_deps onExit pl ctxFull
    tp (pl.symAddr "__libc") auxvPtr base
    (dfracHalf dqLse) dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs
    (AbiCallOk.mono_ctx hsub hgetauxval) (AbiCallOk.mono_ctx hsub hsas_disable)
    (AbiCallOk.mono_ctx hsub hmunmap) (AbiCallOk.mono_ctx hsub herrno) hcas4 hcas8 hswp4
    hlk.ven_drop_28 hlk.ven_drop_58 hlk.ven_drop_64 hlk.ven_drop_68
    hlk.ven_drop_84 hlk.ven_drop_c8 hlk.ven_drop_2d4
  have hcall := drop_handler_active_call_ok (ctx := ctxFull) tp (pl.symAddr "__libc") auxvPtr base
    (dfracHalf dqLse) dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs
    (AbiCallOk.mono_ctx (by dsimp [ctxFull, langStartCleanupCodeCtx]; sep_frame) hraw)
  refine AbiCallOk.conseq (Nat.le_refl 304) ?_ ?_ hcall
  · intro rb; dsimp only [dropHandlerCallSpec, dropHandlerActiveCallPre, dropHandlerMutexSep,
      dropActiveCorePre, langStartThreadInfoGlobals]
    generalize altStackTotalPgLen auxPairs = pgLen; sep_frame
  · intro rb rb'; dsimp only [dropHandlerCallSpec, dropHandlerActiveCallPost, dropHandlerMutexSep,
      dropActiveCorePost, langStartThreadInfoGlobals]
    generalize altStackTotalPgLen auxPairs = pgLen; sep_frame

/-- Instantiated cleanup & epilogue (`+0x394 .. +0x3ec`) when `STDOUT` was never initialized
    (`ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32`). -/
theorem lang_start_cleanup_uninit_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (rb rbM : MachineRegs) (stackTail initStack : Nat)
    (tp auxvPtr base : BitVec 64)
    (dqLse dqCleanupVtab dqHandler dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdoutInitPre stdoutInitPost rest : SepProp)
    (hlk : LangStartCleanupLinked pl)
    (hsp_al : rb.sp.toNat % 16 = 0) (hsp_cap : 256 + stackTail ≤ rb.sp.toNat)
    (hst_once : 192 + Nat.max initStack 304 ≤ stackTail)
    (hbase_min : MMAP_MIN_ADDR ≤ base.toNat) (hbase_pg : base.toNat % PAGE_SIZE = 0)
    (hbase_lim : base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT)
    (haux_51 : (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35)
    (haux_nz : ∀ p ∈ auxPairs, p.1 ≠ 0#64)
    (haux_bnd : auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (hrbM_sp : rbM.sp = rb.sp - 256#64) (hrbM_fp : rbM.x29 = (rb.sp - 256#64) + 160#64)
    (hrbM_simd : RtSimdCalleeSaved rb rbM)
    (hinit : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) calleeCtx
      (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost))
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv auxPairs))
    (hsas_disable : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackDisablePadSpec { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
        (altStackDataSize auxPairs)))
    (hmunmap : AbiCallOk onExit (pl.symAddr "munmap") calleeCtx
      (munmapSpec (protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
        (altStackTotalPgLen auxPairs - 4096)))
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp)) :
    let sp0 := rb.sp - 256#64
    Reaches onExit (pl.atomAddr langStartInternalAtom.id + 0x394#64)
      (langStartCleanupCodeCtx pl ∗ calleeCtx ∗ regsOwn rbM ∗
        StackBelow sp0 stackTail ∗ ptsToUninit sp0 160 ∗ langStartSavedRegs sp0 rb ∗
        langStartCleanupPreCommon pl tp auxvPtr base
          dqLse dqCleanupVtab dqHandler dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ stdoutInitPre ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (256 + stackTail) ∗
          (⌜rb'.x0 = (rbM.x0.truncate 32).signExtend 64⌝ ∗
            langStartCleanupCodeCtx pl ∗ calleeCtx ∗
            langStartCleanupPostCommon pl tp auxvPtr base
              dqLse dqCleanupVtab dqHandler dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs ∗
            ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost ∗ rest)) := by
  intro sp0; dsimp only [sp0, langStartCleanupPreCommon, langStartCleanupPostCommon]
  rw [altStackInstalled_def base auxPairs]
  refine drop_anon_left (addr := base) (len := altStackTotalPgLen auxPairs)
    (by sep_frame; exact Entails.rfl) ?_
  obtain ⟨_, hsp0_al8, _, _, _, _, _, _, _, _⟩ := sp0_cleanup_facts hsp_al hsp_cap
  have hbase_ne0 := base_add_4096_ne_zero hbase_min hbase_lim
  let ctxFull := langStartCleanupCodeCtx pl ∗ calleeCtx
  have hsub : ctxFull ⊢ calleeCtx := by dsimp [ctxFull]; sep_frame
  have hdrop := drop_handler_active_cleanup_ok onExit pl calleeCtx tp auxvPtr base
    dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs
    hlk hgetauxval hsas_disable hmunmap herrno
  let clPre := ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler (base + 4096#64) ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ stdoutInitPre ∗ tpidrOwn .discarded tp ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ErrnoOwn ∗
    sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
    protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096) ∗
    langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison
  let clPost := ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler (base + 4096#64) ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost ∗ tpidrOwn .discarded tp ∗
    ErrnoOwn ∗ dropActiveCorePost pl auxvPtr dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv auxPairs
  have hclos_raw := rt_cleanup_closure_uninit_ok_of_deps onExit pl ctxFull
    (rb.sp - 256#64) ((rb.sp - 256#64) + 156#64) (base + 4096#64) .full dqHandler
    initStack 304 stdoutInitPre stdoutInitPost
    (tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
      ErrnoOwn ∗ dropActiveCorePre pl auxvPtr base dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv auxPairs)
    (tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
      ErrnoOwn ∗ dropActiveCorePost pl auxvPtr dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv auxPairs)
    (AbiCallOk.mono_ctx hsub hinit) hdrop hlk.ven_cl_1bc hlk.ven_cl_18c
  have hunix_bnd := hlk.unix_bound
  have hp_cl : (rb.sp - 256#64).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64 :=
    ⟨hsp0_al8, hlk.stdout_align, hlk.stdout_bound, hlk.unix_align, by omega⟩
  have hp_drop : base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
      base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 :=
    ⟨hbase_ne0, hbase_min, hbase_pg, hbase_lim, hlk.unix_align, by omega, haux_51, haux_nz, haux_bnd⟩
  have hfn : AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id) ctxFull
      (onceClosureSpec (rb.sp - 256#64) (96 + Nat.max initStack 304)
        (ptsToU64 (rb.sp - 256#64) .full ((rb.sp - 256#64) + 156#64) ∗
          ptsToU8 ((rb.sp - 256#64) + 156#64) .full 1#8 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ clPre)
        (ptsToU64 (rb.sp - 256#64) .full ((rb.sp - 256#64) + 156#64) ∗
          ptsToU8 ((rb.sp - 256#64) + 156#64) .full 0#8 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ clPost)) := by
    refine AbiCallOk.conseq (Nat.le_refl (96 + Nat.max initStack 304)) ?_ ?_
      (AbiCallOk.mono_ctx (by dsimp [ctxFull, langStartCleanupCodeCtx]; sep_frame) hclos_raw)
    · intro rb1; dsimp only [onceClosureSpec, rtCleanupUninitPre, dropActiveCorePre, clPre]
      generalize altStackTotalPgLen auxPairs = pgLen at hp_drop ⊢; sep_frame
    · intro rb1 rb2; dsimp only [onceClosureSpec, rtCleanupUninitPost, clPost]; sep_frame
  have honce := once_call_incomplete_builtins_sym_ok (onExit := onExit) (pl := pl) (ctx := ctxFull)
    (cleanupGlobalAddr pl) (rb.sp - 256#64) (cleanupVtableAddr pl) (pl.atomAddr rtCleanupClosureAtom.id)
    (dfracHalf dqLse) dqCleanupVtab lseFlag (96 + Nat.max initStack 304) _ _
    hlk.sym_once_call hlk.sym_cas4_acq hlk.sym_swp4_rel
    (by dsimp [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (by dsimp [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (by dsimp [ctxFull, langStartCleanupCodeCtx]; sep_frame) hlk.ven_once_60 hlk.ven_once_1f4 hlk.ven_once_124 hfn
  have hcas8_ep := AbiCallOk.mono_ctx (ctx' := ctxFull)
    (by dsimp [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (aarch64_cas8_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#64 hlk.sym_cas8_acq)
  refine Reaches.mono_pre
    (by dsimp only [ctxFull, langStartCleanupCodeCtx, clPre]
        generalize altStackTotalPgLen auxPairs = pgLen; sep_frame)
    (Reaches.mono_post ?_
      (lang_start_cleanup_reaches onExit pl ctxFull rb rbM stackTail (96 + Nat.max initStack 304)
        tp (pl.atomAddr rtCleanupClosureAtom.id) dqLse dqCleanupVtab lseFlag clPre clPost rest
        hsp_al hsp_cap (by omega) hlk.cleanup_align hlk.unix_align hlk.unix_bound
        hrbM_sp hrbM_fp hrbM_simd honce (AbiCallOk.mono_ctx hsub herrno) hcas8_ep
        hlk.ven_ls_560 hlk.ven_ls_3a8 hlk.ven_ls_3c0))
  intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
  dsimp only [ctxFull, langStartCleanupCodeCtx, clPost, dropActiveCorePost]
  generalize altStackTotalPgLen auxPairs = pgLen; sep_frame

/-- Instantiated cleanup & epilogue (`+0x394 .. +0x3ec`) when `STDOUT` was initialized by `main`
    (`ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32`), flushing/dropping `LineWriter<StdoutRaw>`
    and tearing down `altStackInstalled base auxPairs`. -/
theorem lang_start_cleanup_init_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (rb rbM : MachineRegs) (stackTail dropGlueStack : Nat)
    (tp tid auxvPtr base : BitVec 64)
    (dqTid dqLse dqCleanupVtab dqHandler dqOnce dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (lineWriterPre lineWriterPost rest : SepProp)
    (hlk : LangStartCleanupLinked pl)
    (hsp_al : rb.sp.toNat % 16 = 0) (hsp_cap : 256 + stackTail ≤ rb.sp.toNat)
    (hst_once : 192 + Nat.max dropGlueStack 304 ≤ stackTail)
    (htid_ne0 : tid ≠ 0#64) (htls_al : (tp + currentThreadIdTlsOff pl).toNat % 8 = 0)
    (hbase_min : MMAP_MIN_ADDR ≤ base.toNat) (hbase_pg : base.toNat % PAGE_SIZE = 0)
    (hbase_lim : base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT)
    (haux_51 : (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35)
    (haux_nz : ∀ p ∈ auxPairs, p.1 ≠ 0#64)
    (haux_bnd : auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (hrbM_sp : rbM.sp = rb.sp - 256#64) (hrbM_fp : rbM.x29 = (rb.sp - 256#64) + 160#64)
    (hrbM_simd : RtSimdCalleeSaved rb rbM)
    (hdrop_glue : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) calleeCtx
      (dropGlueLineWriterStdoutSpec pl dropGlueStack
        (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost)))
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv auxPairs))
    (hsas_disable : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackDisablePadSpec { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
        (altStackDataSize auxPairs)))
    (hmunmap : AbiCallOk onExit (pl.symAddr "munmap") calleeCtx
      (munmapSpec (protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
        (altStackTotalPgLen auxPairs - 4096)))
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp)) :
    let sp0 := rb.sp - 256#64
    Reaches onExit (pl.atomAddr langStartInternalAtom.id + 0x394#64)
      (langStartCleanupCodeCtx pl ∗ calleeCtx ∗ regsOwn rbM ∗
        StackBelow sp0 stackTail ∗ ptsToUninit sp0 160 ∗ langStartSavedRegs sp0 rb ∗
        langStartCleanupPreCommon pl tp auxvPtr base
          dqLse dqCleanupVtab dqHandler dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs ∗
        ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        stdoutReentrantLockUnlocked pl ∗ lineWriterPre ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (256 + stackTail) ∗
          (⌜rb'.x0 = (rbM.x0.truncate 32).signExtend 64⌝ ∗
            langStartCleanupCodeCtx pl ∗ calleeCtx ∗
            langStartCleanupPostCommon pl tp auxvPtr base
              dqLse dqCleanupVtab dqHandler dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs ∗
            ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
            stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
            ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ rest)) := by
  intro sp0; dsimp only [sp0, langStartCleanupPreCommon, langStartCleanupPostCommon]
  rw [altStackInstalled_def base auxPairs]
  refine drop_anon_left (addr := base) (len := altStackTotalPgLen auxPairs)
    (by sep_frame; exact Entails.rfl) ?_
  obtain ⟨_, hsp0_al8, _, _, _, _, _, _, _, _⟩ := sp0_cleanup_facts hsp_al hsp_cap
  have hbase_ne0 := base_add_4096_ne_zero hbase_min hbase_lim
  let ctxFull := langStartCleanupCodeCtx pl ∗ calleeCtx
  have hsub : ctxFull ⊢ calleeCtx := by dsimp [ctxFull]; sep_frame
  have hdrop := drop_handler_active_cleanup_ok onExit pl calleeCtx tp auxvPtr base
    dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs
    hlk hgetauxval hsas_disable hmunmap herrno
  have hcas4_cl := AbiCallOk.mono_ctx (ctx' := ctxFull)
    (by dsimp [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (aarch64_cas4_acq_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 0#32 hlk.sym_cas4_acq)
  have hswp4_cl := AbiCallOk.mono_ctx (ctx' := ctxFull)
    (by dsimp [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (aarch64_swp4_rel_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 1#32 hlk.sym_swp4_rel)
  let clPre := tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler (base + 4096#64) ∗
    stdoutReentrantLockUnlocked pl ∗ lineWriterPre ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ErrnoOwn ∗
    sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
    protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096) ∗
    langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison
  let clPost := tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler (base + 4096#64) ∗
    stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
    ErrnoOwn ∗ dropActiveCorePost pl auxvPtr dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv auxPairs
  have hclos_raw := rt_cleanup_closure_init_ok_of_deps onExit pl ctxFull
    tp tid (rb.sp - 256#64) ((rb.sp - 256#64) + 156#64) (base + 4096#64)
    dqTid (dfracHalf dqLse) .full dqHandler dqOnce lseFlag dropGlueStack 304 lineWriterPre lineWriterPost
    (dropActiveCorePre pl auxvPtr base dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv auxPairs)
    (dropActiveCorePost pl auxvPtr dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv auxPairs)
    hcas4_cl (AbiCallOk.mono_ctx hsub hdrop_glue) hswp4_cl hdrop
    hlk.ven_cl_ec hlk.ven_cl_138 hlk.ven_cl_178 hlk.ven_cl_18c
  have hunix_bnd := hlk.unix_bound
  have hp_cl : (rb.sp - 256#64).toNat % 8 = 0 ∧ tid ≠ 0#64 ∧
      (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64 :=
    ⟨hsp0_al8, htid_ne0, htls_al, hlk.stdout_align, hlk.stdout_bound, hlk.unix_align, by omega⟩
  have hp_drop : base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
      base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 :=
    ⟨hbase_ne0, hbase_min, hbase_pg, hbase_lim, hlk.unix_align, by omega, haux_51, haux_nz, haux_bnd⟩
  have hfn : AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id) ctxFull
      (onceClosureSpec (rb.sp - 256#64) (96 + Nat.max dropGlueStack 304)
        (ptsToU64 (rb.sp - 256#64) .full ((rb.sp - 256#64) + 156#64) ∗
          ptsToU8 ((rb.sp - 256#64) + 156#64) .full 1#8 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ clPre)
        (ptsToU64 (rb.sp - 256#64) .full ((rb.sp - 256#64) + 156#64) ∗
          ptsToU8 ((rb.sp - 256#64) + 156#64) .full 0#8 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ clPost)) := by
    refine AbiCallOk.conseq (Nat.le_refl (96 + Nat.max dropGlueStack 304)) ?_ ?_
      (AbiCallOk.mono_ctx (by dsimp [ctxFull, langStartCleanupCodeCtx]; sep_frame) hclos_raw)
    · intro rb1; dsimp only [onceClosureSpec, rtCleanupInitPre, stdoutReentrantLockUnlocked, dropActiveCorePre, clPre]
      generalize altStackTotalPgLen auxPairs = pgLen at hp_drop ⊢; sep_frame
    · intro rb1 rb2; dsimp only [onceClosureSpec, rtCleanupInitPost, stdoutReentrantLockUnlocked,
        stdoutLineWriterCleaned, clPost]; sep_frame
  have honce := once_call_incomplete_builtins_sym_ok (onExit := onExit) (pl := pl) (ctx := ctxFull)
    (cleanupGlobalAddr pl) (rb.sp - 256#64) (cleanupVtableAddr pl) (pl.atomAddr rtCleanupClosureAtom.id)
    (dfracHalf dqLse) dqCleanupVtab lseFlag (96 + Nat.max dropGlueStack 304) _ _
    hlk.sym_once_call hlk.sym_cas4_acq hlk.sym_swp4_rel
    (by dsimp [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (by dsimp [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (by dsimp [ctxFull, langStartCleanupCodeCtx]; sep_frame) hlk.ven_once_60 hlk.ven_once_1f4 hlk.ven_once_124 hfn
  have hcas8_ep := AbiCallOk.mono_ctx (ctx' := ctxFull) (by dsimp [ctxFull, langStartCleanupCodeCtx]; sep_frame)
    (aarch64_cas8_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#64 hlk.sym_cas8_acq)
  refine Reaches.mono_pre (by dsimp only [ctxFull, langStartCleanupCodeCtx, clPre]; generalize altStackTotalPgLen auxPairs = pgLen; sep_frame)
    (Reaches.mono_post ?_ (lang_start_cleanup_reaches onExit pl ctxFull rb rbM stackTail (96 + Nat.max dropGlueStack 304)
      tp (pl.atomAddr rtCleanupClosureAtom.id) dqLse dqCleanupVtab lseFlag clPre clPost rest
      hsp_al hsp_cap (by omega) hlk.cleanup_align hlk.unix_align hlk.unix_bound hrbM_sp hrbM_fp hrbM_simd
      honce (AbiCallOk.mono_ctx hsub herrno) hcas8_ep hlk.ven_ls_560 hlk.ven_ls_3a8 hlk.ven_ls_3c0))
  intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
  dsimp only [ctxFull, langStartCleanupCodeCtx, clPost, dropActiveCorePost]
  generalize altStackTotalPgLen auxPairs = pgLen; sep_frame

end VerifiedLibraries.RustStd

end
