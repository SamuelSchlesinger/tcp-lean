/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeUnmapBase

/-! # All-Free Unlink, Head Activation & Counter Update (`NontrivialFreeUnmap`) -/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 4. All-Free Unlink, Head Activation & Counter Update (`+0x68 .. +0x1dc`, `+0x258 .. +0x2d8`, `+0x4a8 .. +0x4ac`) -/

/-- FVar-abstracted `.rodata` load of `malloc_size_classesAtom` at `+0x94 .. +0xb4` (`-> +0xe4` or `+0xb8`). -/
private theorem step_rodata_sc_94 {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {sc : Nat} {u16 : BitVec 16} {flags : BitVec 64} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl) (hcs : NontrivialFreeCalleeSaved rb0 rb)
    (hsc : sc < 48) (hx0 : rb.x0 = BitVec.ofNat 64 sc) (hx5 : rb.x5 = flags)
    (h_e4 : ∀ rb' : MachineRegs, NontrivialFreeCalleeSaved rb0 rb' → rb'.x0 = BitVec.ofNat 64 sc → rb'.x8 = BitVec.ofNat 64 sc →
      rb'.x1 = rb.x1 → rb'.x3 = rb.x3 → rb'.x4 = rb.x4 → rb'.x6 = rb.x6 → rb'.x19 = rb.x19 →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0xe4#64) (ctx ∗ regsOwn rb' ∗ F) post)
    (h_b8 : ∀ rb' : MachineRegs, NontrivialFreeCalleeSaved rb0 rb' → rb'.x0 = BitVec.ofNat 64 sc → rb'.x8 = BitVec.ofNat 64 sc →
      rb'.x1 = rb.x1 → rb'.x3 = rb.x3 → rb'.x4 = rb.x4 → rb'.x6 = rb.x6 → rb'.x19 = rb.x19 →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0xb8#64) (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x94#64)
      (ctx ∗ regsOwn rb ∗ ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * sc)) .discarded u16 ∗ F) post := by
  refine Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _) (Entails.trans hsc_ro (roDataAtomLoaded_bounds malloc_size_classesAtom pl))) fun ⟨hsc_al0, hsc_bnd0⟩ => ?_
  let scAddr := pl.atomAddr malloc_size_classesAtom.id
  have hand : BitVec.ofNat 64 sc &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = BitVec.ofNat 64 sc :=
    (show ∀ k : Fin 48, BitVec.ofNat 64 k.val &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = BitVec.ofNat 64 k.val by decide) ⟨sc, hsc⟩
  have haddr : scAddr + BitVec.ofNat 64 (2 * sc) = scAddr + BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc)) <<< 1 := by
    rw [(show ∀ k : Fin 48, BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val)) <<< 1 = BitVec.ofNat 64 (2 * k.val) by decide) ⟨sc, hsc⟩]
  have hal_sc : (scAddr + BitVec.ofNat 64 (2 * sc)).toNat % 2 = 0 ∧ (scAddr + BitVec.ofNat 64 (2 * sc)).toNat + 2 ≤ 2 ^ 64 := by
    have hpow : 2 ^ 48 < 2 ^ 64 := by decide
    have hdvd2 : 2 ∣ Nat.max malloc_size_classesAtom.align 1 := by decide
    have hsc_al2 : scAddr.toNat % 2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd2 (Nat.dvd_of_mod_eq_zero hsc_al0))
    have hsz : malloc_size_classesAtom.size = 96 := by decide
    have hsc_bnd1 : scAddr.toNat + 96 ≤ 2 ^ 48 := by rw [← hsz]; exact hsc_bnd0
    have ht : (scAddr + BitVec.ofNat 64 (2 * sc)).toNat = scAddr.toNat + 2 * sc := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨by rw [ht]; omega, by rw [ht]; omega⟩
  rw [haddr] at hal_sc
  rw [haddr, show rb = { etaRegs rb with x0 := BitVec.ofNat 64 sc, x5 := flags } by
    dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx0, hx5, AtomSep.SimdRegs.eta_eq rb.simd]]
  have hb31 : BitVec.getLsbD (BitVec.ofNat 64 sc) 31 = false :=
    (show ∀ k : Fin 48, BitVec.getLsbD (BitVec.ofNat 64 k.val) 31 = false by decide) ⟨sc, hsc⟩
  have hx8_simp : BitVec.ofNat 64 sc &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      0#64 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = BitVec.ofNat 64 sc := by
    rw [hand]; ext i hi; simp
  sym_step; rw [hpl.sym_size_classes]; sym_steps 3
  rw [hx8_simp]; unfold ptsToU16; sym_steps 3
  sym_branch hbr
  · refine reaches_with_regs_u ?_; intro rb1
    exact Reaches.mono_pre (by sep_frame) (h_e4 rb1 (cs_eta hcs) rfl rfl rfl rfl rfl rfl rfl)
  · refine reaches_with_regs_u ?_; intro rb1
    exact Reaches.mono_pre (by sep_frame) (h_b8 rb1 (cs_eta hcs) rfl rfl rfl rfl rfl rfl rfl)

private def usageFrameSep (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState) (sc physBudget slotsBudget : Nat) : SepProp :=
  let c := pl.atomAddr malloc_contextAtom.id
  mallocCtxHeadSep c st ∗ ptsToU32 (c + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗ mallocCtxMidSep c st ∗
  mallocCtxActiveSep c st ∗ mallocCtxUsageRestSep c st sc ∗ mallocCtxUnmapSep c st ∗ mallocCtxBouncesSep c st ∗
  ptsTo (c + 0x390#64) .full [st.seq] ∗ mallocCtxTailSepAt vg c st physBudget slotsBudget
private theorem allocMetaStateSep_eq_usage {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState) {sc : Nat} (hsc : sc < 48) (physBudget slotsBudget : Nat) :
    allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x1d0 + 8 * sc)) .full (st.usageByClass.getD sc 0#64) ∗
        usageFrameSep vg pl st sc physBudget slotsBudget) := by
  rw [allocMetaStateSep_eq_slotFields, mallocCtxUsageSep_extract _ st hsc]; unfold usageFrameSep; dsimp only; generalize pl.atomAddr malloc_contextAtom.id = c; sep_perm
private theorem usageFrameSep_set {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState) {sc : Nat} (_hlen : st.usageByClass.length = 48)
    (v : BitVec 64) (physBudget slotsBudget : Nat) :
    usageFrameSep vg pl { st with usageByClass := st.usageByClass.set sc v } sc physBudget slotsBudget = usageFrameSep vg pl st sc physBudget slotsBudget := by
  let st' : Pure.MallocngState := { st with usageByClass := st.usageByClass.set sc v }; unfold usageFrameSep; dsimp only
  rw [mallocCtxHeadSep_congr _ (st := st') (st' := st) rfl rfl, mallocCtxMidSep_congr _ (st := st') (st' := st) rfl rfl rfl rfl rfl rfl rfl rfl,
      mallocCtxActiveSep_congr _ (st := st') (st' := st) rfl rfl,
      mallocCtxUsageRestSep_congr _ (st := st') (st' := st) (fun i hne => by simp [st', List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]),
      mallocCtxUnmapSep_congr _ (st := st') (st' := st) rfl, mallocCtxBouncesSep_congr _ (st := st') (st' := st) rfl,
      mallocCtxTailSep_congr _ (st := st') (st' := st) rfl rfl rfl rfl rfl rfl rfl rfl]
attribute [irreducible] usageFrameSep

private theorem step_c0_x20 {onExit : ProcessOutcome → Prop} {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hcont : Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0xc4#64)
      (ctx ∗ regsOwn { rb with x20 := pl.atomAddr malloc_contextAtom.id } ∗ R) post) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0xc0#64) (ctx ∗ regsOwn rb ∗ R) post := by
  let base := pl.atomAddr nontrivial_freeAtom.id
  have hdup : (ctx ∗ regsOwn rb ∗ R) ⊢ (CodeAtomLoaded nontrivial_freeAtom pl ∗ (ctx ∗ regsOwn rb ∗ R)) :=
    extract_pers (Entails.trans (sepConj_elim_left ctx _) hcode)
  have hunp : (CodeAtomLoaded nontrivial_freeAtom pl ∗ (ctx ∗ regsOwn rb ∗ R)) ⊢
      ∃ₛ s, ⌜codeAtomRealizesSlice nontrivial_freeAtom pl s = true⌝ ∗ ((codeAt base s ∗ ctx) ∗ regsOwn rb ∗ R) := by
    unfold CodeAtomLoaded; rw [sepExists_sepConj_left]; refine sepExists_mono fun s => ?_; dsimp only [base]; sep_frame
  refine Reaches.mono_pre (Entails.trans hdup hunp) (Reaches.exists_left fun slice => Reaches.pure_left fun hreal => ?_)
  have hb := codeAtomRealizesSlice_bounds hreal
  have hextr := codeAtomRealizesSlice_adrpAdd hreal
    (by decide : relaxableAdrpAddAt nontrivial_freeAtom 188 =
      some (20#32, { offset := 188, kind := .adrpHi21, target := .sym "__malloc_context" false, addend := 0 }))
  dsimp only at hextr
  rcases hextr with ⟨_, hoff_bnd8, ⟨_, _, hwElf1⟩ | ⟨hrange, _, hwElf1⟩⟩
  all_goals
    have hal4 : (base + 0xc0#64).toNat % 4 = 0 := atomOffset_align4 hb.2.2.1 (by decide : 192 % 4 = 0) (by decide)
    have hpc4 : (base + BitVec.ofNat 64 188) + 4#64 = base + 0xc0#64 := by rw [BitVec.add_assoc]; rfl
    have hpc8 : (base + 0xc0#64) + 4#64 = base + 0xc4#64 := by rw [BitVec.add_assoc]; rfl
    have ht_eq : pl.resolveTarget (.sym "__malloc_context" false) 0 = pl.atomAddr malloc_contextAtom.id := by
      simp [LinkPlacement.resolveTarget, hpl.sym_malloc_context]
    have hcode1 : (codeAt base slice ∗ ctx) ⊢ codeAt (base + 0xc0#64) (leBytes32 (Arm64.word32OfBytesLE slice (188 + 4))) := by
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)]
      exact Entails.trans (sepConj_elim_left _ ctx) (codeAt_subslice (by omega) (by omega))
    rw [hwElf1] at hcode1
  · rcases decode_addLo12Word_eval (pc := base + 0xc0#64)
        (target := pl.resolveTarget (.sym "__malloc_context" false) 0) rb
        (by decide : Arm64.word32OfBytesLE nontrivial_freeAtom.bytes (188 + 4) &&& 0xffc00000#32 = 0x91000000#32) with
      ⟨inst1, hdec1, hev1⟩
    have hsum_ctx : Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) + (pl.atomAddr malloc_contextAtom.id &&& 4095#64) = pl.atomAddr malloc_contextAtom.id :=
      AtomSep.Pure.pageOf_add_lo12Of _
    rw [show Reg.fromSPBits ((Arm64.word32OfBytesLE nontrivial_freeAtom.bytes (188 + 4)).extractLsb' 0 5) = .gpr 20#5 by decide,
        show Reg.fromSPBits ((Arm64.word32OfBytesLE nontrivial_freeAtom.bytes (188 + 4)).extractLsb' 5 5) = .gpr 20#5 by decide,
        ht_eq, show rb.readReg64 (.gpr 20#5) = rb.x20 from rfl, hx20, hsum_ctx, hpc8] at hev1
    exact Reaches.step_pure_in_ctx hcode1 hal4 hdec1 hev1 (Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ ctx)) hcont)
  · rw [hpc4] at hrange hwElf1 hcode1
    rcases decode_adrWord_eval rb (by decide : adrTemplate 20#32 &&& 0x9f000000#32 = 0x10000000#32) hrange with ⟨inst1, hdec1, hev1⟩
    rw [show Reg.fromZRBits ((adrTemplate 20#32).extractLsb' 0 5) = .gpr 20#5 by decide, ht_eq, hpc8] at hev1
    exact Reaches.step_pure_in_ctx hcode1 hal4 hdec1 hev1 (Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ ctx)) hcont)

private theorem step_usage_dec_c0 {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {st : Pure.MallocngState} {sc lastIdx physBudget slotsBudget : Nat} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl) (hcs : NontrivialFreeCalleeSaved rb0 rb)
    (hsc : sc < 48) (hlast : lastIdx < 32) (hul : st.usageByClass.length = 48)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id)) (hx8 : rb.x8 = BitVec.ofNat 64 sc) (hx6 : rb.x6 = BitVec.ofNat 64 lastIdx)
    (hcont : ∀ rb' : MachineRegs, NontrivialFreeCalleeSaved rb0 rb' → rb'.x0 = rb.x0 → rb'.x19 = rb.x19 →
      let u' := st.usageByClass.set sc (st.usageByClass.getD sc 0#64 - BitVec.ofNat 64 (lastIdx + 1))
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x1d4#64)
        (ctx ∗ regsOwn rb' ∗ allocMetaStateSepAt vg pl { st with usageByClass := u' } physBudget slotsBudget ∗ F) post) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0xc0#64)
      (ctx ∗ regsOwn rb ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ F) post := by
  refine step_c0_x20 hpl hcode hx20 ?_
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  have hu_addr : ctxAddr + (BitVec.ofNat 64 sc + 0x3a#64) <<< 3 = ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc) := by
    rw [(show ∀ k : Fin 48, (BitVec.ofNat 64 k.val + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * k.val) by decide) ⟨sc, hsc⟩]
  have hu_al : (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)).toNat % 8 = 0 ∧ (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)).toNat + 8 ≤ 2 ^ 64 :=
    ⟨ctxAddr_off_align8 (0x1d0 + 8 * sc) hpl.ctx_align hpl.ctx_bound (by omega) (by omega), ctxAddr_off_bound (0x1d0 + 8 * sc) 8 hpl.ctx_bound (by omega)⟩
  rw [← hu_addr] at hu_al
  have hsub_eq : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 lastIdx) + BitVec.truncate 32 1#64) = BitVec.ofNat 64 (lastIdx + 1) :=
    (show ∀ k : Fin 32, BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val) + BitVec.truncate 32 1#64) = BitVec.ofNat 64 (k.val + 1) by decide) ⟨lastIdx, hlast⟩
  have hrb_eq : ({ rb with x20 := pl.atomAddr malloc_contextAtom.id } : MachineRegs) =
      { etaRegs rb with x6 := BitVec.ofNat 64 lastIdx, x8 := BitVec.ofNat 64 sc, x20 := ctxAddr } := by
    cases rb; cases ‹SimdRegs›; dsimp only [etaRegs, ctxAddr] at hx6 hx8 ⊢; subst hx6 hx8; rfl
  rw [allocMetaStateSep_eq_usage pl st hsc, ← hu_addr, hrb_eq]
  sym_steps 6
  have hsc_u : sc < st.usageByClass.length := by omega
  refine reaches_with_regs_u ?_; intro rb1
  refine Reaches.mono_pre ?_ (hcont rb1 (cs_eta hcs) rfl rfl)
  let u' := st.usageByClass.set sc (st.usageByClass.getD sc 0#64 - BitVec.ofNat 64 (lastIdx + 1))
  rw [allocMetaStateSep_eq_usage pl { st with usageByClass := u' } hsc, usageFrameSep_set pl st hul, hu_addr,
      show u'.getD sc 0#64 = st.usageByClass.getD sc 0#64 - BitVec.ofNat 64 (lastIdx + 1) by
        simp [u', List.getD_eq_getElem?_getD, List.getElem?_set_self hsc_u], hsub_eq]; sep_frame

private theorem step_act_llsc_2ac {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 : MachineRegs} {mAddr : BitVec 64} {fm fm' : BitVec 32} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl) (hm28_al : (mAddr + 28#64).toNat % 4 = 0) (_hm28_bnd : (mAddr + 28#64).toNat + 4 ≤ 2 ^ 64) :
    ∀ (k : Nat) (rb : MachineRegs), NontrivialFreeCalleeSaved rb0 rb → rb.x2 = mAddr + 28#64 → rb.x3 = fm.zeroExtend 64 → rb.x1 = fm'.zeroExtend 64 →
      (∀ rb' : MachineRegs, NontrivialFreeCalleeSaved rb0 rb' → rb'.x3 = fm.zeroExtend 64 → rb'.x4 = rb.x4 → rb'.x6 = rb.x6 → rb'.x19 = rb.x19 → rb'.x20 = rb.x20 →
        Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x2c0#64) (ctx ∗ regsOwn rb' ∗ ptsToU32 (mAddr + 28#64) .full fm' ∗ F) post) →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x2ac#64) (ctx ∗ regsOwn rb ∗ ptsToU32 (mAddr + 28#64) .full fm ∗ exclFuel k ∗ F) post := by
  intro k rb hcs hx2 hx3 hx1 hcont
  induction k generalizing rb with
  | zero =>
    rw [show rb = { etaRegs rb with x1 := fm'.zeroExtend 64, x2 := mAddr + 28#64, x3 := fm.zeroExtend 64 } by
      dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx1, hx2, hx3, AtomSep.SimdRegs.eta_eq rb.simd]]
    unfold ptsToU32; sym_steps 3; sym_stxr hk
    · sym_step; refine reaches_with_regs_u ?_; intro rb1
      exact Reaches.mono_pre (by unfold ptsToU32; sep_frame) (hcont rb1 (cs_eta hcs) rfl rfl rfl rfl rfl)
    · omega
  | succ k ih =>
    rw [show rb = { etaRegs rb with x1 := fm'.zeroExtend 64, x2 := mAddr + 28#64, x3 := fm.zeroExtend 64 } by
      dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx1, hx2, hx3, AtomSep.SimdRegs.eta_eq rb.simd]]
    unfold ptsToU32; sym_steps 3; sym_stxr _hk
    · sym_step; refine reaches_with_regs_u ?_; intro rb1
      exact Reaches.mono_pre (by unfold ptsToU32; sep_frame) (hcont rb1 (cs_eta hcs) rfl rfl rfl rfl rfl)
    · sym_step; refine reaches_with_regs_u ?_; intro rb1
      exact Reaches.mono_pre (by unfold ptsToU32; simp only [Nat.add_sub_cancel]; sep_frame)
        (ih rb1 (cs_eta hcs) rfl rfl rfl fun rb' hcs' h3' h4' h6' h19' h20' => hcont rb' hcs' h3' h4' h6' h19' h20')

private theorem step_activate_264 {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {st0 : Pure.MallocngState} {sc physBudget slotsBudget : Nat} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl) (hcs : NontrivialFreeCalleeSaved rb0 rb)
    (hsc : sc < 48) (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)) (hx8 : rb.x8 = BitVec.ofNat 64 sc)
    (hact_cases : activeHeadMetaAddr st0 sc = 0#64 ∨
      ∃ (hPos : Nat) (hhPos : hPos < st0.groups.length),
        let hg := st0.groups[hPos]'hhPos
        activeHeadMetaAddr st0 sc = hg.metaAddr ∧ hg.availMask = 0#32 ∧ hg.activeIdx < 32 ∧
        hg.metaAddr ≠ 0#64 ∧ hg.metaAddr.toNat % 8 = 0 ∧ hg.metaAddr.toNat + 40 ≤ USER_VA_LIMIT ∧ (hg.groupAddr + 8#64).toNat + 1 ≤ 2 ^ 64)
    (hcont_none : activeHeadMetaAddr st0 sc = 0#64 → ∀ rb' : MachineRegs, NontrivialFreeCalleeSaved rb0 rb' →
      rb'.x19 = rb.x19 → rb'.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x1c4#64)
        (ctx ∗ regsOwn rb' ∗ allocMetaStateSepAt vg pl st0 physBudget slotsBudget ∗ sepList (groupSepAt vg) st0.groups ∗ F) post)
    (hcont_some : ∀ (hPos : Nat) (hhPos : hPos < st0.groups.length) (rb' : MachineRegs),
      activeHeadMetaAddr st0 sc = (st0.groups[hPos]'hhPos).metaAddr → (st0.groups[hPos]'hhPos).availMask = 0#32 →
      NontrivialFreeCalleeSaved rb0 rb' → rb'.x19 = rb.x19 → rb'.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) →
      let st1 := Pure.activateHeadGroupState st0 hPos (st0.groups[hPos]'hhPos).activeIdx
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x1c4#64)
        (ctx ∗ regsOwn rb' ∗ allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗ sepList (groupSepAt vg) st1.groups ∗ F) post) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x264#64)
      (ctx ∗ regsOwn rb ∗ allocMetaStateSepAt vg pl st0 physBudget slotsBudget ∗ sepList (groupSepAt vg) st0.groups ∗ F) post := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl; let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hal_act : (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)).toNat % 8 = 0 ∧ (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)).toNat + 8 ≤ 2 ^ 64 := by
    dsimp only [ctxAddr]; rw [← hmca]
    exact ⟨ctxAddr_off_align8 (0x50 + 8 * sc) hpl.ctx_align hpl.ctx_bound (by omega) (by omega), ctxAddr_off_bound (0x50 + 8 * sc) 8 hpl.ctx_bound (by omega)⟩
  rw [← active_addr_lsl3 ctxAddr hsc] at hal_act
  have hctx_pre : allocMetaStateSepAt vg pl st0 physBudget slotsBudget =
      (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full (activeHeadMetaAddr st0 sc) ∗ mallocCtxNonActiveSepAt vg ctxAddr st0 sc physBudget slotsBudget) := by
    rw [allocMetaStateSepAt_eq_active_split pl st0 hsc physBudget slotsBudget, ← active_addr_lsl3 ctxAddr hsc]
  rw [hctx_pre, show rb = { etaRegs rb with x8 := BitVec.ofNat 64 sc, x20 := Arm64.Obj.pageOf ctxAddr } by
    dsimp only [etaRegs, ctxAddr]; conv => lhs; rw [MachineRegs.eta_eq rb, hx8, hx20, AtomSep.SimdRegs.eta_eq rb.simd]]
  sym_steps 2; rw [hpl.sym_malloc_context, hmca, add_pageOf_lo12Of]; sym_step
  rcases hact_cases with hact0 | ⟨hPos, hhPos, hact_eq, hav0, hna, hm_ne, hm_al, hm_lim, hg8_bnd⟩
  · rw [hact0]; sym_step; refine reaches_with_regs_u ?_; intro rb1
    exact Reaches.mono_pre (by rw [hctx_pre, hact0]; sep_frame) (hcont_none hact0 rb1 (cs_eta hcs) rfl rfl)
  · let hg := st0.groups[hPos]'hhPos
    change activeHeadMetaAddr st0 sc = hg.metaAddr at hact_eq
    change hg.availMask = 0#32 at hav0; change hg.activeIdx < 32 at hna
    change hg.metaAddr ≠ 0#64 at hm_ne; change hg.metaAddr.toNat % 8 = 0 at hm_al
    change hg.metaAddr.toNat + 40 ≤ USER_VA_LIMIT at hm_lim; change (hg.groupAddr + 8#64).toNat + 1 ≤ 2 ^ 64 at hg8_bnd
    obtain ⟨_, _, _, _, hm28_al, hm28_bnd⟩ := metaAddr_off_bounds hm_al hm_lim
    obtain ⟨⟨hm16_al1, hm16_b16⟩, _⟩ := meta_off16_32_align hm_al hm_lim
    have hm16_al : (hg.metaAddr + 16#64).toNat % 8 = 0 ∧ (hg.metaAddr + 16#64).toNat + 8 ≤ 2 ^ 64 := ⟨hm16_al1, by omega⟩
    have hm24_al : (hg.metaAddr + 24#64).toNat % 4 = 0 ∧ (hg.metaAddr + 24#64).toNat + 4 ≤ 2 ^ 64 := by
      have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
      have ht : (hg.metaAddr + 24#64).toNat = hg.metaAddr.toNat + 24 := by
        rw [BitVec.toNat_add]; change (hg.metaAddr.toNat + 24) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
      exact ⟨by rw [ht]; omega, by rw [ht]; omega⟩
    obtain ⟨hsp_get, hsp_set⟩ := sepList_pos_split (groupSepAt vg) st0.groups hhPos
      { hg with activeIdx := hg.activeIdx, availMask := Pure.fullSlotMask32 hg.activeIdx &&& hg.freedMask,
                freedMask := hg.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 hg.activeIdx)) }
    rw [hact_eq, hsp_get]; dsimp only [hg]
    sym_branch hz4
    · exact absurd (eq_of_beq (by simpa using hz4)) hm_ne
    · rw [groupSepAt_eq_act hg, hav0]
      refine reaches_with_regs_u ?_; intro rb_nz
      refine Reaches.mono_pre (P' := (∃ₛ activeByte : BitVec 8, ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (hg.activeIdx % 32)⌝ ∗
          (ctx ∗ regsOwn rb_nz ∗ ptsToU64 (hg.metaAddr + 16#64) .full hg.groupAddr ∗ ptsToU32 (hg.metaAddr + 24#64) .full 0#32 ∗
            ptsToU32 (hg.metaAddr + 28#64) .full hg.freedMask ∗ ptsTo (hg.groupAddr + 8#64) .full [activeByte] ∗
            (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full hg.metaAddr ∗ mallocCtxNonActiveSepAt vg ctxAddr st0 sc physBudget slotsBudget ∗
              ptsToU64 hg.metaAddr .full hg.prevMeta ∗ ptsToU64 (hg.metaAddr + 8#64) .full hg.nextMeta ∗
              ptsToU64 (hg.metaAddr + 32#64) .full (Pure.packMetaFlags hg.lastIdx hg.freeable hg.sc hg.mapPages) ∗
              groupSepActRestAt vg hg ∗ sepList (groupSepAt vg) (Pure.eraseAt st0.groups hPos) ∗ F))))
        (Entails.trans (Q := (∃ₛ activeByte : BitVec 8, ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (hg.activeIdx % 32)⌝ ∗
            ptsTo (hg.groupAddr + 8#64) .full [activeByte]) ∗
            (ctx ∗ regsOwn rb_nz ∗ ptsToU64 (hg.metaAddr + 16#64) .full hg.groupAddr ∗ ptsToU32 (hg.metaAddr + 24#64) .full 0#32 ∗
              ptsToU32 (hg.metaAddr + 28#64) .full hg.freedMask ∗
              (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full hg.metaAddr ∗ mallocCtxNonActiveSepAt vg ctxAddr st0 sc physBudget slotsBudget ∗
                ptsToU64 hg.metaAddr .full hg.prevMeta ∗ ptsToU64 (hg.metaAddr + 8#64) .full hg.nextMeta ∗
                ptsToU64 (hg.metaAddr + 32#64) .full (Pure.packMetaFlags hg.lastIdx hg.freeable hg.sc hg.mapPages) ∗
                groupSepActRestAt vg hg ∗ sepList (groupSepAt vg) (Pure.eraseAt st0.groups hPos) ∗ F)))
          (by sep_frame) (by rw [sepExists_sepConj_left]; refine sepExists_mono fun activeByte => by sep_frame)) ?_
      refine Reaches.exists_left fun activeByte => Reaches.pure_left fun hab => ?_
      dsimp only [rb_nz]
      sym_steps 7
      rw [show BitVec.ofNat 64 (Nat.shiftLeft 1 5 - 1) = 31#64 from rfl, activeByte_ubfx5_eq hna hab]; sym_steps 6
      have hmask_neg : ∀ (k : Fin 32) (fm : BitVec 32),
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 fm &&&
            BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - BitVec.truncate 32 2#64 <<< ((BitVec.truncate 32 (BitVec.ofNat 64 k.val)).toNat % 32)))) =
          (fm &&& (0#32 - (2#32 <<< BitVec.ofNat 32 k.val))).zeroExtend 64 := by
        intro k fm
        have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 fm &&&
            BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - BitVec.truncate 32 2#64 <<< ((BitVec.truncate 32 (BitVec.ofNat 64 k.val)).toNat % 32))) =
            fm &&& (BitVec.truncate 32 0#64 - BitVec.truncate 32 2#64 <<< ((BitVec.truncate 32 (BitVec.ofNat 64 k.val)).toNat % 32)) := by
          ext i hi; simp
        rw [htr]; congr 2; clear fm htr; revert k; decide
      have hmask_full : ∀ k : Fin 32,
          BitVec.truncate 32 2#64 <<< ((BitVec.truncate 32 (BitVec.ofNat 64 k.val)).toNat % 32) - BitVec.truncate 32 1#64 =
          Pure.fullSlotMask32 k.val := by decide
      refine reaches_with_regs_u ?_; intro rb_ll; refine Reaches.intro_exclFuel fun k => ?_
      let fm' := hg.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 hg.activeIdx))
      let av' := Pure.fullSlotMask32 hg.activeIdx &&& hg.freedMask
      have hll : Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x2ac#64)
          (ctx ∗ regsOwn rb_ll ∗ ptsToU32 (hg.metaAddr + 28#64) .full hg.freedMask ∗ exclFuel k ∗
            (ptsToU64 (hg.metaAddr + 16#64) .full hg.groupAddr ∗ ptsToU32 (hg.metaAddr + 24#64) .full 0#32 ∗
              ptsTo (hg.groupAddr + 8#64) .full [activeByte] ∗
              (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full hg.metaAddr ∗ mallocCtxNonActiveSepAt vg ctxAddr st0 sc physBudget slotsBudget ∗
                ptsToU64 hg.metaAddr .full hg.prevMeta ∗ ptsToU64 (hg.metaAddr + 8#64) .full hg.nextMeta ∗
                ptsToU64 (hg.metaAddr + 32#64) .full (Pure.packMetaFlags hg.lastIdx hg.freeable hg.sc hg.mapPages) ∗
                groupSepActRestAt vg hg ∗ sepList (groupSepAt vg) (Pure.eraseAt st0.groups hPos) ∗ F))) post := by
        refine step_act_llsc_2ac (fm := hg.freedMask) (fm' := fm') hcode hm28_al hm28_bnd k rb_ll
          (cs_eta hcs) rfl rfl (by dsimp only [rb_ll, etaRegs, fm']; exact hmask_neg ⟨hg.activeIdx, hna⟩ hg.freedMask)
          fun rb_sc hcs_sc hx3_sc hx4_sc hx6_sc hx19_sc hx20_sc => ?_
        have hx4_eq : rb_sc.x4 = hg.metaAddr := hx4_sc
        have hx19_eq : rb_sc.x19 = rb.x19 := hx19_sc
        have hx20_eq : rb_sc.x20 = Arm64.Obj.pageOf ctxAddr := hx20_sc
        have hx6_eq : rb_sc.x6 = (Pure.fullSlotMask32 hg.activeIdx).zeroExtend 64 := by
          rw [hx6_sc]; dsimp only [rb_ll, etaRegs]; rw [hmask_full ⟨hg.activeIdx, hna⟩]
        rw [show rb_sc = { etaRegs rb_sc with x3 := hg.freedMask.zeroExtend 64, x4 := hg.metaAddr, x6 := (Pure.fullSlotMask32 hg.activeIdx).zeroExtend 64, x19 := rb.x19, x20 := Arm64.Obj.pageOf ctxAddr } by
          dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb_sc, hx3_sc, hx4_eq, hx6_eq, hx19_eq, hx20_eq, AtomSep.SimdRegs.eta_eq rb_sc.simd]]
        unfold ptsToU32; sym_steps 3
        have htr_av : ptsTo (hg.metaAddr + 24#64) .full (leBytes32 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (Pure.fullSlotMask32 hg.activeIdx) &&& BitVec.zeroExtend 64 hg.freedMask))) =
            ptsToU32 (hg.metaAddr + 24#64) .full av' := by
          unfold ptsToU32; congr 2; dsimp only [av']; ext i hi; simp
        have htr_fm : ptsTo (hg.metaAddr + 28#64) .full (leBytes32 fm') = ptsToU32 (hg.metaAddr + 28#64) .full fm' := rfl
        rw [htr_av, htr_fm]; refine reaches_with_regs_u ?_; intro rb_end
        refine Reaches.mono_pre ?_ (hcont_some hPos hhPos rb_end hact_eq hav0 (cs_eta hcs_sc) rfl rfl)
        let hg' : Pure.GroupDesc := { hg with activeIdx := hg.activeIdx, availMask := av', freedMask := fm' }
        have hst1_eq : Pure.activateHeadGroupState st0 hPos hg.activeIdx = { st0 with groups := st0.groups.set hPos hg' } := by
          simp [Pure.activateHeadGroupState, List.getElem?_eq_getElem hhPos, hg, hg', av', fm']
        rw [hst1_eq, ← allocMetaStateSepAt_set_group pl st0 hPos hg' hhPos rfl rfl physBudget slotsBudget, hctx_pre, hact_eq, ← hsp_set,
            groupSepAt_eq_act hg', groupSepActRestAt_activate hg hg.activeIdx av' fm']
        dsimp only [hg']
        have h_ex : ptsTo (hg.groupAddr + 8#64) .full [activeByte] ⊢
            ∃ₛ b, ⌜b &&& 0x1f#8 = BitVec.ofNat 8 (hg.activeIdx % 32)⌝ ∗ ptsTo (hg.groupAddr + 8#64) .full [b] :=
          Entails.trans (pure_sepConj_intro_left hab Entails.rfl)
            (sepExists_intro (fun b => ⌜b &&& 0x1f#8 = BitVec.ofNat 8 (hg.activeIdx % 32)⌝ ∗ ptsTo (hg.groupAddr + 8#64) .full [b]) activeByte)
        exact Entails.trans (Q := ptsTo (hg.groupAddr + 8#64) .full [activeByte] ∗
            (ctx ∗ regsOwn rb_end ∗ (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full hg.metaAddr ∗ mallocCtxNonActiveSepAt vg ctxAddr st0 sc physBudget slotsBudget) ∗
              ptsToU64 hg.metaAddr .full hg.prevMeta ∗ ptsToU64 (hg.metaAddr + 8#64) .full hg.nextMeta ∗ ptsToU64 (hg.metaAddr + 16#64) .full hg.groupAddr ∗
              ptsToU32 (hg.metaAddr + 24#64) .full av' ∗ ptsToU32 (hg.metaAddr + 28#64) .full fm' ∗
              ptsToU64 (hg.metaAddr + 32#64) .full (Pure.packMetaFlags hg.lastIdx hg.freeable hg.sc hg.mapPages) ∗
              groupSepActRestAt vg hg ∗ sepList (groupSepAt vg) (Pure.eraseAt st0.groups hPos) ∗ F))
          (by sep_frame) (Entails.trans (sepConj_mono h_ex Entails.rfl) (by sep_frame))
      exact Reaches.mono_pre (by sep_frame) hll

end VerifiedLibraries.Mallocng
end
