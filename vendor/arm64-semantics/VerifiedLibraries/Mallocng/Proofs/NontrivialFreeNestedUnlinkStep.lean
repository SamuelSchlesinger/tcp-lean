/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedFinalize

/-! # Stride Check, Head Activation & Post-Unlink Step Helpers (`NontrivialFreeNestedUnlinkStep`) -/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Sub-Word Exposure, `.rodata` Stride Check & `usage_by_class[sc]` Decrement -/

theorem ptsToU64_lo8_lo16_eq (addr : BitVec 64) (w : BitVec 64) :
    ptsToU64 addr .full w =
      (ptsTo addr .full [BitVec.truncate 8 w] ∗
       ptsTo (addr + 1#64) .full ((leBytes64 w).drop 1)) ∧
    ptsToU64 addr .full w =
      (ptsToU16 addr .full (BitVec.truncate 16 w) ∗
       ptsTo (addr + 2#64) .full ((leBytes64 w).drop 2)) := by
  have hb0 : w.extractLsb' 0 8 = BitVec.truncate 8 w := by ext i hi; simp
  have hb01 : [w.extractLsb' 0 8, w.extractLsb' 8 8] = leBytes16 (BitVec.truncate 16 w) := by
    unfold leBytes16; congr 1
    · ext i hi; simp [show i < 16 by omega]
    · congr 1; ext i hi; simp; omega
  refine ⟨?_, ?_⟩
  · unfold ptsToU64
    have htk : leBytes64 w = [BitVec.truncate 8 w] ++ (leBytes64 w).drop 1 := by
      unfold leBytes64; simp [hb0]
    conv => lhs; rw [htk]
    exact ptsTo_append (by simp [leBytes64])
  · unfold ptsToU64 ptsToU16
    have htk : leBytes64 w = leBytes16 (BitVec.truncate 16 w) ++ (leBytes64 w).drop 2 := by
      rw [← hb01]; unfold leBytes64; rfl
    conv => lhs; rw [htk]
    rw [ptsTo_append (by simp [leBytes16, leBytes64])]
    unfold leBytes16; rfl

/-- `.rodata` load of `malloc_size_classesAtom` at `+0x94 .. +0xb4` (`-> +0xe4` with
    `Pure.sizeClassStride sc ≤ mapPages * 4096 - 16`, or `-> +0xb8`). -/
theorem step_rodata_sc_94 {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {sc mapPages : Nat} {flags : BitVec 64} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl) (hcs : NontrivialFreeCalleeSaved rb0 rb)
    (hsc : sc < 48) (hmp_pos : 0 < mapPages) (hmp_lim : mapPages * 4096 ≤ USER_VA_LIMIT)
    (hflags_hi : flags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (mapPages * 4096))
    (hx0 : rb.x0 = BitVec.ofNat 64 sc) (hx5 : rb.x5 = flags)
    (h_e4 : Pure.sizeClassStride sc ≤ mapPages * 4096 - 16 →
      ∀ rb1 : MachineRegs, NontrivialFreeCalleeSaved rb0 rb1 → rb1.x0 = BitVec.ofNat 64 sc → rb1.x8 = BitVec.ofNat 64 sc →
        rb1.x1 = rb.x1 → rb1.x3 = rb.x3 → rb1.x4 = rb.x4 → rb1.x6 = rb.x6 → rb1.x19 = rb.x19 →
        Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0xe4#64) (ctx ∗ regsOwn rb1 ∗ F) post)
    (h_b8 : ∀ rb1 : MachineRegs, NontrivialFreeCalleeSaved rb0 rb1 → rb1.x0 = BitVec.ofNat 64 sc → rb1.x8 = BitVec.ofNat 64 sc →
      rb1.x1 = rb.x1 → rb1.x3 = rb.x3 → rb1.x4 = rb.x4 → rb1.x6 = rb.x6 → rb1.x19 = rb.x19 →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0xb8#64) (ctx ∗ regsOwn rb1 ∗ F) post) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x94#64) (ctx ∗ regsOwn rb ∗ F) post := by
  have hdup : (ctx ∗ regsOwn rb ∗ F) ⊢
      (ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * sc)) .discarded
        (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) ∗ (ctx ∗ regsOwn rb ∗ F)) :=
    extract_pers (Entails.trans (sepConj_elim_left ctx _) (Entails.trans hsc_ro (roData_sizeClass_u16 hsc)))
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗
      ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * sc)) .discarded
        (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) ∗ F)
    (Entails.trans hdup (by sep_frame)) ?_
  refine Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _) (Entails.trans hsc_ro (roDataAtomLoaded_bounds malloc_size_classesAtom pl))) fun ⟨hsc_al0, hsc_bnd0⟩ => ?_
  let scAddr := pl.atomAddr malloc_size_classesAtom.id
  have hand : BitVec.ofNat 64 sc &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = BitVec.ofNat 64 sc :=
    (show ∀ k : Fin 48, BitVec.ofNat 64 k.val &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = BitVec.ofNat 64 k.val by decide) ⟨sc, hsc⟩
  have haddr : scAddr + BitVec.ofNat 64 (2 * sc) = scAddr + BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc)) <<< 1 := by
    rw [(show ∀ k : Fin 48, BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val)) <<< 1 = BitVec.ofNat 64 (2 * k.val) by decide) ⟨sc, hsc⟩]
  have hpow64 : 2 ^ 48 < 2 ^ 64 := by decide
  have hlim64 : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hal_sc : (scAddr + BitVec.ofNat 64 (2 * sc)).toNat % 2 = 0 ∧ (scAddr + BitVec.ofNat 64 (2 * sc)).toNat + 2 ≤ 2 ^ 64 := by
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
  have hx2_val : BitVec.ofNat 64 (mapPages * 4096) - 16#64 = BitVec.ofNat 64 (mapPages * 4096 - 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le]
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show mapPages * 4096 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show mapPages * 4096 - 16 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]
    · rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show mapPages * 4096 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]; omega
  sym_step; rw [hpl.sym_size_classes]; sym_steps 3
  rw [hx8_simp, hflags_hi, hx2_val]; unfold ptsToU16; sym_steps 3
  sym_branch hbr
  · have hstride_le : Pure.sizeClassStride sc ≤ mapPages * 4096 - 16 := by
      have hubfiz : ∀ k : Fin 48,
          ((BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits k.val)) &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)) <<< 4) =
          BitVec.ofNat 64 (Pure.sizeClassStride k.val) := by decide
      have hsc_bnd := (Pure.sizeClassStride_bounds hsc).2
      have hle_bv := of_decide_eq_true hbr
      rw [hubfiz ⟨sc, hsc⟩, BitVec.le_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show Pure.sizeClassStride sc < 2 ^ 64 by omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show mapPages * 4096 - 16 < 2 ^ 64 by omega)] at hle_bv
      exact hle_bv
    refine reaches_with_regs_u ?_; intro rb1
    exact Reaches.mono_pre (P' := ptsToU16 (scAddr + BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc)) <<< 1) .discarded
        (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) ∗ (ctx ∗ regsOwn rb1 ∗ F))
      (by unfold ptsToU16; sep_frame)
      (Reaches.mono_pre (sepConj_elim_right _ _) (h_e4 hstride_le rb1 (cs_eta hcs) rfl rfl rfl rfl rfl rfl rfl))
  · refine reaches_with_regs_u ?_; intro rb1
    exact Reaches.mono_pre (P' := ptsToU16 (scAddr + BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc)) <<< 1) .discarded
        (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) ∗ (ctx ∗ regsOwn rb1 ∗ F))
      (by unfold ptsToU16; sep_frame)
      (Reaches.mono_pre (sepConj_elim_right _ _) (h_b8 rb1 (cs_eta hcs) rfl rfl rfl rfl rfl rfl rfl))

def usageFrameSepAt (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState) (sc physBudget slotsBudget : Nat) : SepProp :=
  let c := pl.atomAddr malloc_contextAtom.id
  mallocCtxHeadSep c st ∗ ptsToU32 (c + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗ mallocCtxMidSep c st ∗
  mallocCtxActiveSep c st ∗ mallocCtxUsageRestSep c st sc ∗ mallocCtxUnmapSep c st ∗ mallocCtxBouncesSep c st ∗
  ptsTo (c + 0x390#64) .full [st.seq] ∗ mallocCtxTailSepAt vg c st physBudget slotsBudget

abbrev usageFrameSep (pl : LinkPlacement) (st : Pure.MallocngState) (sc physBudget slotsBudget : Nat) : SepProp :=
  usageFrameSepAt .gib64 pl st sc physBudget slotsBudget

theorem allocMetaStateSep_eq_usage {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState) {sc : Nat} (hsc : sc < 48) (physBudget slotsBudget : Nat) :
    allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x1d0 + 8 * sc)) .full (st.usageByClass.getD sc 0#64) ∗
        usageFrameSepAt vg pl st sc physBudget slotsBudget) := by
  rw [allocMetaStateSep_eq_slotFields, mallocCtxUsageSep_extract _ st hsc]; unfold usageFrameSepAt; dsimp only; generalize pl.atomAddr malloc_contextAtom.id = c; sep_perm

private theorem usageFrameSep_set {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState) {sc : Nat} (_hlen : st.usageByClass.length = 48)
    (v : BitVec 64) (physBudget slotsBudget : Nat) :
    usageFrameSepAt vg pl { st with usageByClass := st.usageByClass.set sc v } sc physBudget slotsBudget = usageFrameSepAt vg pl st sc physBudget slotsBudget := by
  let stNew : Pure.MallocngState := { st with usageByClass := st.usageByClass.set sc v }; unfold usageFrameSepAt; dsimp only
  rw [mallocCtxHeadSep_congr _ (st := stNew) (st' := st) rfl rfl, mallocCtxMidSep_congr _ (st := stNew) (st' := st) rfl rfl rfl rfl rfl rfl rfl rfl,
      mallocCtxActiveSep_congr _ (st := stNew) (st' := st) rfl rfl,
      mallocCtxUsageRestSep_congr _ (st := stNew) (st' := st) (fun i hne => by simp [stNew, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]),
      mallocCtxUnmapSep_congr _ (st := stNew) (st' := st) rfl, mallocCtxBouncesSep_congr _ (st := stNew) (st' := st) rfl,
      mallocCtxTailSep_congr _ (st := stNew) (st' := st) rfl rfl rfl rfl rfl rfl rfl rfl]
attribute [irreducible] usageFrameSepAt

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

private theorem step_usage_dec_c4 {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {st : Pure.MallocngState} {sc lastIdx physBudget slotsBudget : Nat} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl) (hcs : NontrivialFreeCalleeSaved rb0 rb)
    (hsc : sc < 48) (hlast : lastIdx < 32) (hul : st.usageByClass.length = 48)
    (hx8 : rb.x8 = BitVec.ofNat 64 sc) (hx6 : rb.x6 = BitVec.ofNat 64 lastIdx)
    (hcont : ∀ rb1 : MachineRegs, NontrivialFreeCalleeSaved rb0 rb1 → rb1.x0 = rb.x0 → rb1.x19 = rb.x19 →
      let uDec := st.usageByClass.set sc (st.usageByClass.getD sc 0#64 - BitVec.ofNat 64 (lastIdx + 1))
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x1d4#64)
        (ctx ∗ regsOwn rb1 ∗ allocMetaStateSepAt vg pl { st with usageByClass := uDec } physBudget slotsBudget ∗ F) post) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0xc4#64)
      (ctx ∗ regsOwn { rb with x20 := pl.atomAddr malloc_contextAtom.id } ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ F) post := by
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
  let uDec := st.usageByClass.set sc (st.usageByClass.getD sc 0#64 - BitVec.ofNat 64 (lastIdx + 1))
  rw [allocMetaStateSep_eq_usage pl { st with usageByClass := uDec } hsc, usageFrameSep_set pl st hul, hu_addr,
      show uDec.getD sc 0#64 = st.usageByClass.getD sc 0#64 - BitVec.ofNat 64 (lastIdx + 1) by
        simp [uDec, List.getD_eq_getElem?_getD, List.getElem?_set_self hsc_u], hsub_eq]; sep_frame

theorem step_usage_dec_c0 {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {st : Pure.MallocngState} {sc lastIdx physBudget slotsBudget : Nat} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl) (hcs : NontrivialFreeCalleeSaved rb0 rb)
    (hsc : sc < 48) (hlast : lastIdx < 32) (hul : st.usageByClass.length = 48)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id)) (hx8 : rb.x8 = BitVec.ofNat 64 sc) (hx6 : rb.x6 = BitVec.ofNat 64 lastIdx)
    (hcont : ∀ rb1 : MachineRegs, NontrivialFreeCalleeSaved rb0 rb1 → rb1.x0 = rb.x0 → rb1.x19 = rb.x19 →
      let uDec := st.usageByClass.set sc (st.usageByClass.getD sc 0#64 - BitVec.ofNat 64 (lastIdx + 1))
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x1d4#64)
        (ctx ∗ regsOwn rb1 ∗ allocMetaStateSepAt vg pl { st with usageByClass := uDec } physBudget slotsBudget ∗ F) post) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0xc0#64)
      (ctx ∗ regsOwn rb ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ F) post :=
  step_c0_x20 hpl hcode hx20 (step_usage_dec_c4 hpl hcode hcs hsc hlast hul hx8 hx6 hcont)

theorem step_usage_dec_bc {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {st : Pure.MallocngState} {sc lastIdx physBudget slotsBudget : Nat} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl) (hcs : NontrivialFreeCalleeSaved rb0 rb)
    (hsc : sc < 48) (hlast : lastIdx < 32) (hul : st.usageByClass.length = 48)
    (hx8 : rb.x8 = BitVec.ofNat 64 sc) (hx6 : rb.x6 = BitVec.ofNat 64 lastIdx)
    (hcont : ∀ rb1 : MachineRegs, NontrivialFreeCalleeSaved rb0 rb1 → rb1.x0 = rb.x0 → rb1.x19 = rb.x19 →
      let uDec := st.usageByClass.set sc (st.usageByClass.getD sc 0#64 - BitVec.ofNat 64 (lastIdx + 1))
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x1d4#64)
        (ctx ∗ regsOwn rb1 ∗ allocMetaStateSepAt vg pl { st with usageByClass := uDec } physBudget slotsBudget ∗ F) post) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0xbc#64)
      (ctx ∗ regsOwn rb ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ F) post := by
  have hpc_bc : pl.atomAddr nontrivial_freeAtom.id + 0xbc#64 = pl.atomAddr nontrivial_freeAtom.id + BitVec.ofNat 64 188 := rfl
  have hpc_c4 : (pl.atomAddr nontrivial_freeAtom.id + BitVec.ofNat 64 188) + 8#64 = pl.atomAddr nontrivial_freeAtom.id + 0xc4#64 := by
    rw [BitVec.add_assoc]; rfl
  have ht_eq : pl.resolveTarget (.sym "__malloc_context" false) 0 = pl.atomAddr malloc_contextAtom.id := by
    simp [LinkPlacement.resolveTarget, hpl.sym_malloc_context]
  rw [hpc_bc]
  refine step_atom_adrpAdd hcode
    (by decide : relaxableAdrpAddAt nontrivial_freeAtom 188 =
      some (20#32, { offset := 188, kind := .adrpHi21, target := .sym "__malloc_context" false, addend := 0 }))
    (hcont := ?_)
  rw [hpc_c4, show Reg.fromZRBits ((20#32).setWidth 5) = .gpr 20#5 by decide, ht_eq]
  exact step_usage_dec_c4 hpl hcode hcs hsc hlast hul hx8 hx6 hcont

/-! ## 2. Head Activation (`+0x264 .. +0x2c8`) & Post-Unlink Finalization (`+0x1c4 .. +0x1dc`) -/

private theorem step_act_llsc_2ac {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 : MachineRegs} {mAddr : BitVec 64} {fm fmNew : BitVec 32} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl) (hm28_al : (mAddr + 28#64).toNat % 4 = 0) (_hm28_bnd : (mAddr + 28#64).toNat + 4 ≤ 2 ^ 64) :
    ∀ (k : Nat) (rb : MachineRegs), NontrivialFreeCalleeSaved rb0 rb → rb.x2 = mAddr + 28#64 → rb.x3 = fm.zeroExtend 64 → rb.x1 = fmNew.zeroExtend 64 →
      (∀ rb1 : MachineRegs, NontrivialFreeCalleeSaved rb0 rb1 → rb1.x3 = fm.zeroExtend 64 → rb1.x4 = rb.x4 → rb1.x6 = rb.x6 → rb1.x19 = rb.x19 → rb1.x20 = rb.x20 →
        Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x2c0#64) (ctx ∗ regsOwn rb1 ∗ ptsToU32 (mAddr + 28#64) .full fmNew ∗ F) post) →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x2ac#64) (ctx ∗ regsOwn rb ∗ ptsToU32 (mAddr + 28#64) .full fm ∗ exclFuel k ∗ F) post := by
  intro k rb hcs hx2 hx3 hx1 hcont
  induction k generalizing rb with
  | zero =>
    rw [show rb = { etaRegs rb with x1 := fmNew.zeroExtend 64, x2 := mAddr + 28#64, x3 := fm.zeroExtend 64 } by
      dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx1, hx2, hx3, AtomSep.SimdRegs.eta_eq rb.simd]]
    unfold ptsToU32; sym_steps 3; sym_stxr hk
    · sym_step; refine reaches_with_regs_u ?_; intro rb1
      exact Reaches.mono_pre (by unfold ptsToU32; sep_frame) (hcont rb1 (cs_eta hcs) rfl rfl rfl rfl rfl)
    · omega
  | succ k ih =>
    rw [show rb = { etaRegs rb with x1 := fmNew.zeroExtend 64, x2 := mAddr + 28#64, x3 := fm.zeroExtend 64 } by
      dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx1, hx2, hx3, AtomSep.SimdRegs.eta_eq rb.simd]]
    unfold ptsToU32; sym_steps 3; sym_stxr _hk
    · sym_step; refine reaches_with_regs_u ?_; intro rb1
      exact Reaches.mono_pre (by unfold ptsToU32; sep_frame) (hcont rb1 (cs_eta hcs) rfl rfl rfl rfl rfl)
    · sym_step; refine reaches_with_regs_u ?_; intro rb1
      exact Reaches.mono_pre (by unfold ptsToU32; simp only [Nat.add_sub_cancel]; sep_frame)
        (ih rb1 (cs_eta hcs) rfl rfl rfl fun rb2 hcs2 h3_2 h4_2 h6_2 h19_2 h20_2 => hcont rb2 hcs2 h3_2 h4_2 h6_2 h19_2 h20_2)

theorem step_activate_264_some {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {stUnl : Pure.MallocngState} {sc hPos physBudget slotsBudget : Nat} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl) (hcs : NontrivialFreeCalleeSaved rb0 rb)
    (hsc : sc < 48) (hhPos : hPos < stUnl.groups.length)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)) (hx8 : rb.x8 = BitVec.ofNat 64 sc)
    (hact_eq : activeHeadMetaAddr stUnl sc = (stUnl.groups[hPos]'hhPos).metaAddr)
    (hav0 : (stUnl.groups[hPos]'hhPos).availMask = 0#32) (hna : (stUnl.groups[hPos]'hhPos).activeIdx < 32)
    (hm_ne : (stUnl.groups[hPos]'hhPos).metaAddr ≠ 0#64) (hm_al : (stUnl.groups[hPos]'hhPos).metaAddr.toNat % 8 = 0)
    (hm_lim : (stUnl.groups[hPos]'hhPos).metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hg8_bnd : ((stUnl.groups[hPos]'hhPos).groupAddr + 8#64).toNat + 1 ≤ 2 ^ 64)
    (hcont : ∀ rb1 : MachineRegs, NontrivialFreeCalleeSaved rb0 rb1 →
      rb1.x19 = rb.x19 → rb1.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) →
      let stAct := Pure.activateHeadGroupState stUnl hPos (stUnl.groups[hPos]'hhPos).activeIdx
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x1c4#64)
        (ctx ∗ regsOwn rb1 ∗ allocMetaStateSepAt vg pl stAct physBudget slotsBudget ∗ sepList (groupSepAt vg) stAct.groups ∗ F) post) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x264#64)
      (ctx ∗ regsOwn rb ∗ allocMetaStateSepAt vg pl stUnl physBudget slotsBudget ∗ sepList (groupSepAt vg) stUnl.groups ∗ F) post := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl; let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hal_act : (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)).toNat % 8 = 0 ∧ (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)).toNat + 8 ≤ 2 ^ 64 := by
    dsimp only [ctxAddr]; rw [← hmca]
    exact ⟨ctxAddr_off_align8 (0x50 + 8 * sc) hpl.ctx_align hpl.ctx_bound (by omega) (by omega), ctxAddr_off_bound (0x50 + 8 * sc) 8 hpl.ctx_bound (by omega)⟩
  rw [← active_addr_lsl3 ctxAddr hsc] at hal_act
  have hctx_pre : allocMetaStateSepAt vg pl stUnl physBudget slotsBudget =
      (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full (activeHeadMetaAddr stUnl sc) ∗ mallocCtxNonActiveSepAt vg ctxAddr stUnl sc physBudget slotsBudget) := by
    rw [allocMetaStateSepAt_eq_active_split pl stUnl hsc physBudget slotsBudget, ← active_addr_lsl3 ctxAddr hsc]
  rw [hctx_pre, show rb = { etaRegs rb with x8 := BitVec.ofNat 64 sc, x20 := Arm64.Obj.pageOf ctxAddr } by
    dsimp only [etaRegs, ctxAddr]; conv => lhs; rw [MachineRegs.eta_eq rb, hx8, hx20, AtomSep.SimdRegs.eta_eq rb.simd]]
  sym_steps 2; rw [hpl.sym_malloc_context, hmca, add_pageOf_lo12Of]; sym_step
  let hg := stUnl.groups[hPos]'hhPos
  change activeHeadMetaAddr stUnl sc = hg.metaAddr at hact_eq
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
  obtain ⟨hsp_get, hsp_set⟩ := sepList_pos_split (groupSepAt vg) stUnl.groups hhPos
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
          (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full hg.metaAddr ∗ mallocCtxNonActiveSepAt vg ctxAddr stUnl sc physBudget slotsBudget ∗
            ptsToU64 hg.metaAddr .full hg.prevMeta ∗ ptsToU64 (hg.metaAddr + 8#64) .full hg.nextMeta ∗
            ptsToU64 (hg.metaAddr + 32#64) .full (Pure.packMetaFlags hg.lastIdx hg.freeable hg.sc hg.mapPages) ∗
            groupSepActRestAt vg hg ∗ sepList (groupSepAt vg) (Pure.eraseAt stUnl.groups hPos) ∗ F))))
      (Entails.trans (Q := (∃ₛ activeByte : BitVec 8, ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (hg.activeIdx % 32)⌝ ∗
          ptsTo (hg.groupAddr + 8#64) .full [activeByte]) ∗
          (ctx ∗ regsOwn rb_nz ∗ ptsToU64 (hg.metaAddr + 16#64) .full hg.groupAddr ∗ ptsToU32 (hg.metaAddr + 24#64) .full 0#32 ∗
            ptsToU32 (hg.metaAddr + 28#64) .full hg.freedMask ∗
            (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full hg.metaAddr ∗ mallocCtxNonActiveSepAt vg ctxAddr stUnl sc physBudget slotsBudget ∗
              ptsToU64 hg.metaAddr .full hg.prevMeta ∗ ptsToU64 (hg.metaAddr + 8#64) .full hg.nextMeta ∗
              ptsToU64 (hg.metaAddr + 32#64) .full (Pure.packMetaFlags hg.lastIdx hg.freeable hg.sc hg.mapPages) ∗
              groupSepActRestAt vg hg ∗ sepList (groupSepAt vg) (Pure.eraseAt stUnl.groups hPos) ∗ F)))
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
    let fmNew := hg.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 hg.activeIdx))
    let avNew := Pure.fullSlotMask32 hg.activeIdx &&& hg.freedMask
    have hll : Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x2ac#64)
        (ctx ∗ regsOwn rb_ll ∗ ptsToU32 (hg.metaAddr + 28#64) .full hg.freedMask ∗ exclFuel k ∗
          (ptsToU64 (hg.metaAddr + 16#64) .full hg.groupAddr ∗ ptsToU32 (hg.metaAddr + 24#64) .full 0#32 ∗
            ptsTo (hg.groupAddr + 8#64) .full [activeByte] ∗
            (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full hg.metaAddr ∗ mallocCtxNonActiveSepAt vg ctxAddr stUnl sc physBudget slotsBudget ∗
              ptsToU64 hg.metaAddr .full hg.prevMeta ∗ ptsToU64 (hg.metaAddr + 8#64) .full hg.nextMeta ∗
              ptsToU64 (hg.metaAddr + 32#64) .full (Pure.packMetaFlags hg.lastIdx hg.freeable hg.sc hg.mapPages) ∗
              groupSepActRestAt vg hg ∗ sepList (groupSepAt vg) (Pure.eraseAt stUnl.groups hPos) ∗ F))) post := by
      refine step_act_llsc_2ac (fm := hg.freedMask) (fmNew := fmNew) hcode hm28_al hm28_bnd k rb_ll
        (cs_eta hcs) rfl rfl (by dsimp only [rb_ll, etaRegs, fmNew]; exact hmask_neg ⟨hg.activeIdx, hna⟩ hg.freedMask)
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
          ptsToU32 (hg.metaAddr + 24#64) .full avNew := by
        unfold ptsToU32; congr 2; dsimp only [avNew]; ext i hi; simp
      have htr_fm : ptsTo (hg.metaAddr + 28#64) .full (leBytes32 fmNew) = ptsToU32 (hg.metaAddr + 28#64) .full fmNew := rfl
      rw [htr_av, htr_fm]; refine reaches_with_regs_u ?_; intro rb_end
      refine Reaches.mono_pre ?_ (hcont rb_end (cs_eta hcs_sc) rfl rfl)
      let hgNew : Pure.GroupDesc := { hg with activeIdx := hg.activeIdx, availMask := avNew, freedMask := fmNew }
      have hst1_eq : Pure.activateHeadGroupState stUnl hPos hg.activeIdx = { stUnl with groups := stUnl.groups.set hPos hgNew } := by
        simp [Pure.activateHeadGroupState, List.getElem?_eq_getElem hhPos, hg, hgNew, avNew, fmNew]
      rw [hst1_eq, ← allocMetaStateSepAt_set_group pl stUnl hPos hgNew hhPos rfl rfl physBudget slotsBudget, hctx_pre, hact_eq, ← hsp_set,
          groupSepAt_eq_act hgNew, groupSepActRestAt_activate hg hg.activeIdx avNew fmNew]
      dsimp only [hgNew]
      have h_ex : ptsTo (hg.groupAddr + 8#64) .full [activeByte] ⊢
          ∃ₛ b, ⌜b &&& 0x1f#8 = BitVec.ofNat 8 (hg.activeIdx % 32)⌝ ∗ ptsTo (hg.groupAddr + 8#64) .full [b] :=
        Entails.trans (pure_sepConj_intro_left hab Entails.rfl)
          (sepExists_intro (fun b => ⌜b &&& 0x1f#8 = BitVec.ofNat 8 (hg.activeIdx % 32)⌝ ∗ ptsTo (hg.groupAddr + 8#64) .full [b]) activeByte)
      exact Entails.trans (Q := ptsTo (hg.groupAddr + 8#64) .full [activeByte] ∗
          (ctx ∗ regsOwn rb_end ∗ (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full hg.metaAddr ∗ mallocCtxNonActiveSepAt vg ctxAddr stUnl sc physBudget slotsBudget) ∗
            ptsToU64 hg.metaAddr .full hg.prevMeta ∗ ptsToU64 (hg.metaAddr + 8#64) .full hg.nextMeta ∗ ptsToU64 (hg.metaAddr + 16#64) .full hg.groupAddr ∗
            ptsToU32 (hg.metaAddr + 24#64) .full avNew ∗ ptsToU32 (hg.metaAddr + 28#64) .full fmNew ∗
            ptsToU64 (hg.metaAddr + 32#64) .full (Pure.packMetaFlags hg.lastIdx hg.freeable hg.sc hg.mapPages) ∗
            groupSepActRestAt vg hg ∗ sepList (groupSepAt vg) (Pure.eraseAt stUnl.groups hPos) ∗ F))
        (by sep_frame) (Entails.trans (sepConj_mono h_ex Entails.rfl) (by sep_frame))
    exact Reaches.mono_pre (by sep_frame) hll

/-- Shared `+0x1d4` finish for `g.sc < 48`: reads `flags` at `[x19, #0x20]`, branches to `h_nested_304`
    when `g.mapPages = 0`, or collapses the `mmap` group via `nontrivialFree_mmap_collapse_1e0`. -/
theorem step_finish_1d4 {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {st stMid : Pure.MallocngState} {g : Pure.GroupDesc}
    {physBudget slotsBudget stackRem : Nat}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : stackRem + 32 ≤ rb0.sp.toNat)
    (hcs : NontrivialFreeCalleeSaved rb0 rb) (hg_mem : g ∈ st.groups) (hsc48 : g.sc < 48)
    (hm_al : g.metaAddr.toNat % 8 = 0) (hm_lim : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hmp_lim_raw : g.mapPages * 4096 < 2 ^ 64)
    (hx19 : rb.x19 = g.metaAddr) (hx0 : rb.x0 = BitVec.ofNat 64 g.sc)
    (hmmap_post : 0 < g.mapPages →
      Pure.MallocngStateInv stMid ∧ stMid.initDone = 1 ∧
      (∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvWithInFlight stMid (k + 1)) ∧
      UserAllocCountsEq stMid st ∧
      stMid.nextGroupId = st.nextGroupId ∧ stMid.availMetaCount = st.availMetaCount ∧
      stMid.groups.length + 1 = st.groups.length ∧ stMid.freeMetaRing = st.freeMetaRing ∧
      GroupsSubPreserved stMid.groups st.groups ∧
      (∀ g' ∈ stMid.groups, g'.groupId ≠ g.groupId) ∧
      g.metaAddr ≠ 0#64 ∧
      (∃ ma ∈ stMid.metaAreas, ∃ k < ma.carvedSlots, g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
      g.metaAddr ∉ stMid.freeMetaRing ∧ g.metaAddr ∉ stMid.groups.map Pure.GroupDesc.metaAddr ∧
      16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 ∧ 4 ≤ g.stride ∧
      g.groupAddr ≠ 0#64 ∧ g.groupAddr.toNat % 4096 = 0 ∧ g.groupAddr.toNat + g.mapPages * 4096 ≤ USER_VA_LIMIT ∧
      g.slots.length = g.lastIdx + 1 ∧ (∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3) ∧
      stMid.allocTable = st.allocTable ∧ stMid.metaAreas = st.metaAreas ∧
      (∀ gx ∈ stMid.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1))) ∧
      (stMid.groups.map Pure.GroupDesc.physBytes).sum + g.mapPages * 4096 = (st.groups.map Pure.GroupDesc.physBytes).sum)
    (hnested_post : g.mapPages = 0 → Nonempty (NestedCollapseCtx st stMid g))
    (h_nested_304 : ∀ (rb1 : MachineRegs) (stMid1 : Pure.MallocngState),
      NontrivialFreeCalleeSaved rb0 rb1 → rb1.x19 = g.metaAddr →
      NestedCollapseCtx st stMid1 g →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x304#64)
        (ctx ∗ regsOwn rb1 ∗ nontrivialFreeStackSep rb0 stackRem ∗
          groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
          allocMetaStateSepAt vg pl stMid1 physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid1.groups)
        (nontrivialFreeRecPostAt vg pl rb0 st g physBudget slotsBudget stackRem)) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x1d4#64)
      (ctx ∗ regsOwn rb ∗ groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
        allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid.groups ∗
        nontrivialFreeStackSep rb0 stackRem)
      (nontrivialFreeRecPostAt vg pl rb0 st g physBudget slotsBudget stackRem) := by
  let gZero : Pure.GroupDesc := { g with prevMeta := 0#64, nextMeta := 0#64 }
  obtain ⟨_, hm32_al⟩ := meta_off16_32_align hm_al hm_lim
  have hgZ_sep : groupSepAt vg gZero = (ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      (ptsToU64 g.metaAddr .full 0#64 ∗ ptsToU64 (g.metaAddr + 8#64) .full 0#64 ∗
       ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ groupHdrOnlySep gZero ∗
       sepList (slotSep gZero) gZero.slots.zipIdx ∗ groupTailSepAt vg gZero)) := by
    rw [groupSepAt_eq_parts gZero]; unfold groupMetaOnlySep; dsimp only [gZero]; sep_perm
  rw [show ({ g with prevMeta := 0#64, nextMeta := 0#64 } : Pure.GroupDesc) = gZero from rfl, hgZ_sep,
      show rb = { etaRegs rb with x0 := BitVec.ofNat 64 g.sc, x19 := g.metaAddr } by
        dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx0, hx19, AtomSep.SimdRegs.eta_eq rb.simd]]
  sym_steps 2
  rw [packMetaFlags_mask_hi52 g.lastIdx g.freeable g.sc g.mapPages hmp_lim_raw]
  by_cases hmp0 : g.mapPages = 0
  · obtain ⟨ctx_nest⟩ := hnested_post hmp0
    rw [hmp0]; simp only [Nat.zero_mul]; sym_step
    refine reaches_with_regs_u ?_; intro rb1
    refine Reaches.mono_pre ?_ (h_nested_304 rb1 stMid (cs_eta hcs) rfl ctx_nest)
    rw [show ({ g with prevMeta := 0#64, nextMeta := 0#64 } : Pure.GroupDesc) = gZero from rfl, hgZ_sep, hmp0]; sep_frame
  · have hmp_pos : 0 < g.mapPages := Nat.pos_of_ne_zero hmp0
    obtain ⟨hinvM, hinitM, hpoolM, huacM, hngidM, hamcM, hglenM, hfmrM, hsubM, hnot_gidM,
      hm_ne, hmaM, hnot_fmrM, hnot_grpM, hfitM, h4M, hg_neM, hg_alM, hg_limM, hslM, hfreeM,
      htblM, hma_eqM, hlast0M, hphysM⟩ := hmmap_post hmp_pos
    have hnz_mp : BitVec.ofNat 64 (g.mapPages * 4096) ≠ 0#64 := by
      intro heq; have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmp_lim_raw] at ht
      change g.mapPages * 4096 = 0 at ht; omega
    sym_branch hz
    · exact absurd (eq_of_beq (by simpa using hz)) hnz_mp
    · refine reaches_with_regs_u ?_; intro rb1
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb1 ∗ groupSepAt vg gZero ∗
          allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid.groups ∗
          nontrivialFreeStackSep rb0 stackRem)
        (by rw [hgZ_sep]; sep_frame) ?_
      exact nontrivialFree_mmap_collapse_1e0 (g := gZero) hpl hcode (cs_eta hcs) hinvM hinitM
        hm_ne hmaM hnot_fmrM hnot_grpM hmp_pos hfitM h4M hg_neM hg_alM hg_limM hslM hfreeM
        (Or.inl hsc48) rfl rfl
        fun rbOut stOut hcsOut hinvOut htblOut hmaOut hgrpOut hfmrOut hngidOut hamcOut hpoolOut hphysOut =>
          Reaches.mono_pre (by sep_frame)
            (nontrivialFreeRec_epilogue_490 hcode hsp_al hsp_bound hcsOut hinvOut
              (fun k hpk => hpoolOut k (hpoolM k hpk))
              (htblOut.trans htblM) (hmaOut.trans hma_eqM)
              (UserAllocCountsEq.trans (UserAllocCountsEq_of_groups_eq hgrpOut) huacM)
              ⟨hngidOut.trans hngidM, hamcOut.trans hamcM,
                by rw [hgrpOut, hfmrOut, List.length_append, List.length_singleton, hfmrM]; omega⟩
              (by rw [hgrpOut]; exact hlast0M) (by rw [hgrpOut]; exact hsubM)
              (by rw [hphysOut]; exact hphysM)
              (fun _ => ⟨rfl, by rw [hgrpOut]; exact hnot_gidM⟩) (fun _ => rfl) (fun _ _ => rfl)
              (fun _ => ⟨g, hg_mem, hmp_pos, rfl, by rw [hgrpOut]; exact hnot_gidM⟩))

/-- Cut-point `+0x1c4 -> +0x2cc -> +0xc0 -> +0x1d4` (`step_finish_1d4`) for `g.sc < 48`. -/
theorem step_post_unlink_1c4 {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {st stAct : Pure.MallocngState}
    {gPos idx physBudget slotsBudget stackRem : Nat} {optRIdx : Option Nat}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : stackRem + 32 ≤ rb0.sp.toNat)
    (hcs : NontrivialFreeCalleeSaved rb0 rb) (hvac : Pure.VacatedSlotState st gPos idx)
    (hall : (1#32 <<< idx) + ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx)
    (hsc48 : (st.groups[gPos]'hvac.1).sc < 48)
    (hsc0_st : ∀ gx ∈ st.groups, gx.sc = 0 → gx.activeIdx = gx.lastIdx)
    (hlast0_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)))
    (hsc48_stride_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.stride < 2 ^ 31)
    (hm_al : (st.groups[gPos]'hvac.1).metaAddr.toNat % 8 = 0)
    (hm_lim : (st.groups[gPos]'hvac.1).metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hmp_lim_raw : (st.groups[gPos]'hvac.1).mapPages * 4096 < 2 ^ 64)
    (hg_freeable : (st.groups[gPos]'hvac.1).freeable = true)
    (hx19 : rb.x19 = (st.groups[gPos]'hvac.1).metaAddr)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId))
    (hopt : match optRIdx with
      | none => ∀ (hsc : (st.groups[gPos]'hvac.1).sc < st.activeRings.length),
          (st.groups[gPos]'hvac.1).groupId ∉ st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc
      | some rIdx =>
          (st.groups[gPos]'hvac.1).sc < 48 ∧
          ∃ (hsc : (st.groups[gPos]'hvac.1).sc < st.activeRings.length)
            (hrIdx : rIdx < (st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc).length),
            (st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc)[rIdx]'hrIdx = (st.groups[gPos]'hvac.1).groupId)
    (hact : stAct = Pure.unlinkAndEraseMmapGroupState st gPos optRIdx st.usageByClass ∨
      ∃ (hPos : Nat) (hhPos : hPos < (Pure.unlinkAndEraseMmapGroupState st gPos optRIdx st.usageByClass).groups.length)
        (gid_h : Nat) (rest_h : List Nat),
        let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos optRIdx st.usageByClass
        let hg := stUnl.groups[hPos]'hhPos
        stUnl.activeRings[(st.groups[gPos]'hvac.1).sc]? = some (gid_h :: rest_h) ∧
        hg.groupId = gid_h ∧ hg.sc = (st.groups[gPos]'hvac.1).sc ∧ hg.availMask = 0#32 ∧ hg.activeIdx ≤ hg.lastIdx ∧
        stAct = Pure.activateHeadGroupState stUnl hPos hg.activeIdx)
    (h_nested_304 : ∀ (rb1 : MachineRegs) (stMid1 : Pure.MallocngState),
      NontrivialFreeCalleeSaved rb0 rb1 → rb1.x19 = (st.groups[gPos]'hvac.1).metaAddr →
      NestedCollapseCtx st stMid1 (st.groups[gPos]'hvac.1) →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x304#64)
        (ctx ∗ regsOwn rb1 ∗ nontrivialFreeStackSep rb0 stackRem ∗
          groupSepAt vg { (st.groups[gPos]'hvac.1) with prevMeta := 0#64, nextMeta := 0#64 } ∗
          allocMetaStateSepAt vg pl stMid1 physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid1.groups)
        (nontrivialFreeRecPostAt vg pl rb0 st (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem)) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x1c4#64)
      (ctx ∗ regsOwn rb ∗ groupSepAt vg { (st.groups[gPos]'hvac.1) with prevMeta := 0#64, nextMeta := 0#64 } ∗
        allocMetaStateSepAt vg pl stAct physBudget slotsBudget ∗ sepList (groupSepAt vg) stAct.groups ∗
        nontrivialFreeStackSep rb0 stackRem)
      (nontrivialFreeRecPostAt vg pl rb0 st (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem) := by
  let g := st.groups[gPos]'hvac.1
  let gZero : Pure.GroupDesc := { g with prevMeta := 0#64, nextMeta := 0#64 }
  obtain ⟨_, _, _, _, _, _, _, hlast32, _, _, _, _⟩ := Pure.VacatedSlotState.groupWf_wit hvac
  change g.lastIdx < 32 at hlast32
  change g.sc < 48 at hsc48
  change g.metaAddr.toNat % 8 = 0 at hm_al
  change g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT at hm_lim
  change g.mapPages * 4096 < 2 ^ 64 at hmp_lim_raw
  change g.freeable = true at hg_freeable
  obtain ⟨hul_act, hmmap_post, hnested_post⟩ :=
    unlink_finalize_post hvac hall hsc48 hsc0_st hlast0_st hsc48_stride_st
      (optRIdx := optRIdx) (by cases optRIdx <;> exact hopt) hact
  obtain ⟨_, hm32_al8, hm32_b8⟩ := meta_off16_32_align hm_al hm_lim
  have hm32_al2 : (g.metaAddr + 32#64).toNat % 2 = 0 ∧ (g.metaAddr + 32#64).toNat + 2 ≤ 2 ^ 64 := ⟨by omega, by omega⟩
  have hm32_b1 : (g.metaAddr + 32#64).toNat + 1 ≤ 2 ^ 64 := by omega
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  obtain ⟨hfl8, hfl16⟩ := ptsToU64_lo8_lo16_eq (g.metaAddr + 32#64) flags
  have hgZ_sep16 : groupSepAt vg gZero = (ptsToU16 (g.metaAddr + 32#64) .full (BitVec.truncate 16 flags) ∗
      (ptsTo ((g.metaAddr + 32#64) + 2#64) .full ((leBytes64 flags).drop 2) ∗
       ptsToU64 g.metaAddr .full 0#64 ∗ ptsToU64 (g.metaAddr + 8#64) .full 0#64 ∗
       ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ groupHdrOnlySep gZero ∗
       sepList (slotSep gZero) gZero.slots.zipIdx ∗ groupTailSepAt vg gZero)) := by
    rw [groupSepAt_eq_parts gZero]; unfold groupMetaOnlySep; dsimp only [gZero]
    change (ptsToU64 g.metaAddr .full 0#64 ∗ ptsToU64 (g.metaAddr + 8#64) .full 0#64 ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ ptsToU64 (g.metaAddr + 32#64) .full flags) ∗ _ = _
    rw [hfl16]; sep_perm
  have hgZ_sep8 : groupSepAt vg gZero = (ptsTo (g.metaAddr + 32#64) .full [BitVec.truncate 8 flags] ∗
      (ptsTo ((g.metaAddr + 32#64) + 1#64) .full ((leBytes64 flags).drop 1) ∗
       ptsToU64 g.metaAddr .full 0#64 ∗ ptsToU64 (g.metaAddr + 8#64) .full 0#64 ∗
       ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ groupHdrOnlySep gZero ∗
       sepList (slotSep gZero) gZero.slots.zipIdx ∗ groupTailSepAt vg gZero)) := by
    rw [groupSepAt_eq_parts gZero]; unfold groupMetaOnlySep; dsimp only [gZero]
    change (ptsToU64 g.metaAddr .full 0#64 ∗ ptsToU64 (g.metaAddr + 8#64) .full 0#64 ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ ptsToU64 (g.metaAddr + 32#64) .full flags) ∗ _ = _
    rw [hfl8]; sep_perm
  have hsc_ubfx : ((BitVec.zeroExtend 64 (BitVec.truncate 16 flags)) >>> 6) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) =
      BitVec.ofNat 64 g.sc := by
    dsimp only [flags]; rw [hg_freeable]; exact packMetaFlags_lo16_sc hlast32 (by omega)
  have hlast_and : (BitVec.zeroExtend 64 (BitVec.truncate 8 flags)) &&& 0x1f#64 = BitVec.ofNat 64 g.lastIdx := by
    dsimp only [flags]; rw [hg_freeable]; exact (packMetaFlags_lo8_bits hlast32 (by omega)).1
  have hb31_sc : BitVec.getLsbD (BitVec.ofNat 64 g.sc) 31 = false :=
    (show ∀ k : Fin 48, BitVec.getLsbD (BitVec.ofNat 64 k.val) 31 = false by decide) ⟨g.sc, hsc48⟩
  have hand_sc : BitVec.ofNat 64 g.sc &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      0#64 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = BitVec.ofNat 64 g.sc := by
    have h0 : BitVec.ofNat 64 g.sc &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = BitVec.ofNat 64 g.sc :=
      (show ∀ k : Fin 48, BitVec.ofNat 64 k.val &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = BitVec.ofNat 64 k.val by decide) ⟨g.sc, hsc48⟩
    rw [h0]; ext i hi; simp
  rw [show ({ (st.groups[gPos]'hvac.1) with prevMeta := 0#64, nextMeta := 0#64 } : Pure.GroupDesc) = gZero from rfl,
      hgZ_sep16, show rb = { etaRegs rb with x19 := g.metaAddr, x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) } by
        dsimp only [etaRegs, g]; conv => lhs; rw [MachineRegs.eta_eq rb, hx19, hx20, AtomSep.SimdRegs.eta_eq rb.simd]]
  unfold ptsToU16; sym_steps 3
  rw [hsc_ubfx]
  sym_branch hle
  · refine reaches_with_regs_u ?_; intro rb_2cc
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_2cc ∗ groupSepAt vg gZero ∗
        allocMetaStateSepAt vg pl stAct physBudget slotsBudget ∗ sepList (groupSepAt vg) stAct.groups ∗
        nontrivialFreeStackSep rb0 stackRem)
      (by rw [hgZ_sep16]; unfold ptsToU16; sep_frame) ?_
    rw [hgZ_sep8]
    dsimp only [rb_2cc]; sym_steps 4
    refine reaches_with_regs_u ?_; intro rb_c0
    have hx8_c0 : rb_c0.x8 = BitVec.ofNat 64 g.sc := hand_sc
    have hx6_c0 : rb_c0.x6 = BitVec.ofNat 64 g.lastIdx := by
      dsimp only [rb_c0, etaRegs]
      have htr : ∀ b8 : BitVec 8,
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b8 &&& 133143986207#64)) =
          BitVec.zeroExtend 64 b8 &&& 0x1f#64 := by decide
      exact (htr (BitVec.truncate 8 flags)).trans hlast_and
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_c0 ∗ allocMetaStateSepAt vg pl stAct physBudget slotsBudget ∗
        (groupSepAt vg gZero ∗ sepList (groupSepAt vg) stAct.groups ∗ nontrivialFreeStackSep rb0 stackRem))
      (by rw [hgZ_sep8]; sep_frame) ?_
    exact step_usage_dec_c0 hpl hcode (cs_eta hcs) hsc48 hlast32 hul_act rfl hx8_c0 hx6_c0
      fun rb_1d4 hcs_1d4 hx0_1d4 hx19_1d4 =>
        Reaches.mono_pre (by sep_frame)
          (step_finish_1d4 hpl hcode hsp_al hsp_bound hcs_1d4 (List.getElem_mem hvac.1) hsc48 hm_al hm_lim hmp_lim_raw
            hx19_1d4 hx0_1d4 hmmap_post hnested_post h_nested_304)
  · exfalso
    have himp : ∀ k : Fin 48,
        ((BitVec.truncate 32 (BitVec.ofNat 64 k.val)).sle (BitVec.truncate 32 47#64) = false) → False := by decide
    exact himp ⟨g.sc, hsc48⟩ hle

end VerifiedLibraries.Mallocng
end
