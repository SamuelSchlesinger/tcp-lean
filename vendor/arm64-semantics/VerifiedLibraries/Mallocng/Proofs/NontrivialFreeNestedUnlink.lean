/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedUnlinkRing

/-! # All-Free Dispatch, `okay_to_free` Heuristic & Ring Unlink (`NontrivialFreeNestedUnlink`) -/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 3. Top-Level All-Free Dispatch (`nontrivialFree_allfree_68`) -/

/-- Cut-point `+0x68`: all-free dispatch across `g.sc = Pure.MMAP_SC` (`63`) and `g.sc < 48`
    (Ring Cases 1, 2, 3), handing off nested collapse (`g.mapPages = 0`) at `+0x304` to `h_nested_304`. -/
theorem nontrivialFree_allfree_68 {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget stackRem : Nat}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : stackRem + 32 ≤ rb0.sp.toNat)
    (hcs : NontrivialFreeCalleeSaved rb0 rb) (hvac : Pure.VacatedSlotState st gPos idx)
    (hall : (1#32 <<< idx) + ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx)
    (hsc0_st : ∀ gx ∈ st.groups, gx.sc = 0 → gx.activeIdx = gx.lastIdx)
    (hlast0_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)))
    (hsc48_stride_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.stride < 2 ^ 31)
    (hx0 : rb.x0 = BitVec.ofNat 64 (st.groups[gPos]'hvac.1).sc)
    (hx1 : rb.x1 = (1#32 <<< idx).zeroExtend 64)
    (hx6 : rb.x6 = BitVec.ofNat 64 (st.groups[gPos]'hvac.1).lastIdx)
    (hx19 : rb.x19 = (st.groups[gPos]'hvac.1).metaAddr)
    (h_nested_304 : ∀ (rb1 : MachineRegs) (stMid1 : Pure.MallocngState),
      NontrivialFreeCalleeSaved rb0 rb1 → rb1.x19 = (st.groups[gPos]'hvac.1).metaAddr →
      NestedCollapseCtx st stMid1 (st.groups[gPos]'hvac.1) →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x304#64)
        (ctx ∗ regsOwn rb1 ∗ nontrivialFreeStackSep rb0 stackRem ∗
          groupSepAt vg { (st.groups[gPos]'hvac.1) with prevMeta := 0#64, nextMeta := 0#64 } ∗
          allocMetaStateSepAt vg pl stMid1 physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid1.groups)
        (nontrivialFreeRecPostAt vg pl rb0 st (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem)) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x68#64)
      (ctx ∗ regsOwn rb ∗ nontrivialFreeStackSep rb0 stackRem ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (nontrivialFreeRecPostAt vg pl rb0 st (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem) := by
  have hva_eq : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hlim64 : USER_VA_LIMIT < 2 ^ 64 := by decide
  obtain ⟨gw, hinv_stw, hgw_id, _, _, _, _, hgw_sc, hnd_gid, _, _, _⟩ := vacated_stw_facts_pub hvac
  have ⟨hgPos, _, _, req_v, off_v, _, hinv_dw⟩ := hvac
  obtain ⟨_, _, _, _, _, _, _, hlast32, hg_s_len, _, _, _⟩ := Pure.VacatedSlotState.groupWf_wit hvac
  obtain ⟨hslots_free, _, _, _⟩ := Pure.vacated_all_slots_free hvac hall
  let g := st.groups[gPos]'hgPos
  change g.lastIdx < 32 at hlast32; change g.slots.length = g.lastIdx + 1 at hg_s_len
  let gw0 : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req_v off_v) }
  let stw0 : Pure.MallocngState := { st with nextAllocId := st.nextAllocId + 1, groups := st.groups.set gPos gw0 }
  have hinv_stw0 : Pure.MallocngStateInv stw0 := by
    unfold Pure.withDummyUserAlloc at hinv_dw; rwa [List.getElem?_eq_getElem hgPos] at hinv_dw
  have hgw0_mem : gw0 ∈ stw0.groups := List.mem_of_getElem
    (i := gPos) (h := by dsimp only [stw0]; rw [List.length_set]; exact hgPos) (by dsimp only [stw0]; exact List.getElem_set_self _)
  have hgw_wf := hinv_stw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 gw0 hgw0_mem
  have hg_freeable : g.freeable = true := hgw_wf.2.2.2.2.2.2.2.1
  have hsc_cases : g.sc < 48 ∨ g.sc = Pure.MMAP_SC := hgw_wf.2.2.2.2.2.2.2.2.1
  obtain ⟨ma_g, hma_g_mem, k_g, hk_g_lt, hm_eq_ma⟩ := hgw_wf.2.2.1
  have hma_g_wf := hinv_stw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ma_g hma_g_mem
  have hnslots : ma_g.carvedSlots ≤ 101 := hma_g_wf.2.2.2.2
  have hma_lim : ma_g.base.toNat + 4096 ≤ USER_VA_LIMIT := hva_eq ▸ hma_g_wf.2.2.2.1
  have hma_al : ma_g.base.toNat % 4096 = 0 := hma_g_wf.2.1
  have hm_toNat : g.metaAddr.toNat = ma_g.base.toNat + (24 + 40 * k_g) := by
    rw [hm_eq_ma, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 24 + 40 * k_g < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hm_al : g.metaAddr.toNat % 8 = 0 := by rw [hm_toNat]; omega
  have hm_lim : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT := by rw [hm_toNat]; omega
  have hmp_lim : g.mapPages * 4096 ≤ USER_VA_LIMIT := by
    by_cases hmp0 : g.mapPages = 0
    · rw [hmp0]; exact Nat.zero_le _
    · have h := (hgw_wf.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.pos_of_ne_zero hmp0)).2.2.2.2
      dsimp only [gw0] at h; rw [hva_eq] at h; omega
  have hmp_lim_raw : g.mapPages * 4096 < 2 ^ 64 := by omega
  obtain ⟨_, _, hm8_al8, hm8_b8, _, _⟩ := metaAddr_off_bounds hm_al hm_lim
  obtain ⟨_, hm32_al8, hm32_b8⟩ := meta_off16_32_align hm_al hm_lim
  have hm32_b1 : (g.metaAddr + 32#64).toNat + 1 ≤ 2 ^ 64 := by omega
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  obtain ⟨hfl8, _⟩ := ptsToU64_lo8_lo16_eq (g.metaAddr + 32#64) flags
  obtain ⟨hsp_g, _⟩ := sepList_pos_split (groupSepAt vg) st.groups hgPos g
  have hg_sep8 : groupSepAt vg g = (ptsTo (g.metaAddr + 32#64) .full [BitVec.truncate 8 flags] ∗
      ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
      (ptsTo ((g.metaAddr + 32#64) + 1#64) .full ((leBytes64 flags).drop 1) ∗
       ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
       ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
       groupHdrOnlySep g ∗ sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g)) := by
    rw [groupSepAt_eq_parts g]; unfold groupMetaOnlySep; dsimp only [g]
    change (ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ ptsToU64 (g.metaAddr + 32#64) .full flags) ∗ _ = _
    rw [hfl8]; sep_perm
  have hsc64 : g.sc < 64 := by
    rcases hsc_cases with h | h
    · omega
    · rw [h]; exact (by decide : Pure.MMAP_SC < 64)
  have hb5_true : (BitVec.zeroExtend 64 (BitVec.truncate 8 flags)).getLsbD 5 = true := by
    rw [(show ∀ b : BitVec 8, (BitVec.zeroExtend 64 b).getLsbD 5 = b.getLsbD 5 by decide)]
    dsimp only [flags]; rw [hg_freeable]
    exact (packMetaFlags_lo8_bits (mapPages := g.mapPages) hlast32 hsc64).2
  rw [hsp_g, show st.groups[gPos]'hgPos = g from rfl, hg_sep8,
      show rb = { etaRegs rb with
        x0 := BitVec.ofNat 64 g.sc, x1 := (1#32 <<< idx).zeroExtend 64,
        x6 := BitVec.ofNat 64 g.lastIdx, x19 := g.metaAddr } by
      dsimp only [etaRegs, g]; conv => lhs; rw [MachineRegs.eta_eq rb, hx0, hx1, hx6, hx19, AtomSep.SimdRegs.eta_eq rb.simd]]
  sym_steps 4
  rcases hsc_cases with hsc48 | hsc_mmap
  · -- Branch A: `g.sc < 48` (`78: b.gt 0x4a8` NOT taken)
    sym_branch hgt
    · exfalso
      have himp : ∀ k : Fin 48, ((BitVec.truncate 32 47#64).slt (BitVec.truncate 32 (BitVec.ofNat 64 k.val)) = true) → False := by decide
      exact himp ⟨g.sc, hsc48⟩ hgt
    · refine reaches_with_regs_u ?_; intro rb_7c
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_7c ∗ groupSepAt vg g ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
          nontrivialFreeStackSep rb0 stackRem)
        (by rw [hg_sep8]; sep_frame) ?_
      -- Shared cut-point at `+0xb8`:
      have h_at_b8 : ∀ rb_b8 : MachineRegs, NontrivialFreeCalleeSaved rb0 rb_b8 →
          rb_b8.x0 = BitVec.ofNat 64 g.sc → rb_b8.x8 = BitVec.ofNat 64 g.sc →
          rb_b8.x4 = g.nextMeta → rb_b8.x6 = BitVec.ofNat 64 g.lastIdx → rb_b8.x19 = g.metaAddr →
          Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0xb8#64)
            (ctx ∗ regsOwn rb_b8 ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
              sepList (groupSepAt vg) st.groups ∗ nontrivialFreeStackSep rb0 stackRem)
            (nontrivialFreeRecPostAt vg pl rb0 st (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem) := by
        intro rb_b8 hcs_b8 hx0_b8 hx8_b8 hx4_b8 hx6_b8 hx19_b8
        rw [show rb_b8 = { etaRegs rb_b8 with
              x0 := BitVec.ofNat 64 g.sc, x4 := g.nextMeta,
              x6 := BitVec.ofNat 64 g.lastIdx, x8 := BitVec.ofNat 64 g.sc, x19 := g.metaAddr } by
            dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb_b8, hx0_b8, hx4_b8, hx6_b8, hx8_b8, hx19_b8, AtomSep.SimdRegs.eta_eq rb_b8.simd]]
        sym_branch hnz4
        · -- `b8: cbnz x4, 0x17c` taken (`g.nextMeta ≠ 0#64`):
          have hne0 : g.nextMeta ≠ 0#64 := fun h => by simp [h] at hnz4
          have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
          let ctxAddr := pl.atomAddr malloc_contextAtomId
          have hal_act : (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)).toNat % 8 = 0 ∧ (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)).toNat + 8 ≤ 2 ^ 64 := by
            dsimp only [ctxAddr]; rw [← hmca]
            exact ⟨ctxAddr_off_align8 (0x50 + 8 * g.sc) hpl.ctx_align hpl.ctx_bound (by omega) (by omega),
                   ctxAddr_off_bound (0x50 + 8 * g.sc) 8 hpl.ctx_bound (by omega)⟩
          rw [← active_addr_lsl3 ctxAddr hsc48] at hal_act
          have hctx_st : allocMetaStateSepAt vg pl st physBudget slotsBudget =
              (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) .full (activeHeadMetaAddr st g.sc) ∗
                mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget) := by
            rw [allocMetaStateSepAt_eq_active_split pl st hsc48 physBudget slotsBudget, ← active_addr_lsl3 ctxAddr hsc48]
          rw [hctx_st]; dsimp only [ctxAddr] at hal_act ⊢
          sym_steps 3; rw [hpl.sym_malloc_context, hmca, add_pageOf_lo12Of]; sym_steps 2
          sym_branch heq_self
          · -- `190: b.eq 0x120` (`g.metaAddr = g.nextMeta`):
            have hn_self : g.nextMeta = g.metaAddr := (eq_of_beq (by simpa using heq_self)).symm
            obtain ⟨_, hc2, _⟩ := unlink_ring_cases (vg := vg) (pl := pl) (physBudget := physBudget) (slotsBudget := slotsBudget) hvac hsc48
            obtain ⟨_, _, hact_st, _, _, _⟩ := hc2 hn_self
            refine reaches_with_regs_u ?_; intro rb_120
            refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_120 ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
                sepList (groupSepAt vg) st.groups ∗ nontrivialFreeStackSep rb0 stackRem)
              (by rw [hctx_st]; sep_frame) ?_
            exact step_singleton_zero_120 hpl hcode hsp_al hsp_bound (cs_eta hcs_b8) hvac hall hsc48 hsc0_st hlast0_st hsc48_stride_st
              hm_al hm_lim hmp_lim_raw hg_freeable hn_self hact_st rfl rfl rfl h_nested_304
          · -- `190` falls through to `+0x194` (`g.nextMeta ≠ g.metaAddr`):
            have hne_self : g.nextMeta ≠ g.metaAddr := fun h => ne_of_beq_false (by simpa using heq_self) h.symm
            refine reaches_with_regs_u ?_; intro rb_194
            refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_194 ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
                sepList (groupSepAt vg) st.groups ∗ nontrivialFreeStackSep rb0 stackRem)
              (by rw [hctx_st]; sep_frame) ?_
            exact step_ring_unlink_194 hpl hcode hsp_al hsp_bound (cs_eta hcs_b8) hvac hall hsc48 hsc0_st hlast0_st hsc48_stride_st
              hm_al hm_lim hmp_lim_raw hg_freeable hne0 hne_self rfl rfl rfl rfl rfl h_nested_304
        · -- `b8` falls through to `+0xbc` (`g.nextMeta = 0#64`, Ring Case 1):
          have hn0 : g.nextMeta = 0#64 := eq_of_beq (by simpa using hnz4)
          obtain ⟨hc1, _, _⟩ := unlink_ring_cases (vg := vg) (pl := pl) (physBudget := physBudget) (slotsBudget := slotsBudget) hvac hsc48
          obtain ⟨_, hnot_in, hctx_unl_eq, hgrp_unl_eq⟩ := hc1 hn0
          let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos none st.usageByClass
          obtain ⟨hul_unl, hmmap_post, hnested_post⟩ :=
            unlink_finalize_post hvac hall hsc48 hsc0_st hlast0_st hsc48_stride_st
              (optRIdx := none) hnot_in (Or.inl rfl)
          refine reaches_with_regs_u ?_; intro rb_bc
          refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_bc ∗ allocMetaStateSepAt vg pl stUnl physBudget slotsBudget ∗
              (groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗ sepList (groupSepAt vg) stUnl.groups ∗
               nontrivialFreeStackSep rb0 stackRem))
            (by rw [hctx_unl_eq, hgrp_unl_eq]; sep_frame) ?_
          exact step_usage_dec_bc hpl hcode (cs_eta hcs_b8) hsc48 hlast32 hul_unl rfl rfl
            fun rb_1d4 hcs_1d4 hx0_1d4 hx19_1d4 =>
              Reaches.mono_pre (by sep_frame)
                (step_finish_1d4 hpl hcode hsp_al hsp_bound hcs_1d4 (List.getElem_mem hgPos) hsc48 hm_al hm_lim hmp_lim_raw
                  hx19_1d4 hx0_1d4 hmmap_post hnested_post h_nested_304)
      -- Shared cut-point at `+0xe4` (with `0 < g.mapPages` and `Pure.sizeClassStride g.sc ≤ g.stride`):
      have h_at_e4 : 0 < g.mapPages → Pure.sizeClassStride g.sc ≤ g.stride →
          ∀ rb_e4 : MachineRegs, NontrivialFreeCalleeSaved rb0 rb_e4 →
          rb_e4.x0 = BitVec.ofNat 64 g.sc → rb_e4.x8 = BitVec.ofNat 64 g.sc →
          rb_e4.x1 = (1#32 <<< idx).zeroExtend 64 → rb_e4.x4 = g.nextMeta →
          rb_e4.x6 = BitVec.ofNat 64 g.lastIdx → rb_e4.x19 = g.metaAddr →
          Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0xe4#64)
            (ctx ∗ regsOwn rb_e4 ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
              sepList (groupSepAt vg) st.groups ∗ nontrivialFreeStackSep rb0 stackRem)
            (nontrivialFreeRecPostAt vg pl rb0 st (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem) := by
        intro hmp_pos_e4 hstride_le rb_e4 hcs_e4 hx0_e4 hx8_e4 hx1_e4 hx4_e4 hx6_e4 hx19_e4
        rw [show rb_e4 = { etaRegs rb_e4 with
              x0 := BitVec.ofNat 64 g.sc, x1 := (1#32 <<< idx).zeroExtend 64,
              x4 := g.nextMeta, x6 := BitVec.ofNat 64 g.lastIdx, x8 := BitVec.ofNat 64 g.sc, x19 := g.metaAddr } by
            dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb_e4, hx0_e4, hx1_e4, hx4_e4, hx6_e4, hx8_e4, hx19_e4, AtomSep.SimdRegs.eta_eq rb_e4.simd]]
        sym_step
        sym_branch heq_self
        · -- `e8: b.eq 0x104` (`g.metaAddr = g.nextMeta`, Singleton heuristic):
          have hn_self : g.nextMeta = g.metaAddr := (eq_of_beq (by simpa using heq_self)).symm
          refine reaches_with_regs_u ?_; intro rb_104
          exact step_okay_to_free_104 hpl hcode hsp_al hsp_bound (cs_eta hcs_e4) hvac hall hsc48 hmp_pos_e4 hstride_le
            hsc0_st hlast0_st hsc48_stride_st hm_al hm_lim hmp_lim_raw hg_freeable
            hn_self rfl rfl rfl rfl h_nested_304
        · have hne_self : g.nextMeta ≠ g.metaAddr := fun h => ne_of_beq_false (by simpa using heq_self) h.symm
          sym_branch hz4
          · -- `ec: cbz x4, 0xbc` (`g.nextMeta = 0#64`, Ring Case 1):
            have hn0 : g.nextMeta = 0#64 := eq_of_beq (by simpa using hz4)
            obtain ⟨hc1, _, _⟩ := unlink_ring_cases (vg := vg) (pl := pl) (physBudget := physBudget) (slotsBudget := slotsBudget) hvac hsc48
            obtain ⟨_, hnot_in, hctx_unl_eq, hgrp_unl_eq⟩ := hc1 hn0
            let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos none st.usageByClass
            obtain ⟨hul_unl, hmmap_post, hnested_post⟩ :=
              unlink_finalize_post hvac hall hsc48 hsc0_st hlast0_st hsc48_stride_st
                (optRIdx := none) hnot_in (Or.inl rfl)
            refine reaches_with_regs_u ?_; intro rb_bc
            refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_bc ∗ allocMetaStateSepAt vg pl stUnl physBudget slotsBudget ∗
                (groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗ sepList (groupSepAt vg) stUnl.groups ∗
                 nontrivialFreeStackSep rb0 stackRem))
              (by rw [hctx_unl_eq, hgrp_unl_eq]; sep_frame) ?_
            exact step_usage_dec_bc hpl hcode (cs_eta hcs_e4) hsc48 hlast32 hul_unl rfl rfl
              fun rb_1d4 hcs_1d4 hx0_1d4 hx19_1d4 =>
                Reaches.mono_pre (by sep_frame)
                  (step_finish_1d4 hpl hcode hsp_al hsp_bound hcs_1d4 (List.getElem_mem hgPos) hsc48 hm_al hm_lim hmp_lim_raw
                    hx19_1d4 hx0_1d4 hmmap_post hnested_post h_nested_304)
          · -- `f0 .. 100 -> +0x194` (Ring Case 3):
            have hne0 : g.nextMeta ≠ 0#64 := ne_of_beq_false (by simpa using hz4)
            have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
            let ctxAddr := pl.atomAddr malloc_contextAtomId
            have hal_act : (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)).toNat % 8 = 0 ∧ (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)).toNat + 8 ≤ 2 ^ 64 := by
              dsimp only [ctxAddr]; rw [← hmca]
              exact ⟨ctxAddr_off_align8 (0x50 + 8 * g.sc) hpl.ctx_align hpl.ctx_bound (by omega) (by omega),
                     ctxAddr_off_bound (0x50 + 8 * g.sc) 8 hpl.ctx_bound (by omega)⟩
            rw [← active_addr_lsl3 ctxAddr hsc48] at hal_act
            have hctx_st : allocMetaStateSepAt vg pl st physBudget slotsBudget =
                (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) .full (activeHeadMetaAddr st g.sc) ∗
                  mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget) := by
              rw [allocMetaStateSepAt_eq_active_split pl st hsc48 physBudget slotsBudget, ← active_addr_lsl3 ctxAddr hsc48]
            rw [hctx_st]; dsimp only [ctxAddr] at hal_act ⊢
            sym_steps 3; rw [hpl.sym_malloc_context, hmca, add_pageOf_lo12Of]; sym_steps 2
            refine reaches_with_regs_u ?_; intro rb_194
            refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_194 ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
                sepList (groupSepAt vg) st.groups ∗ nontrivialFreeStackSep rb0 stackRem)
              (by rw [hctx_st]; sep_frame) ?_
            exact step_ring_unlink_194 hpl hcode hsp_al hsp_bound (cs_eta hcs_e4) hvac hall hsc48 hsc0_st hlast0_st hsc48_stride_st
              hm_al hm_lim hmp_lim_raw hg_freeable hne0 hne_self rfl rfl rfl rfl rfl h_nested_304
      -- Step `+0x7c .. +0x88`:
      have hg_sep32 : groupSepAt vg g = (ptsToU64 (g.metaAddr + 32#64) .full flags ∗
          (ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
           ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
           ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ groupHdrOnlySep g ∗
           sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g)) := by
        rw [groupSepAt_eq_parts g]; unfold groupMetaOnlySep; dsimp only [g, flags]; sep_perm
      have hb31_sc : BitVec.getLsbD (BitVec.ofNat 64 g.sc) 31 = false :=
        (show ∀ k : Fin 48, BitVec.getLsbD (BitVec.ofNat 64 k.val) 31 = false by decide) ⟨g.sc, hsc48⟩
      have hand_sc : BitVec.ofNat 64 g.sc &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
          0#64 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = BitVec.ofNat 64 g.sc := by
        have h0 : BitVec.ofNat 64 g.sc &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = BitVec.ofNat 64 g.sc :=
          (show ∀ k : Fin 48, BitVec.ofNat 64 k.val &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = BitVec.ofNat 64 k.val by decide) ⟨g.sc, hsc48⟩
        rw [h0]; ext i hi; simp
      have hflags_hi : flags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (g.mapPages * 4096) :=
        packMetaFlags_mask_hi52 g.lastIdx g.freeable g.sc g.mapPages hmp_lim_raw
      have hlast_and : (BitVec.zeroExtend 64 (BitVec.truncate 8 flags)) &&& 0x1f#64 = BitVec.ofNat 64 g.lastIdx := by
        dsimp only [flags]; rw [hg_freeable]; exact (packMetaFlags_lo8_bits hlast32 hsc64).1
      rw [hg_sep32]; dsimp only [rb_7c]; sym_steps 3
      rw [hflags_hi, hlast_and]
      sym_branch hne_last
      · -- `88: b.ne 0xdc` (`g.lastIdx ≠ 0`):
        have hlast_ne0 : g.lastIdx ≠ 0 := by intro h0; simp [h0] at hne_last
        have hstride_eq : g.stride = Pure.sizeClassStride g.sc :=
          Pure.groupStride_multi_slot hsc48 (Or.inl hlast_ne0)
        sym_step; rw [hand_sc]
        by_cases hmp0 : g.mapPages = 0
        · rw [hmp0]; simp only [Nat.zero_mul]; sym_step
          refine reaches_with_regs_u ?_; intro rb_b8
          refine Reaches.mono_pre (by rw [hsp_g, show st.groups[gPos]'hgPos = g from rfl, hg_sep32]; sep_frame)
            (h_at_b8 rb_b8 (cs_eta hcs) rfl rfl rfl rfl rfl)
        · have hmp_pos : 0 < g.mapPages := Nat.pos_of_ne_zero hmp0
          have hnz_mp : BitVec.ofNat 64 (g.mapPages * 4096) ≠ 0#64 := by
            intro heq; have ht := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmp_lim_raw] at ht; change g.mapPages * 4096 = 0 at ht; omega
          sym_branch hz_mp
          · exact absurd (eq_of_beq (by simpa using hz_mp)) hnz_mp
          · refine reaches_with_regs_u ?_; intro rb_e4
            refine Reaches.mono_pre (by rw [hsp_g, show st.groups[gPos]'hgPos = g from rfl, hg_sep32]; sep_frame)
              (h_at_e4 hmp_pos (by rw [hstride_eq]; exact Nat.le_refl _) rb_e4 (cs_eta hcs) rfl rfl rfl rfl rfl rfl)
      · -- `88` falls through (`g.lastIdx = 0`):
        have hlast0 : g.lastIdx = 0 := by
          have hz : BitVec.ofNat 64 g.lastIdx = 0#64 := by simpa using hne_last
          have ht := congrArg BitVec.toNat hz
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
        sym_step; rw [hand_sc]
        by_cases hmp0 : g.mapPages = 0
        · rw [hmp0]; simp only [Nat.zero_mul]; sym_step
          refine reaches_with_regs_u ?_; intro rb_b8
          refine Reaches.mono_pre (by rw [hsp_g, show st.groups[gPos]'hgPos = g from rfl, hg_sep32]; sep_frame)
            (h_at_b8 rb_b8 (cs_eta hcs) rfl rfl rfl rfl rfl)
        · have hmp_pos : 0 < g.mapPages := Nat.pos_of_ne_zero hmp0
          have hnz_mp : BitVec.ofNat 64 (g.mapPages * 4096) ≠ 0#64 := by
            intro heq; have ht := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmp_lim_raw] at ht; change g.mapPages * 4096 = 0 at ht; omega
          sym_branch hz_mp
          · exact absurd (eq_of_beq (by simpa using hz_mp)) hnz_mp
          · refine reaches_with_regs_u ?_; intro rb_94
            refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_94 ∗
                (allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups ∗ nontrivialFreeStackSep rb0 stackRem))
              (by rw [hsp_g, show st.groups[gPos]'hgPos = g from rfl, hg_sep32]; sep_frame) ?_
            have hstride_mp : g.stride = g.mapPages * 4096 - 16 := by
              change Pure.groupStride g.sc g.lastIdx g.mapPages = _; simp [Pure.groupStride, hsc48, hlast0, hmp_pos]
            exact step_rodata_sc_94 hpl hcode hsc_ro (cs_eta hcs) hsc48 hmp_pos hmp_lim hflags_hi rfl rfl
              (fun hle rb_e4 hcs_e4 hx0_e4 hx8_e4 hx1_e4 _ hx4_e4 hx6_e4 hx19_e4 =>
                Reaches.mono_pre (by sep_frame)
                  (h_at_e4 hmp_pos (hstride_mp ▸ hle) rb_e4 hcs_e4 hx0_e4 hx8_e4 hx1_e4 hx4_e4 hx6_e4 hx19_e4))
              (fun rb_b8 hcs_b8 hx0_b8 hx8_b8 _ _ hx4_b8 hx6_b8 hx19_b8 =>
                Reaches.mono_pre (by sep_frame)
                  (h_at_b8 rb_b8 hcs_b8 hx0_b8 hx8_b8 hx4_b8 hx6_b8 hx19_b8))
  · -- Branch B: `g.sc = Pure.MMAP_SC` (`63`, `+0x78 -> +0x4a8 -> +0x1d4 -> +0x1e0`):
    have hgt63 : decide (BitVec.slt 0x2f#32 (BitVec.truncate 32 (BitVec.ofNat 64 Pure.MMAP_SC))) = true := by decide
    obtain ⟨hlast0_m, hmp_pos, _⟩ := hgw_wf.2.2.2.2.2.2.2.2.2.1 hsc_mmap
    dsimp only [gw0] at hlast0_m hmp_pos
    have hlinks0 := hinv_stw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 gw0 hgw0_mem
      (Or.inl (show gw0.sc ≥ 48 by change g.sc ≥ 48; rw [hsc_mmap]; decide))
    have hp0 : g.prevMeta = 0#64 := hlinks0.1
    have hn0 : g.nextMeta = 0#64 := hlinks0.2.1
    have hul_st : st.usageByClass.length = 48 := hinv_stw.2.2.2.2.1
    let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos none st.usageByClass
    have hstUnl_eq : stUnl = { st with groups := Pure.eraseAt st.groups gPos } := by
      unfold stUnl Pure.unlinkAndEraseMmapGroupState; rw [List.getElem?_eq_getElem hgPos]
    obtain ⟨hinv_u, htbl_u, hma_u, _, hnot_fmr_u, hnot_grp_u, hma_wit_u, hm_ne_u, hphys_u⟩ :=
      Pure.unlinkAndEraseMmapGroup_inv (optRIdx := none) hvac hall hmp_pos (Or.inl hsc_mmap) hul_st
    have hlast0_u := unlinkAndEraseMmapGroupState_last0_sc (gPos := gPos) (optRIdx := none) (usage' := st.usageByClass) hlast0_st
    have hmp_props := hgw_wf.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos
    dsimp only [gw0] at hmp_props
    have hg_s4 : 4 ≤ g.stride := by
      change 4 ≤ Pure.groupStride g.sc g.lastIdx g.mapPages
      rw [hsc_mmap, Pure.groupStride_mmap]; omega
    have hrings_wf := hinv_stw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hact_all : ∀ i, activeHeadMetaAddr stUnl i = activeHeadMetaAddr st i := fun i => by
      unfold activeHeadMetaAddr; rw [hstUnl_eq]; dsimp only
      cases hh : (st.activeRings.getD i []).head? with
      | none => rfl
      | some gid =>
        have hmem_i : gid ∈ st.activeRings.getD i [] := List.mem_of_head? hh
        have hne_gid : gid ≠ g.groupId := by
          intro heq
          by_cases hi_lt : i < st.activeRings.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt] at hmem_i
            obtain ⟨gx, hgx_w, hgx_id, hgx_sc⟩ := (hrings_wf i hi_lt).2.1 gid hmem_i
            have hi48 : i < 48 := by have hl : st.activeRings.length = 48 := hinv_stw.2.2.2.2.2.2.2.1; omega
            obtain ⟨k, hk_w, rfl⟩ := List.mem_iff_getElem.mp hgx_w
            have hk : k < st.groups.length := by simpa using hk_w
            by_cases hkg : k = gPos
            · subst hkg; simp [hgw_sc] at hgx_sc; rw [hsc_mmap] at hgx_sc; change 63 = i at hgx_sc; omega
            · simp only [List.getElem_set_ne (Ne.symm hkg)] at hgx_id
              exact hkg (Pure.nodup_map_getElem_eq hnd_gid hk hgPos (hgx_id.trans heq))
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi_lt)] at hmem_i; cases hmem_i
        exact Pure.find_eraseAt_metaAddr st.groups gPos hgPos gid hne_gid
    have hctx_unl_eq : allocMetaStateSepAt vg pl stUnl physBudget slotsBudget = allocMetaStateSepAt vg pl st physBudget slotsBudget := by
      rw [allocMetaStateSepAt_eq_active_split pl stUnl (sc := 0) (by decide) physBudget slotsBudget,
          allocMetaStateSepAt_eq_active_split pl st (sc := 0) (by decide) physBudget slotsBudget, hact_all 0]
      congr 1
      exact mallocCtxNonActiveSepAt_congr_ring _ physBudget slotsBudget (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) (by rw [hstUnl_eq])
        (by rw [hstUnl_eq]) (by rw [hstUnl_eq]) fun i _ => hact_all i
    have hg_sep32 : groupSepAt vg g = (ptsToU64 (g.metaAddr + 32#64) .full flags ∗
        (ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
         ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
         ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ groupHdrOnlySep g ∗
         sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g)) := by
      rw [groupSepAt_eq_parts g]; unfold groupMetaOnlySep; dsimp only [g, flags]; sep_perm
    rw [hsc_mmap, hn0]; sym_steps 3
    -- Now at `+0x1d4`:
    refine reaches_with_regs_u ?_; intro rb_1d4
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_1d4 ∗
        (ptsToU64 (g.metaAddr + 32#64) .full flags ∗
          (ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
           ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
           ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ groupHdrOnlySep g ∗
           sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g)) ∗
        allocMetaStateSepAt vg pl stUnl physBudget slotsBudget ∗ sepList (groupSepAt vg) stUnl.groups ∗
        nontrivialFreeStackSep rb0 stackRem)
      (by rw [← hg_sep32, hg_sep8, hn0, hctx_unl_eq, hstUnl_eq]; sep_frame) ?_
    dsimp only [rb_1d4]; sym_steps 2
    rw [packMetaFlags_mask_hi52 g.lastIdx g.freeable g.sc g.mapPages hmp_lim_raw]
    have hnz_mp : BitVec.ofNat 64 (g.mapPages * 4096) ≠ 0#64 := by
      intro heq; have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmp_lim_raw] at ht; change g.mapPages * 4096 = 0 at ht; omega
    sym_branch hz_mp
    · exact absurd (eq_of_beq (by simpa using hz_mp)) hnz_mp
    · refine reaches_with_regs_u ?_; intro rb_1e0
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_1e0 ∗ groupSepAt vg g ∗
          allocMetaStateSepAt vg pl stUnl physBudget slotsBudget ∗ sepList (groupSepAt vg) stUnl.groups ∗
          nontrivialFreeStackSep rb0 stackRem)
        (by rw [hg_sep32]; sep_frame) ?_
      have ⟨ma0, hma0_m, _⟩ := hma_wit_u
      have hua0_g : g.userAllocCount = 0 := userAllocCount_eq_zero_of_all_free hslots_free
      have hpool_u : ∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvWithInFlight stUnl (k + 1) := fun k hpk =>
        (Pure.PoolStructInvWithInFlight_eraseMmapGroup hpk hnd_gid hgPos hua0_g (optRIdx := none) trivial (Or.inr ⟨hsc_mmap, rfl⟩)).1
      have huac_u : UserAllocCountsEq stUnl st :=
        UserAllocCountsEq_unlinkAndEraseMmapGroup none st.usageByClass hgPos hua0_g
      have hsub_u : GroupsSubPreserved stUnl.groups st.groups :=
        GroupsSubPreserved_unlinkAndEraseMmapGroup st gPos none st.usageByClass
      have hnot_gid_u : ∀ g' ∈ stUnl.groups, g'.groupId ≠ g.groupId :=
        unlinkAndEraseMmapGroup_not_mem_groupId hnd_gid hgPos none st.usageByClass
      have her_len : stUnl.groups.length + 1 = st.groups.length := by
        rw [hstUnl_eq]; simp only [Pure.eraseAt, List.length_append, List.length_take, List.length_drop]; omega
      have hfmr_u : stUnl.freeMetaRing = st.freeMetaRing := by rw [hstUnl_eq]
      exact nontrivialFree_mmap_collapse_1e0 (g := g) hpl hcode (cs_eta hcs) hinv_u
        (initDone_eq_one_of_metaArea hinv_u hma0_m) hm_ne_u hma_wit_u hnot_fmr_u hnot_grp_u
        hmp_pos hmp_props.2.2.2.1 hg_s4 hgw_wf.2.2.2.1 hmp_props.2.2.1 (hva_eq ▸ hmp_props.2.2.2.2)
        hg_s_len hslots_free (Or.inr hsc_mmap) rfl (by dsimp only [rb_1e0, etaRegs]; rw [hsc_mmap])
        fun rbOut stOut hcsOut hinvOut htblOut hmaOut hgrpOut hfmrOut hngidOut hamcOut hpoolOut hphysOut =>
          Reaches.mono_pre (by sep_frame)
            (nontrivialFreeRec_epilogue_490 hcode hsp_al hsp_bound hcsOut hinvOut
              (fun k hpk => hpoolOut k (hpool_u k hpk))
              (htblOut.trans htbl_u) (hmaOut.trans hma_u)
              (UserAllocCountsEq.trans (UserAllocCountsEq_of_groups_eq hgrpOut) huac_u)
              ⟨hngidOut.trans (by rw [hstUnl_eq]), hamcOut.trans (by rw [hstUnl_eq]),
                by rw [hgrpOut, hfmrOut, List.length_append, List.length_singleton, hfmr_u]; omega⟩
              (by rw [hgrpOut]; exact hlast0_u) (by rw [hgrpOut]; exact hsub_u)
              (by rw [hphysOut]; exact hphys_u)
              (fun _ => ⟨rfl, by rw [hgrpOut]; exact hnot_gid_u⟩) (fun _ => rfl) (fun _ _ => rfl)
              (fun _ => ⟨g, List.getElem_mem hgPos, hmp_pos, rfl, by rw [hgrpOut]; exact hnot_gid_u⟩))

end VerifiedLibraries.Mallocng
end
