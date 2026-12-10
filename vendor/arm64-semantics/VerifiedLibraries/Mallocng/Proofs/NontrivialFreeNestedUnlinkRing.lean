/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedUnlinkStep

/-! # `okay_to_free` Heuristic & Active-Ring Unlink Helpers (`NontrivialFreeNestedUnlinkRing`) -/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Link-Field Exposure & Singleton Ring Unlink (`+0x104 .. +0x178`) -/

private def groupLinksRestSep (vg : VaGranularity) (gx : Pure.GroupDesc) : SepProp :=
  ptsToU64 (gx.metaAddr + 16#64) .full gx.groupAddr ∗
  ptsToU32 (gx.metaAddr + 24#64) .full gx.availMask ∗
  ptsToU32 (gx.metaAddr + 28#64) .full gx.freedMask ∗
  ptsToU64 (gx.metaAddr + 32#64) .full (Pure.packMetaFlags gx.lastIdx gx.freeable gx.sc gx.mapPages) ∗
  groupHdrOnlySep gx ∗ sepList (slotSep gx) gx.slots.zipIdx ∗ groupTailSepAt vg gx

private theorem groupSep_eq_links_nf {vg : VaGranularity} (gx : Pure.GroupDesc) :
    groupSepAt vg gx = (ptsToU64 gx.metaAddr .full gx.prevMeta ∗
      ptsToU64 (gx.metaAddr + 8#64) .full gx.nextMeta ∗ groupLinksRestSep vg gx) := by
  rw [groupSepAt_eq_parts gx]; unfold groupMetaOnlySep groupLinksRestSep; sep_perm

private theorem groupSep_eq_pair16 {vg : VaGranularity} (gx : Pure.GroupDesc) :
    groupSepAt vg gx = (ptsTo gx.metaAddr .full (leBytes64 gx.prevMeta ++ leBytes64 gx.nextMeta) ∗
      groupLinksRestSep vg gx) := by
  rw [groupSep_eq_links_nf gx, ptsTo_pair64_u]

private theorem groupLinksRestSep_set_links {vg : VaGranularity} (gx : Pure.GroupDesc) (p n : BitVec 64) :
    groupLinksRestSep vg { gx with prevMeta := p, nextMeta := n } = groupLinksRestSep vg gx := rfl

private theorem evalPureInstr?_ccmp_w32_imm (pc : BitVec 64) (rn : Reg) (imm5 : BitVec 5)
    (nzcv : BitVec 4) (cond : CondCode) (rb : MachineRegs) :
    evalPureInstr? pc (.condCompareImm .W32 true rn imm5 nzcv cond) rb =
      some (pc + 4#64, rb.setPState
        (if ConditionHolds cond rb.pstate then
           subPState ((rb.readReg .W32 rn).truncate 32) (BitVec.truncate 32 (imm5.zeroExtend 64))
         else PState.ofBits4 nzcv)) := by
  dsimp only [evalPureInstr?, evalCondComparePure]
  cases ConditionHolds cond rb.pstate <;> rfl

attribute [irreducible] groupLinksRestSep

/-- Singleton ring zeroing (`+0x120 -> +0x1b8 -> +0x264 -> +0x1c4` `step_post_unlink_1c4`). -/
theorem step_singleton_zero_120 {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget stackRem : Nat}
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
    (hn_self : (st.groups[gPos]'hvac.1).nextMeta = (st.groups[gPos]'hvac.1).metaAddr)
    (hx0 : rb.x0 = (st.groups[gPos]'hvac.1).metaAddr)
    (hx8 : rb.x8 = BitVec.ofNat 64 (st.groups[gPos]'hvac.1).sc)
    (hx19 : rb.x19 = (st.groups[gPos]'hvac.1).metaAddr)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId))
    (h_nested_304 : ∀ (rb1 : MachineRegs) (stMid1 : Pure.MallocngState),
      NontrivialFreeCalleeSaved rb0 rb1 → rb1.x19 = (st.groups[gPos]'hvac.1).metaAddr →
      NestedCollapseCtx st stMid1 (st.groups[gPos]'hvac.1) →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x304#64)
        (ctx ∗ regsOwn rb1 ∗ nontrivialFreeStackSep rb0 stackRem ∗
          groupSepAt vg { (st.groups[gPos]'hvac.1) with prevMeta := 0#64, nextMeta := 0#64 } ∗
          allocMetaStateSepAt vg pl stMid1 physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid1.groups)
        (nontrivialFreeRecPostAt vg pl rb0 st (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem)) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x120#64)
      (ctx ∗ regsOwn rb ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
        sepList (groupSepAt vg) st.groups ∗ nontrivialFreeStackSep rb0 stackRem)
      (nontrivialFreeRecPostAt vg pl rb0 st (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem) := by
  let g := st.groups[gPos]'hvac.1
  change g.sc < 48 at hsc48; change g.metaAddr.toNat % 8 = 0 at hm_al; change g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT at hm_lim
  obtain ⟨_, hc2, _⟩ := unlink_ring_cases (vg := vg) (pl := pl) (physBudget := physBudget) (slotsBudget := slotsBudget) hvac hsc48
  obtain ⟨_, ⟨hsc_lt, hr0, hget0, _⟩, _, hact_unl0, hnon_eq, hgrp_eq⟩ := hc2 hn_self
  let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos (some 0) st.usageByClass
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hal_act : (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)).toNat % 8 = 0 ∧ (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)).toNat + 8 ≤ 2 ^ 64 := by
    dsimp only [ctxAddr]; rw [← hmca]
    exact ⟨ctxAddr_off_align8 (0x50 + 8 * g.sc) hpl.ctx_align hpl.ctx_bound (by omega) (by omega),
           ctxAddr_off_bound (0x50 + 8 * g.sc) 8 hpl.ctx_bound (by omega)⟩
  rw [← active_addr_lsl3 ctxAddr hsc48] at hal_act
  have hm16_al : g.metaAddr.toNat % 8 = 0 ∧ g.metaAddr.toNat + 16 ≤ 2 ^ 64 := by
    have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
    exact ⟨hm_al, by omega⟩
  have hctx_st : allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) .full (activeHeadMetaAddr st g.sc) ∗
        mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget) := by
    rw [allocMetaStateSepAt_eq_active_split pl st hsc48 physBudget slotsBudget, ← active_addr_lsl3 ctxAddr hsc48]
  have hctx_unl : allocMetaStateSepAt vg pl stUnl physBudget slotsBudget =
      (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) .full 0#64 ∗
        mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget) := by
    rw [allocMetaStateSepAt_eq_active_split pl stUnl hsc48 physBudget slotsBudget, ← active_addr_lsl3 ctxAddr hsc48, hact_unl0, hnon_eq]
  rw [hctx_st, hgrp_eq, groupSep_eq_pair16 g,
      show rb = { etaRegs rb with x0 := g.metaAddr, x8 := BitVec.ofNat 64 g.sc, x19 := g.metaAddr, x20 := Arm64.Obj.pageOf ctxAddr } by
        dsimp only [etaRegs, g, ctxAddr]; conv => lhs; rw [MachineRegs.eta_eq rb, hx0, hx8, hx19, hx20, AtomSep.SimdRegs.eta_eq rb.simd]]
  sym_step; rw [hpl.sym_malloc_context, hmca, add_pageOf_lo12Of]; sym_steps 6
  -- At `+0x264`:
  sym_steps 2; rw [hpl.sym_malloc_context, hmca, add_pageOf_lo12Of]; sym_steps 2
  refine reaches_with_regs_u ?_; intro rb_1c4
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_1c4 ∗ groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
      allocMetaStateSepAt vg pl stUnl physBudget slotsBudget ∗ sepList (groupSepAt vg) stUnl.groups ∗
      nontrivialFreeStackSep rb0 stackRem)
    (by dsimp only [g]; rw [groupSep_eq_pair16 { st.groups[gPos]'hvac.1 with prevMeta := 0#64, nextMeta := 0#64 },
                            groupLinksRestSep_set_links (st.groups[gPos]'hvac.1) 0#64 0#64, hctx_unl]; sep_frame) ?_
  exact step_post_unlink_1c4 hpl hcode hsp_al hsp_bound (cs_eta hcs) hvac hall hsc48 hsc0_st hlast0_st hsc48_stride_st
    hm_al hm_lim hmp_lim_raw hg_freeable rfl rfl
    (optRIdx := some 0) ⟨hsc48, hsc_lt, hr0, hget0⟩ (Or.inl rfl) h_nested_304

/-- Singleton `okay_to_free` heuristic (`+0x104 .. +0x178`): either unlinks (`-> +0x114 -> +0x120`)
    or retains `g` in `ctx.active[sc]` and jumps to `nontrivialFreeRec_llsc_474`. -/
theorem step_okay_to_free_104 {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget stackRem : Nat}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : stackRem + 32 ≤ rb0.sp.toNat)
    (hcs : NontrivialFreeCalleeSaved rb0 rb) (hvac : Pure.VacatedSlotState st gPos idx)
    (hall : (1#32 <<< idx) + ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx)
    (hsc48 : (st.groups[gPos]'hvac.1).sc < 48)
    (hmp_pos : 0 < (st.groups[gPos]'hvac.1).mapPages)
    (hstride : Pure.sizeClassStride (st.groups[gPos]'hvac.1).sc ≤ (st.groups[gPos]'hvac.1).stride)
    (hsc0_st : ∀ gx ∈ st.groups, gx.sc = 0 → gx.activeIdx = gx.lastIdx)
    (hlast0_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)))
    (hsc48_stride_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.stride < 2 ^ 31)
    (hm_al : (st.groups[gPos]'hvac.1).metaAddr.toNat % 8 = 0)
    (hm_lim : (st.groups[gPos]'hvac.1).metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hmp_lim_raw : (st.groups[gPos]'hvac.1).mapPages * 4096 < 2 ^ 64)
    (hg_freeable : (st.groups[gPos]'hvac.1).freeable = true)
    (hn_self : (st.groups[gPos]'hvac.1).nextMeta = (st.groups[gPos]'hvac.1).metaAddr)
    (hx0 : rb.x0 = BitVec.ofNat 64 (st.groups[gPos]'hvac.1).sc)
    (hx8 : rb.x8 = BitVec.ofNat 64 (st.groups[gPos]'hvac.1).sc)
    (hx1 : rb.x1 = (1#32 <<< idx).zeroExtend 64)
    (hx19 : rb.x19 = (st.groups[gPos]'hvac.1).metaAddr)
    (h_nested_304 : ∀ (rb1 : MachineRegs) (stMid1 : Pure.MallocngState),
      NontrivialFreeCalleeSaved rb0 rb1 → rb1.x19 = (st.groups[gPos]'hvac.1).metaAddr →
      NestedCollapseCtx st stMid1 (st.groups[gPos]'hvac.1) →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x304#64)
        (ctx ∗ regsOwn rb1 ∗ nontrivialFreeStackSep rb0 stackRem ∗
          groupSepAt vg { (st.groups[gPos]'hvac.1) with prevMeta := 0#64, nextMeta := 0#64 } ∗
          allocMetaStateSepAt vg pl stMid1 physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid1.groups)
        (nontrivialFreeRecPostAt vg pl rb0 st (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem)) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x104#64)
      (ctx ∗ regsOwn rb ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
        sepList (groupSepAt vg) st.groups ∗ nontrivialFreeStackSep rb0 stackRem)
      (nontrivialFreeRecPostAt vg pl rb0 st (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem) := by
  let g := st.groups[gPos]'hvac.1
  change g.sc < 48 at hsc48
  obtain ⟨_, hc2, _⟩ := unlink_ring_cases (vg := vg) (pl := pl) (physBudget := physBudget) (slotsBudget := slotsBudget) hvac hsc48
  obtain ⟨_, ⟨hsc_lt, _, _, hring_sing⟩, hact_st, _, _, _⟩ := hc2 hn_self
  have hin_ring : ∀ hsc : g.sc < st.activeRings.length, g.groupId ∈ st.activeRings[g.sc]'hsc := by
    intro hsc; rw [hring_sing]; exact List.mem_singleton_self _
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
  -- Shared `+0x114 -> +0x120` entry for `okay_to_free = true`:
  have h_114 : ∀ rb1 : MachineRegs, NontrivialFreeCalleeSaved rb0 rb1 →
      rb1.x8 = BitVec.ofNat 64 g.sc → rb1.x19 = g.metaAddr → rb1.x20 = Arm64.Obj.pageOf ctxAddr →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x114#64)
        (ctx ∗ regsOwn rb1 ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
          sepList (groupSepAt vg) st.groups ∗ nontrivialFreeStackSep rb0 stackRem)
        (nontrivialFreeRecPostAt vg pl rb0 st (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem) := by
    intro rb1 hcs1 hx8_1 hx19_1 hx20_1
    rw [hctx_st, show rb1 = { etaRegs rb1 with x8 := BitVec.ofNat 64 g.sc, x19 := g.metaAddr, x20 := Arm64.Obj.pageOf ctxAddr } by
      dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb1, hx8_1, hx19_1, hx20_1, AtomSep.SimdRegs.eta_eq rb1.simd]]
    sym_step; rw [hpl.sym_malloc_context, hmca, add_pageOf_lo12Of]; sym_steps 2
    refine reaches_with_regs_u ?_; intro rb2
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb2 ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
        sepList (groupSepAt vg) st.groups ∗ nontrivialFreeStackSep rb0 stackRem)
      (by rw [hctx_st]; sep_frame) ?_
    exact step_singleton_zero_120 hpl hcode hsp_al hsp_bound (cs_eta hcs1) hvac hall hsc48 hsc0_st hlast0_st hsc48_stride_st
      hm_al hm_lim hmp_lim_raw hg_freeable hn_self hact_st rfl rfl rfl h_nested_304
  rw [show rb = { etaRegs rb with
        x0 := BitVec.ofNat 64 g.sc, x1 := (1#32 <<< idx).zeroExtend 64,
        x8 := BitVec.ofNat 64 g.sc, x19 := g.metaAddr } by
      dsimp only [etaRegs, g]; conv => lhs; rw [MachineRegs.eta_eq rb, hx0, hx1, hx8, hx19, AtomSep.SimdRegs.eta_eq rb.simd]]
  sym_step; sym_step; rw [hpl.sym_malloc_context, hmca]; sym_step
  sym_branch hls
  · -- `110: b.ls 0x130` taken (`7 ≤ g.sc < 39`)
    have hsc_mid : 7 ≤ g.sc ∧ g.sc < 39 ∧
        BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - BitVec.truncate 32 7#64) + 0x370#64 =
        BitVec.ofNat 64 (0x370 + (g.sc - 7)) :=
      (show ∀ k : Fin 48, decide (BitVec.truncate 32 (BitVec.ofNat 64 k.val) - BitVec.truncate 32 7#64 ≤
          BitVec.truncate 32 0x1f#64) = true →
          7 ≤ k.val ∧ k.val < 39 ∧
          BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val) - BitVec.truncate 32 7#64) + 0x370#64 =
          BitVec.ofNat 64 (0x370 + (k.val - 7)) by decide) ⟨g.sc, hsc48⟩ hls
    have hb_idx : g.sc - 7 < 32 := by omega
    have hb_addr : (ctxAddr + BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - BitVec.truncate 32 7#64)) + 0x370#64 =
        ctxAddr + BitVec.ofNat 64 (0x370 + (g.sc - 7)) := by
      rw [BitVec.add_assoc, hsc_mid.2.2]
    have hb_bnd : ((ctxAddr + BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - BitVec.truncate 32 7#64)) + 0x370#64).toNat + 1 ≤ 2 ^ 64 := by
      rw [hb_addr]; dsimp only [ctxAddr]; rw [← hmca]
      exact ctxAddr_off_bound (0x370 + (g.sc - 7)) 1 hpl.ctx_bound (by omega)
    have hctx_bounces : allocMetaStateSepAt vg pl st physBudget slotsBudget =
        (ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + (g.sc - 7))) .full [st.bounces.getD (g.sc - 7) 0#8] ∗
          (mallocCtxBouncesRestSep ctxAddr st (g.sc - 7) ∗ mallocCtxHeadSep ctxAddr st ∗
           ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗ mallocCtxMidSep ctxAddr st ∗
           mallocCtxActiveSep ctxAddr st ∗ mallocCtxUsageSep ctxAddr st ∗ mallocCtxUnmapSep ctxAddr st ∗
           ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗ mallocCtxTailSepAt vg ctxAddr st physBudget slotsBudget)) := by
      rw [allocMetaStateSep_eq_slotFields]; dsimp only [ctxAddr]; rw [← hmca, mallocCtxBouncesSep_extract _ st hb_idx]; sep_perm
    rw [hctx_bounces, ← hb_addr]
    sym_step; rw [hpl.sym_malloc_context, hmca, add_pageOf_lo12Of]; sym_steps 3
    sym_branch hls_b
    · refine reaches_with_regs_u ?_; intro rb_114
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_114 ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
          sepList (groupSepAt vg) st.groups ∗ nontrivialFreeStackSep rb0 stackRem)
        (by rw [hctx_bounces, ← hb_addr]; sep_frame)
        (h_114 rb_114 (cs_eta hcs) rfl rfl rfl)
    · -- `bounces ≥ 100` (`+0x144`): read `usageByClass[g.sc]`
      refine reaches_with_regs_u ?_; intro rb_144
      have hu_addr : ctxAddr + (BitVec.ofNat 64 g.sc + 0x3a#64) <<< 3 = ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * g.sc) := by
        rw [(show ∀ k : Fin 48, (BitVec.ofNat 64 k.val + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * k.val) by decide) ⟨g.sc, hsc48⟩]
      have hu_al : (ctxAddr + (BitVec.ofNat 64 g.sc + 0x3a#64) <<< 3).toNat % 8 = 0 ∧
          (ctxAddr + (BitVec.ofNat 64 g.sc + 0x3a#64) <<< 3).toNat + 8 ≤ 2 ^ 64 := by
        rw [hu_addr]; dsimp only [ctxAddr]; rw [← hmca]
        exact ⟨ctxAddr_off_align8 (0x1d0 + 8 * g.sc) hpl.ctx_align hpl.ctx_bound (by omega) (by omega),
               ctxAddr_off_bound (0x1d0 + 8 * g.sc) 8 hpl.ctx_bound (by omega)⟩
      have hctx_u : allocMetaStateSepAt vg pl st physBudget slotsBudget =
          (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 0x3a#64) <<< 3) .full (st.usageByClass.getD g.sc 0#64) ∗
            usageFrameSepAt vg pl st g.sc physBudget slotsBudget) := by
        rw [hu_addr]; dsimp only [ctxAddr]; rw [← hmca]
        exact allocMetaStateSep_eq_usage pl st hsc48 physBudget slotsBudget
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_144 ∗
          (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 0x3a#64) <<< 3) .full (st.usageByClass.getD g.sc 0#64) ∗
           usageFrameSepAt vg pl st g.sc physBudget slotsBudget) ∗ sepList (groupSepAt vg) st.groups ∗ nontrivialFreeStackSep rb0 stackRem)
        (by rw [← hctx_u, hctx_bounces, ← hb_addr]; sep_frame) ?_
      dsimp only [rb_144, ctxAddr] at hu_al ⊢
      sym_steps 6
      refine step_atom_pure_noReloc (off := 0x15c)
        (inst := .condCompareImm .W32 true (.gpr 6#5) 19#5 0#4 .CS)
        hcode (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
        (evalPureInstr?_ccmp_w32_imm _ _ _ _ _ _) ?_
      rw [BitVec.add_assoc, show BitVec.ofNat 64 0x15c + 4#64 = 0x160#64 from rfl]
      dsimp only [MachineRegs.setPState]
      sym_branch hle_u
      · refine reaches_with_regs_u ?_; intro rb_114b
        refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_114b ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
            sepList (groupSepAt vg) st.groups ∗ nontrivialFreeStackSep rb0 stackRem)
          (by dsimp only [ctxAddr] at hctx_u; rw [hctx_u]; sep_frame)
          (h_114 rb_114b (cs_eta hcs) rfl rfl rfl)
      · -- `!okay_to_free` (`+0x164`): retain `g` and jump to `+0x474`
        have hbr_retain : (1#32 <<< idx) + (g.freedMask ||| g.availMask) ≠ Pure.fullSlotMask32 g.lastIdx ∨
            (0 < g.mapPages ∧ Pure.sizeClassStride g.sc ≤ g.stride ∧ 7 ≤ g.sc ∧ g.sc < 39 ∧
              st.activeRings[g.sc]? = some [g.groupId]) :=
          Or.inr ⟨hmp_pos, hstride, hsc_mid.1, hsc_mid.2.1,
            (List.getElem?_eq_getElem hsc_lt).trans (congrArg some hring_sing)⟩
        refine reaches_with_regs_u ?_; intro rb_164
        refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_164 ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
            sepList (groupSepAt vg) st.groups ∗ nontrivialFreeStackSep rb0 stackRem)
          (by dsimp only [ctxAddr] at hctx_u; rw [hctx_u]; sep_frame) ?_
        dsimp only [rb_164]
        sym_branch hnz3
        · refine reaches_with_regs_u ?_; intro rb_474a
          exact Reaches.mono_pre (by sep_frame)
            (nontrivialFreeRec_llsc_474 hcode hsp_al hsp_bound (cs_eta hcs) hvac hlast0_st
              ⟨hsc48, hstride, hin_ring⟩ hbr_retain rfl rfl)
        · rw [hctx_st]; dsimp only [ctxAddr] at hal_act ⊢; sym_steps 3; rw [hact_st]
          sym_branch hne_m
          · dsimp only [g] at hne_m; simp at hne_m
          · sym_step; refine reaches_with_regs_u ?_; intro rb_474b
            exact Reaches.mono_pre (by rw [hctx_st, hact_st]; dsimp only [ctxAddr]; sep_frame)
              (nontrivialFreeRec_llsc_474 (rb := rb_474b) hcode hsp_al hsp_bound (cs_eta hcs) hvac hlast0_st
                ⟨hsc48, hstride, hin_ring⟩ hbr_retain rfl rfl)
  · refine reaches_with_regs_u ?_; intro rb_114c
    exact h_114 rb_114c (cs_eta hcs) rfl rfl rfl

/-! ## 2. Multi-Element Ring Unlink (`+0x194 .. +0x1c0`, `+0x258 .. +0x260`) -/

theorem step_ring_unlink_194 {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget stackRem : Nat}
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
    (hne0 : (st.groups[gPos]'hvac.1).nextMeta ≠ 0#64)
    (hne_self : (st.groups[gPos]'hvac.1).nextMeta ≠ (st.groups[gPos]'hvac.1).metaAddr)
    (hx0 : rb.x0 = activeHeadMetaAddr st (st.groups[gPos]'hvac.1).sc)
    (hx4 : rb.x4 = (st.groups[gPos]'hvac.1).nextMeta)
    (hx8 : rb.x8 = BitVec.ofNat 64 (st.groups[gPos]'hvac.1).sc)
    (hx19 : rb.x19 = (st.groups[gPos]'hvac.1).metaAddr)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId))
    (h_nested_304 : ∀ (rb1 : MachineRegs) (stMid1 : Pure.MallocngState),
      NontrivialFreeCalleeSaved rb0 rb1 → rb1.x19 = (st.groups[gPos]'hvac.1).metaAddr →
      NestedCollapseCtx st stMid1 (st.groups[gPos]'hvac.1) →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x304#64)
        (ctx ∗ regsOwn rb1 ∗ nontrivialFreeStackSep rb0 stackRem ∗
          groupSepAt vg { (st.groups[gPos]'hvac.1) with prevMeta := 0#64, nextMeta := 0#64 } ∗
          allocMetaStateSepAt vg pl stMid1 physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid1.groups)
        (nontrivialFreeRecPostAt vg pl rb0 st (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem)) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x194#64)
      (ctx ∗ regsOwn rb ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
        sepList (groupSepAt vg) st.groups ∗ nontrivialFreeStackSep rb0 stackRem)
      (nontrivialFreeRecPostAt vg pl rb0 st (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem) := by
  let g := st.groups[gPos]'hvac.1
  change g.sc < 48 at hsc48; change g.metaAddr.toNat % 8 = 0 at hm_al; change g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT at hm_lim
  obtain ⟨_, _, hc3⟩ := unlink_ring_cases (vg := vg) (pl := pl) (physBudget := physBudget) (slotsBudget := slotsBudget) hvac hsc48
  obtain ⟨rIdx, ⟨hsc_lt, hrIdx, hget_r⟩, hnon_eq, hhead_cases, hn_cases⟩ := hc3 hne0 hne_self
  let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos (some rIdx) st.usageByClass
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hpow64 : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hal_act : (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)).toNat % 8 = 0 ∧ (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)).toNat + 8 ≤ 2 ^ 64 := by
    dsimp only [ctxAddr]; rw [← hmca]
    exact ⟨ctxAddr_off_align8 (0x50 + 8 * g.sc) hpl.ctx_align hpl.ctx_bound (by omega) (by omega),
           ctxAddr_off_bound (0x50 + 8 * g.sc) 8 hpl.ctx_bound (by omega)⟩
  rw [← active_addr_lsl3 ctxAddr hsc48] at hal_act
  have hm_al8 : g.metaAddr.toNat % 8 = 0 ∧ g.metaAddr.toNat + 8 ≤ 2 ^ 64 := ⟨hm_al, by omega⟩
  have hm_al16 : g.metaAddr.toNat % 8 = 0 ∧ g.metaAddr.toNat + 16 ≤ 2 ^ 64 := ⟨hm_al, by omega⟩
  obtain ⟨_, _, hm8_al8, hm8_b8, _, _⟩ := metaAddr_off_bounds hm_al hm_lim
  have hctx_st : allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) .full (activeHeadMetaAddr st g.sc) ∗
        mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget) := by
    rw [allocMetaStateSepAt_eq_active_split pl st hsc48 physBudget slotsBudget, ← active_addr_lsl3 ctxAddr hsc48]
  -- Shared continuation at `+0x1ac` after neighbor links `gp.next` and `gn.prev` have been updated:
  have h_1ac : ∀ rb1 : MachineRegs, NontrivialFreeCalleeSaved rb0 rb1 →
      rb1.x0 = activeHeadMetaAddr st g.sc → rb1.x1 = ctxAddr →
      rb1.x3 = BitVec.ofNat 64 g.sc + 10#64 → rb1.x8 = BitVec.ofNat 64 g.sc →
      rb1.x19 = g.metaAddr → rb1.x20 = Arm64.Obj.pageOf ctxAddr →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x1ac#64)
        (ctx ∗ regsOwn rb1 ∗ groupSepAt vg g ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
          sepList (groupSepAt vg) stUnl.groups ∗ nontrivialFreeStackSep rb0 stackRem)
        (nontrivialFreeRecPostAt vg pl rb0 st (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem) := by
    intro rb1 hcs1 hx0_1 hx1_1 hx3_1 hx8_1 hx19_1 hx20_1
    rw [hctx_st, show rb1 = { etaRegs rb1 with
          x0 := activeHeadMetaAddr st g.sc, x1 := ctxAddr,
          x3 := BitVec.ofNat 64 g.sc + 10#64, x8 := BitVec.ofNat 64 g.sc, x19 := g.metaAddr, x20 := Arm64.Obj.pageOf ctxAddr } by
        dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb1, hx0_1, hx1_1, hx3_1, hx8_1, hx19_1, hx20_1, AtomSep.SimdRegs.eta_eq rb1.simd]]
    rcases hhead_cases with ⟨hr0, hact_st, hact_unl, hPos, hhPos, hact_hg, hav0_h, hna_h, hm_ne_h, hm_al_h, hm_lim_h, hg8_bnd_h, gid_h, rest_h, hring_h, hgid_h, hsc_h, hact_le_h⟩ | ⟨_, hact_ne, hact_same⟩
    · -- `rIdx = 0` (`g` is ring head): `1b4` branches to `258`, updates `ctx.active[g.sc] := g.nextMeta`, zeroes `[x19]`, activates new head at `264`
      have hctx_unl : allocMetaStateSepAt vg pl stUnl physBudget slotsBudget =
          (ptsToU64 (ctxAddr + (BitVec.ofNat 64 g.sc + 10#64) <<< 3) .full g.nextMeta ∗
            mallocCtxNonActiveSepAt vg ctxAddr st g.sc physBudget slotsBudget) := by
        rw [allocMetaStateSepAt_eq_active_split pl stUnl hsc48 physBudget slotsBudget, ← active_addr_lsl3 ctxAddr hsc48, hact_unl, hnon_eq]
      rw [hact_st, groupSep_eq_links_nf g]
      sym_steps 2
      sym_branch heq1
      · sym_steps 3
        refine reaches_with_regs_u ?_; intro rb_1b8
        refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_1b8 ∗
            ptsTo g.metaAddr .full (leBytes64 g.prevMeta ++ leBytes64 g.nextMeta) ∗
            groupLinksRestSep vg g ∗ allocMetaStateSepAt vg pl stUnl physBudget slotsBudget ∗
            sepList (groupSepAt vg) stUnl.groups ∗ nontrivialFreeStackSep rb0 stackRem)
          (by rw [← ptsTo_pair64_u, hctx_unl]; sep_frame) ?_
        dsimp only [rb_1b8]; sym_steps 3
        refine reaches_with_regs_u ?_; intro rb_264
        refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_264 ∗ allocMetaStateSepAt vg pl stUnl physBudget slotsBudget ∗
            sepList (groupSepAt vg) stUnl.groups ∗
            (groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗ nontrivialFreeStackSep rb0 stackRem))
          (by dsimp only [g]; rw [groupSep_eq_pair16 { st.groups[gPos]'hvac.1 with prevMeta := 0#64, nextMeta := 0#64 },
                                  groupLinksRestSep_set_links (st.groups[gPos]'hvac.1) 0#64 0#64]; sep_frame) ?_
        exact step_activate_264_some hpl hcode (cs_eta hcs1) hsc48 hhPos rfl rfl hact_hg hav0_h hna_h hm_ne_h hm_al_h hm_lim_h hg8_bnd_h
          fun rb_1c4 hcs_1c4 hx19_1c4 hx20_1c4 =>
            Reaches.mono_pre (by sep_frame)
              (step_post_unlink_1c4 hpl hcode hsp_al hsp_bound hcs_1c4 hvac hall hsc48 hsc0_st hlast0_st hsc48_stride_st
                hm_al hm_lim hmp_lim_raw hg_freeable hx19_1c4 hx20_1c4
                (optRIdx := some rIdx) ⟨hsc48, hsc_lt, hrIdx, hget_r⟩
                (Or.inr ⟨hPos, hhPos, gid_h, rest_h, hring_h, hgid_h, hsc_h, hav0_h, hact_le_h, rfl⟩) h_nested_304)
      · exact absurd rfl (ne_of_beq_false heq1)
    · -- `0 < rIdx` (`g` is non-head): neither `1b4` nor `1c0` branches; `allocMetaStateSepAt` unchanged
      have hctx_unl : allocMetaStateSepAt vg pl stUnl physBudget slotsBudget = allocMetaStateSepAt vg pl st physBudget slotsBudget := by
        rw [allocMetaStateSepAt_eq_active_split pl stUnl hsc48 physBudget slotsBudget,
            allocMetaStateSepAt_eq_active_split pl st hsc48 physBudget slotsBudget, hact_same, hnon_eq]
      rw [groupSep_eq_pair16 g]; sym_steps 2
      sym_branch heq1
      · exact absurd (eq_of_beq (by simpa using heq1)).symm hact_ne
      · sym_steps 3
        refine reaches_with_regs_u ?_; intro rb_1c4
        refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_1c4 ∗ groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
            allocMetaStateSepAt vg pl stUnl physBudget slotsBudget ∗ sepList (groupSepAt vg) stUnl.groups ∗
            nontrivialFreeStackSep rb0 stackRem)
          (by dsimp only [g]; rw [groupSep_eq_pair16 { st.groups[gPos]'hvac.1 with prevMeta := 0#64, nextMeta := 0#64 },
                                  groupLinksRestSep_set_links (st.groups[gPos]'hvac.1) 0#64 0#64, hctx_unl, hctx_st]; sep_frame) ?_
        exact step_post_unlink_1c4 hpl hcode hsp_al hsp_bound (cs_eta hcs1) hvac hall hsc48 hsc0_st hlast0_st hsc48_stride_st
          hm_al hm_lim hmp_lim_raw hg_freeable rfl rfl
          (optRIdx := some rIdx) ⟨hsc48, hsc_lt, hrIdx, hget_r⟩ (Or.inl rfl) h_nested_304
  -- Step `+0x194 .. +0x1a8` across 2-element vs `≥ 3`-element ring neighbor shapes:
  rw [show rb = { etaRegs rb with
        x0 := activeHeadMetaAddr st g.sc, x4 := g.nextMeta,
        x8 := BitVec.ofNat 64 g.sc, x19 := g.metaAddr, x20 := Arm64.Obj.pageOf ctxAddr } by
      dsimp only [etaRegs, g, ctxAddr]; conv => lhs; rw [MachineRegs.eta_eq rb, hx0, hx4, hx8, hx19, hx20, AtomSep.SimdRegs.eta_eq rb.simd]]
  rcases hn_cases with ⟨gp, _, _, hgp_eq_p, hgn_eq_gp, hgp_al, hgp_lim, hgrp_pre, hgrp_post⟩ |
      ⟨gp, _, gn, _, _, _, _, hgp_eq_p, hgn_eq_n, hgp_al, hgp_lim, hgn_al, hgn_lim, hgrp_pre, hgrp_post⟩
  · -- 2-element ring (`gp` is both `prev` and `next` of `g`):
    obtain ⟨_, _, hgp8_al, hgp8_b, _, _⟩ := metaAddr_off_bounds hgp_al hgp_lim
    have hgp0_al : gp.metaAddr.toNat % 8 = 0 ∧ gp.metaAddr.toNat + 8 ≤ 2 ^ 64 := ⟨hgp_al, by omega⟩
    rw [hgrp_pre, groupSep_eq_links_nf g, groupSep_eq_links_nf gp, ← hgp_eq_p, hgn_eq_gp]
    sym_step; sym_step; rw [hpl.sym_malloc_context, hmca, add_pageOf_lo12Of]; sym_steps 4
    refine reaches_with_regs_u ?_; intro rb1
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb1 ∗ groupSepAt vg g ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
        sepList (groupSepAt vg) stUnl.groups ∗ nontrivialFreeStackSep rb0 stackRem)
      (by rw [← hgrp_post, groupSep_eq_links_nf g, groupSep_eq_links_nf { gp with prevMeta := gp.metaAddr, nextMeta := gp.metaAddr },
              groupLinksRestSep_set_links gp gp.metaAddr gp.metaAddr, ← hgp_eq_p, hgn_eq_gp]; sep_frame)
      (h_1ac rb1 (cs_eta hcs) rfl rfl rfl rfl rfl rfl)
  · -- `≥ 3`-element ring (`gp ≠ gn`):
    obtain ⟨_, _, hgp8_al, hgp8_b, _, _⟩ := metaAddr_off_bounds hgp_al hgp_lim
    have hgn0_al : gn.metaAddr.toNat % 8 = 0 ∧ gn.metaAddr.toNat + 8 ≤ 2 ^ 64 := ⟨hgn_al, by omega⟩
    rw [hgrp_pre, groupSep_eq_links_nf g, groupSep_eq_links_nf gp, groupSep_eq_links_nf gn, ← hgp_eq_p, ← hgn_eq_n]
    sym_step; sym_step; rw [hpl.sym_malloc_context, hmca, add_pageOf_lo12Of]; sym_steps 4
    refine reaches_with_regs_u ?_; intro rb1
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb1 ∗ groupSepAt vg g ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
        sepList (groupSepAt vg) stUnl.groups ∗ nontrivialFreeStackSep rb0 stackRem)
      (by rw [← hgrp_post, groupSep_eq_links_nf g, groupSep_eq_links_nf { gp with nextMeta := gn.metaAddr },
              groupSep_eq_links_nf { gn with prevMeta := gp.metaAddr },
              groupLinksRestSep_set_links gp gp.prevMeta gn.metaAddr,
              groupLinksRestSep_set_links gn gp.metaAddr gn.nextMeta, ← hgp_eq_p, ← hgn_eq_n]; sep_frame)
      (h_1ac rb1 (cs_eta hcs) rfl rfl rfl rfl rfl rfl)


end VerifiedLibraries.Mallocng
end
