/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedBase

/-! # Recursive Nested-Group Collapse (`+0x390 .. +0x404 -> +0x224`, `NontrivialFreeNested`) -/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Stepping `get_meta` Suffix (`+0x390 .. +0x3fc`) & Full `get_meta` (`+0x304 .. +0x3fc`) -/

private theorem bitvec32_slt_ofNat {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 a).slt (BitVec.ofNat 32 b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide]
  have hta : (BitVec.ofNat 32 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  have htb : (BitVec.ofNat 32 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  rw [hta, htb]
  exact decide_eq_decide.mpr ⟨by omega, by omega⟩

theorem bitvec32_sle_ofNat {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 a).sle (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  rw [BitVec.sle_eq_decide]
  have hta : (BitVec.ofNat 32 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
  have htb : (BitVec.ofNat 32 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
  rw [hta, htb]; exact decide_eq_decide.mpr ⟨by omega, by omega⟩

/-- Steps `+0x390 .. +0x3fc`: verifies `meta_area.check == ctx.secret`, loads `.rodata`
    `malloc_size_classes[pg.sc]` (`pg.sc < 48`), verifies `pidx * u ≤ off16 < (pidx + 1) * u`,
    and verifies `off16 ≤ pg.mapPages * 256 - 1` when `pg.mapPages > 0`. -/
theorem step_nested_get_meta_390 {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rbMid : MachineRegs} {st0 stMid : Pure.MallocngState} {g : Pure.GroupDesc}
    {physBudget slotsBudget : Nat} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hcs : NontrivialFreeCalleeSaved rb0 rbMid)
    (hctx : NestedCollapseCtx st0 stMid g)
    (hx0 : rbMid.x0 = (stMid.groups[hctx.pPosMid]'hctx.hpMid).metaAddr)
    (hx1 : rbMid.x1 = BitVec.ofNat 64 hctx.pidx)
    (hx3 : rbMid.x3 = g.groupAddr)
    (hx4 : rbMid.x4 = BitVec.zeroExtend 64 (BitVec.ofNat 16
      (hctx.pidx * ((stMid.groups[hctx.pPosMid]'hctx.hpMid).stride / 16) + hctx.poff)))
    (hx19 : rbMid.x19 = g.metaAddr)
    (hcont : ∀ rb1 : MachineRegs, NontrivialFreeCalleeSaved rb0 rb1 →
      rb1.x0 = (stMid.groups[hctx.pPosMid]'hctx.hpMid).metaAddr →
      rb1.x1 = BitVec.ofNat 64 hctx.pidx →
      rb1.x3 = g.groupAddr →
      rb1.x19 = g.metaAddr →
      rb1.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x3fc#64)
        (ctx ∗ regsOwn rb1 ∗
          allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗
          sepList (groupSepAt vg) stMid.groups ∗ F) post) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x390#64)
      (ctx ∗ regsOwn rbMid ∗
        allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗
        sepList (groupSepAt vg) stMid.groups ∗ F) post := by
  have hlim64 : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hpow48 : 2 ^ 48 < 2 ^ 64 := by decide
  have hlim_val : USER_VA_LIMIT = 2 ^ 48 := rfl
  let pg := stMid.groups[hctx.pPosMid]'hctx.hpMid
  let pidx := hctx.pidx
  let poff := hctx.poff
  let baseOff := pidx * (pg.stride / 16)
  let off16 := baseOff + poff
  let u := Pure.sizeClassUnits pg.sc
  have hpg_sc48 : pg.sc < 48 := hctx.hpg_sc48
  obtain ⟨_, hu_max⟩ := sizeClassUnits_le8191 hpg_sc48
  change u ≤ 8191 at hu_max
  obtain ⟨_, hpidx32, _, _, _, hoff16_lt, _, _, hu_lo, hu_hi, hu_20, hmp_fn⟩ := nested_parent_geom hctx
  change pidx < 32 at hpidx32
  change off16 < 65536 at hoff16_lt
  change pidx * u ≤ off16 at hu_lo
  change off16 < (pidx + 1) * u at hu_hi
  change (pidx + 1) * u < 2 ^ 20 at hu_20
  obtain ⟨ma_pg, hma_pg_mem, k_pg, hk_pg, hpgm_eq, _, hma_pg_al, hma_pg_lim, hma_pg_ns⟩ := hctx.hma_pg
  have hns101 : ma_pg.carvedSlots ≤ 101 := hma_pg_ns
  obtain ⟨maIdx, hmaIdx, hma_get⟩ := List.mem_iff_getElem.mp hma_pg_mem
  have hpgm_tn : pg.metaAddr.toNat = ma_pg.base.toNat + (24 + 40 * k_pg) := by
    change (stMid.groups[hctx.pPosMid]'hctx.hpMid).metaAddr.toNat = _
    rw [hpgm_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 24 + 40 * k_pg < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hpgm_al : pg.metaAddr.toNat % 8 = 0 := by rw [hpgm_tn]; omega
  have hpgm_lim : pg.metaAddr.toNat + 40 ≤ USER_VA_LIMIT := by rw [hpgm_tn]; omega
  obtain ⟨_, ⟨hpgm32_al, hpgm32_b8⟩⟩ := meta_off16_32_align hpgm_al hpgm_lim
  have hpgm32_b2 : (pg.metaAddr + 32#64).toNat % 2 = 0 ∧ (pg.metaAddr + 32#64).toNat + 2 ≤ 2 ^ 64 :=
    ⟨by omega, by omega⟩
  have hctx_al8 : (pl.atomAddr malloc_contextAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr malloc_contextAtom.id).toNat + 8 ≤ 2 ^ 64 :=
    ⟨hpl.ctx_align, by have := hpl.ctx_bound; omega⟩
  have hctx_al8_sym : (pl.symAddr "__malloc_context").toNat % 8 = 0 ∧
      (pl.symAddr "__malloc_context").toNat + 8 ≤ 2 ^ 64 := by
    rw [hpl.sym_malloc_context]; exact hctx_al8
  have hma_al8 : ma_pg.base.toNat % 8 = 0 ∧ ma_pg.base.toNat + 8 ≤ 2 ^ 64 := ⟨by omega, by omega⟩
  -- `.rodata` duplicate for `sizeClassUnits pg.sc`:
  have hdup : (ctx ∗ regsOwn rbMid ∗ allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗
      sepList (groupSepAt vg) stMid.groups ∗ F) ⊢
      (ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * pg.sc)) .discarded
        (BitVec.ofNat 16 u) ∗
        (ctx ∗ regsOwn rbMid ∗ allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗
          sepList (groupSepAt vg) stMid.groups ∗ F)) :=
    extract_pers (Entails.trans (sepConj_elim_left ctx _) (Entails.trans hsc_ro (roData_sizeClass_u16 hctx.hpg_sc48)))
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbMid ∗
      ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * pg.sc)) .discarded (BitVec.ofNat 16 u) ∗
      allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid.groups ∗ F)
    (Entails.trans hdup (by sep_frame)) ?_
  refine Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _)
    (Entails.trans hsc_ro (roDataAtomLoaded_bounds malloc_size_classesAtom pl))) fun ⟨hsc_al0, hsc_bnd0⟩ => ?_
  let scAddr := pl.atomAddr malloc_size_classesAtom.id
  have hal_sc : (scAddr + BitVec.ofNat 64 (2 * pg.sc)).toNat % 2 = 0 ∧
      (scAddr + BitVec.ofNat 64 (2 * pg.sc)).toNat + 2 ≤ 2 ^ 64 := by
    have hsc48_pg : pg.sc < 48 := hctx.hpg_sc48
    have hdvd2 : 2 ∣ Nat.max malloc_size_classesAtom.align 1 := by decide
    have hsc_al2 : scAddr.toNat % 2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd2 (Nat.dvd_of_mod_eq_zero hsc_al0))
    have hsz : malloc_size_classesAtom.size = 96 := by decide
    have hsc_bnd1 : scAddr.toNat + 96 ≤ 2 ^ 48 := by dsimp only [scAddr]; rw [← hsz]; exact hsc_bnd0
    have ht : (scAddr + BitVec.ofNat 64 (2 * pg.sc)).toNat = scAddr.toNat + 2 * pg.sc := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 2 * pg.sc < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    exact ⟨by rw [ht]; omega, by rw [ht]; omega⟩
  -- Expose `pgFlags` at `pg.metaAddr + 32` and `secret` from `allocMetaStateSepAt`:
  let pgFlags := Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages
  obtain ⟨hsp_pg, _⟩ := sepList_pos_split (groupSepAt vg) stMid.groups hctx.hpMid pg
  obtain ⟨PgRest, hpg_fl_sep⟩ : ∃ PgRest : SepProp, groupSepAt vg pg =
      (ptsToU64 (pg.metaAddr + 32#64) .full pgFlags ∗ PgRest) := by
    obtain ⟨MetaRest, hmeta_sep⟩ : ∃ R : SepProp, groupMetaOnlySep pg =
        (ptsToU64 (pg.metaAddr + 32#64) .full pgFlags ∗ R) :=
      ⟨ptsToU64 pg.metaAddr .full pg.prevMeta ∗ ptsToU64 (pg.metaAddr + 8#64) .full pg.nextMeta ∗
        ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
        ptsToU32 (pg.metaAddr + 24#64) .full pg.availMask ∗ ptsToU32 (pg.metaAddr + 28#64) .full pg.freedMask,
        by unfold groupMetaOnlySep; dsimp only [pgFlags]; ac_rfl⟩
    refine ⟨MetaRest ∗ groupHdrOnlySep pg ∗ sepList (slotSep pg) pg.slots.zipIdx ∗ groupTailSepAt vg pg, ?_⟩
    rw [groupSepAt_eq_parts pg, hmeta_sep]; ac_rfl
  obtain ⟨AmRest, ham_sp⟩ := allocMetaStateSep_secret_area_split (vg := vg) pl stMid hmaIdx physBudget slotsBudget
  rw [hma_get] at ham_sp
  obtain ⟨_, hpg_fl16⟩ := ptsToU64_lo8_lo16_eq (pg.metaAddr + 32#64) pgFlags
  dsimp only [pgFlags] at hpg_fl16
  have hpg_page : pg.metaAddr &&& 0xfffffffffffff000#64 = ma_pg.base := by
    change (stMid.groups[hctx.pPosMid]'hctx.hpMid).metaAddr &&& _ = _
    rw [hpgm_eq]
    exact page_mask_metaArea_nf hma_pg_al hma_pg_lim (by omega)
  -- Step `+0x390 .. +0x3b4`:
  rw [hsp_pg, show stMid.groups[hctx.pPosMid]'hctx.hpMid = pg from rfl, hpg_fl_sep, ham_sp,
      show rbMid = { etaRegs rbMid with
        x0 := pg.metaAddr, x1 := BitVec.ofNat 64 pidx, x3 := g.groupAddr,
        x4 := BitVec.zeroExtend 64 (BitVec.ofNat 16 off16), x19 := g.metaAddr } by
        dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rbMid, hx0, hx1, hx3, hx4, hx19,
          AtomSep.SimdRegs.eta_eq rbMid.simd]]
  unfold ptsToU64 ptsToU16 at hpg_fl16 ⊢
  sym_step
  rw [hpg_page, ← hpl.sym_malloc_context]
  sym_steps 5
  rw [hpl.sym_malloc_context, hpg_fl16]
  sym_steps 2
  have hsc64 : pg.sc < 64 := by omega
  try simp only [beq_self_eq_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [packMetaFlags_lo16_ubfx6_nf pg.lastIdx pg.freeable pg.mapPages hsc64]
  sym_step
  sym_branch hhi
  · exfalso
    exact (by decide : ∀ k : Fin 48,
      ¬(decide (BitVec.truncate 32 47#64 < BitVec.truncate 32 (BitVec.ofNat 64 k.val)) = true))
      ⟨pg.sc, hpg_sc48⟩ hhi
  · -- Step `+0x3b8 .. +0x3dc`:
    refine reaches_recombine_mem hpg_fl16 (by sep_frame; exact Entails.refl _) ?_
    have haddr_sc : scAddr + BitVec.ofNat 64 (2 * pg.sc) =
        scAddr + BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 pg.sc)) <<< 1 := by
      rw [(by decide : ∀ k : Fin 48,
        BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val)) <<< 1 =
          BitVec.ofNat 64 (2 * k.val)) ⟨pg.sc, hpg_sc48⟩]
    rw [haddr_sc] at hal_sc ⊢
    sym_step; rw [hpl.sym_size_classes]; sym_steps 3
    have hw4_z32 : BitVec.zeroExtend 32 (BitVec.ofNat 16 off16) = BitVec.ofNat 32 off16 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hoff16_lt, Nat.mod_eq_of_lt (show off16 < 2 ^ 32 by omega)]
    have hu_z32 : BitVec.zeroExtend 32 (BitVec.ofNat 16 u) = BitVec.ofNat 32 u := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (show u < 2 ^ 16 by omega), Nat.mod_eq_of_lt (show u < 2 ^ 32 by omega)]
    have hpidx_t32 : BitVec.truncate 32 (BitVec.ofNat 64 pidx) = BitVec.ofNat 32 pidx := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, Nat.mod_eq_of_lt (show pidx < 2 ^ 32 by omega)]
    have hw5_mul : BitVec.truncate 32 0#64 + BitVec.truncate 32 (BitVec.ofNat 64 pidx) *
        BitVec.zeroExtend 32 (BitVec.ofNat 16 u) = BitVec.ofNat 32 (pidx * u) := by
      rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, BitVec.zero_add, hpidx_t32, hu_z32]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (show pidx < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show u < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show pidx * u < 2 ^ 32 by omega)]
    have hw2_add : BitVec.zeroExtend 32 (BitVec.ofNat 16 u) + BitVec.ofNat 32 (pidx * u) =
        BitVec.ofNat 32 ((pidx + 1) * u) := by
      rw [hu_z32]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, Nat.add_one_mul, Nat.add_comm (pidx * u) u]
      simp [Nat.mod_eq_of_lt (show u < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show pidx * u < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show u + pidx * u < 2 ^ 32 by omega)]
    have hw2_add' : BitVec.ofNat 32 (pidx * u) + BitVec.zeroExtend 32 (BitVec.ofNat 16 u) =
        BitVec.ofNat 32 ((pidx + 1) * u) := by rw [BitVec.add_comm]; exact hw2_add
    sym_branch hlt_br
    · exfalso
      rw [hw4_z32, hw5_mul, bitvec32_slt_ofNat (by omega) (by omega)] at hlt_br
      have := of_decide_eq_true hlt_br; omega
    · sym_steps 2
      sym_branch hge_br
      · exfalso
        try rw [hw4_z32] at hge_br; try rw [hw5_mul] at hge_br
        try rw [hw2_add] at hge_br; try rw [hw2_add'] at hge_br
        try rw [bitvec32_sle_ofNat (by omega) (by omega)] at hge_br
        simp [show ¬((pidx + 1) * u ≤ off16) by omega] at hge_br
      · -- Step `+0x3dc .. +0x3fc`:
        have hmp_lim_pg : pg.mapPages * 4096 < 2 ^ 64 := by
          by_cases hmp0 : pg.mapPages = 0
          · rw [hmp0]; decide
          · have hlim_mp : pg.mapPages * 4096 ≤ USER_VA_LIMIT := (hmp_fn (Nat.pos_of_ne_zero hmp0)).2
            omega
        have hpg_hi52 : pgFlags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (pg.mapPages * 4096) :=
          packMetaFlags_mask_hi52 pg.lastIdx pg.freeable pg.sc pg.mapPages hmp_lim_pg
        sym_steps 2
        have hrefold : ∀ rbF : MachineRegs,
            (ctx ∗ regsOwn rbF ∗
              ptsTo (scAddr + BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 pg.sc)) <<< 1) .discarded
                (leBytes16 (BitVec.ofNat 16 u)) ∗
              ptsTo (pl.atomAddr malloc_contextAtom.id) .full (leBytes64 stMid.secret) ∗
              ptsTo ma_pg.base .full (leBytes64 stMid.secret) ∗ AmRest ∗
              ptsTo (pg.metaAddr + 32#64) .full (leBytes64 pgFlags) ∗ PgRest ∗
              sepList (groupSepAt vg) (Pure.eraseAt stMid.groups hctx.pPosMid) ∗ F) ⊢
            (ctx ∗ regsOwn rbF ∗
              allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid.groups ∗ F) := by
          intro rbF
          rw [hsp_pg, show stMid.groups[hctx.pPosMid]'hctx.hpMid = pg from rfl, hpg_fl_sep, ham_sp]
          unfold ptsToU64
          exact Entails.trans (by sep_frame : _ ⊢
            ptsTo (scAddr + BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 pg.sc)) <<< 1) .discarded
              (leBytes16 (BitVec.ofNat 16 u)) ∗ _) (sepConj_elim_right _ _)
        sym_branch hmp_eq0
        · refine reaches_with_regs_u ?_; intro rb1
          exact Reaches.mono_pre (by sep_frame) (Reaches.mono_pre (hrefold rb1)
            (hcont rb1 (cs_eta hcs) rfl rfl rfl rfl rfl))
        · have hmp_pos : 0 < pg.mapPages := by
            by_cases h0 : pg.mapPages = 0
            · exfalso; rw [hpg_hi52, h0] at hmp_eq0; simp at hmp_eq0
            · exact Nat.pos_of_ne_zero h0
          obtain ⟨hoff_le_mp, hmp_lim_u⟩ := hmp_fn hmp_pos
          change off16 ≤ pg.mapPages * 256 - 1 at hoff_le_mp
          change pg.mapPages * 4096 ≤ USER_VA_LIMIT at hmp_lim_u
          have hx2_mp : ((pgFlags &&& 0xfffffffffffff000#64) >>> 4) - 1#64 =
              BitVec.ofNat 64 (pg.mapPages * 256 - 1) := by
            rw [hpg_hi52]; apply BitVec.eq_of_toNat_eq
            have h1 : (BitVec.ofNat 64 (pg.mapPages * 4096) >>> 4).toNat = pg.mapPages * 256 := by
              rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : pg.mapPages * 4096 < 2 ^ 64), Nat.shiftRight_eq_div_pow]
              omega
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; simp; omega), h1]
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pg.mapPages * 256 - 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
          have hoff_z64 : BitVec.zeroExtend 64 (BitVec.ofNat 16 off16) = BitVec.ofNat 64 off16 := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hoff16_lt, Nat.mod_eq_of_lt (show off16 < 2 ^ 64 by omega)]
          sym_steps 4
          sym_branch hlo_br
          · exfalso
            have hite_lsr :
                (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
                  (pgFlags &&& 0xfffffffffffff000#64) >>> 4
                else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
                  (pgFlags &&& 0xfffffffffffff000#64).sshiftRight 4
                else
                  (pgFlags &&& 0xfffffffffffff000#64) >>> 4 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 60 - 1)) =
                (pgFlags &&& 0xfffffffffffff000#64) >>> 4 := rfl
            rw [hite_lsr, hx2_mp, hoff_z64] at hlo_br
            have hlt_bv := of_decide_eq_true hlo_br
            rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pg.mapPages * 256 - 1 < 2 ^ 64),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off16 < 2 ^ 64)] at hlt_bv
            omega
          · refine reaches_with_regs_u ?_; intro rb1
            exact Reaches.mono_pre (by sep_frame) (Reaches.mono_pre (hrefold rb1)
              (hcont rb1 (cs_eta hcs) rfl rfl rfl rfl rfl))

/-- Full `get_meta(g.groupAddr)` check (`+0x304 .. +0x3fc`), composing `+0x304 .. +0x390`
    and `+0x390 .. +0x3fc`. -/
theorem step_nested_get_meta_304 {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {st0 stMid : Pure.MallocngState} {g : Pure.GroupDesc}
    {physBudget slotsBudget : Nat} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hcs : NontrivialFreeCalleeSaved rb0 rb) (hx19 : rb.x19 = g.metaAddr)
    (hctx : NestedCollapseCtx st0 stMid g)
    (hm_al : g.metaAddr.toNat % 8 = 0) (hm_lim : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hcont : ∀ rb1 : MachineRegs, NontrivialFreeCalleeSaved rb0 rb1 →
      rb1.x0 = (stMid.groups[hctx.pPosMid]'hctx.hpMid).metaAddr →
      rb1.x1 = BitVec.ofNat 64 hctx.pidx →
      rb1.x3 = g.groupAddr →
      rb1.x19 = g.metaAddr →
      rb1.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x3fc#64)
        (ctx ∗ regsOwn rb1 ∗
          groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
          allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗
          sepList (groupSepAt vg) stMid.groups ∗ F) post) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x304#64)
      (ctx ∗ regsOwn rb ∗
        groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
        allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗
        sepList (groupSepAt vg) stMid.groups ∗ F) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_nested_get_meta_304a (vg := vg) (F := allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗ F)
      hcode hcs hx19 hctx hm_al hm_lim fun rbMid hcsM hx0M hx1M hx3M hx4M hx19M => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (step_nested_get_meta_390 (vg := vg) (physBudget := physBudget) (slotsBudget := slotsBudget)
      (F := groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗ F)
      hpl hcode hsc_ro hcsM hctx hx0M hx1M hx3M hx4M hx19M fun rb1 hcs1 hx0_1 hx1_1 hx3_1 hx19_1 hx20_1 => ?_)
  exact Reaches.mono_pre (by sep_perm) (hcont rb1 hcs1 hx0_1 hx1_1 hx3_1 hx19_1 hx20_1)

/-! ## 2. Spatial Collapse, Recursive Call & `free_meta` Push (`nontrivialFree_nested_304`) -/

/-- Cut-point `+0x304`: collapses an all-free nested child group back into its parent's slot,
    recursively invokes `nontrivial_free(pg.metaAddr, pidx)` (`g.sc < pg.sc < 48`), and pushes
    `g.metaAddr` onto `freeMetaRing` at `+0x224 -> +0x490`. -/
theorem nontrivialFree_nested_304 {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {st0 stMid : Pure.MallocngState} {g : Pure.GroupDesc}
    {physBudget slotsBudget stackRem : Nat}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : stackRem + 32 ≤ rb0.sp.toNat)
    (hneed : nontrivialFreeStackNeed g.sc ≤ stackRem + 32)
    (hcs : NontrivialFreeCalleeSaved rb0 rb) (hx19 : rb.x19 = g.metaAddr)
    (hctx : NestedCollapseCtx st0 stMid g)
    (h_rec : ∀ (rbCall : MachineRegs) (stRec : Pure.MallocngState) (pPos pidx stackRem' : Nat)
      (hvacRec : Pure.VacatedSlotState stRec pPos pidx),
      g.sc < (stRec.groups[pPos]'hvacRec.1).sc →
      (stRec.groups[pPos]'hvacRec.1).sc < 48 →
      rbCall.sp.toNat % 16 = 0 →
      stackRem' + 32 ≤ rbCall.sp.toNat →
      nontrivialFreeStackNeed (stRec.groups[pPos]'hvacRec.1).sc ≤ stackRem' + 32 →
      (∀ gx ∈ stRec.groups, gx.sc = 0 → gx.activeIdx = gx.lastIdx) →
      (∀ gx ∈ stRec.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1))) →
      (∀ gx ∈ stRec.groups, gx.sc < 48 → gx.stride < 2 ^ 31) →
      rbCall.x0 = (stRec.groups[pPos]'hvacRec.1).metaAddr →
      rbCall.x1.truncate 32 = BitVec.ofNat 32 pidx →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id)
        (ctx ∗ regsOwn rbCall ∗
          ptsToUninit (rbCall.sp - BitVec.ofNat 64 (stackRem' + 32)) (stackRem' + 32) ∗
          allocMetaStateSepAt vg pl stRec physBudget slotsBudget ∗ sepList (groupSepAt vg) stRec.groups)
        (nontrivialFreeRecPostAt vg pl rbCall stRec
          (stRec.groups[pPos]'hvacRec.1)
          physBudget slotsBudget stackRem')) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x304#64)
      (ctx ∗ regsOwn rb ∗ nontrivialFreeStackSep rb0 stackRem ∗
        groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
        allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid.groups)
      (nontrivialFreeRecPostAt vg pl rb0 st0 g physBudget slotsBudget stackRem) := by
  have hva_eq : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hlim64 : USER_VA_LIMIT < 2 ^ 64 := by decide
  let pg := stMid.groups[hctx.pPosMid]'hctx.hpMid
  let pidx := hctx.pidx
  let poff := hctx.poff
  let baseOff := pidx * (pg.stride / 16)
  let phdr3 := nestedVacatedHdr3 pidx baseOff poff
  let pg' : Pure.GroupDesc := { pg with slots := pg.slots.set pidx (.free (some phdr3)) }
  let stNext : Pure.MallocngState := { stMid with groups := stMid.groups.set hctx.pPosMid pg' }
  obtain ⟨hvacNext, ⟨hpNext, hmeta_next, hsc_next⟩,
    hpool_next, huac_next, hngid_next, hamc_next, hglen_next, hfmr_next, hsub_next,
    htbl_next, hma_next, hphys_next,
    hsc0_next, hlast0_next, hstr_next⟩ := hctx.hcollapse phdr3
  -- Derive `g.metaAddr` alignment & bounds from `hctx.hma_g` + `hvacNext`:
  obtain ⟨ma_g, hma_g0, k_g, hk_g, hgm_eq⟩ := hctx.hma_g
  have ⟨hgPosN, _, _, req_v, off_v, _, hinv_dw⟩ := hvacNext
  have hinv_stw : Pure.MallocngStateInv (Pure.withDummyUserAlloc stNext hctx.pPosMid pidx req_v off_v) := hinv_dw
  have hma_stw : (Pure.withDummyUserAlloc stNext hctx.pPosMid pidx req_v off_v).metaAreas = st0.metaAreas := by
    unfold Pure.withDummyUserAlloc; split <;> exact hma_next
  have hma_g_wf := hinv_stw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ma_g (hma_stw.symm ▸ hma_g0)
  have hgm_tn : g.metaAddr.toNat = ma_g.base.toNat + (24 + 40 * k_g) := by
    have hma_lim : ma_g.base.toNat + 4096 ≤ USER_VA_LIMIT := hva_eq ▸ hma_g_wf.2.2.2.1
    have hns : ma_g.carvedSlots ≤ 101 := hma_g_wf.2.2.2.2
    rw [hgm_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 24 + 40 * k_g < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hm_al : g.metaAddr.toNat % 8 = 0 := by
    have := hma_g_wf.2.1; rw [hgm_tn]; omega
  have hm_lim : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT := by
    have hma_lim : ma_g.base.toNat + 4096 ≤ USER_VA_LIMIT := hva_eq ▸ hma_g_wf.2.2.2.1
    have hns : ma_g.carvedSlots ≤ 101 := hma_g_wf.2.2.2.2
    rw [hgm_tn]; omega
  -- Step `+0x304 .. +0x3fc`:
  refine Reaches.mono_pre (by sep_perm)
    (step_nested_get_meta_304 (vg := vg) (physBudget := physBudget) (slotsBudget := slotsBudget)
      (F := nontrivialFreeStackSep rb0 stackRem)
      hpl hcode hsc_ro hcs hx19 hctx hm_al hm_lim fun rb1 hcs1 hx0_1 hx1_1 hx3_1 hx19_1 hx20_1 => ?_)
  -- Step `3fc: str xzr, [x3]` and `400: bl 0x0 <nontrivial_free>`:
  let gZero : Pure.GroupDesc := { g with prevMeta := 0#64, nextMeta := 0#64 }
  have hg_al8 : g.groupAddr.toNat % 8 = 0 ∧ g.groupAddr.toNat + 8 ≤ 2 ^ 64 := by
    have := hctx.hg_al16; have := hctx.hg_lim; have := hctx.hnb_fit; have := hctx.hg_s4
    exact ⟨by omega, by omega⟩
  have hgZero_hdr : groupSepAt vg gZero =
      (ptsToU64 g.groupAddr .full g.metaAddr ∗
       (groupMetaOnlySep gZero ∗
        (∃ₛ activeByte : BitVec 8,
          ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
          ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
        ptsToUninit (g.groupAddr + 9#64) 3 ∗
        sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g)) := by
    rw [groupSepAt_eq_parts gZero]; unfold groupHdrOnlySep; dsimp only [gZero]
    have hsl_eq : sepList (slotSep gZero) gZero.slots.zipIdx = sepList (slotSep g) g.slots.zipIdx := rfl
    have htl_eq : groupTailSepAt vg gZero = groupTailSepAt vg g := rfl
    rw [hsl_eq, htl_eq]; sep_perm
  rw [hgZero_hdr, show rb1 = { etaRegs rb1 with
      x0 := pg.metaAddr, x1 := BitVec.ofNat 64 pidx, x3 := g.groupAddr,
      x19 := g.metaAddr, x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id),
      sp := rb0.sp - 0x20#64 } by
    dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb1, hx0_1, hx1_1, hx3_1, hx19_1, hx20_1,
      hcs1.sp_eq, AtomSep.SimdRegs.eta_eq rb1.simd]]
  unfold ptsToU64
  sym_steps 2
  -- Collapse child group + parent `.nestedGroup` slot into `stNext`:
  obtain ⟨hsp_pg, hset_pg⟩ := sepList_pos_split (groupSepAt vg) stMid.groups hctx.hpMid pg'
  have hpg_64 : pg.stride ≤ 2 ^ 64 := by
    have hlim_pg : pg.groupAddr.toNat + 12 + (pg.lastIdx + 1) * pg.stride ≤ USER_VA_LIMIT := hctx.hpg_g_lim
    have : pg.stride ≤ (pg.lastIdx + 1) * pg.stride := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hcollapse_sep :
      (ptsTo g.groupAddr .full (leBytes64 0#64) ∗
       ((∃ₛ activeByte : BitVec 8,
          ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
          ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
        ptsToUninit (g.groupAddr + 9#64) 3 ∗
        sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g) ∗
       sepList (groupSepAt vg) stMid.groups) ⊢
      |==> sepList (groupSepAt vg) stNext.groups := by
    rw [hsp_pg, show stMid.groups[hctx.pPosMid]'hctx.hpMid = pg from rfl,
        groupSepAt_extract_slot pg pidx hctx.hpidx, hctx.hpg_slot]
    rw [show slotSep pg (.nestedGroup g.groupId g.nestedBytes poff, pidx) =
          (nestedSlotPrefixSep (pg.slotAddr pidx) pidx baseOff poff ∗
           activeSlotSuffixSep (pg.slotAddr pidx + BitVec.ofNat 64 (16 * poff + g.nestedBytes))
             (pg.slotEndAddr pidx) ((pg.stride - 4) - (16 * poff + g.nestedBytes))) from rfl,
        nestedSlotPrefixSep_expose_hdr (pg.slotAddr pidx) pidx baseOff poff, ← hctx.hcaddr]
    have hupd := collapseAllFreeNestedGroup_sep (vg := vg) g pg 0#64 pidx poff hctx.hmap0
      hctx.hnb_fit hctx.hg_s4 hctx.hg_s_len hctx.hg_free hctx.hpfit hpg_64 hctx.hcaddr
    unfold ptsToU64 at hupd
    refine Entails.trans (by sep_perm : _ ⊢ _ ∗
      (groupMetaOnlySep pg ∗ groupHdrOnlySep pg ∗
       sepList (slotSep pg) (Pure.eraseAt pg.slots.zipIdx pidx) ∗ groupTailSepAt vg pg ∗
       sepList (groupSepAt vg) (Pure.eraseAt stMid.groups hctx.pPosMid)))
      (Entails.trans (bupd_left_u hupd) (bupd_mono ?_))
    have hrep := groupSepAt_replace_slot (vg := vg) pg pidx hctx.hpidx (.free (some phdr3))
    dsimp only [stNext, pg'] at hset_pg ⊢
    rw [← hset_pg, ← hrep]
    sep_frame
  have ham_next : allocMetaStateSepAt vg pl stMid physBudget slotsBudget =
      allocMetaStateSepAt vg pl stNext physBudget slotsBudget :=
    allocMetaStateSepAt_set_group pl stMid hctx.pPosMid pg' hctx.hpMid rfl rfl physBudget slotsBudget
  obtain ⟨hrem32, hneed_pg⟩ := nontrivialFreeStackNeed_parent hctx.hsc_lt_pg hctx.hpg_sc48 hneed
  let stackRem' := stackRem - 32
  have hrem_eq : stackRem' + 32 = stackRem := by omega
  have hsp_sub_eq : (rb0.sp - 0x20#64) - BitVec.ofNat 64 (stackRem' + 32) =
      rb0.sp - BitVec.ofNat 64 (stackRem + 32) := by
    rw [hrem_eq]; apply BitVec.eq_of_toNat_eq
    have h64 : rb0.sp.toNat < 2 ^ 64 := rb0.sp.isLt
    have hs1 : (rb0.sp - 0x20#64).toNat = rb0.sp.toNat - 32 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 32 ≤ rb0.sp.toNat; omega)]; rfl
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        hs1, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : stackRem < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : stackRem + 32 < 2 ^ 64)]
    omega
  -- Apply `bupd` collapse and split stack frame for recursive `nontrivial_free` call:
  refine reaches_with_regs_u ?_; intro rbCall
  let spilled32 : SepProp :=
    let sp' := rb0.sp - 0x20#64
    ptsToU64 sp' .full rb0.x29 ∗ ptsToU64 (sp' + 8#64) .full rb0.x30 ∗
    ptsToU64 (sp' + 16#64) .full rb0.x19 ∗ ptsToU64 (sp' + 24#64) .full rb0.x20
  have hstack_split : nontrivialFreeStackSep rb0 stackRem =
      (spilled32 ∗ ptsToUninit (rbCall.sp - BitVec.ofNat 64 (stackRem' + 32)) (stackRem' + 32)) := by
    have hsp_call : rbCall.sp = rb0.sp - 0x20#64 := rfl
    rw [hsp_call, hsp_sub_eq, hrem_eq]; unfold nontrivialFreeStackSep spilled32; dsimp only; sep_perm
  refine Reaches.bupd_left
    (Q := (spilled32 ∗ groupMetaOnlySep gZero) ∗
      (ctx ∗ regsOwn rbCall ∗
        ptsToUninit (rbCall.sp - BitVec.ofNat 64 (stackRem' + 32)) (stackRem' + 32) ∗
        allocMetaStateSepAt vg pl stNext physBudget slotsBudget ∗ sepList (groupSepAt vg) stNext.groups))
    ?_ ?_
  · rw [ham_next, hstack_split]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo g.groupAddr .full (leBytes64 0#64) ∗
        ((∃ₛ activeByte : BitVec 8,
           ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
           ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
         ptsToUninit (g.groupAddr + 9#64) 3 ∗ sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g) ∗
        sepList (groupSepAt vg) stMid.groups) ∗
      ((spilled32 ∗ groupMetaOnlySep gZero) ∗
       (ctx ∗ regsOwn rbCall ∗
         ptsToUninit (rbCall.sp - BitVec.ofNat 64 (stackRem' + 32)) (stackRem' + 32) ∗
         allocMetaStateSepAt vg pl stNext physBudget slotsBudget)))
      (Entails.trans (bupd_left_u hcollapse_sep) (bupd_mono ?_))
    sep_frame
  -- Invoke `h_rec` on `stNext`, framing `spilled32 ∗ groupMetaOnlySep gZero` with `Reaches.dupl_pers` on `ctx`:
  refine Reaches.mono_pre (P' := ctx ∗ ((spilled32 ∗ groupMetaOnlySep gZero) ∗
      (regsOwn rbCall ∗ ptsToUninit (rbCall.sp - BitVec.ofNat 64 (stackRem' + 32)) (stackRem' + 32) ∗
        allocMetaStateSepAt vg pl stNext physBudget slotsBudget ∗ sepList (groupSepAt vg) stNext.groups))) (by sep_frame) ?_
  refine Reaches.dupl_pers (Reaches.mono_pre (P' := (ctx ∗ spilled32 ∗ groupMetaOnlySep gZero) ∗
      (ctx ∗ regsOwn rbCall ∗ ptsToUninit (rbCall.sp - BitVec.ofNat 64 (stackRem' + 32)) (stackRem' + 32) ∗
        allocMetaStateSepAt vg pl stNext physBudget slotsBudget ∗ sepList (groupSepAt vg) stNext.groups)) (by sep_frame) ?_)
  have hs1_call : rbCall.sp.toNat = rb0.sp.toNat - 32 := by
    change (rb0.sp - 0x20#64).toNat = rb0.sp.toNat - 32
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 32 ≤ rb0.sp.toNat; omega)]; rfl
  have hsp_call_al : rbCall.sp.toNat % 16 = 0 := by rw [hs1_call]; omega
  have hsp_call_bnd : stackRem' + 32 ≤ rbCall.sp.toNat := by rw [hs1_call]; omega
  have hpidx32 : pidx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hctx.hpidx_le_act hctx.hpg_act_le) hctx.hpg_last32
  have hx1_call : rbCall.x1.truncate 32 = BitVec.ofNat 32 pidx :=
    (by decide : ∀ k : Fin 32, (BitVec.ofNat 64 k.val).truncate 32 = BitVec.ofNat 32 k.val) ⟨pidx, hpidx32⟩
  have hgNext_eq : stNext.groups[hctx.pPosMid]'hvacNext.1 = stNext.groups[hctx.pPosMid]'hpNext := rfl
  have hcall := h_rec rbCall stNext hctx.pPosMid pidx stackRem' hvacNext
    (by rw [hgNext_eq, hsc_next]; exact hctx.hsc_lt_pg)
    (by rw [hgNext_eq, hsc_next]; exact hctx.hpg_sc48)
    hsp_call_al hsp_call_bnd
    (by rw [hgNext_eq, hsc_next, hrem_eq]; exact hneed_pg)
    hsc0_next hlast0_next hstr_next
    (by rw [hgNext_eq, hmeta_next]) hx1_call
  rw [BitVec.add_zero]
  refine Reaches.trans (Reaches.frame_left (ctx ∗ spilled32 ∗ groupMetaOnlySep gZero) hcall) fun pcRet => ?_
  let gNext := stNext.groups[hctx.pPosMid]'hvacNext.1
  conv =>
    arg 3
    unfold nontrivialFreeRecPostAt
    simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun rbOut => Reaches.exists_left fun stOut => Reaches.exists_left fun unmapPages => ?_
  refine Reaches.mono_pre (P' := ⌜pcRet = rbCall.x30⌝ ∗
      ⌜rbOut.sp = rbCall.sp ∧ rbOut.x19 = rbCall.x19 ∧ rbOut.x20 = rbCall.x20 ∧ rbOut.x21 = rbCall.x21 ∧ rbOut.x22 = rbCall.x22 ∧
        rbOut.x23 = rbCall.x23 ∧ rbOut.x24 = rbCall.x24 ∧ rbOut.x25 = rbCall.x25 ∧ rbOut.x26 = rbCall.x26 ∧ rbOut.x27 = rbCall.x27 ∧
        rbOut.x28 = rbCall.x28 ∧ rbOut.x29 = rbCall.x29 ∧ rbOut.x30 = rbCall.x30 ∧ rbOut.simd = rbCall.simd ∧
        Pure.MallocngStateInv stOut ∧
        (∀ k, Pure.PoolStructInvWithInFlight stNext k → Pure.PoolStructInvWithInFlight stOut k) ∧
        stOut.allocTable = stNext.allocTable ∧ stOut.metaAreas = stNext.metaAreas ∧
        Pure.slottedUserAllocCount stOut = Pure.slottedUserAllocCount stNext ∧
        Pure.mmap63UserAllocCount stOut = Pure.mmap63UserAllocCount stNext ∧
        (∀ gidLo, Pure.slottedUserAllocCountAfter stOut gidLo = Pure.slottedUserAllocCountAfter stNext gidLo) ∧
        stOut.nextGroupId = stNext.nextGroupId ∧ stOut.availMetaCount = stNext.availMetaCount ∧
        stOut.groups.length + stOut.freeMetaRing.length = stNext.groups.length + stNext.freeMetaRing.length ∧
        (∀ gx ∈ stOut.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1))) ∧
        GroupsSubPreserved stOut.groups stNext.groups ∧
        (stOut.groups.map Pure.GroupDesc.physBytes).sum + unmapPages * 4096 = (stNext.groups.map Pure.GroupDesc.physBytes).sum ∧
        (gNext.sc = Pure.MMAP_SC → unmapPages = gNext.mapPages ∧ ∀ g' ∈ stOut.groups, g'.groupId ≠ gNext.groupId) ∧
        (gNext.sc < 48 ∧ gNext.lastIdx = 0 ∧ 0 < gNext.mapPages ∧ gNext.stride < Pure.sizeClassStride gNext.sc → unmapPages = gNext.mapPages) ∧
        (Pure.PoolStructInv stNext → 39 ≤ gNext.sc ∧ gNext.sc < 48 ∧ 0 < gNext.mapPages ∧ gNext.userAllocCount = 0 → unmapPages = gNext.mapPages) ∧
        (0 < unmapPages → ∃ gx ∈ stNext.groups, 0 < gx.mapPages ∧ unmapPages = gx.mapPages ∧ ∀ g' ∈ stOut.groups, g'.groupId ≠ gx.groupId)⌝ ∗
      ctx ∗ regsOwn rbOut ∗ nontrivialFreeStackSep rb0 stackRem ∗ groupMetaOnlySep gZero ∗
      nontrivialFreeUnmapPayloadAt vg unmapPages rbOut.x0 rbOut.x1 ∗
      allocMetaStateSepAt vg pl stOut physBudget slotsBudget ∗ sepList (groupSepAt vg) stOut.groups)
    (by rw [hstack_split]; sep_frame) ?_
  -- Resume at `+0x404` (`b 0x224`) -> `nontrivialFree_push_meta_224` -> `nontrivialFreeRec_epilogue_490`:
  refine Reaches.pure_left fun hpc => ?_
  rw [hpc, show rbCall.x30 = pl.atomAddr nontrivial_freeAtom.id + 0x404#64 from rfl]
  refine Reaches.pure_left fun ⟨hspO, hx19O, hx20O, hx21O, hx22O, hx23O, hx24O, hx25O, hx26O, hx27O, hx28O,
    _, _, hsimdO, hinvOut, hpoolOut, htblOut, hmaOut, hslOut, hm63Out, hslaOut,
    hngidOut, hamcOut, hlenOut, hlast0Out, hsubOut, hphysOut, _, _, _, heraseOut⟩ => ?_
  have hcsOut : NontrivialFreeCalleeSaved rb0 rbOut :=
    ⟨hspO, hx21O.trans hcs1.x21_eq, hx22O.trans hcs1.x22_eq, hx23O.trans hcs1.x23_eq,
      hx24O.trans hcs1.x24_eq, hx25O.trans hcs1.x25_eq, hx26O.trans hcs1.x26_eq,
      hx27O.trans hcs1.x27_eq, hx28O.trans hcs1.x28_eq, hsimdO.trans hcs1.simd_eq⟩
  sym_step
  refine reaches_with_regs_u ?_; intro rbMid
  refine Reaches.assert_pure (φ := gZero.metaAddr ∉ stOut.freeMetaRing)
    (Entails.trans (by sep_frame; exact Entails.refl _ : _ ⊢ (groupMetaOnlySep gZero ∗ allocMetaStateSepAt vg pl stOut physBudget slotsBudget) ∗ _)
      (Entails.trans (sepConj_elim_left _ _) (groupMetaOnlySep_not_mem_freeMetaRing gZero pl stOut physBudget slotsBudget)))
    fun hnot_free => ?_
  refine Reaches.assert_pure (φ := gZero.metaAddr ∉ stOut.groups.map Pure.GroupDesc.metaAddr)
    (Entails.trans (by sep_frame; exact Entails.refl _ : _ ⊢ (groupMetaOnlySep gZero ∗ sepList (groupSepAt vg) stOut.groups) ∗ _)
      (Entails.trans (sepConj_elim_left _ _) (groupMetaOnlySep_not_mem_groups gZero stOut.groups)))
    fun hnot_grp => ?_
  have hma_stOut : stOut.metaAreas = st0.metaAreas := hmaOut.trans hma_next
  have hinitOut : stOut.initDone = 1 := initDone_eq_one_of_metaArea hinvOut (hma_stOut.symm ▸ hma_g0)
  have hma_gOut : ∃ ma ∈ stOut.metaAreas, ∃ k < ma.carvedSlots,
      gZero.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k) :=
    ⟨ma_g, hma_stOut.symm ▸ hma_g0, k_g, hk_g, hgm_eq⟩
  refine Reaches.mono_pre (by sep_perm)
    (nontrivialFree_push_meta_224 (vg := vg) (g := gZero) (physBudget := physBudget) (slotsBudget := slotsBudget)
      (F := nontrivialFreeStackSep rb0 stackRem ∗ nontrivialFreeUnmapPayloadAt vg unmapPages rbOut.x0 rbOut.x1)
      hpl hcode (cs_eta hcsOut) hinvOut hinitOut hctx.hm_ne hma_gOut hnot_free hnot_grp
      hx19O hx20O fun rbEnd hcsEnd hx0E hx1E hinvEnd htblEnd hmaEnd hphysEnd => ?_)
  change rbEnd.x0 = rbOut.x0 at hx0E
  change rbEnd.x1 = rbOut.x1 at hx1E
  rw [← hx0E, ← hx1E]
  let stEnd := Pure.pushFreeMetaState stOut gZero.metaAddr
  have hpoolEnd : ∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvWithInFlight stEnd k := fun k hp0 =>
    (Pure.PoolStructInvWithInFlight_returnFreeMeta gZero.metaAddr (hpoolOut (k + 1) (hpool_next k hp0))).1
  have huacEnd : UserAllocCountsEq stEnd st0 :=
    UserAllocCountsEq.trans (UserAllocCountsEq_of_groups_eq rfl)
      (UserAllocCountsEq.trans ⟨hslOut, hm63Out, hslaOut⟩ huac_next)
  have hmetaCntEnd : stEnd.nextGroupId = st0.nextGroupId ∧ stEnd.availMetaCount = st0.availMetaCount ∧
      stEnd.groups.length + stEnd.freeMetaRing.length = st0.groups.length + st0.freeMetaRing.length :=
    ⟨hngidOut.trans hngid_next, hamcOut.trans hamc_next, by
      change stNext.groups.length + 1 = st0.groups.length at hglen_next
      change stNext.freeMetaRing = st0.freeMetaRing at hfmr_next
      have hfmr_len : stNext.freeMetaRing.length = st0.freeMetaRing.length := congrArg List.length hfmr_next
      dsimp only [stEnd, Pure.pushFreeMetaState]
      rw [List.length_append, List.length_singleton]; omega⟩
  have hsubEnd : GroupsSubPreserved stEnd.groups st0.groups :=
    GroupsSubPreserved.trans hsubOut hsub_next
  have heraseEnd : 0 < unmapPages → ∃ gx ∈ st0.groups, 0 < gx.mapPages ∧ unmapPages = gx.mapPages ∧
      ∀ g' ∈ stEnd.groups, g'.groupId ≠ gx.groupId := fun hup => by
    obtain ⟨gx, hgx_m, hgx_mp, hup_eq, hnot_out⟩ := heraseOut hup
    obtain ⟨gOrig, hgOrig_m, hp⟩ := hsub_next gx hgx_m
    exact ⟨gOrig, hgOrig_m, hp.2.2.2.1 ▸ hgx_mp, hup_eq.trans hp.2.2.2.1,
      fun g' hg' => hp.1 ▸ hnot_out g' hg'⟩
  have hep := nontrivialFreeRec_epilogue_490 (vg := vg) (onExit := onExit) (ctx := ctx) (pl := pl)
    (rb0 := rb0) (rb := rbEnd) (st0 := st0) (stOut := stEnd) (g0 := g)
    (physBudget := physBudget) (slotsBudget := slotsBudget) (stackRem := stackRem)
    (unmapPages := unmapPages)
    hcode hsp_al hsp_bound hcsEnd hinvEnd hpoolEnd
    ((htblEnd.trans htblOut).trans htbl_next) (hmaEnd.trans hma_stOut)
    huacEnd hmetaCntEnd (pushFreeMetaState_last0_sc hlast0Out) hsubEnd
    (by rw [hphysEnd, hphysOut]; exact hphys_next)
    (fun hm => absurd hm (by have := hctx.hsc48; unfold Pure.MMAP_SC; omega))
    (fun h => absurd h.2.2.1 (by rw [hctx.hmap0]; omega))
    (fun _ h => absurd h.2.2.1 (by rw [hctx.hmap0]; omega))
    heraseEnd
  refine Reaches.mono_pre ?_ hep
  sep_perm

end VerifiedLibraries.Mallocng

end
