/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolStep
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask

/-!
# Pure Slab Bijection & `AllocSlotStepTrace` Step (`VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolSlab`)

Proves the pure slab-accounting step core backing amortized `mallocng` slab pools:
1. `AllocSlotStepTrace_slab_step` (`RootGroupValid`, `PrefixNestedRel`, parent-child crossing
   identity, `usageAtSc`, `coldRootSlotsAt`, `coldSmallNestedSlotsAt`).
2. `SmallNestedChildValid_step_of_prefix` and `nestedParentSlotsAt_le_cap`.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Slab Bijection & `AllocSlotStepTrace` Step -/

theorem filter_set_map_sum_eq {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (v : α) (p : α → Bool) (f : α → Nat) (hp : p v = p (xs[i]'hi)) (hf : f v = f (xs[i]'hi)) :
    (((xs.set i v).filter p).map f).sum = ((xs.filter p).map f).sum := by
  rw [filter_set_map_eq xs hi v p f hp hf]

/-- Combined structural step lemma across `AllocSlotStepTrace sc req st0 st1` (`sc < 48`),
    needing zero intermediate `MallocngStateInv` assumptions. -/
theorem AllocSlotStepTrace_slab_step {sc req : Nat} {st0 st1 : MallocngState}
    (hsc48 : sc < 48)
    (htr : AllocSlotStepTrace sc req st0 st1) :
    ((∀ g ∈ st0.groups, RootGroupValid g) → ∀ g ∈ st1.groups, RootGroupValid g) ∧
    PrefixNestedRel st0.groups st1.groups ∧
    (∀ (j : Nat) (hj : j < st1.groups.length), st0.groups.length ≤ j →
      let gj := st1.groups[j]'hj
      sc ≤ gj.sc ∧
      (gj.mapPages = 0 → gj.sc ≤ 8 →
        gj.sc = sc ∧ gj.lastIdx + 1 = exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat)) ∧
    (∀ T,
      (T ≤ sc ∨ (sc ≤ 6 ∧
        exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat = smallB0Cnt sc ∧
        T = (if sc = 0 then 15 else if sc ≤ 2 then 19 else 23))) →
      parentSlotsGt st1 T + childGroupsGe st0 T = parentSlotsGt st0 T + childGroupsGe st1 T) ∧
    (∀ c < 48,
      usageAtSc st1 c = usageAtSc st0 c ∨
      ((∀ g0 ∈ st0.groups, g0.sc = c → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
        usageAtSc st1 c ≤ usageAtSc st0 c + 32)) ∧
    (∀ c < 48,
      coldRootSlotsAt st1 c = coldRootSlotsAt st0 c ∨
      (9 ≤ c ∧ c ≤ 27 ∧ (st0.usageByClass.getD c 0#64).toNat < 128 ∧
        coldRootSlotsAt st1 c ≤ usageAtSc st0 c + 32)) ∧
    (∀ c,
      (c < sc → coldSmallNestedSlotsAt st1 c = coldSmallNestedSlotsAt st0 c) ∧
      (c ≤ 8 →
        coldSmallNestedSlotsAt st1 c = coldSmallNestedSlotsAt st0 c ∨
        (1 ≤ c ∧ (st0.usageByClass.getD c 0#64).toNat < 124 ∧
          coldSmallNestedSlotsAt st1 c ≤ usageAtSc st0 c + 31))) := by
  induction htr with
  | reuse hgrps _ _ =>
    obtain ⟨hu, hcr, hcs, hps, hcg, hrv⟩ := GroupsSlotRel_slab_eq hgrps
    exact ⟨hrv, PrefixNestedRel.of_slotRel hgrps, fun j hj _ => absurd hj (by rw [hgrps.1]; omega),
      fun T _ => by rw [hps T, hcg T], fun c _ => Or.inl (hu c), fun c _ => Or.inl (hcr c),
      fun c => ⟨fun _ => hcs c, fun _ => Or.inl (hcs c)⟩⟩
  | @rootMmap sc req cnt' pgLen st st' prevGroups newG
      hsc hreq_sc hcnt' hmp hng hprev hgrps' _ hfull hgt2048 hchoice =>
    have hprev_st : GroupsSlotRel st.groups ({ st with groups := prevGroups }).groups := hprev
    obtain ⟨hu0, hcr0, hcs0, hps0, hcg0, hrv0⟩ := GroupsSlotRel_slab_eq hprev_st
    obtain ⟨hrv_new, hcold_new⟩ := newRootGroup_valid hsc hreq_sc hcnt' hmp ⟨hng.1, hng.2.1⟩ hgt2048 hchoice
    have hn_nest : newG.nestedSlotCount = 0 := by
      unfold GroupDesc.nestedSlotCount; rw [hng.2.2]; exact nestedSlotCount_replicate_free cnt'
    have hn_sm : isColdSmallNested newG = false := by unfold isColdSmallNested; simp [Nat.ne_of_gt hmp.1]
    have hcs_eq : ∀ c, coldSmallNestedSlotsAt st' c = coldSmallNestedSlotsAt st c := fun c => by
      have hcs_prev : ((prevGroups.filter (fun g => (g.sc == c) && isColdSmallNested g)).map
          (fun g => g.lastIdx + 1)).sum = coldSmallNestedSlotsAt st c := hcs0 c
      unfold coldSmallNestedSlotsAt; rw [hgrps', List.filter_append, List.map_append, List.sum_append, hcs_prev]
      simp [hn_sm]; rfl
    refine ⟨fun hr g hg => ?_,
      (PrefixNestedRel.of_slotRel hprev).trans (hgrps' ▸ PrefixNestedRel.append_one prevGroups newG),
      fun j hj hge => ?_, fun T _ => ?_, fun c _ => ?_, fun c _ => ?_,
      fun c => ⟨fun _ => hcs_eq c, fun _ => Or.inl (hcs_eq c)⟩⟩
    · rw [hgrps', List.mem_append, List.mem_singleton] at hg
      exact hg.elim (hrv0 hr _) (fun he => he ▸ hrv_new)
    · have hj_eq : j = prevGroups.length := by rw [hgrps'] at hj; simp at hj; have := hprev.1; omega
      have hgj : st'.groups[j]'hj = newG := by simp only [hgrps']; subst hj_eq; simp
      dsimp only []; rw [hgj, hng.1]; exact ⟨Nat.le_refl _, fun h0 => absurd h0 (Nat.ne_of_gt hmp.1)⟩
    · have hp1 : parentSlotsGt st' T = parentSlotsGt { st with groups := prevGroups } T := by
        unfold parentSlotsGt; rw [hgrps', List.filter_append, List.map_append, List.sum_append]
        by_cases hb : (decide (T < newG.sc) && decide (newG.sc < 48)) = true
        · simp [hb, hn_nest]
        · simp [Bool.eq_false_iff.mpr hb]
      have hc1 : childGroupsGe st' T = childGroupsGe { st with groups := prevGroups } T := by
        unfold childGroupsGe; rw [hgrps', List.filter_append]; simp [Nat.ne_of_gt hmp.1]
      rw [hp1, hc1, hps0 T, hcg0 T]
    · have hu_prev : ((prevGroups.filter (·.sc == c)).map (fun g => g.lastIdx + 1)).sum =
          usageAtSc st c := hu0 c
      unfold usageAtSc; rw [hgrps', List.filter_append, List.map_append, List.sum_append, hu_prev]
      by_cases hcs_eq : sc = c
      · subst hcs_eq; right; refine ⟨hfull, ?_⟩
        simp only [hng.1, beq_self_eq_true, List.filter_cons, ↓reduceIte, List.filter_nil,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        change usageAtSc st sc + (newG.lastIdx + 1 + 0) ≤ usageAtSc st sc + 32; omega
      · left; simp only [hng.1, beq_false_of_ne hcs_eq, List.filter_cons, Bool.false_eq_true,
          ↓reduceIte, List.filter_nil, List.map_nil, List.sum_nil, Nat.add_zero]; rfl
    · have hcr_prev : ((prevGroups.filter (fun g => (g.sc == c) && isColdRootGroup g)).map
          (fun g => g.lastIdx + 1)).sum = coldRootSlotsAt st c := hcr0 c
      unfold coldRootSlotsAt; rw [hgrps', List.filter_append, List.map_append, List.sum_append, hcr_prev]
      by_cases hb : ((newG.sc == c) && isColdRootGroup newG) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hb
        have hc_eq : c = sc := hb.1.symm.trans hng.1; subst hc_eq
        obtain ⟨h9, h27, hin128⟩ := hcold_new hb.2; right; refine ⟨h9, h27, hin128, ?_⟩
        have hle := coldRootSlotsAt_le_usageAtSc st c
        simp only [hb.1, hb.2, beq_self_eq_true, Bool.and_self, List.filter_cons, ↓reduceIte,
          List.filter_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
      · left; simp only [Bool.eq_false_iff.mpr hb, List.filter_cons, Bool.false_eq_true,
          ↓reduceIte, List.filter_nil, List.map_nil, List.sum_nil, Nat.add_zero]; rfl
  | @nested sc req cnt pSc preq pPos pIdx st st2 st3 st' pHdr3 pg' childG
      hsc_bounds hcnt_bds hcnt_eq hfit2048 hpreq hfull_sc hrel2 _ hrec _ hcommit ih =>
    have hpSc48 : pSc < 48 := by omega
    obtain ⟨ih_rv, ih_pref, ih_new, ih_cross, ih_u, ih_cr, ih_cs⟩ := ih hpSc48
    obtain ⟨hu2, hcr2, hcs2, hps2, hcg2, hrv2⟩ := GroupsSlotRel_slab_eq hrel2.1
    obtain ⟨hpPos, hpg_sc, hpIdx, hsl_opt, hpg_id, hpg'_sc, hpg'_li, hpg'_mp, hpg'_str,
      hpg'_sl, hch_sc, hch_mp, hch_li, hch_sl, hgrps', _, _⟩ := hcommit
    have hsl_free : (st3.groups[pPos]'hpPos).slots[pIdx]'hpIdx = .free pHdr3 := by
      rw [List.getElem?_eq_getElem hpIdx] at hsl_opt; injection hsl_opt
    have hpg'_nest : pg'.nestedSlotCount = (st3.groups[pPos]'hpPos).nestedSlotCount + 1 := by
      unfold GroupDesc.nestedSlotCount; rw [hpg'_sl]
      exact nestedSlotCount_set_free_to_nested _ hpIdx pHdr3 _ _ _ hsl_free
    have hch_nest : childG.nestedSlotCount = 0 := by
      unfold GroupDesc.nestedSlotCount; rw [hch_sl]; exact nestedSlotCount_replicate_free cnt
    have hch_rv : RootGroupValid childG := fun _ hpos => absurd hpos (by rw [hch_mp]; omega)
    have hch_cr : isColdRootGroup childG = false := by unfold isColdRootGroup; simp [hch_mp]
    have hch_li1 : childG.lastIdx + 1 = cnt := by omega
    have hpSc10 : 10 ≤ pSc := by
      by_cases h8 : sc ≤ 8
      · have h448 := (newSmallNested_valid (inUse := (st.usageByClass.getD sc 0#64).toNat) h8).2.2.1
        have hstr := sizeToClass_stride_ge (n := preq) (by unfold MMAP_THRESHOLD; omega)
        have hpSc15 : ¬ pSc < 15 := fun hlt => by
          have hle400 : sizeClassStride pSc ≤ 400 :=
            (by decide : ∀ s : Fin 15, sizeClassStride s.val ≤ 400) ⟨pSc, hlt⟩
          rw [← hpreq.2] at hstr; rw [← hcnt_eq] at h448; omega
        omega
      · omega
    have hder := AllocSlotStepTrace.derived hpSc48 hrec
    have hfull2_iff : ∀ c,
        (∀ g2 ∈ st2.groups, g2.sc = c → g2.availMask = 0#32 ∧ g2.freedMask = 0#32) →
        (∀ g0 ∈ st.groups, g0.sc = c → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) := by
      intro c hf2 g0 hg0 hgc
      obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
      have hi2 : i < st2.groups.length := hrel2.1.1 ▸ hi0
      have hsc_eq := (hrel2.1.2 i hi2 hi0).2.1
      have hmasks := hrel2.2.2.1 i hi2 hi0
      have hf := hf2 _ (List.getElem_mem hi2) (hsc_eq.trans hgc)
      exact ⟨hmasks.1.symm.trans hf.1, hmasks.2.symm.trans hf.2⟩
    refine ⟨fun hr g hg => ?_,
      (PrefixNestedRel.of_slotRel hrel2.1).trans
        (ih_pref.trans (hgrps' ▸ PrefixNestedRel.set_append_one hpPos hpIdx pHdr3 hsl_free pg' childG _
          ⟨hpg_id, hpg'_sc, hpg'_li, hpg'_mp, hpg'_str, hpg'_sl⟩)),
      fun j hj hge => ?_, fun T hT => ?_, fun c hc48 => ?_, fun c hc48 => ?_, fun c => ⟨fun hlt => ?_, fun hc8 => ?_⟩⟩
    · rw [hgrps', List.mem_append, List.mem_singleton] at hg
      rcases hg with hset | rfl
      · rcases List.mem_or_eq_of_mem_set hset with hm3 | rfl
        · exact ih_rv (hrv2 hr) _ hm3
        · have h0 := ih_rv (hrv2 hr) _ (List.getElem_mem hpPos)
          unfold RootGroupValid GroupDesc.physBytes at h0 ⊢
          rw [hpg'_sc, hpg'_li, hpg'_mp]; exact h0
      · exact hch_rv
    · have hj0 := hj
      rw [hgrps'] at hj; simp only [List.length_append, List.length_set, List.length_singleton] at hj
      by_cases hj3 : j < st3.groups.length
      · have hj_set : j < (st3.groups.set pPos pg').length := by simpa using hj3
        have hge2 : st2.groups.length ≤ j := hrel2.1.1 ▸ hge
        have hnew3 := ih_new j hj3 hge2
        have hsc_j : (st'.groups[j]'hj0).sc = (st3.groups[j]'hj3).sc := by
          simp only [hgrps', List.getElem_append_left hj_set]
          by_cases hjp : j = pPos
          · subst hjp; simp [hpg'_sc]
          · simp [List.getElem_set_ne (Ne.symm hjp)]
        dsimp only []
        exact ⟨by rw [hsc_j]; have := hnew3.1; omega,
          fun _ h8 => absurd h8 (by rw [hsc_j]; have := hnew3.1; omega)⟩
      · have hj_eq : j = st3.groups.length := by omega
        have hgj : st'.groups[j]'hj0 = childG := by
          simp only [hgrps']; subst hj_eq; simp
        dsimp only []; simp only [hgj]
        exact ⟨by rw [hch_sc]; omega, fun _ _ => ⟨hch_sc, hch_li1.trans hcnt_eq⟩⟩
    · rcases hT with hT_le | ⟨hsc6, hb0, rfl⟩
      · have hcr3 := ih_cross T (Or.inl (by omega))
        have hp_step : parentSlotsGt st' T = parentSlotsGt st3 T + 1 := by
          unfold parentSlotsGt; rw [hgrps', List.filter_append, List.map_append, List.sum_append]
          have hs := filter_set_nested_add1 st3.groups hpPos pg'
            (fun g => decide (T < g.sc) && decide (g.sc < 48)) (by simp [hpg'_sc]) hpg'_nest
          have hp_true : (decide (T < (st3.groups[pPos]'hpPos).sc) &&
              decide ((st3.groups[pPos]'hpPos).sc < 48)) = true := by rw [hpg_sc]; simp; omega
          rw [hs, hp_true]
          by_cases hcb : (decide (T < childG.sc) && decide (childG.sc < 48)) = true
          · simp [hcb, hch_nest]
          · simp [Bool.eq_false_iff.mpr hcb]
        have hc_step : childGroupsGe st' T = childGroupsGe st3 T + 1 := by
          unfold childGroupsGe; rw [hgrps', List.filter_append, List.length_append]
          have hl := filter_set_map_eq st3.groups hpPos pg'
            (fun g => (g.mapPages == 0) && decide (T ≤ g.sc)) (fun _ => ()) (by simp [hpg'_mp, hpg'_sc]) rfl
          have hlen_eq : ((st3.groups.set pPos pg').filter (fun g => (g.mapPages == 0) && decide (T ≤ g.sc))).length =
              (st3.groups.filter (fun g => (g.mapPages == 0) && decide (T ≤ g.sc))).length := by
            simpa using congrArg List.length hl
          rw [hlen_eq]; simp [hch_mp, hch_sc, hT_le]
        rw [hp_step, hc_step, ← hcg2 T, ← hps2 T]; omega
      · let T0 := if sc = 0 then 15 else if sc ≤ 2 then 19 else 23
        have hj3 := exactSmallCntIdx_lt_3 sc (st.usageByClass.getD sc 0#64).toNat
        have hcnt_tab : cnt = (smallCntTabBytes.getD
            (3 * sc + exactSmallCntIdx sc (st.usageByClass.getD sc 0#64).toNat) 0#8).toNat := by
          rw [hcnt_eq]; unfold exactAllocSlotCnt; simp [show sc ≤ 8 by omega]
        obtain ⟨_, _, _, hp_tab⟩ := small_nested_table_bounds (by omega : sc ≤ 8) hj3
        have hpSc_eq : pSc = T0 :=
          hpreq.2.trans (hpreq.1 ▸ hcnt_tab ▸ (hp_tab (hcnt_tab ▸ hfit2048)).2 hsc6 (hcnt_tab.symm.trans (hcnt_eq.trans hb0)))
        have hcr3 := ih_cross T0 (Or.inl (by omega))
        have hc_lt : childG.sc < T0 := by
          rw [hch_sc]; dsimp only [T0]; by_cases h0 : sc = 0
          · simp [h0]
          · by_cases h2 : sc ≤ 2 <;> simp [h0, h2] <;> omega
        have hp_step : parentSlotsGt st' T0 = parentSlotsGt st3 T0 := by
          unfold parentSlotsGt; rw [hgrps', List.filter_append, List.map_append, List.sum_append]
          have hs := filter_set_nested_add1 st3.groups hpPos pg'
            (fun g => decide (T0 < g.sc) && decide (g.sc < 48)) (by simp [hpg'_sc]) hpg'_nest
          have hp_false : (decide (T0 < (st3.groups[pPos]'hpPos).sc) &&
              decide ((st3.groups[pPos]'hpPos).sc < 48)) = false := by rw [hpg_sc, hpSc_eq]; simp
          rw [hs, hp_false]; simp [show ¬ T0 < childG.sc by omega]
        have hc_step : childGroupsGe st' T0 = childGroupsGe st3 T0 := by
          unfold childGroupsGe; rw [hgrps', List.filter_append, List.length_append]
          have hl := filter_set_map_eq st3.groups hpPos pg'
            (fun g => (g.mapPages == 0) && decide (T0 ≤ g.sc)) (fun _ => ()) (by simp [hpg'_mp, hpg'_sc]) rfl
          have hlen_eq : ((st3.groups.set pPos pg').filter (fun g => (g.mapPages == 0) && decide (T0 ≤ g.sc))).length =
              (st3.groups.filter (fun g => (g.mapPages == 0) && decide (T0 ≤ g.sc))).length := by
            simpa using congrArg List.length hl
          rw [hlen_eq]; simp [show ¬ T0 ≤ childG.sc by omega]
        change parentSlotsGt st' T0 + childGroupsGe st T0 = parentSlotsGt st T0 + childGroupsGe st' T0
        rw [hp_step, hc_step, ← hcg2 T0, ← hps2 T0]; exact hcr3
    · have hu_set : (((st3.groups.set pPos pg').filter (·.sc == c)).map (fun g => g.lastIdx + 1)).sum =
          usageAtSc st3 c :=
        filter_set_map_sum_eq st3.groups hpPos pg' (·.sc == c) (fun g => g.lastIdx + 1)
          (by simp [hpg'_sc]) (by simp [hpg'_li])
      unfold usageAtSc
      rw [hgrps', List.filter_append, List.map_append, List.sum_append, hu_set]
      by_cases hcs_eq : sc = c
      · subst hcs_eq
        have hu3_eq : usageAtSc st3 sc = usageAtSc st sc :=
          (hder.2.2.2.1 sc hsc_bounds.2.2.2.1).1.trans (hu2 sc)
        right; refine ⟨hfull_sc, ?_⟩
        rw [hu3_eq]
        simp only [hch_sc, beq_self_eq_true, List.filter_cons, ↓reduceIte, List.filter_nil,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        change usageAtSc st sc + (childG.lastIdx + 1 + 0) ≤ usageAtSc st sc + 32; omega
      · simp only [hch_sc, beq_false_of_ne hcs_eq, List.filter_cons, Bool.false_eq_true,
          ↓reduceIte, List.filter_nil, List.map_nil, List.sum_nil, Nat.add_zero]
        change usageAtSc st3 c = usageAtSc st c ∨ _
        rcases ih_u c hc48 with heq | ⟨hf2, hle⟩
        · exact Or.inl (heq.trans (hu2 c))
        · exact Or.inr ⟨hfull2_iff c hf2, by rw [hu2 c] at hle; exact hle⟩
    · have hcr_set : (((st3.groups.set pPos pg').filter (fun g => (g.sc == c) && isColdRootGroup g)).map
          (fun g => g.lastIdx + 1)).sum = coldRootSlotsAt st3 c :=
        filter_set_map_sum_eq st3.groups hpPos pg' (fun g => (g.sc == c) && isColdRootGroup g)
          (fun g => g.lastIdx + 1)
          (by unfold isColdRootGroup; rw [hpg'_sc, hpg'_li, hpg'_mp]) (by rw [hpg'_li])
      have hcr_eq : coldRootSlotsAt st' c = coldRootSlotsAt st3 c := by
        unfold coldRootSlotsAt; rw [hgrps', List.filter_append, List.map_append, List.sum_append, hcr_set]
        simp [hch_cr]; rfl
      rw [hcr_eq]
      rcases ih_cr c hc48 with heq | ⟨h9, h27, hin, hle⟩
      · exact Or.inl (heq.trans (hcr2 c))
      · rw [hrel2.2.1] at hin; rw [hu2 c] at hle; exact Or.inr ⟨h9, h27, hin, hle⟩
    · have hcs_set : (((st3.groups.set pPos pg').filter (fun g => (g.sc == c) && isColdSmallNested g)).map
          (fun g => g.lastIdx + 1)).sum = coldSmallNestedSlotsAt st3 c :=
        filter_set_map_sum_eq st3.groups hpPos pg' (fun g => (g.sc == c) && isColdSmallNested g)
          (fun g => g.lastIdx + 1)
          (by unfold isColdSmallNested; rw [hpg'_sc, hpg'_li, hpg'_mp]) (by rw [hpg'_li])
      have hne : (childG.sc == c) = false := beq_false_of_ne (by rw [hch_sc]; omega)
      have h3 : coldSmallNestedSlotsAt st3 c = coldSmallNestedSlotsAt st c := ((ih_cs c).1 (by omega)).trans (hcs2 c)
      unfold coldSmallNestedSlotsAt; rw [hgrps', List.filter_append, List.map_append, List.sum_append, hcs_set]
      simp [hne, h3]; rfl
    · have hcs_set : (((st3.groups.set pPos pg').filter (fun g => (g.sc == c) && isColdSmallNested g)).map
          (fun g => g.lastIdx + 1)).sum = coldSmallNestedSlotsAt st3 c :=
        filter_set_map_sum_eq st3.groups hpPos pg' (fun g => (g.sc == c) && isColdSmallNested g)
          (fun g => g.lastIdx + 1)
          (by unfold isColdSmallNested; rw [hpg'_sc, hpg'_li, hpg'_mp]) (by rw [hpg'_li])
      have h3 : coldSmallNestedSlotsAt st3 c = coldSmallNestedSlotsAt st c := ((ih_cs c).1 (by omega)).trans (hcs2 c)
      unfold coldSmallNestedSlotsAt; rw [hgrps', List.filter_append, List.map_append, List.sum_append, hcs_set, h3]
      by_cases hcs_eq : sc = c
      · subst hcs_eq
        obtain ⟨_, _, _, _, hcold_imp⟩ := newSmallNested_valid (inUse := (st.usageByClass.getD sc 0#64).toNat) hc8
        by_cases hb : isColdSmallNested childG = true
        · have hne_b0 : cnt ≠ smallB0Cnt sc := by
            unfold isColdSmallNested at hb; rw [hch_mp, hch_sc, hch_li1] at hb; simp at hb; exact hb.2
          obtain ⟨h1, hin124⟩ := hcold_imp (hcnt_eq ▸ hne_b0); right; refine ⟨h1, hin124, ?_⟩
          have hle := coldSmallNestedSlotsAt_le_usageAtSc st sc
          simp only [hch_sc, beq_self_eq_true, hb, Bool.and_self, List.filter_cons, ↓reduceIte,
            List.filter_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          change coldSmallNestedSlotsAt st sc + (childG.lastIdx + 1 + 0) ≤ usageAtSc st sc + 31; omega
        · left; simp [hch_sc, Bool.eq_false_iff.mpr hb]; rfl
      · left; simp [hch_sc, beq_false_of_ne hcs_eq]; rfl

/-! ## 2. Small Nested Child Preservation & Parent-Slot Cap -/

theorem SmallNestedChildValid_step_of_prefix {sc inUse : Nat} {st0 stOut : MallocngState}
    (hinv0 : MallocngStateInv st0) (hinvOut : MallocngStateInv stOut)
    (hsnc0 : ∀ g ∈ st0.groups, SmallNestedChildValid st0 g)
    (hpref : PrefixNestedRel st0.groups stOut.groups)
    (hnew : ∀ (j : Nat) (hj : j < stOut.groups.length), st0.groups.length ≤ j →
      let gj := stOut.groups[j]'hj
      sc ≤ gj.sc ∧
      (gj.mapPages = 0 → gj.sc ≤ 8 →
        gj.sc = sc ∧ gj.lastIdx + 1 = exactAllocSlotCnt sc inUse))
    (hcross : ∀ T,
      (T ≤ sc ∨ (sc ≤ 6 ∧ exactAllocSlotCnt sc inUse = smallB0Cnt sc ∧
        T = (if sc = 0 then 15 else if sc ≤ 2 then 19 else 23))) →
      parentSlotsGt stOut T + childGroupsGe st0 T = parentSlotsGt st0 T + childGroupsGe stOut T) :
    ∀ g ∈ stOut.groups, SmallNestedChildValid stOut g := by
  have hgid_nd0 := hinv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgw0 := hinv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpar0 := hinv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgid_ndOut := hinvOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgwOut := hinvOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hparOut := hinvOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hold_par : ∀ (i : Nat) (hi0 : i < st0.groups.length) (hiOut : i < stOut.groups.length),
      (st0.groups[i]'hi0).mapPages = 0 →
      ∃ (p0 : Nat) (hp0 : p0 < st0.groups.length) (hpOut : p0 < stOut.groups.length) (idx0 : Nat),
        (st0.groups[i]'hi0).parentSlot = some ((st0.groups[p0]'hp0).groupId, idx0) ∧
        (stOut.groups[i]'hiOut).parentSlot = some ((stOut.groups[p0]'hpOut).groupId, idx0) ∧
        (stOut.groups[p0]'hpOut).groupId = (st0.groups[p0]'hp0).groupId ∧
        (stOut.groups[p0]'hpOut).sc = (st0.groups[p0]'hp0).sc ∧
        (stOut.groups[p0]'hpOut).sc < 48 := by
    intro i hi0 hiOut hmp0
    have hps_ne : (st0.groups[i]'hi0).parentSlot ≠ none := fun hn => by
      have := (hgw0 _ (List.getElem_mem hi0)).2.2.2.2.2.2.2.2.2.2.1.mp hn; omega
    cases hps0 : (st0.groups[i]'hi0).parentSlot with
    | none => exact False.elim (hps_ne hps0)
    | some pair =>
      rcases pair with ⟨pid0, idx0⟩
      obtain ⟨pg0, hpg0_m, hpg0_id, hpidx0, preq0, off0, hsl0⟩ :=
        hpar0 _ (List.getElem_mem hi0) pid0 idx0 hps0
      obtain ⟨p0, hp0, rfl⟩ := List.getElem_of_mem hpg0_m
      have hpOut : p0 < stOut.groups.length := Nat.lt_of_lt_of_le hp0 hpref.1
      obtain ⟨ep_id, ep_sc, _, _, _, ep_len, ep_sl⟩ := hpref.2 p0 hp0 hpOut
      obtain ⟨ei_id, _, _, _, _, _, _⟩ := hpref.2 i hi0 hiOut
      have hpidxOut : idx0 < (stOut.groups[p0]'hpOut).slots.length := ep_len.symm ▸ hpidx0
      have hslOut : (stOut.groups[p0]'hpOut).slots[idx0]'hpidxOut =
          .nestedGroup (stOut.groups[i]'hiOut).groupId preq0 off0 :=
        ei_id ▸ ep_sl idx0 hpidx0 hpidxOut _ preq0 off0 hsl0
      have hwOut := groupWf_slot (hgwOut _ (List.getElem_mem hpOut)) idx0 hpidxOut
      rw [hslOut] at hwOut
      obtain ⟨cg', hcg'_m, hcg'_id, _, _, hcg'_ps, _⟩ := hwOut.2.2.2.2
      obtain ⟨c', hc', rfl⟩ := List.getElem_of_mem hcg'_m
      cases nodup_getElem_inj GroupDesc.groupId hgid_ndOut hc' hiOut hcg'_id
      exact ⟨p0, hp0, hpOut, idx0, by rw [hpg0_id], hcg'_ps, ep_id, ep_sc, hwOut.2.1⟩
  intro cg hcg_m hmp hsc8; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcg_m
  by_cases hj0 : j < st0.groups.length
  · obtain ⟨_, e_sc, e_li, e_mp, _, _, _⟩ := hpref.2 j hj0 hj
    have hmp0 : (st0.groups[j]'hj0).mapPages = 0 := e_mp ▸ hmp
    obtain ⟨h4, h448, hs0, hb0⟩ := hsnc0 _ (List.getElem_mem hj0) hmp0 (e_sc ▸ hsc8)
    obtain ⟨p0, hp0, hpOut, idx0, hps0, hpsOut, _, ep_sc, _⟩ := hold_par j hj0 hj hmp0
    refine ⟨e_li ▸ h4, by rw [e_li, e_sc]; exact h448, fun hz => e_li ▸ hs0 (e_sc ▸ hz),
      fun h6 hcnt pg hpg_m idx hps => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hpg_m
    rw [hpsOut] at hps; injection hps with hpair; injection hpair with hid_eq _
    cases nodup_getElem_inj GroupDesc.groupId hgid_ndOut hpOut hp hid_eq
    rw [ep_sc, e_sc]
    exact hb0 (e_sc ▸ h6) (by rw [← e_li, ← e_sc]; exact hcnt) _ (List.getElem_mem hp0) idx0 hps0
  · obtain ⟨rfl_sc, hli1⟩ := (hnew j hj (by omega)).2 hmp hsc8
    obtain ⟨h4, _, h448, hs0, _⟩ := newSmallNested_valid (inUse := inUse) (rfl_sc ▸ hsc8)
    refine ⟨by rw [hli1]; exact h4, by rw [hli1, rfl_sc]; exact h448,
      fun hz => hli1.trans (hs0 (rfl_sc ▸ hz)), fun h6 hcnt pg hpg_m idx hps => ?_⟩
    have hsc6 : sc ≤ 6 := rfl_sc ▸ h6
    have hb0_eq : exactAllocSlotCnt sc inUse = smallB0Cnt sc := hli1.symm.trans (rfl_sc ▸ hcnt)
    let T0 := if sc = 0 then 15 else if sc ≤ 2 then 19 else 23
    rw [rfl_sc]; change pg.sc ≤ T0; refine Classical.byContradiction fun hgt => ?_
    obtain ⟨pg', hpg'_m, hpg'_id, hpidx', _, _, hsl'⟩ := hparOut _ hcg_m pg.groupId idx hps
    obtain ⟨p1, hp1, rfl⟩ := List.getElem_of_mem hpg_m; obtain ⟨p2, hp2, rfl⟩ := List.getElem_of_mem hpg'_m
    cases nodup_getElem_inj GroupDesc.groupId hgid_ndOut hp1 hp2 hpg'_id.symm
    have hw_p := groupWf_slot (hgwOut _ hpg_m) idx hpidx'; rw [hsl'] at hw_p
    have hcr := hcross T0 (Or.inr ⟨hsc6, hb0_eq, rfl⟩)
    have hb0_bij := parent_child_bijection hinv0 T0; have hbOut_bij := parent_child_bijection hinvOut T0
    let P (s : MallocngState) (g : GroupDesc) : Bool := (g.mapPages == 0) && decide (g.sc < T0) && hasParentGt s g T0
    have hlen_eq : (stOut.groups.filter (P stOut)).length = (st0.groups.filter (P st0)).length := by dsimp only [P]; omega
    let ids0 := (st0.groups.filter (P st0)).map GroupDesc.groupId
    let idsOut := (stOut.groups.filter (P stOut)).map GroupDesc.groupId
    have hcg_in : (stOut.groups[j]'hj).groupId ∈ idsOut := by
      refine List.mem_map_of_mem (List.mem_filter.mpr ⟨List.getElem_mem hj, ?_⟩)
      have hltT : (stOut.groups[j]'hj).sc < T0 := by
        rw [rfl_sc]; dsimp only [T0]; by_cases e0 : sc = 0
        · simp [e0]
        · by_cases e2 : sc ≤ 2 <;> simp [e0, e2] <;> omega
      have hhas : hasParentGt stOut (stOut.groups[j]'hj) T0 = true := by
        unfold hasParentGt; rw [hps, List.any_eq_true]; exact ⟨stOut.groups[p1]'hp1, hpg_m, by simp [hw_p.2.1]; omega⟩
      simp [P, hmp, hltT, hhas]
    have hsub : ∀ id0 ∈ ids0, id0 ∈ idsOut ∧ id0 ≠ (stOut.groups[j]'hj).groupId := by
      intro id0 hm0; obtain ⟨g0, hg0_f, rfl⟩ := List.mem_map.mp hm0
      obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem (List.mem_filter.mp hg0_f).1
      have hiOut : i < stOut.groups.length := Nat.lt_of_lt_of_le hi0 hpref.1
      have hb_i := (List.mem_filter.mp hg0_f).2
      simp only [P, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hb_i
      obtain ⟨p0, hp0, hpOut, idx0, hps0, hpsOut, _, ep_sc, ep_48⟩ := hold_par i hi0 hiOut hb_i.1.1
      obtain ⟨ei_id, ei_sc, _, ei_mp, _, _, _⟩ := hpref.2 i hi0 hiOut
      have hgt_p0 : T0 < (st0.groups[p0]'hp0).sc := by
        have hhas0 := hb_i.2; unfold hasParentGt at hhas0; rw [hps0, List.any_eq_true] at hhas0
        obtain ⟨qx, hqx_m, hqx_b⟩ := hhas0
        simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hqx_b
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hqx_m
        cases nodup_getElem_inj GroupDesc.groupId hgid_nd0 hq hp0 hqx_b.1.1; exact hqx_b.1.2
      have hhasOut : hasParentGt stOut (stOut.groups[i]'hiOut) T0 = true := by
        unfold hasParentGt; rw [hpsOut, List.any_eq_true]
        exact ⟨stOut.groups[p0]'hpOut, List.getElem_mem hpOut, by simp [ep_48]; omega⟩
      exact ⟨ei_id ▸ List.mem_map_of_mem (List.mem_filter.mpr
        ⟨List.getElem_mem hiOut, by simp [P, ei_mp, hb_i.1.1, ei_sc, hb_i.1.2, hhasOut]⟩),
        fun heq => by have := nodup_getElem_inj GroupDesc.groupId hgid_ndOut hiOut hj (ei_id.trans heq); omega⟩
    have hnd_cons : ((stOut.groups[j]'hj).groupId :: ids0).Nodup :=
      List.nodup_cons.mpr ⟨fun hm => (hsub _ hm).2 rfl, (List.filter_sublist.map GroupDesc.groupId).nodup hgid_nd0⟩
    have hle_bad := nodup_len_le_of_sub hnd_cons (ys := idsOut) fun x hx =>
      (List.mem_cons.mp hx).elim (· ▸ hcg_in) fun hm => (hsub x hm).1
    simp only [ids0, idsOut, List.length_cons, List.length_map] at hle_bad; omega

theorem map_one_sum {α : Type} : ∀ (xs : List α), (xs.map (fun _ => 1)).sum = xs.length
  | [] => rfl
  | _ :: tl => by simp [map_one_sum tl]; omega

theorem filter_sub_sum_le {α : Type} (p q : α → Bool) (f : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = true → q x = true) → ((xs.filter p).map f).sum ≤ ((xs.filter q).map f).sum
  | [], _ => Nat.le_refl _
  | x :: tl, h => by
    have ih := filter_sub_sum_le p q f tl fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases hp : p x = true
    · simp [hp, h x List.mem_cons_self hp]; omega
    · simp only [List.filter_cons, Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]; cases q x <;> simp <;> omega

theorem nestedParentSlotsAt_le_cap {st : MallocngState} {paid : List Nat}
    (hinv : MallocngStateInv st) (hpool : PoolStructInv st)
    (hrv : ∀ g ∈ st.groups, RootGroupValid g) (hmed : ∀ c, 9 ≤ c → c ≤ 19 → nestedSlotsAtSc st c ≤ 159)
    (hsnc : ∀ g ∈ st.groups, SmallNestedChildValid st g)
    (hcs : ∀ c ≤ 8, coldSmallNestedSlotsAt st c ≤ if 1 ≤ c then 154 else 0)
    (hu_s : ∀ s ≤ 6, usageAtSc st s ≤ paid.getD s 0 + 172) :
    (∀ r, nestedParentSlotsAt st r ≤ nestedParentCap paid r) ∧
    (st.groups.filter (·.mapPages == 0)).length ≤
      1173 + ((List.range 7).map (fun s => (paid.getD s 0 + 172) / smallB0Cnt s)).sum := by
  have hgid_nd := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgw_all := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpar_inv := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let isB0Small (g : GroupDesc) : Bool :=
    (g.mapPages == 0) && decide (g.sc ≤ 6) && (g.lastIdx + 1 == smallB0Cnt g.sc)
  let isOtherNested (g : GroupDesc) : Bool := (g.mapPages == 0) && !isB0Small g
  have hchild_props : ∀ cg ∈ st.groups, cg.mapPages = 0 →
      ∃ pg ∈ st.groups, ∃ idx, cg.parentSlot = some (pg.groupId, idx) ∧
        14 ≤ pg.sc ∧ pg.sc ≤ 23 ∧
        (cg.sc ∈ [7, 8] → cg.lastIdx + 1 ≠ smallB0Cnt cg.sc) ∧
        (isB0Small cg = true →
          pg.sc = (if cg.sc = 0 then 15 else if cg.sc ≤ 2 then 19 else 23)) := by
    intro cg hcg_m hmp
    have hps_ne : cg.parentSlot ≠ none := fun hn => by
      have := (hgw_all cg hcg_m).2.2.2.2.2.2.2.2.2.2.1.mp hn; omega
    cases hps : cg.parentSlot with
    | none => exact False.elim (hps_ne hps)
    | some pair =>
      rcases pair with ⟨pid, pidx⟩
      obtain ⟨pg, hpg_m, hpg_id, hpidx, preq, off, hsl⟩ := hpar_inv cg hcg_m pid pidx hps
      have hpsc23 := (hpool.nested_gid_lt cg hcg_m pg hpg_m pidx (hpg_id ▸ hps)).2
      have hpsc48 : pg.sc < 48 := by omega
      have hpg_multi : pg.lastIdx ≠ 0 ∨ pg.mapPages = 0 := by
        by_cases hpm : pg.mapPages = 0
        · exact Or.inr hpm
        · refine Or.inl fun h0 => ?_
          have h4096 := (hrv pg hpg_m hpsc48 (by omega)).2.1
          have hw23 := (by decide : ∀ s : Fin 24, steadyRootSlotWeight s.val ≤ 4064) ⟨pg.sc, by omega⟩
          rw [h0] at h4096; dsimp only [] at hw23; omega
      have hpg_str : pg.stride = sizeClassStride pg.sc :=
        groupStride_multi_slot hpsc48 hpg_multi
      have hcg_nb := hpool.nested_sc_bound cg hcg_m hmp
      have hcg_str : cg.stride = sizeClassStride cg.sc :=
        groupStride_multi_slot (by omega) (Or.inr hmp)
      have hcg_fit := (hgw_all cg hcg_m).2.2.2.2.2.2.2.2.2.2.2.2.1 hmp
      have hw := groupWf_slot (hgw_all pg hpg_m) pidx hpidx; rw [hsl] at hw
      obtain ⟨cg', hcg'_m, hcg'_id, _, _, _, _, _, hpreq_eq⟩ := hw.2.2.2.2
      obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hcg_m
      obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hcg'_m
      cases nodup_getElem_inj GroupDesc.groupId hgid_nd hi1 hi2 hcg'_id.symm
      have hfit_p : ((st.groups[i1]'hi1).lastIdx + 1) * sizeClassStride (st.groups[i1]'hi1).sc + 16 ≤
          sizeClassStride pg.sc := by
        have h1 := hw.2.2.2.1; have h2 := hcg_fit.2.1
        rw [hcg_str] at h2; rw [hpg_str] at h1; omega
      have hpsc14 : 14 ≤ pg.sc := Classical.byContradiction fun hlt14 => by
        have h320 := (by decide : ∀ r : Fin 14, sizeClassStride r.val ≤ 320) ⟨pg.sc, by omega⟩
        dsimp only [] at h320
        by_cases h8 : (st.groups[i1]'hi1).sc ≤ 8
        · have := (hsnc _ hcg_m hmp h8).2.1; omega
        · have hs9 : 9 ≤ (st.groups[i1]'hi1).sc ∧ (st.groups[i1]'hi1).sc < 20 := ⟨by omega, by omega⟩
          have h160 := (by decide : ∀ s : Fin 20, 9 ≤ s.val → 160 ≤ sizeClassStride s.val)
            ⟨(st.groups[i1]'hi1).sc, hs9.2⟩ hs9.1
          dsimp only [] at h160
          have hmul : 2 * 160 ≤ ((st.groups[i1]'hi1).lastIdx + 1) * sizeClassStride (st.groups[i1]'hi1).sc :=
            Nat.mul_le_mul (by have := hcg_nb.2.2.2; omega) h160
          omega
      have hnot78 : (st.groups[i1]'hi1).sc ∈ [7, 8] →
          (st.groups[i1]'hi1).lastIdx + 1 ≠ smallB0Cnt (st.groups[i1]'hi1).sc := by
        intro hm78 heq_b0
        have h2032 := (by decide : ∀ r : Fin 24, sizeClassStride r.val ≤ 2032) ⟨pg.sc, by omega⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm78
        have hs7 : 7 ≤ (st.groups[i1]'hi1).sc ∧ (st.groups[i1]'hi1).sc < 9 := by
          rcases hm78 with h | h <;> omega
        have hgt := (by decide : ∀ s : Fin 9, 7 ≤ s.val → 2033 ≤ smallB0Cnt s.val * sizeClassStride s.val + 16)
          ⟨(st.groups[i1]'hi1).sc, hs7.2⟩ hs7.1
        dsimp only [] at h2032 hgt; rw [heq_b0] at hfit_p; omega
      have hps_id : (st.groups[i1]'hi1).parentSlot = some (pg.groupId, pidx) := by
        rw [hpg_id]; exact hps
      refine ⟨pg, hpg_m, pidx, by rw [hpg_id], hpsc14, hpsc23, hnot78, fun hb => ?_⟩
      simp only [isB0Small, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
      have hle_T := (hsnc _ hcg_m hmp (by omega)).2.2.2 hb.1.2 hb.2 pg hpg_m pidx hps_id
      have hge_T := (by decide : ∀ (s : Fin 7) (r : Fin 24),
        smallB0Cnt s.val * sizeClassStride s.val + 16 ≤ sizeClassStride r.val →
        (if s.val = 0 then 15 else if s.val ≤ 2 then 19 else 23) ≤ r.val)
        ⟨(st.groups[i1]'hi1).sc, by omega⟩ ⟨pg.sc, by omega⟩ (hb.2 ▸ hfit_p)
      dsimp only [] at hge_T; omega
  have hfilter_imp_len : ∀ (p q : GroupDesc → Bool) (xs : List GroupDesc),
      (∀ g ∈ xs, p g = true → q g = true) → (xs.filter p).length ≤ (xs.filter q).length := by
    intro p q xs; induction xs with
    | nil => simp
    | cons x tl ih =>
      intro h; have htl := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      by_cases hp : p x = true
      · simp [hp, h x List.mem_cons_self hp, htl]
      · cases hq : q x <;> simp [Bool.eq_false_iff.mpr hp, hq] <;> omega
  have hother_le : (st.groups.filter isOtherNested).length ≤ 1173 := by
    have hsum := filter_sum_by_sc isOtherNested (fun _ => 1) 1 19 st.groups fun g hg hb => by
      simp only [isOtherNested, isB0Small, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
      have hnb := hpool.nested_sc_bound g hg hb.1
      refine ⟨?_, by omega⟩
      by_cases hz : g.sc = 0
      · have h30 := (hsnc g hg hb.1 (by omega)).2.2.1 hz
        simp [hb.1, hz, h30] at hb; exact absurd (rfl : 30 = smallB0Cnt 0) hb
      · omega
    rw [map_one_sum] at hsum; rw [hsum]
    refine Nat.le_trans (list_map_sum_le _ (fun c => if c ≤ 8 then 38 else 79) _ fun c hc => ?_) (by decide)
    rw [map_one_sum]; have hcr := List.mem_range'.mp hc
    by_cases hc8 : c ≤ 8
    · simp only [hc8, ↓reduceIte]
      have hsub := hfilter_imp_len (fun g => (g.sc == c) && isOtherNested g)
        (fun g => (g.sc == c) && isColdSmallNested g) st.groups fun g hg hb => by
          simp only [isOtherNested, isB0Small, isColdSmallNested, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb ⊢
          refine ⟨hb.1, ⟨⟨hb.2.1, decide_eq_true (hb.1 ▸ hc8)⟩, ?_⟩⟩
          by_cases h6 : c ≤ 6
          · simp [hb.2.1, decide_eq_true (hb.1 ▸ h6)] at hb; exact beq_false_of_ne hb.2
          · obtain ⟨_, _, _, _, _, _, hn78, _⟩ := hchild_props g hg hb.2.1
            exact beq_false_of_ne (hn78 (by simp; omega))
      have h4 := filter_len_mul_le_sum 4 (fun g => (g.sc == c) && isColdSmallNested g)
        (fun g => g.lastIdx + 1) st.groups fun g hg hb => by
          simp only [isColdSmallNested, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
          exact (hsnc g hg hb.2.1.1 hb.2.1.2).1
      have hcs_c := hcs c hc8; simp only [show 1 ≤ c by omega, ↓reduceIte] at hcs_c
      unfold coldSmallNestedSlotsAt at hcs_c; omega
    · simp only [hc8, ↓reduceIte]
      have hsub := hfilter_imp_len (fun g => (g.sc == c) && isOtherNested g)
        (fun g => (g.sc == c) && (g.mapPages == 0)) st.groups fun g _ hb => by
          simp only [isOtherNested, Bool.and_eq_true] at hb ⊢; exact ⟨hb.1, hb.2.1⟩
      have h2 := filter_len_mul_le_sum 2 (fun g => (g.sc == c) && (g.mapPages == 0))
        (fun g => g.lastIdx + 1) st.groups fun g hg hb => by
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          have := (hpool.nested_sc_bound g hg hb.2).2.2.2; omega
      have hm_c := hmed c (by omega) (by omega); unfold nestedSlotsAtSc at hm_c; omega
  have hb0_le : ∀ s ≤ 6, (st.groups.filter (fun g => (g.sc == s) && isB0Small g)).length ≤
      (paid.getD s 0 + 172) / smallB0Cnt s := fun s hs6 => by
    have hpos : 0 < smallB0Cnt s := by
      have := (by decide : ∀ x : Fin 7, 18 ≤ smallB0Cnt x.val) ⟨s, by omega⟩; dsimp only [] at this; omega
    rw [Nat.le_div_iff_mul_le hpos, Nat.mul_comm]
    have hmul := filter_len_mul_le_sum (smallB0Cnt s) (fun g => (g.sc == s) && isB0Small g)
      (fun g => g.lastIdx + 1) st.groups fun g _ hb => by
        simp only [isB0Small, Bool.and_eq_true, beq_iff_eq] at hb; rw [hb.1] at hb; omega
    have hsub := filter_sub_sum_le (fun g => (g.sc == s) && isB0Small g) (·.sc == s) (fun g => g.lastIdx + 1)
      st.groups fun _ _ hb => (Bool.and_eq_true _ _).mp hb |>.1
    have hu := hu_s s hs6; unfold usageAtSc at hu; omega
  refine ⟨fun r => ?_, ?_⟩
  · let lhs := (st.groups.filter (fun g : GroupDesc => g.sc == r)).flatMap groupNestedChildIds
    have hlhs_len : lhs.length = nestedParentSlotsAt st r := by
      unfold lhs nestedParentSlotsAt; rw [List.length_flatMap]; congr 1
      exact List.map_congr_left fun g _ => groupNestedChildIds_length g
    have hlhs_nd : lhs.Nodup := (flatMap_filter_sublist _ _ st.groups).nodup (allNestedChildIds_nodup hinv)
    rw [← hlhs_len]; unfold nestedParentCap
    by_cases hr : 14 ≤ r ∧ r ≤ 23
    · simp only [hr, and_self, ↓reduceIte]
      let pPar (g : GroupDesc) : Bool :=
        isB0Small g && (r == if g.sc = 0 then 15 else if g.sc ≤ 2 then 19 else 23)
      have hsub : lhs.length ≤
          ((st.groups.filter isOtherNested ++ st.groups.filter pPar).map GroupDesc.groupId).length := by
        refine nodup_len_le_of_sub hlhs_nd fun cgid hm => ?_
        obtain ⟨pg, hpg_f, hcid⟩ := List.mem_flatMap.mp hm
        have hpg_m := (List.mem_filter.mp hpg_f).1
        have hpg_r : pg.sc = r := by simpa using (List.mem_filter.mp hpg_f).2
        obtain ⟨idx, hidx, _, _, hsl⟩ := (groupNestedChildIds_mem_iff pg cgid).mp hcid
        have hw := groupWf_slot (hgw_all pg hpg_m) idx hidx; rw [hsl] at hw
        obtain ⟨cg, hcg_m, hcg_id, _, hcg_mp, hcg_ps, _⟩ := hw.2.2.2.2
        obtain ⟨pg0, hpg0_m, idx0, hps0, _, _, _, hb0_par⟩ := hchild_props cg hcg_m hcg_mp
        obtain ⟨p1, hp1, rfl⟩ := List.getElem_of_mem hpg_m
        obtain ⟨p2, hp2, rfl⟩ := List.getElem_of_mem hpg0_m
        rw [hcg_ps] at hps0; injection hps0 with hp_eq; injection hp_eq with hid_eq _
        cases nodup_getElem_inj GroupDesc.groupId hgid_nd hp1 hp2 hid_eq
        rw [List.map_append, List.mem_append]
        by_cases hb0 : isB0Small cg = true
        · exact Or.inr (List.mem_map.mpr ⟨cg, List.mem_filter.mpr
            ⟨hcg_m, by simp [pPar, hb0, hpg_r.symm.trans (hb0_par hb0)]⟩, hcg_id⟩)
        · exact Or.inl (List.mem_map.mpr ⟨cg, List.mem_filter.mpr
            ⟨hcg_m, by simp [isOtherNested, hcg_mp, Bool.eq_false_iff.mpr hb0]⟩, hcg_id⟩)
      rw [List.length_map, List.length_append] at hsub
      have hpPar_sum := filter_sum_by_sc pPar (fun _ => 1) 0 7 st.groups fun g _ hb => by
        simp only [pPar, isB0Small, Bool.and_eq_true, decide_eq_true_eq] at hb; omega
      rw [map_one_sum, ← List.range_eq_range'] at hpPar_sum
      let parOf (s : Nat) : Nat := if s = 0 then 15 else if s ≤ 2 then 19 else 23
      have hpPar_le : (st.groups.filter pPar).length ≤
          ((List.range 7).map (fun s => if r = parOf s then (paid.getD s 0 + 172) / smallB0Cnt s else 0)).sum := by
        rw [hpPar_sum]; refine list_map_sum_le _ _ _ fun s hs => ?_
        rw [map_one_sum]; have hsr := List.mem_range.mp hs
        by_cases he : r = parOf s
        · simp only [he, ↓reduceIte]
          exact Nat.le_trans (hfilter_imp_len (fun g => (g.sc == s) && pPar g)
            (fun g => (g.sc == s) && isB0Small g) st.groups fun g _ hb => by
              simp only [pPar, Bool.and_eq_true] at hb ⊢; exact ⟨hb.1, hb.2.1⟩) (hb0_le s (by omega))
        · simp only [he, ↓reduceIte, Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro g _ hb; simp only [pPar, Bool.and_eq_true, beq_iff_eq] at hb
          exact he (hb.2.2.trans (by dsimp only [parOf]; rw [hb.1]))
      have hp_eval : parOf 0 = 15 ∧ parOf 1 = 19 ∧ parOf 2 = 19 ∧ parOf 3 = 23 ∧
          parOf 4 = 23 ∧ parOf 5 = 23 ∧ parOf 6 = 23 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hc_eval : smallB0Cnt 0 = 30 ∧ smallB0Cnt 1 = 31 ∧ smallB0Cnt 2 = 20 ∧ smallB0Cnt 3 = 31 ∧
          smallB0Cnt 4 = 25 ∧ smallB0Cnt 5 = 21 ∧ smallB0Cnt 6 = 18 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl] at hpPar_le
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hp_eval.1, hp_eval.2.1, hp_eval.2.2.1, hp_eval.2.2.2.1, hp_eval.2.2.2.2.1, hp_eval.2.2.2.2.2.1, hp_eval.2.2.2.2.2.2,
        hc_eval.1, hc_eval.2.1, hc_eval.2.2.1, hc_eval.2.2.2.1, hc_eval.2.2.2.2.1, hc_eval.2.2.2.2.2.1, hc_eval.2.2.2.2.2.2] at hpPar_le
      by_cases e15 : r = 15
      · subst e15; simp only [↓reduceIte, Nat.reduceEqDiff] at hpPar_le ⊢; omega
      · by_cases e19 : r = 19
        · subst e19; simp only [↓reduceIte, Nat.reduceEqDiff] at hpPar_le ⊢; omega
        · by_cases e23 : r = 23
          · subst e23; simp only [↓reduceIte, Nat.reduceEqDiff] at hpPar_le ⊢; omega
          · simp only [↓reduceIte, e15, e19, e23] at hpPar_le ⊢; omega
    · simp only [hr, ↓reduceIte, Nat.le_zero, List.length_eq_zero_iff]
      refine List.eq_nil_iff_forall_not_mem.mpr fun cgid hm => hr ?_
      obtain ⟨pg, hpg_f, hcid⟩ := List.mem_flatMap.mp hm
      have hpg_m := (List.mem_filter.mp hpg_f).1
      have hpg_r : pg.sc = r := by simpa using (List.mem_filter.mp hpg_f).2
      obtain ⟨idx, hidx, _, _, hsl⟩ := (groupNestedChildIds_mem_iff pg cgid).mp hcid
      have hw := groupWf_slot (hgw_all pg hpg_m) idx hidx; rw [hsl] at hw
      obtain ⟨cg, hcg_m, _, _, hcg_mp, hcg_ps, _⟩ := hw.2.2.2.2
      obtain ⟨pg0, hpg0_m, _, hps0, h14, h23, _, _⟩ := hchild_props cg hcg_m hcg_mp
      obtain ⟨p1, hp1, rfl⟩ := List.getElem_of_mem hpg_m
      obtain ⟨p2, hp2, rfl⟩ := List.getElem_of_mem hpg0_m
      rw [hcg_ps] at hps0; injection hps0 with hp_eq; injection hp_eq with hid_eq _
      cases nodup_getElem_inj GroupDesc.groupId hgid_nd hp1 hp2 hid_eq; omega
  · have hpart : (st.groups.filter (·.mapPages == 0)).length =
        (st.groups.filter isOtherNested).length + (st.groups.filter isB0Small).length := by
      have hp := filter_len_partition isB0Small (st.groups.filter (·.mapPages == 0))
      rw [List.filter_filter, List.filter_filter] at hp
      have he1 : (fun a => isB0Small a && (a.mapPages == 0)) = isB0Small :=
        funext fun g => by unfold isB0Small; cases (g.mapPages == 0) <;> simp
      have he2 : (fun a => (!isB0Small a) && (a.mapPages == 0)) = isOtherNested :=
        funext fun g => by unfold isOtherNested; rw [Bool.and_comm]
      rw [he1, he2] at hp; omega
    have hb0_sum := filter_sum_by_sc isB0Small (fun _ => 1) 0 7 st.groups fun g _ hb => by
      simp only [isB0Small, Bool.and_eq_true, decide_eq_true_eq] at hb; omega
    rw [map_one_sum, ← List.range_eq_range'] at hb0_sum
    have hb0_tot : (st.groups.filter isB0Small).length ≤
        ((List.range 7).map (fun s => (paid.getD s 0 + 172) / smallB0Cnt s)).sum := by
      rw [hb0_sum]; refine list_map_sum_le _ _ _ fun s hs => ?_
      rw [map_one_sum]; exact hb0_le s (by have := List.mem_range.mp hs; omega)
    omega

end VerifiedLibraries.Mallocng.Pure

end
