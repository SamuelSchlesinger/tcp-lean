/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolSlab

/-!
# Paid-Slot Aggregate Slab Accounting (`VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolPaid`)

Defines `paidWeightSum` and proves the aggregate slab-bound theorems
`slabBounds_of_paidUserSlots`, `slabPoolInv_of_paidUserSlots_of_caps` (parametric in
`cfg : SlabPoolBounds`), and `slabPoolInv_of_paidUserSlots` (at `DEFAULT_SLAB_BOUNDS`).

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. `paidWeightSum` & Per-Class Increment Lemmas -/

@[expose] def paidWeightSum (paid : List Nat) : Nat :=
  ((List.range 48).map (fun sc => paid.getD sc 0 * steadyRootSlotWeight sc)).sum

theorem paidWeightSum_replicate_zero : paidWeightSum (List.replicate 48 0) = 0 := by decide

theorem paid_set_incr_getD {paid : List Nat} {sc : Nat} (hlen : paid.length = 48) (hsc : sc < 48)
    (c : Nat) :
    (paid.set sc (paid.getD sc 0 + 1)).getD c 0 = paid.getD c 0 + if c = sc then 1 else 0 := by
  have hi : sc < paid.length := by omega
  clear hlen hsc; unfold List.getD
  induction paid generalizing sc c with
  | nil => nomatch hi
  | cons x tl ih =>
    cases sc <;> cases c <;> simp [List.set]
    exact ih _ (Nat.lt_of_succ_lt_succ hi)

theorem paid_set_incr_sum {paid : List Nat} {sc : Nat} (hlen : paid.length = 48) (hsc : sc < 48) :
    (paid.set sc (paid.getD sc 0 + 1)).sum = paid.sum + 1 := by
  have hi : sc < paid.length := by omega
  clear hlen hsc; unfold List.getD
  induction paid generalizing sc with
  | nil => nomatch hi
  | cons x tl ih => cases sc with
    | zero => simp [List.set]; omega
    | succ j => simp [List.set, ih (Nat.lt_of_succ_lt_succ hi)]; omega

theorem paidWeightSum_set_incr {paid : List Nat} {sc : Nat} (hlen : paid.length = 48) (hsc : sc < 48) :
    paidWeightSum (paid.set sc (paid.getD sc 0 + 1)) = paidWeightSum paid + steadyRootSlotWeight sc := by
  unfold paidWeightSum
  have hr := range'_sum_add_at (fun c => paid.getD c 0 * steadyRootSlotWeight c) sc
    (steadyRootSlotWeight sc) 0 48 (Nat.zero_le _) (by omega)
  rw [List.range_eq_range', hr]
  congr 1; refine List.map_congr_left fun c _ => ?_
  rw [paid_set_incr_getD hlen hsc c, Nat.add_mul]
  by_cases hcs : c = sc
  · subst hcs; simp
  · simp [hcs, Ne.symm hcs]

/-! ## 2. `slabBounds_of_paidUserSlots` & `slabPoolInv_of_paidUserSlots` -/

private theorem map_mul_const_sum {α : Type} (f : α → Nat) (k : Nat) :
    ∀ (xs : List α), (xs.map (fun x => f x * k)).sum = (xs.map f).sum * k
  | [] => by simp
  | _ :: tl => by simp [map_mul_const_sum f k tl, Nat.add_mul]

private theorem const_mul_map_sum {α : Type} (k : Nat) (f : α → Nat) :
    ∀ (xs : List α), k * (xs.map f).sum = (xs.map (fun x => k * f x)).sum
  | [] => by simp
  | _ :: tl => by simp [const_mul_map_sum k f tl, Nat.mul_add]

private theorem map_add_sum {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum
  | [] => by simp
  | _ :: tl => by simp [map_add_sum f g tl]; omega

private theorem getD_0_to_6_sum_le (xs : List Nat) :
    xs.getD 0 0 + xs.getD 1 0 + xs.getD 2 0 + xs.getD 3 0 + xs.getD 4 0 + xs.getD 5 0 + xs.getD 6 0 ≤ xs.sum := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp [List.getD] <;> omega

private theorem div_mul_ratio_le {x cnt wp ws : Nat} (hr : 100 * wp ≤ 106 * (cnt * ws)) :
    100 * (((x + 172) / cnt) * wp) ≤ 106 * (x * ws) + 18232 * ws := by
  have h1 := Nat.mul_le_mul_left ((x + 172) / cnt) hr
  have h2 := Nat.mul_le_mul_right (106 * ws) (Nat.div_mul_le_self (x + 172) cnt)
  have he1 : 100 * (((x + 172) / cnt) * wp) = ((x + 172) / cnt) * (100 * wp) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 100, Nat.mul_assoc]
  have he2 : ((x + 172) / cnt) * (106 * (cnt * ws)) = (((x + 172) / cnt) * cnt) * (106 * ws) := by
    rw [← Nat.mul_assoc 106 cnt ws, Nat.mul_comm 106 cnt, Nat.mul_assoc cnt 106 ws, Nat.mul_assoc]
  have he3 : (x + 172) * (106 * ws) = 106 * (x * ws) + 18232 * ws := by
    rw [Nat.add_mul, ← Nat.mul_assoc, Nat.mul_comm x 106, Nat.mul_assoc,
      show 172 * (106 * ws) = 18232 * ws by rw [← Nat.mul_assoc]]
  omega

private theorem nestedParentCap_weight_bound (paid : List Nat) :
    100 * ((List.range' 7 21).map (fun c => nestedParentCap paid c * steadyRootSlotWeight c)).sum ≤
      106 * ((List.range' 0 7).map (fun s => paid.getD s 0 * steadyRootSlotWeight s)).sum + 2800000000 := by
  have hr21 : List.range' 7 21 = List.range' 7 7 ++ (List.range' 14 10 ++ List.range' 24 4) := rfl
  have hz1 : ((List.range' 7 7).map (fun c => nestedParentCap paid c * steadyRootSlotWeight c)).sum = 0 := by
    rw [List.sum_eq_zero_iff_forall_eq_nat]; simp only [List.mem_map, List.mem_range']
    rintro _ ⟨c, hc, rfl⟩; unfold nestedParentCap; simp [show ¬(14 ≤ c ∧ c ≤ 23) by omega]
  have hz2 : ((List.range' 24 4).map (fun c => nestedParentCap paid c * steadyRootSlotWeight c)).sum = 0 := by
    rw [List.sum_eq_zero_iff_forall_eq_nat]; simp only [List.mem_map, List.mem_range']
    rintro _ ⟨c, hc, rfl⟩; unfold nestedParentCap; simp [show ¬(14 ≤ c ∧ c ≤ 23) by omega]
  have h14_split : ((List.range' 14 10).map (fun c => nestedParentCap paid c * steadyRootSlotWeight c)).sum =
      ((List.range' 14 10).map (fun c => 1173 * steadyRootSlotWeight c)).sum +
      (((paid.getD 0 0 + 172) / 30) * steadyRootSlotWeight 15 +
       (((paid.getD 1 0 + 172) / 31) * steadyRootSlotWeight 19 + ((paid.getD 2 0 + 172) / 20) * steadyRootSlotWeight 19) +
       (((paid.getD 3 0 + 172) / 31) * steadyRootSlotWeight 23 + ((paid.getD 4 0 + 172) / 25) * steadyRootSlotWeight 23 +
        ((paid.getD 5 0 + 172) / 21) * steadyRootSlotWeight 23 + ((paid.getD 6 0 + 172) / 18) * steadyRootSlotWeight 23)) := by
    rw [show List.range' 14 10 = [14, 15, 16, 17, 18, 19, 20, 21, 22, 23] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nestedParentCap,
      ↓reduceIte, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, Nat.add_mul]
    omega
  have hc_const : 100 * ((List.range' 14 10).map (fun c => 1173 * steadyRootSlotWeight c)).sum +
      (18232 * steadyRootSlotWeight 0 + 18232 * steadyRootSlotWeight 1 + 18232 * steadyRootSlotWeight 2 +
       18232 * steadyRootSlotWeight 3 + 18232 * steadyRootSlotWeight 4 + 18232 * steadyRootSlotWeight 5 +
       18232 * steadyRootSlotWeight 6) ≤ 2800000000 := by decide
  have hr0 := div_mul_ratio_le (x := paid.getD 0 0) (by decide : 100 * steadyRootSlotWeight 15 ≤ 106 * (30 * steadyRootSlotWeight 0))
  have hr1 := div_mul_ratio_le (x := paid.getD 1 0) (by decide : 100 * steadyRootSlotWeight 19 ≤ 106 * (31 * steadyRootSlotWeight 1))
  have hr2 := div_mul_ratio_le (x := paid.getD 2 0) (by decide : 100 * steadyRootSlotWeight 19 ≤ 106 * (20 * steadyRootSlotWeight 2))
  have hr3 := div_mul_ratio_le (x := paid.getD 3 0) (by decide : 100 * steadyRootSlotWeight 23 ≤ 106 * (31 * steadyRootSlotWeight 3))
  have hr4 := div_mul_ratio_le (x := paid.getD 4 0) (by decide : 100 * steadyRootSlotWeight 23 ≤ 106 * (25 * steadyRootSlotWeight 4))
  have hr5 := div_mul_ratio_le (x := paid.getD 5 0) (by decide : 100 * steadyRootSlotWeight 23 ≤ 106 * (21 * steadyRootSlotWeight 5))
  have hr6 := div_mul_ratio_le (x := paid.getD 6 0) (by decide : 100 * steadyRootSlotWeight 23 ≤ 106 * (18 * steadyRootSlotWeight 6))
  rw [hr21, show List.range' 0 7 = [0, 1, 2, 3, 4, 5, 6] from rfl, List.map_append, List.map_append, List.sum_append, List.sum_append, hz1, hz2, h14_split]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

theorem slabBounds_of_paidUserSlots {st : MallocngState} {paid : List Nat}
    (hinv : MallocngStateInv st) (hpool : PoolStructInv st)
    (hrv : ∀ g ∈ st.groups, RootGroupValid g) (hsnc : ∀ g ∈ st.groups, SmallNestedChildValid st g)
    (hmed : ∀ c, 9 ≤ c → c ≤ 19 → nestedSlotsAtSc st c ≤ 159)
    (hcr : ∀ c < 48, coldRootSlotsAt st c ≤ if 9 ≤ c ∧ c ≤ 27 then 159 else 0)
    (hcs : ∀ c ≤ 8, coldSmallNestedSlotsAt st c ≤ if 1 ≤ c then 154 else 0)
    (hu : ∀ c < 48, usageAtSc st c ≤ paid.getD c 0 + nestedParentCap paid c + 172)
    (hpaid_cnt : paid.sum ≤ 2098176) (hpaid_wt : paidWeightSum paid ≤ 188000000)
    (hmmap_cnt : (st.groups.filter (·.sc == MMAP_SC)).length ≤ 245) :
    slottedRootPhysUsed st ≤ 515000000 ∧ slottedMappedGroupCount st ≤ 52000 ∧ st.groups.length ≤ 180000 := by
  have hnested_cnt : (st.groups.filter (·.mapPages == 0)).length ≤ 118000 := by
    have hu_s : ∀ s ≤ 6, usageAtSc st s ≤ paid.getD s 0 + 172 := fun s hs => by
      have := hu s (by omega); unfold nestedParentCap at this; simpa [show ¬(14 ≤ s ∧ s ≤ 23) by omega] using this
    obtain ⟨_, hnested_le⟩ := nestedParentSlotsAt_le_cap hinv hpool hrv hmed hsnc hcs hu_s
    have hq18 : 18 * ((List.range 7).map (fun s => (paid.getD s 0 + 172) / smallB0Cnt s)).sum ≤
        ((List.range 7).map (fun s => paid.getD s 0 + 172)).sum := by
      rw [const_mul_map_sum]; refine list_map_sum_le _ _ _ fun s hs => ?_
      have hc18 := (by decide : ∀ i : Fin 7, 18 ≤ smallB0Cnt i.val) ⟨s, List.mem_range.mp hs⟩
      rw [Nat.mul_comm 18]; exact Nat.le_trans (Nat.mul_le_mul_left _ hc18) (Nat.div_mul_le_self _ _)
    have h06_sum : ((List.range 7).map (fun s => paid.getD s 0 + 172)).sum ≤ paid.sum + 1204 := by
      rw [map_add_sum]; have h1 := getD_0_to_6_sum_le paid
      have h2 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
      have h3 : ([0, 1, 2, 3, 4, 5, 6].map (fun _ => 172)).sum = 1204 := rfl
      rw [h2] at *; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega
    generalize ((List.range 7).map (fun s => (paid.getD s 0 + 172) / smallB0Cnt s)).sum = qSum at hnested_le hq18; omega
  let F (c : Nat) : Nat := usageAtSc st c * steadyRootSlotWeight c
  let P (c : Nat) : Nat := paid.getD c 0 * steadyRootSlotWeight c
  have hp_split : ((List.range' 0 7).map P).sum + (((List.range' 7 21).map P).sum +
      ((List.range' 28 20).map P).sum) = paidWeightSum paid := by
    unfold paidWeightSum P
    rw [List.range_eq_range', show 48 = 7 + (21 + 20) from rfl, ← List.range'_append, ← List.range'_append,
      List.map_append, List.map_append, List.sum_append, List.sum_append]
  have hw7_27 : ((List.range' 7 21).map F).sum ≤ ((List.range' 7 21).map P).sum +
      ((List.range' 7 21).map (fun c => nestedParentCap paid c * steadyRootSlotWeight c)).sum + 8500000 := by
    have hle := list_map_sum_le F (fun c => (P c + nestedParentCap paid c * steadyRootSlotWeight c) +
      172 * steadyRootSlotWeight c) (List.range' 7 21) fun c hc => by
        have := Nat.mul_le_mul_right (steadyRootSlotWeight c) (hu c (by have := List.mem_range'.mp hc; omega))
        dsimp only [F, P]; rw [Nat.add_mul, Nat.add_mul] at this; exact this
    rw [map_add_sum, map_add_sum] at hle
    have : ((List.range' 7 21).map (fun c => 172 * steadyRootSlotWeight c)).sum ≤ 8500000 := by decide
    omega
  have hw28_47 : ((List.range' 28 20).map F).sum ≤ ((List.range' 28 20).map P).sum + 266000000 := by
    have hle := list_map_sum_le F (fun c => P c + 172 * steadyRootSlotWeight c) (List.range' 28 20) fun c hc => by
      have hm := List.mem_range'.mp hc; have huc := hu c (by omega)
      unfold nestedParentCap at huc; simp only [show ¬(14 ≤ c ∧ c ≤ 23) by omega, ↓reduceIte, Nat.add_zero] at huc
      have := Nat.mul_le_mul_right (steadyRootSlotWeight c) huc; dsimp only [F, P]; rw [Nat.add_mul] at this; exact this
    rw [map_add_sum] at hle
    have : ((List.range' 28 20).map (fun c => 172 * steadyRootSlotWeight c)).sum ≤ 266000000 := by decide
    omega
  have hnpc : 100 * ((List.range' 7 21).map (fun c => nestedParentCap paid c * steadyRootSlotWeight c)).sum ≤
      106 * ((List.range' 0 7).map P).sum + 2800000000 := nestedParentCap_weight_bound paid
  have hw_comb : ((List.range' 7 21).map F).sum + ((List.range' 28 20).map P).sum ≤ 236000000 := by omega
  let pMap (g : GroupDesc) : Bool := decide (g.sc < 48) && decide (0 < g.mapPages)
  have hphys_eq : slottedRootPhysUsed st = ((st.groups.filter pMap).map GroupDesc.physBytes).sum := by
    unfold slottedRootPhysUsed
    suffices h : ∀ gs : List GroupDesc, ((gs.filter (fun g => decide (g.sc < 48))).map GroupDesc.physBytes).sum =
        ((gs.filter pMap).map GroupDesc.physBytes).sum from h st.groups
    intro gs; induction gs with
    | nil => rfl
    | cons g tl ih =>
      dsimp only [pMap] at ih ⊢; simp only [List.filter_cons]
      by_cases h48 : g.sc < 48
      · by_cases hm : 0 < g.mapPages <;> simp [h48, hm, GroupDesc.physBytes, ih, show ¬0 < g.mapPages → g.mapPages = 0 by omega]
      · simp [h48, ih]
  have hphys_sc := filter_sum_by_sc pMap GroupDesc.physBytes 7 41 st.groups fun g hg hb => by
    simp only [pMap, Bool.and_eq_true, decide_eq_true_eq] at hb; exact ⟨(hrv g hg hb.1 hb.2).1, by omega⟩
  have hphys_le : slottedRootPhysUsed st ≤ 515000000 := by
    rw [hphys_eq, hphys_sc, show List.range' 7 41 = List.range' 7 21 ++ List.range' 28 20 from rfl,
      List.map_append, List.sum_append]
    have hsub : ∀ cs : List Nat, ((cs.map (fun c => ((st.groups.filter (fun g => (g.sc == c) && pMap g)).map GroupDesc.physBytes).sum)).sum) ≤ (cs.map F).sum :=
      fun cs => list_map_sum_le _ _ cs fun c _ => by
        refine Nat.le_trans (list_map_sum_le _ (fun g => (g.lastIdx + 1) * steadyRootSlotWeight c) _ fun g hg => ?_) ?_
        · obtain ⟨hgm, hgb⟩ := List.mem_filter.mp hg
          simp only [pMap, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgb
          exact hgb.1 ▸ (hrv g hgm hgb.2.1 hgb.2.2).2.2.1
        · rw [map_mul_const_sum (fun g : GroupDesc => g.lastIdx + 1) (steadyRootSlotWeight c)]; unfold F usageAtSc
          exact Nat.mul_le_mul_right _ (filter_sub_sum_le _ _ _ st.groups fun g _ hb => (Bool.and_eq_true _ _).mp hb |>.1)
    have := hsub (List.range' 7 21); have := hsub (List.range' 28 20); omega
  let isSteady (g : GroupDesc) : Bool := (!isColdRootGroup g) && pMap g
  have hmap_part : slottedMappedGroupCount st =
      (st.groups.filter isColdRootGroup).length + (st.groups.filter isSteady).length := by
    have hp := filter_len_partition isColdRootGroup (st.groups.filter pMap)
    rw [List.filter_filter, List.filter_filter] at hp
    have he1 : (fun g => isColdRootGroup g && pMap g) = isColdRootGroup := funext fun g => by
      unfold isColdRootGroup pMap; cases decide (g.sc < 48) <;> cases decide (0 < g.mapPages) <;> simp
    rw [he1] at hp; exact hp
  have hcold_le : (st.groups.filter isColdRootGroup).length ≤ 3021 := by
    have hc_sc := filter_sum_by_sc isColdRootGroup (fun _ => 1) 9 19 st.groups fun g hg hb => by
      unfold isColdRootGroup at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have := (hrv g hg hb.1.1 hb.1.2).2.2.2 hb.2; omega
    rw [map_one_sum] at hc_sc; rw [hc_sc]
    refine Nat.le_trans (list_map_sum_le _ (fun _ => 159) _ fun c hc => ?_) (by decide)
    rw [map_one_sum]; have hm := List.mem_range'.mp hc
    have h1 := filter_len_mul_le_sum 1 (fun g => (g.sc == c) && isColdRootGroup g) (fun g => g.lastIdx + 1) st.groups fun _ _ _ => by omega
    have h2 := hcr c (by omega); simp only [show 9 ≤ c ∧ c ≤ 27 by omega, and_self, ↓reduceIte] at h2
    unfold coldRootSlotsAt at h2; omega
  have hst_sc := filter_sum_by_sc isSteady (fun _ => 1) 7 41 st.groups fun g hg hb => by
    simp only [isSteady, pMap, Bool.and_eq_true, decide_eq_true_eq] at hb; exact ⟨(hrv g hg hb.2.1 hb.2.2).1, by omega⟩
  rw [map_one_sum, show List.range' 7 41 = List.range' 7 21 ++ List.range' 28 20 from rfl, List.map_append, List.sum_append] at hst_sc
  have hst7_27 : 8192 * ((List.range' 7 21).map (fun c => ((st.groups.filter (fun g => (g.sc == c) && isSteady g)).map (fun _ => 1)).sum)).sum ≤
      ((List.range' 7 21).map F).sum := by
    rw [const_mul_map_sum]; refine list_map_sum_le _ _ _ fun c _ => ?_
    rw [map_one_sum]
    refine Nat.le_trans (filter_len_mul_le_sum 8192 _ (fun g => (g.lastIdx + 1) * steadyRootSlotWeight c) st.groups fun g _ hb => ?_) ?_
    · simp only [isSteady, isColdRootGroup, pMap, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hb
      rw [← hb.1]; simp [hb.2.2.1, hb.2.2.2] at hb; omega
    · unfold F usageAtSc; rw [← map_mul_const_sum]
      exact filter_sub_sum_le _ _ _ st.groups fun g _ hb => (Bool.and_eq_true _ _).mp hb |>.1
  have hst28_47 : ((List.range' 28 20).map (fun c => ((st.groups.filter (fun g => (g.sc == c) && isSteady g)).map (fun _ => 1)).sum)).sum ≤
      ((List.range' 28 20).map (fun c => paid.getD c 0)).sum + 3440 := by
    refine Nat.le_trans (list_map_sum_le _ (fun c => paid.getD c 0 + 172) (List.range' 28 20) fun c hc => ?_) ?_
    · rw [map_one_sum]; have hm := List.mem_range'.mp hc
      have h1 := filter_len_mul_le_sum 1 (fun g => (g.sc == c) && isSteady g) (fun g => g.lastIdx + 1) st.groups fun _ _ _ => by omega
      have h2 := filter_sub_sum_le (fun g => (g.sc == c) && isSteady g) (·.sc == c) (fun g => g.lastIdx + 1) st.groups fun _ _ hb => (Bool.and_eq_true _ _).mp hb |>.1
      have h3 := hu c (by omega); unfold nestedParentCap at h3
      simp only [show ¬(14 ≤ c ∧ c ≤ 23) by omega, ↓reduceIte, Nat.add_zero] at h3
      unfold usageAtSc at h3; omega
    · rw [map_add_sum]; have : ((List.range' 28 20).map (fun _ => 172)).sum = 3440 := rfl; omega
  have hp28_8192 : 8192 * ((List.range' 28 20).map (fun c => paid.getD c 0)).sum ≤ ((List.range' 28 20).map P).sum := by
    rw [const_mul_map_sum]; refine list_map_sum_le _ _ _ fun c hc => ?_
    have hm := List.mem_range'.mp hc
    have hw8 := (by decide : ∀ s : Fin 48, 28 ≤ s.val → 8192 ≤ steadyRootSlotWeight s.val) ⟨c, by omega⟩ (by dsimp only []; omega)
    dsimp only [P] at hw8 ⊢; rw [Nat.mul_comm 8192]; exact Nat.mul_le_mul_left _ hw8
  have hmap_le : slottedMappedGroupCount st ≤ 52000 := by omega
  have hgrps_part : st.groups.length = slottedMappedGroupCount st +
      (st.groups.filter (·.mapPages == 0)).length + (st.groups.filter (·.sc == MMAP_SC)).length := by
    have hgw := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    unfold slottedMappedGroupCount
    suffices h : ∀ gs : List GroupDesc, (∀ g ∈ gs, (g.sc < 48 ∨ g.sc = MMAP_SC) ∧ (g.sc = MMAP_SC → 0 < g.mapPages)) →
        gs.length = (gs.filter (fun g => decide (g.sc < 48) && decide (0 < g.mapPages))).length +
          (gs.filter (·.mapPages == 0)).length + (gs.filter (·.sc == MMAP_SC)).length from
      h st.groups fun g hg => ⟨(hgw g hg).2.2.2.2.2.2.2.2.1, fun h63 => ((hgw g hg).2.2.2.2.2.2.2.2.2.1 h63).2.1⟩
    intro gs hgs; induction gs with
    | nil => rfl
    | cons g tl ih =>
      obtain ⟨hor, hm63⟩ := hgs g List.mem_cons_self
      have htl := ih fun x hx => hgs x (List.mem_cons_of_mem _ hx)
      rcases hor with h48 | h63
      · have hn63 : (g.sc == MMAP_SC) = false := beq_false_of_ne (by unfold MMAP_SC; omega)
        by_cases hm : g.mapPages = 0 <;> simp [h48, hm, hn63, show ¬g.mapPages = 0 → 0 < g.mapPages by omega] <;> omega
      · have hm := hm63 h63
        simp [h63, show ¬MMAP_SC < 48 by decide, hm, show ¬g.mapPages = 0 by omega]; omega
  exact ⟨hphys_le, hmap_le, by omega⟩

/-- Parametric derivation of `SlabPoolInv cfg` from paid-slot accounting for any `cfg : SlabPoolBounds`
    whose caps cover the amortized slab bounds (`2200`, `515000000`, `52000`, `54200`). -/
theorem slabPoolInv_of_paidUserSlots_of_caps {cfg : SlabPoolBounds} {st : MallocngState}
    {paid : List Nat} {physTotal slotsTotal : Nat}
    (hinv : MallocngStateInv st) (hpool : PoolStructInv st)
    (hpc : cfg.physInit ≤ physTotal + heapPhysUsed st)
    (hsc : cfg.slotsInit ≤ slotsTotal + heapSlotsUsed st)
    (hma : st.metaAreas.length ≤ 2200)
    (hcap_ma : 2200 ≤ cfg.maxMetaAreas)
    (hcap_phys : 515000000 ≤ cfg.maxSlottedPhys)
    (hcap_map : 52000 ≤ cfg.maxSlottedMappedGroups)
    (hcap_comb : 54200 ≤ cfg.maxMetaPlusSlottedMapped)
    (hrv : ∀ g ∈ st.groups, RootGroupValid g) (hsnc : ∀ g ∈ st.groups, SmallNestedChildValid st g)
    (hmed : ∀ c, 9 ≤ c → c ≤ 19 → nestedSlotsAtSc st c ≤ 159)
    (hcr : ∀ c < 48, coldRootSlotsAt st c ≤ if 9 ≤ c ∧ c ≤ 27 then 159 else 0)
    (hcs : ∀ c ≤ 8, coldSmallNestedSlotsAt st c ≤ if 1 ≤ c then 154 else 0)
    (hu : ∀ c < 48, usageAtSc st c ≤ paid.getD c 0 + nestedParentCap paid c + 172)
    (hpaid_cnt : paid.sum ≤ 2098176) (hpaid_wt : paidWeightSum paid ≤ 188000000)
    (hmmap_cnt : (st.groups.filter (·.sc == MMAP_SC)).length ≤ 245) :
    SlabPoolInv cfg st physTotal slotsTotal := by
  obtain ⟨hphys_le, hmap_le, _⟩ :=
    slabBounds_of_paidUserSlots hinv hpool hrv hsnc hmed hcr hcs hu hpaid_cnt hpaid_wt hmmap_cnt
  exact ⟨hinv, hpool, hpc, hsc, by omega, by omega, by omega, by omega, hmed⟩

theorem slabPoolInv_of_paidUserSlots {st : MallocngState} {paid : List Nat} {physTotal slotsTotal : Nat}
    (hinv : MallocngStateInv st) (hpool : PoolStructInv st)
    (hpc : DEFAULT_SLAB_BOUNDS.physInit ≤ physTotal + heapPhysUsed st)
    (hsc : DEFAULT_SLAB_BOUNDS.slotsInit ≤ slotsTotal + heapSlotsUsed st)
    (hma : st.metaAreas.length ≤ 2200)
    (hrv : ∀ g ∈ st.groups, RootGroupValid g) (hsnc : ∀ g ∈ st.groups, SmallNestedChildValid st g)
    (hmed : ∀ c, 9 ≤ c → c ≤ 19 → nestedSlotsAtSc st c ≤ 159)
    (hcr : ∀ c < 48, coldRootSlotsAt st c ≤ if 9 ≤ c ∧ c ≤ 27 then 159 else 0)
    (hcs : ∀ c ≤ 8, coldSmallNestedSlotsAt st c ≤ if 1 ≤ c then 154 else 0)
    (hu : ∀ c < 48, usageAtSc st c ≤ paid.getD c 0 + nestedParentCap paid c + 172)
    (hpaid_cnt : paid.sum ≤ 2098176) (hpaid_wt : paidWeightSum paid ≤ 188000000)
    (hmmap_cnt : (st.groups.filter (·.sc == MMAP_SC)).length ≤ 245) :
    SlabPoolInv DEFAULT_SLAB_BOUNDS st physTotal slotsTotal :=
  slabPoolInv_of_paidUserSlots_of_caps hinv hpool hpc hsc hma
    (by decide) (by decide) (by decide) (by decide)
    hrv hsnc hmed hcr hcs hu hpaid_cnt hpaid_wt hmmap_cnt

end VerifiedLibraries.Mallocng.Pure

end
