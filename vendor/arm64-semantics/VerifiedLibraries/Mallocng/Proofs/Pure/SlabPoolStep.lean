/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolIds

/-!
# Pure Structural Slab & Parent-Child Bijection Lemmas (`VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolStep`)

Pure structural predicates and lemmas backing amortized `mallocng` slab pools:
`RootGroupValid`, `SmallNestedChildValid`, `PureGroupPreservedFrom`, `PureGroupsSubPreserved`,
`PrefixNestedRel`, `GroupsSlotRel_slab_eq`, `full_class_usage_eq`, `parent_child_bijection`,
`nestedParentCap`, and size-class sum partitioning (`filter_sum_by_sc`).

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Structural Root & Nested Group Predicates -/

@[expose] def isColdRootGroup (g : GroupDesc) : Bool :=
  decide (g.sc < 48) && decide (0 < g.mapPages) &&
    decide ((g.lastIdx + 1) * steadyRootSlotWeight g.sc < 8192)

@[expose] def coldRootSlotsAt (st : MallocngState) (sc : Nat) : Nat :=
  ((st.groups.filter (fun g => (g.sc == sc) && isColdRootGroup g)).map (fun g => g.lastIdx + 1)).sum

@[expose] def isColdSmallNested (g : GroupDesc) : Bool :=
  (g.mapPages == 0) && decide (g.sc ≤ 8) && !(g.lastIdx + 1 == smallB0Cnt g.sc)

@[expose] def coldSmallNestedSlotsAt (st : MallocngState) (sc : Nat) : Nat :=
  ((st.groups.filter (fun g => (g.sc == sc) && isColdSmallNested g)).map (fun g => g.lastIdx + 1)).sum

@[expose] def nestedParentSlotsAt (st : MallocngState) (sc : Nat) : Nat :=
  ((st.groups.filter (fun g : GroupDesc => g.sc == sc)).map GroupDesc.nestedSlotCount).sum

@[expose] def parentSlotsGt (st : MallocngState) (T : Nat) : Nat :=
  ((st.groups.filter (fun g => decide (T < g.sc) && decide (g.sc < 48))).map GroupDesc.nestedSlotCount).sum

@[expose] def childGroupsGe (st : MallocngState) (T : Nat) : Nat :=
  (st.groups.filter (fun g => (g.mapPages == 0) && decide (T ≤ g.sc))).length

@[expose] def groupNestedChildIds (g : GroupDesc) : List Nat :=
  g.slots.filterMap fun sl => match sl with | .nestedGroup cgid _ _ => some cgid | _ => none

@[expose] def RootGroupValid (g : GroupDesc) : Prop :=
  g.sc < 48 → 0 < g.mapPages →
    7 ≤ g.sc ∧ 4096 ≤ (g.lastIdx + 1) * steadyRootSlotWeight g.sc ∧
    g.physBytes ≤ (g.lastIdx + 1) * steadyRootSlotWeight g.sc ∧
    ((g.lastIdx + 1) * steadyRootSlotWeight g.sc < 8192 → 9 ≤ g.sc ∧ g.sc ≤ 27)

@[expose] def SmallNestedChildValid (st : MallocngState) (cg : GroupDesc) : Prop :=
  cg.mapPages = 0 → cg.sc ≤ 8 →
    4 ≤ cg.lastIdx + 1 ∧ 448 ≤ (cg.lastIdx + 1) * sizeClassStride cg.sc ∧
    (cg.sc = 0 → cg.lastIdx + 1 = 30) ∧
    (cg.sc ≤ 6 → cg.lastIdx + 1 = smallB0Cnt cg.sc →
      ∀ pg ∈ st.groups, ∀ idx, cg.parentSlot = some (pg.groupId, idx) →
        pg.sc ≤ (if cg.sc = 0 then 15 else if cg.sc ≤ 2 then 19 else 23))

@[expose] def PureGroupPreservedFrom (g' g : GroupDesc) : Prop :=
  g'.groupId = g.groupId ∧ g'.sc = g.sc ∧ g'.lastIdx = g.lastIdx ∧
    g'.mapPages = g.mapPages ∧ g'.stride = g.stride ∧
    g'.parentSlot = g.parentSlot ∧ groupUserAllocReqs g' = groupUserAllocReqs g

@[expose] def PureGroupsSubPreserved (gs' gs : List GroupDesc) : Prop :=
  ∀ g' ∈ gs', ∃ g ∈ gs, PureGroupPreservedFrom g' g

private theorem steadyWeight_ge_two_stride :
    ∀ s : Fin 48, 7 ≤ s.val → 2 * sizeClassStride s.val ≤ steadyRootSlotWeight s.val ∧
      (28 ≤ s.val → 8192 ≤ steadyRootSlotWeight s.val) ∧ (s.val ≤ 27 → sizeClassStride s.val ≤ 4080) := by
  decide

theorem newRootGroup_valid {sc req inUse cnt' pgLen : Nat} {newG : GroupDesc}
    (hsc : 7 ≤ sc ∧ sc < 48) (hreq_sc : req + 4 ≤ sizeClassStride sc) (hcnt' : 1 ≤ cnt' ∧ cnt' ≤ 32)
    (hmp : 0 < newG.mapPages ∧ newG.physBytes = pgLen) (hng : newG.sc = sc ∧ newG.lastIdx = cnt' - 1)
    (hgt2048 : 2048 < exactAllocSlotCnt sc inUse * sizeClassStride sc + 16)
    (hchoice : (isGuardedCntOverride sc (exactAllocSlotCnt sc inUse) cnt' = true ∧
        pgLen = Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc + 16)) ∨
      (cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
        (pgLen < sizeClassStride sc + 16 ∨ (sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen)))) :
    RootGroupValid newG ∧ (isColdRootGroup newG = true → 9 ≤ sc ∧ sc ≤ 27 ∧ inUse < 128) := by
  obtain ⟨hw2, hw28, hst27⟩ := steadyWeight_ge_two_stride ⟨sc, hsc.2⟩ hsc.1
  dsimp only [] at hw2 hw28 hst27; have hli1 : newG.lastIdx + 1 = cnt' := by omega
  rcases hchoice with ⟨hovr, hpg⟩ | ⟨rfl, hpg, hor⟩
  · have hch : GuardedRootMmapChoice sc inUse cnt' := ⟨hsc.2, hgt2048, hovr⟩
    obtain ⟨_, _, _, h2048, hpg_le, _, _, _⟩ := guardedRootMmap_bounds hch
    have hmul : 2 * (cnt' * sizeClassStride sc) ≤ cnt' * steadyRootSlotWeight sc := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 cnt', Nat.mul_assoc]; exact Nat.mul_le_mul_left cnt' hw2
    have hcold_imp : cnt' * steadyRootSlotWeight sc < 8192 → 9 ≤ sc ∧ sc ≤ 27 ∧ inUse < 128 := fun hlt => by
      have hn8 : ¬ sc ≤ 8 := fun h8 => by
        have := (steadyRootSlotWeight_bounds.1 hch (Or.inl h8)).1; omega
      have hn28 : ¬ 28 ≤ sc := fun h28 => by
        have := hw28 h28; have := Nat.mul_le_mul_right (steadyRootSlotWeight sc) hcnt'.1; omega
      have hn128 : ¬ 128 ≤ inUse := fun h128 => by
        have := (steadyRootSlotWeight_bounds.1 hch (Or.inr h128)).1; omega
      omega
    exact ⟨fun _ _ => by rw [hng.1, hli1, hmp.2, hpg]; exact ⟨hsc.1, by omega, by omega,
        fun hlt => ⟨(hcold_imp hlt).1, (hcold_imp hlt).2.1⟩⟩,
      fun hc => by
        unfold isColdRootGroup at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, hng.1, hli1] at hc
        exact hcold_imp hc.2⟩
  · have h28 : 28 ≤ sc := Classical.byContradiction fun hn28 => by
      have hle4080 := hst27 (by omega)
      have hpg4096 : pgLen = 4096 := by
        rw [hpg]; unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
      by_cases h27 : sc = 27
      · have hstr27 : sizeClassStride 27 = 4080 := rfl; rw [h27, hstr27, hpg4096] at hor; omega
      · have := (by decide : ∀ s : Fin 27, sizeClassStride s.val ≤ 3392) ⟨sc, by omega⟩
        rw [hpg4096] at hor; omega
    obtain ⟨hpg_le, h8192⟩ := single_slot_root_ge28_bounds h28 hsc.2 hreq_sc
    exact ⟨fun _ _ => by rw [hng.1, hli1, hmp.2, hpg]; exact ⟨hsc.1, by omega, by omega, fun _ => by omega⟩,
      fun hc => by
        unfold isColdRootGroup at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, hng.1, hli1] at hc; omega⟩

theorem newSmallNested_valid {sc inUse : Nat} (hsc : sc ≤ 8) :
    let cnt := exactAllocSlotCnt sc inUse
    4 ≤ cnt ∧ cnt ≤ 31 ∧ 448 ≤ cnt * sizeClassStride sc ∧ (sc = 0 → cnt = 30) ∧
    (cnt ≠ smallB0Cnt sc → 1 ≤ sc ∧ inUse < 124) := by
  intro cnt; have hj3 := exactSmallCntIdx_lt_3 sc inUse
  have hcnt_eq : cnt = (smallCntTabBytes.getD (3 * sc + exactSmallCntIdx sc inUse) 0#8).toNat := by
    unfold cnt exactAllocSlotCnt; simp [hsc]
  obtain ⟨h4, h31, _, _⟩ := small_nested_table_bounds hsc hj3
  have hfin := (by decide : ∀ (s : Fin 9) (j : Fin 3),
    448 ≤ (smallCntTabBytes.getD (3 * s.val + j.val) 0#8).toNat * sizeClassStride s.val ∧
    (s.val = 0 → (smallCntTabBytes.getD (3 * s.val + j.val) 0#8).toNat = 30) ∧ smallB0Cnt s.val ≤ 31)
    ⟨sc, by omega⟩ ⟨exactSmallCntIdx sc inUse, hj3⟩
  dsimp only [] at hfin; rw [← hcnt_eq] at h4 h31 hfin
  refine ⟨h4, h31, hfin.1, hfin.2.1,
    fun hne => ⟨Classical.byContradiction fun h0 => ?_, Classical.byContradiction fun hge => ?_⟩⟩
  · have hs0 : sc = 0 := by omega
    have hc30 := hfin.2.1 hs0; subst hs0; exact hne hc30
  · have h4b0 : 4 * smallB0Cnt sc ≤ inUse := by have := hfin.2.2; omega
    have hj0 : exactSmallCntIdx sc inUse = 0 := by
      unfold exactSmallCntIdx smallB0Cnt at *; dsimp only []; simp only [h4b0, ↓reduceIte]
    rw [hj0, Nat.add_zero] at hcnt_eq; exact hne hcnt_eq

@[expose] def PrefixNestedRel (gs0 gs1 : List GroupDesc) : Prop :=
  gs0.length ≤ gs1.length ∧ ∀ (i : Nat) (h0 : i < gs0.length) (h1 : i < gs1.length),
    let g0 := gs0[i]'h0; let g1 := gs1[i]'h1
    g1.groupId = g0.groupId ∧ g1.sc = g0.sc ∧ g1.lastIdx = g0.lastIdx ∧
    g1.mapPages = g0.mapPages ∧ g1.stride = g0.stride ∧ g1.slots.length = g0.slots.length ∧
    (∀ (k : Nat) (hk0 : k < g0.slots.length) (hk1 : k < g1.slots.length) (cgid preq off : Nat),
      g0.slots[k]'hk0 = .nestedGroup cgid preq off → g1.slots[k]'hk1 = .nestedGroup cgid preq off)

theorem PrefixNestedRel.of_slotRel {gs0 gs1 : List GroupDesc} (h : GroupsSlotRel gs0 gs1) :
    PrefixNestedRel gs0 gs1 := by
  refine ⟨by have := h.1; omega, fun i h0 h1 => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h.2 i h1 h0
  exact ⟨e1, e2, e3, e4, e5, by rw [e6],
    fun k hk0 hk1 _ _ _ hsl =>
      (by simp [e6] : (gs1[i]'h1).slots[k]'hk1 = (gs0[i]'h0).slots[k]'hk0).trans hsl⟩

theorem PrefixNestedRel.trans {gs0 gs1 gs2 : List GroupDesc}
    (h01 : PrefixNestedRel gs0 gs1) (h12 : PrefixNestedRel gs1 gs2) :
    PrefixNestedRel gs0 gs2 := by
  refine ⟨Nat.le_trans h01.1 h12.1, fun i h0 h2 => ?_⟩
  have h1 : i < gs1.length := Nat.lt_of_lt_of_le h0 h01.1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h01.2 i h0 h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h12.2 i h1 h2
  refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, ?_⟩
  intro k hk0 hk2 cgid preq off hsl0
  have hk1 : k < (gs1[i]'h1).slots.length := a6.symm ▸ hk0
  exact b7 k hk1 hk2 cgid preq off (a7 k hk0 hk1 cgid preq off hsl0)

theorem PrefixNestedRel.set_append_one {gs : List GroupDesc} {pPos pIdx : Nat}
    (hpPos : pPos < gs.length) (hpIdx : pIdx < (gs[pPos]'hpPos).slots.length)
    (hdr : Option (BitVec 8 × BitVec 16)) (hfree : (gs[pPos]'hpPos).slots[pIdx]'hpIdx = .free hdr)
    (pg' newG : GroupDesc) (slNew : SlotStatus)
    (hpg : pg'.groupId = (gs[pPos]'hpPos).groupId ∧ pg'.sc = (gs[pPos]'hpPos).sc ∧
      pg'.lastIdx = (gs[pPos]'hpPos).lastIdx ∧ pg'.mapPages = (gs[pPos]'hpPos).mapPages ∧
      pg'.stride = (gs[pPos]'hpPos).stride ∧ pg'.slots = (gs[pPos]'hpPos).slots.set pIdx slNew) :
    PrefixNestedRel gs ((gs.set pPos pg') ++ [newG]) := by
  refine ⟨by simp, fun i h0 _ => ?_⟩
  rw [List.getElem_append_left (by simpa using h0 : i < (gs.set pPos pg').length)]
  by_cases hip : i = pPos
  · subst hip; rw [List.getElem_set_self]
    refine ⟨hpg.1, hpg.2.1, hpg.2.2.1, hpg.2.2.2.1, hpg.2.2.2.2.1,
      by rw [hpg.2.2.2.2.2, List.length_set], fun k hk0 hk1 cgid preq off hsl => ?_⟩
    have hkne : k ≠ pIdx := fun heq => by subst heq; rw [hfree] at hsl; cases hsl
    simp [hpg.2.2.2.2.2, List.getElem_set_ne hkne.symm, hsl]
  · rw [List.getElem_set_ne (Ne.symm hip)]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ h => h⟩

theorem PrefixNestedRel.append_one (gs : List GroupDesc) (newG : GroupDesc) :
    PrefixNestedRel gs (gs ++ [newG]) :=
  ⟨by simp, fun _ h0 _ => by
    rw [List.getElem_append_left h0]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ h => h⟩⟩

theorem GroupsSlotRel_slab_eq {st0 st1 : MallocngState} (h : GroupsSlotRel st0.groups st1.groups) :
    (∀ c, usageAtSc st1 c = usageAtSc st0 c) ∧ (∀ c, coldRootSlotsAt st1 c = coldRootSlotsAt st0 c) ∧
    (∀ c, coldSmallNestedSlotsAt st1 c = coldSmallNestedSlotsAt st0 c) ∧
    (∀ T, parentSlotsGt st1 T = parentSlotsGt st0 T) ∧ (∀ T, childGroupsGe st1 T = childGroupsGe st0 T) ∧
    ((∀ g0 ∈ st0.groups, RootGroupValid g0) → ∀ g1 ∈ st1.groups, RootGroupValid g1) := by
  refine ⟨fun _ => congrArg List.sum (h.filter_map_eq _ _ fun _ _ _ e2 e3 _ _ _ => ⟨by rw [e2], by rw [e3]⟩),
    fun _ => congrArg List.sum (h.filter_map_eq _ _ fun _ _ _ e2 e3 e4 _ _ =>
      ⟨by unfold isColdRootGroup; rw [e2, e3, e4], by rw [e3]⟩),
    fun _ => congrArg List.sum (h.filter_map_eq _ _ fun _ _ _ e2 e3 e4 _ _ =>
      ⟨by unfold isColdSmallNested; rw [e2, e3, e4], by rw [e3]⟩),
    fun _ => congrArg List.sum (h.filter_map_eq _ _ fun _ _ _ e2 _ _ _ e6 =>
      ⟨by rw [e2], by unfold GroupDesc.nestedSlotCount; rw [e6]⟩),
    fun _ => h.filter_len_eq _ fun _ _ _ e2 _ e4 _ _ => by rw [e2, e4], fun hr g1 hg1 => ?_⟩
  obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hg1
  have hi0 : i < st0.groups.length := h.1 ▸ hi1
  obtain ⟨_, e2, e3, e4, _, _⟩ := h.2 i hi1 hi0
  have h0 := hr _ (List.getElem_mem hi0)
  unfold RootGroupValid GroupDesc.physBytes at h0 ⊢; rw [e2, e3, e4]; exact h0

theorem nestedSlotCount_replicate_free (n : Nat) :
    ((List.replicate n (SlotStatus.free none)).map slotNestedCount).sum = 0 := by
  simp [slotNestedCount]

theorem nestedSlotCount_set_free_to_nested :
    ∀ (xs : List SlotStatus) {i : Nat} (hi : i < xs.length)
      (hdr : Option (BitVec 8 × BitVec 16)) (cgid preq off : Nat),
      xs[i]'hi = .free hdr →
      ((xs.set i (.nestedGroup cgid preq off)).map slotNestedCount).sum = (xs.map slotNestedCount).sum + 1
  | [], _, hi, _, _, _, _, _ => nomatch hi
  | _ :: _, 0, _, _, _, _, _, hfree => by
    simp only [List.getElem_cons_zero] at hfree; subst hfree; simp [slotNestedCount]; omega
  | _ :: tl, _ + 1, hi, hdr, cgid, preq, off, hfree => by
    have ih := nestedSlotCount_set_free_to_nested tl (Nat.lt_of_succ_lt_succ hi) hdr cgid preq off hfree
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, ih]; omega

theorem filter_set_nested_add1 :
    ∀ (xs : List GroupDesc) {i : Nat} (hi : i < xs.length) (v : GroupDesc) (p : GroupDesc → Bool),
      p v = p (xs[i]'hi) → v.nestedSlotCount = (xs[i]'hi).nestedSlotCount + 1 →
      (((xs.set i v).filter p).map GroupDesc.nestedSlotCount).sum =
        ((xs.filter p).map GroupDesc.nestedSlotCount).sum + (if p (xs[i]'hi) then 1 else 0)
  | [], _, hi, _, _, _, _ => nomatch hi
  | x :: _, 0, _, _, p, hp, hv => by
    simp only [List.getElem_cons_zero] at hp hv ⊢
    by_cases hpx : p x = true
    · simp [List.set, hp, hpx, hv]; omega
    · simp [List.set, hp, Bool.eq_false_iff.mpr hpx]
  | x :: tl, _ + 1, hi, v, p, hp, hv => by
    have ih := filter_set_nested_add1 tl (Nat.lt_of_succ_lt_succ hi) v p hp hv
    dsimp only [List.set, List.filter, List.getElem_cons_succ] at ih ⊢
    cases p x <;> simp [ih] <;> omega

theorem groupNestedChildIds_length (g : GroupDesc) :
    (groupNestedChildIds g).length = g.nestedSlotCount := by
  unfold groupNestedChildIds GroupDesc.nestedSlotCount
  induction g.slots with
  | nil => rfl
  | cons sl _ ih =>
    cases sl <;>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons, slotNestedCount,
        List.length_cons, ih] <;> omega

/-! ## 2. Full-Class Usage Decomposition, Parent-Child Bijection, & `nestedParentCap` -/

private theorem slots_no_free_len :
    ∀ (slots : List SlotStatus),
      (∀ (i : Nat) (hi : i < slots.length), ∀ hdr, slots[i]'hi ≠ .free hdr) →
      slots.length = (slots.map slotUserAllocCount).sum + (slots.map slotNestedCount).sum
  | [], _ => rfl
  | sl :: tl, hno => by
    have ih := slots_no_free_len tl fun i hi hdr => hno (i + 1) (Nat.succ_lt_succ hi) hdr
    cases sl with
    | free hdr => exact False.elim (hno 0 (Nat.zero_lt_succ _) hdr rfl)
    | userAlloc _ _ _ | nestedGroup _ _ _ => simp [slotUserAllocCount, slotNestedCount, ih]; omega

theorem full_class_usage_eq {st : MallocngState} {c : Nat} (hinv : MallocngStateInv st)
    (hfull : ∀ g ∈ st.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) :
    usageAtSc st c = userAllocSlotsAt st c + nestedParentSlotsAt st c := by
  have hgw_all := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold usageAtSc userAllocSlotsAt nestedParentSlotsAt
  suffices h : ∀ (gs : List GroupDesc),
      (∀ g ∈ gs, GroupWf st g ∧ (g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32)) →
      ((gs.filter (·.sc == c)).map (fun g => g.lastIdx + 1)).sum =
        ((gs.filter (·.sc == c)).map GroupDesc.userAllocCount).sum +
        ((gs.filter (·.sc == c)).map GroupDesc.nestedSlotCount).sum from
    h st.groups fun g hg => ⟨hgw_all g hg, hfull g hg⟩
  intro gs hgs; induction gs with
  | nil => rfl
  | cons g tl ih =>
    have htl := ih fun x hx => hgs x (List.mem_cons_of_mem _ hx)
    by_cases hsc : (g.sc == c) = true
    · obtain ⟨hgw, hfc⟩ := hgs g (List.mem_cons_self ..); obtain ⟨hav0, hfr0⟩ := hfc (beq_iff_eq.mp hsc)
      have hact_le := hgw.2.2.2.2.2.2.1; have hsl_len := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hfr_gt := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hact_eq : g.activeIdx = g.lastIdx := Classical.byContradiction fun hne => by
        have hbit := hfr_gt g.lastIdx (by omega) (Nat.le_refl _); rw [hfr0] at hbit; simp at hbit
      have hpart := slots_no_free_len g.slots fun idx hidx hdr hfree => by
        have hs := groupWf_slot hgw idx hidx; rw [hfree, hav0, hfr0, hact_eq] at hs
        simp [show ¬ g.lastIdx < idx by omega] at hs
      have hcnt_eq : g.lastIdx + 1 = g.userAllocCount + g.nestedSlotCount := by
        unfold GroupDesc.userAllocCount GroupDesc.nestedSlotCount; omega
      simp only [List.filter_cons, hsc, ↓reduceIte, List.map_cons, List.sum_cons, hcnt_eq, htl]; omega
    · simp [Bool.eq_false_iff.mpr hsc, htl]

theorem nodup_getElem_inj {α : Type} :
    ∀ {xs : List α} (f : α → Nat), (xs.map f).Nodup →
      ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length), f (xs[i]'hi) = f (xs[j]'hj) → i = j
  | [], _, _, _, _, hi, _, _ => nomatch hi
  | _ :: _, _, _, 0, 0, _, _, _ => rfl
  | _ :: _, _, hnd, 0, _ + 1, _, hj, heq =>
    False.elim ((List.nodup_cons.mp hnd).1 (heq ▸ List.mem_map_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))))
  | _ :: _, _, hnd, _ + 1, 0, hi, _, heq =>
    False.elim ((List.nodup_cons.mp hnd).1 (heq.symm ▸ List.mem_map_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hi))))
  | _ :: _, f, hnd, _ + 1, _ + 1, hi, hj, heq =>
    congrArg Nat.succ (nodup_getElem_inj f (List.nodup_cons.mp hnd).2
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem coldRootSlotsAt_le_usageAtSc (st : MallocngState) (c : Nat) :
    coldRootSlotsAt st c ≤ usageAtSc st c := by
  unfold coldRootSlotsAt usageAtSc
  suffices h : ∀ gs : List GroupDesc,
      ((gs.filter (fun g => (g.sc == c) && isColdRootGroup g)).map (·.lastIdx + 1)).sum ≤
      ((gs.filter (·.sc == c)).map (·.lastIdx + 1)).sum from h st.groups
  intro gs; induction gs with
  | nil => exact Nat.le_refl _
  | cons g _ ih =>
    simp only [List.filter_cons]; cases (g.sc == c) <;> cases isColdRootGroup g <;> simp <;> omega

theorem coldSmallNestedSlotsAt_le_usageAtSc (st : MallocngState) (c : Nat) :
    coldSmallNestedSlotsAt st c ≤ usageAtSc st c := by
  unfold coldSmallNestedSlotsAt usageAtSc
  suffices h : ∀ gs : List GroupDesc,
      ((gs.filter (fun g => (g.sc == c) && isColdSmallNested g)).map (·.lastIdx + 1)).sum ≤
      ((gs.filter (·.sc == c)).map (·.lastIdx + 1)).sum from h st.groups
  intro gs; induction gs with
  | nil => exact Nat.le_refl _
  | cons g _ ih =>
    simp only [List.filter_cons]; cases (g.sc == c) <;> cases isColdSmallNested g <;> simp <;> omega

@[expose] def hasParentGt (st : MallocngState) (cg : GroupDesc) (T : Nat) : Bool :=
  match cg.parentSlot with
  | none => false
  | some (pid, _) => st.groups.any (fun pg => (pg.groupId == pid) && decide (T < pg.sc) && decide (pg.sc < 48))

theorem groupNestedChildIds_mem_iff (g : GroupDesc) (cgid : Nat) :
    cgid ∈ groupNestedChildIds g ↔
      ∃ (k : Nat) (hk : k < g.slots.length) (preq off : Nat), g.slots[k]'hk = .nestedGroup cgid preq off := by
  unfold groupNestedChildIds; rw [List.mem_filterMap]
  refine ⟨?_, fun ⟨k, hk, preq, off, hsl⟩ => ⟨.nestedGroup cgid preq off, hsl ▸ List.getElem_mem hk, rfl⟩⟩
  rintro ⟨sl, hsl_mem, hsl_eq⟩; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsl_mem
  cases h : g.slots[k]'hk with
  | free _ | userAlloc _ _ _ => rw [h] at hsl_eq; nomatch hsl_eq
  | nestedGroup id0 preq off =>
    rw [h] at hsl_eq; injection hsl_eq with he; subst he; exact ⟨k, hk, preq, off, h⟩

theorem groupNestedChildIds_nodup_of_wf {st : MallocngState} {g : GroupDesc}
    (hinv : MallocngStateInv st) (hgw : GroupWf st g) : (groupNestedChildIds g).Nodup := by
  have hgid_nd := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hslot := groupWf_slot hgw
  suffices h : ∀ n ≤ g.slots.length,
      ((g.slots.take n).filterMap fun sl => match sl with | .nestedGroup cgid _ _ => some cgid | _ => none).Nodup by
    have hfull := h g.slots.length (Nat.le_refl _); rwa [List.take_length] at hfull
  intro n hn; induction n with
  | zero => simp
  | succ k ih =>
    have hk : k < g.slots.length := hn
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filterMap_append]
    have hnd_k := ih (Nat.le_of_lt hk)
    cases hsl : g.slots[k]'hk with
    | free _ | userAlloc _ _ _ => simpa using hnd_k
    | nestedGroup cgid preq off =>
      simp only [List.filterMap_cons, List.filterMap_nil]; rw [List.nodup_append]
      refine ⟨hnd_k, by simp, fun x hx y hy hxy => ?_⟩
      rw [List.mem_singleton] at hy; subst hy; subst hxy
      obtain ⟨sl0, hsl0_m, hsl0_e⟩ := List.mem_filterMap.mp hx
      obtain ⟨j, hj_tk, rfl⟩ := List.getElem_of_mem hsl0_m
      have hj_lt_k : j < k := by rw [List.length_take_of_le (Nat.le_of_lt hk)] at hj_tk; exact hj_tk
      have hj : j < g.slots.length := Nat.lt_trans hj_lt_k hk
      rw [show (g.slots.take k)[j]'hj_tk = g.slots[j]'hj from List.getElem_take] at hsl0_e
      cases hslj : g.slots[j]'hj with
      | free _ | userAlloc _ _ _ => rw [hslj] at hsl0_e; nomatch hsl0_e
      | nestedGroup id0 p0 o0 =>
        rw [hslj] at hsl0_e; injection hsl0_e with he; subst he
        have hw_k := hslot k hk; rw [hsl] at hw_k; have hw_j := hslot j hj; rw [hslj] at hw_j
        obtain ⟨cg1, hcg1_m, hcg1_id, _, _, hcg1_ps, _⟩ := hw_k.2.2.2.2
        obtain ⟨cg2, hcg2_m, hcg2_id, _, _, hcg2_ps, _⟩ := hw_j.2.2.2.2
        obtain ⟨c1, hc1, rfl⟩ := List.getElem_of_mem hcg1_m
        obtain ⟨c2, hc2, rfl⟩ := List.getElem_of_mem hcg2_m
        cases nodup_getElem_inj GroupDesc.groupId hgid_nd hc1 hc2 (hcg1_id.trans hcg2_id.symm)
        rw [hcg1_ps] at hcg2_ps; injection hcg2_ps with hp; injection hp with _ hkj; omega

theorem allNestedChildIds_nodup {st : MallocngState} (hinv : MallocngStateInv st) :
    (st.groups.flatMap groupNestedChildIds).Nodup := by
  have hgid_nd := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgw_all := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  suffices h : ∀ n ≤ st.groups.length, ((st.groups.take n).flatMap groupNestedChildIds).Nodup by
    simpa using h st.groups.length (Nat.le_refl _)
  intro n hn; induction n with
  | zero => simp
  | succ i ih =>
    have hi : i < st.groups.length := hn
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.flatMap_append,
      List.flatMap_singleton, List.nodup_append]
    refine ⟨ih (Nat.le_of_lt hi), groupNestedChildIds_nodup_of_wf hinv (hgw_all _ (List.getElem_mem hi)),
      fun cgid h1 cgid2 h2 heq => ?_⟩
    subst heq; obtain ⟨g1, hg1_tk, hcg1⟩ := List.mem_flatMap.mp h1
    obtain ⟨j, hj_tk, rfl⟩ := List.getElem_of_mem hg1_tk
    have hj_lt_i : j < i := by rw [List.length_take_of_le (Nat.le_of_lt hi)] at hj_tk; exact hj_tk
    have hj : j < st.groups.length := Nat.lt_trans hj_lt_i hi
    rw [show (st.groups.take i)[j]'hj_tk = st.groups[j]'hj from List.getElem_take] at hcg1
    obtain ⟨kj, hkj, _, _, hslj⟩ := (groupNestedChildIds_mem_iff _ _).mp hcg1
    obtain ⟨ki, hki, _, _, hsli⟩ := (groupNestedChildIds_mem_iff _ _).mp h2
    have hwj := groupWf_slot (hgw_all _ (List.getElem_mem hj)) kj hkj; rw [hslj] at hwj
    have hwi := groupWf_slot (hgw_all _ (List.getElem_mem hi)) ki hki; rw [hsli] at hwi
    obtain ⟨c1, hc1_m, hc1_id, _, _, hc1_ps, _⟩ := hwj.2.2.2.2
    obtain ⟨c2, hc2_m, hc2_id, _, _, hc2_ps, _⟩ := hwi.2.2.2.2
    obtain ⟨p1, hp1, rfl⟩ := List.getElem_of_mem hc1_m
    obtain ⟨p2, hp2, rfl⟩ := List.getElem_of_mem hc2_m
    cases nodup_getElem_inj GroupDesc.groupId hgid_nd hp1 hp2 (hc1_id.trans hc2_id.symm)
    rw [hc1_ps] at hc2_ps; injection hc2_ps with hp; injection hp with hg_eq _
    have := nodup_getElem_inj GroupDesc.groupId hgid_nd hj hi hg_eq; omega

theorem parent_child_bijection {st : MallocngState} (hinv : MallocngStateInv st) (T : Nat) :
    parentSlotsGt st T = childGroupsGe st T +
      (st.groups.filter (fun g => (g.mapPages == 0) && decide (g.sc < T) && hasParentGt st g T)).length := by
  have hgid_nd := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgw_all := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpar_inv := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let lhs := (st.groups.filter (fun g => decide (T < g.sc) && decide (g.sc < 48))).flatMap groupNestedChildIds
  let rhs1 := (st.groups.filter (fun g => (g.mapPages == 0) && decide (T ≤ g.sc))).map GroupDesc.groupId
  let rhs2 := (st.groups.filter (fun g => (g.mapPages == 0) && decide (g.sc < T) && hasParentGt st g T)).map GroupDesc.groupId
  have hlhs_len : lhs.length = parentSlotsGt st T := by
    unfold lhs parentSlotsGt; rw [List.length_flatMap]; congr 1
    exact List.map_congr_left fun g _ => groupNestedChildIds_length g
  have hlhs_nd : lhs.Nodup := (flatMap_filter_sublist _ _ st.groups).nodup (allNestedChildIds_nodup hinv)
  have hrhs_nd : (rhs1 ++ rhs2).Nodup := by
    rw [List.nodup_append]
    refine ⟨(List.filter_sublist.map _).nodup hgid_nd, (List.filter_sublist.map _).nodup hgid_nd, fun x hx y hy hxy => ?_⟩
    subst hxy; obtain ⟨g1, hg1_f, hg1_id⟩ := List.mem_map.mp hx
    obtain ⟨g2, hg2_f, hg2_id⟩ := List.mem_map.mp hy
    obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem (List.mem_filter.mp hg1_f).1
    obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem (List.mem_filter.mp hg2_f).1
    cases nodup_getElem_inj GroupDesc.groupId hgid_nd hi1 hi2 (hg1_id.trans hg2_id.symm)
    have hge : T ≤ (st.groups[i1]'hi1).sc := by have := (List.mem_filter.mp hg1_f).2; simp at this; exact this.2
    have hlt : (st.groups[i1]'hi1).sc < T := by have := (List.mem_filter.mp hg2_f).2; simp at this; exact this.1.2
    omega
  have hext : ∀ cgid, cgid ∈ lhs ↔ cgid ∈ rhs1 ++ rhs2 := by
    intro cgid; refine ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨pg, hpg_f, hcid⟩ := List.mem_flatMap.mp hm
      have hpg_m := (List.mem_filter.mp hpg_f).1; have hpg_b := (List.mem_filter.mp hpg_f).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpg_b
      obtain ⟨idx, hidx, _, _, hsl⟩ := (groupNestedChildIds_mem_iff pg cgid).mp hcid
      have hw := groupWf_slot (hgw_all pg hpg_m) idx hidx; rw [hsl] at hw
      obtain ⟨cg, hcg_m, hcg_id, _, hcg_mp, hcg_ps, _⟩ := hw.2.2.2.2; rw [List.mem_append]
      by_cases hT : T ≤ cg.sc
      · exact Or.inl (List.mem_map.mpr ⟨cg, List.mem_filter.mpr ⟨hcg_m, by simp [hcg_mp, hT]⟩, hcg_id⟩)
      · have hhas : hasParentGt st cg T = true := by
          unfold hasParentGt; rw [hcg_ps, List.any_eq_true]; exact ⟨pg, hpg_m, by simp [hpg_b.1, hpg_b.2]⟩
        exact Or.inr (List.mem_map.mpr ⟨cg, List.mem_filter.mpr ⟨hcg_m, by simp [hcg_mp, hhas]; omega⟩, hcg_id⟩)
    · rcases List.mem_append.mp hm with hm1 | hm2
      · obtain ⟨cg, hcg_f, rfl⟩ := List.mem_map.mp hm1
        have hcg_m := (List.mem_filter.mp hcg_f).1; have hcg_b := (List.mem_filter.mp hcg_f).2
        simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hcg_b
        cases hps : cg.parentSlot with
        | none => have := (hgw_all cg hcg_m).2.2.2.2.2.2.2.2.2.2.1.mp hps; omega
        | some pair =>
          obtain ⟨pg, hpg_m, _, hpidx, preq, off, hsl⟩ := hpar_inv cg hcg_m pair.1 pair.2 hps
          have hw := groupWf_slot (hgw_all pg hpg_m) pair.2 hpidx; rw [hsl] at hw
          obtain ⟨cg', hcg'_m, hcg'_id, _, _⟩ := hw.2.2.2.2
          obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hcg_m
          obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hcg'_m
          cases nodup_getElem_inj GroupDesc.groupId hgid_nd hi1 hi2 hcg'_id.symm
          exact List.mem_flatMap.mpr ⟨pg, List.mem_filter.mpr ⟨hpg_m, by simp [hw.2.1]; omega⟩,
            (groupNestedChildIds_mem_iff pg _).mpr ⟨pair.2, hpidx, preq, off, hsl⟩⟩
      · obtain ⟨cg, hcg_f, rfl⟩ := List.mem_map.mp hm2
        have hcg_m := (List.mem_filter.mp hcg_f).1; have hcg_b := (List.mem_filter.mp hcg_f).2
        simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hcg_b
        have hhas := hcg_b.2; unfold hasParentGt at hhas
        cases hps : cg.parentSlot with
        | none => rw [hps] at hhas; nomatch hhas
        | some pair =>
          rw [hps, List.any_eq_true] at hhas; obtain ⟨pg0, hpg0_m, hpg0_b⟩ := hhas
          simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hpg0_b
          obtain ⟨pg, hpg_m, hpg_id, hpidx, preq, off, hsl⟩ := hpar_inv cg hcg_m pair.1 pair.2 hps
          obtain ⟨i0, hi0, rfl⟩ := List.getElem_of_mem hpg0_m
          obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hpg_m
          cases nodup_getElem_inj GroupDesc.groupId hgid_nd hi0 hi1 (hpg0_b.1.1.trans hpg_id.symm)
          exact List.mem_flatMap.mpr ⟨st.groups[i0]'hi0, List.mem_filter.mpr ⟨hpg0_m, by simp [hpg0_b.1.2, hpg0_b.2]⟩,
            (groupNestedChildIds_mem_iff _ _).mpr ⟨pair.2, hpidx, preq, off, hsl⟩⟩
  have hlen_eq : lhs.length = (rhs1 ++ rhs2).length := Nat.le_antisymm
    (nodup_len_le_of_sub hlhs_nd fun x hx => (hext x).mp hx)
    (nodup_len_le_of_sub hrhs_nd fun x hx => (hext x).mpr hx)
  rw [← hlhs_len, hlen_eq, List.length_append]; simp [rhs1, rhs2, childGroupsGe]

@[expose] def nestedParentCap (paid : List Nat) (r : Nat) : Nat :=
  if 14 ≤ r ∧ r ≤ 23 then
    1173 + (if r = 15 then (paid.getD 0 0 + 172) / 30
      else if r = 19 then (paid.getD 1 0 + 172) / 31 + (paid.getD 2 0 + 172) / 20
      else if r = 23 then (paid.getD 3 0 + 172) / 31 + (paid.getD 4 0 + 172) / 25 +
        (paid.getD 5 0 + 172) / 21 + (paid.getD 6 0 + 172) / 18 else 0)
  else 0

theorem nestedParentCap_mono {paid1 paid2 : List Nat}
    (hle : ∀ c < 48, paid1.getD c 0 ≤ paid2.getD c 0) (r : Nat) :
    nestedParentCap paid1 r ≤ nestedParentCap paid2 r := by
  unfold nestedParentCap
  have h0 := hle 0 (by omega); have h1 := hle 1 (by omega); have h2 := hle 2 (by omega); have h3 := hle 3 (by omega)
  have h4 := hle 4 (by omega); have h5 := hle 5 (by omega); have h6 := hle 6 (by omega)
  split
  · split
    · exact Nat.add_le_add_left (Nat.div_le_div_right (by omega)) 1173
    · split
      · exact Nat.add_le_add_left (Nat.add_le_add (Nat.div_le_div_right (by omega))
          (Nat.div_le_div_right (by omega))) 1173
      · split
        · exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega)))
            (Nat.div_le_div_right (by omega))) (Nat.div_le_div_right (by omega))) 1173
        · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem filter_len_mul_le_sum {α : Type} (k : Nat) (p : α → Bool) (f : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = true → k ≤ f x) → k * (xs.filter p).length ≤ ((xs.filter p).map f).sum
  | [], _ => by simp
  | x :: tl, h => by
    have htl := filter_len_mul_le_sum k p f tl fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases hp : p x = true
    · have := h x List.mem_cons_self hp
      simp only [List.filter_cons_of_pos hp, List.length_cons, List.map_cons, List.sum_cons,
        Nat.mul_add, Nat.mul_one]; omega
    · simp [Bool.eq_false_iff.mpr hp, htl]

theorem list_map_sum_le {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => by simp
  | x :: tl, h => Nat.add_le_add (h x List.mem_cons_self)
      (list_map_sum_le f g tl fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem range'_sum_add_at (F : Nat → Nat) (k v : Nat) :
    ∀ (lo n : Nat), lo ≤ k → k < lo + n →
      ((List.range' lo n).map F).sum + v = ((List.range' lo n).map (fun c => F c + if k = c then v else 0)).sum
  | _, 0, hlo, hhi => by omega
  | lo, m + 1, hlo, hhi => by
    simp only [List.range'_succ, List.map_cons, List.sum_cons]
    by_cases hk : k = lo
    · subst hk; simp only [↓reduceIte]
      have hcongr : List.map (fun c => F c + if k = c then v else 0) (List.range' (k + 1) m) =
          List.map F (List.range' (k + 1) m) :=
        List.map_congr_left fun c hc => by have := List.mem_range'.mp hc; simp [show k ≠ c by omega]
      rw [hcongr]; omega
    · have := range'_sum_add_at F k v (lo + 1) m (by omega) (by omega)
      simp only [hk, ↓reduceIte, Nat.add_zero]; omega

theorem filter_sum_by_sc (p : GroupDesc → Bool) (f : GroupDesc → Nat) (lo n : Nat) :
    ∀ (xs : List GroupDesc), (∀ g ∈ xs, p g = true → lo ≤ g.sc ∧ g.sc < lo + n) →
      ((xs.filter p).map f).sum =
        ((List.range' lo n).map (fun c => ((xs.filter (fun g => (g.sc == c) && p g)).map f).sum)).sum
  | [], _ => by simp; rw [eq_comm, List.sum_eq_zero_iff_forall_eq_nat]; simp; omega
  | x :: tl, h => by
    have htl := filter_sum_by_sc p f lo n tl fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases hp : p x = true
    · obtain ⟨hlo, hhi⟩ := h x List.mem_cons_self hp
      simp only [List.filter_cons_of_pos hp, List.map_cons, List.sum_cons, htl]
      rw [Nat.add_comm (f x), range'_sum_add_at _ x.sc (f x) lo n hlo hhi]
      congr 1; refine List.map_congr_left fun c _ => ?_
      by_cases hc : x.sc = c
      · subst hc; simp [hp, Nat.add_comm]
      · simp [beq_false_of_ne hc, hc]
    · simp only [List.filter_cons_of_neg hp, htl]
      congr 1; exact List.map_congr_left fun _ _ => by simp [Bool.eq_false_iff.mpr hp]

end VerifiedLibraries.Mallocng.Pure

end
