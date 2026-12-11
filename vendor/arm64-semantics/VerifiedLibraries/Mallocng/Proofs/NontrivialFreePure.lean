/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Mallocng.Proofs.Pure.FreePure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.GroupInsertPure

/-!
# Pure Ring-Append, Counter & Head-Activation Lemmas for `nontrivial_free`

1. Circular ring tail-append lemmas (`ringPrev_append_*`, `ringNext_append_*`),
2. `pushFreeMeta_inv` (`free_meta` ring tail append),
3. `updateFreeCounters_inv` (`usage_by_class[sc]`, `seq`, `unmap_seq` updates),
4. `activateNewHead_inv` (`activate_group(new_head)` without requiring non-zero lower mask),
5. Bit-shift & vacated-slot `allocId` helpers (`getLsbD_one_shift32`, `vacated_other_aid_lt`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Circular Ring Tail-Append Lemmas -/

theorem ringPrev_append_old {xs : List (BitVec 64)} {x : BitVec 64}
    (hne : xs ≠ []) {i : Nat} (hi : i < xs.length) :
    ringPrev (xs ++ [x]) i = if i = 0 then x else ringPrev xs i := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest =>
    unfold ringPrev
    simp only [List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_append, List.length_nil]
    simp only [List.length_cons] at hi
    split
    · next hi0 =>
      subst hi0
      have hmod : (0 + (rest.length + 1 + 1) - 1) % (rest.length + 1 + 1) = rest.length + 1 := by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmod, List.getD_eq_getElem?_getD]
      have Happ : (a :: (rest ++ [x]))[rest.length + 1]? = [x][0]? := by
        change ((a :: rest) ++ [x])[rest.length + 1]? = [x][0]?
        rw [List.getElem?_append_right (by simp)]
        simp
      rw [Happ]; simp
    · next hi0 =>
      have hmod1 : (i + (rest.length + 1 + 1) - 1) % (rest.length + 1 + 1) = i - 1 := by
        have : i + (rest.length + 1 + 1) - 1 = (i - 1) + (rest.length + 2) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (i + (rest.length + 1) - 1) % (rest.length + 1) = i - 1 := by
        have : i + (rest.length + 1) - 1 = (i - 1) + (rest.length + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod1, hmod2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      have Happ : (a :: (rest ++ [x]))[i - 1]? = (a :: rest)[i - 1]? := by
        change ((a :: rest) ++ [x])[i - 1]? = (a :: rest)[i - 1]?
        exact List.getElem?_append_left (by simp; omega)
      rw [Happ]

theorem ringPrev_append_new {xs : List (BitVec 64)} {x : BitVec 64} :
    ringPrev (xs ++ [x]) xs.length = if xs.isEmpty then x else xs.getD (xs.length - 1) 0#64 := by
  cases xs with
  | nil => simp [ringPrev]
  | cons a rest =>
    unfold ringPrev
    simp only [List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_append, List.length_nil]
    have hmod : (rest.length + 1 + (rest.length + 1 + 1) - 1) % (rest.length + 1 + 1) = rest.length := by
      have : rest.length + 1 + (rest.length + 1 + 1) - 1 = rest.length + (rest.length + 2) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    have Happ : (a :: (rest ++ [x]))[rest.length]? = (a :: rest)[rest.length]? := by
      change ((a :: rest) ++ [x])[rest.length]? = (a :: rest)[rest.length]?
      exact List.getElem?_append_left (by simp)
    rw [Happ]; simp

theorem ringNext_append_old {xs : List (BitVec 64)} {x : BitVec 64}
    (hne : xs ≠ []) {i : Nat} (hi : i < xs.length) :
    ringNext (xs ++ [x]) i = if i + 1 = xs.length then x else ringNext xs i := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest =>
    unfold ringNext
    simp only [List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_append, List.length_nil]
    simp only [List.length_cons] at hi
    split
    · next hlast =>
      rw [hlast, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD]
      have Happ : (a :: (rest ++ [x]))[rest.length + 1]? = [x][0]? := by
        change ((a :: rest) ++ [x])[rest.length + 1]? = [x][0]?
        rw [List.getElem?_append_right (by simp)]
        simp
      rw [Happ]; simp
    · next hlast =>
      have hlt : i + 1 < rest.length + 1 := by omega
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      have Happ : (a :: (rest ++ [x]))[i + 1]? = (a :: rest)[i + 1]? := by
        change ((a :: rest) ++ [x])[i + 1]? = (a :: rest)[i + 1]?
        exact List.getElem?_append_left (by simp; omega)
      rw [Happ]

theorem ringNext_append_new {xs : List (BitVec 64)} {x : BitVec 64} :
    ringNext (xs ++ [x]) xs.length = if xs.isEmpty then x else xs.getD 0 0#64 := by
  cases xs with
  | nil => simp [ringNext]
  | cons a rest =>
    unfold ringNext
    simp only [List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_append, List.length_nil]
    have hmod : (rest.length + 1 + 1) % (rest.length + 1 + 1) = 0 := Nat.mod_self _
    rw [hmod]; simp

/-! ## 2. `freeMetaRing` Tail Push & Counter Updates -/

def pushFreeMetaState (st : MallocngState) (m : BitVec 64) : MallocngState :=
  { st with freeMetaRing := st.freeMetaRing ++ [m] }

theorem pushFreeMeta_inv {st : MallocngState} {m : BitVec 64}
    (hinv : MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hm_ne : m ≠ 0#64)
    (hma : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, m = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hnot_free : m ∉ st.freeMetaRing)
    (hnot_grp : m ∉ st.groups.map GroupDesc.metaAddr) :
    let st' := pushFreeMetaState st m
    MallocngStateInv st' ∧
    st'.allocTable = st.allocTable ∧
    (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum := by
  dsimp only [pushFreeMetaState]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩ := hinv
  have h9' : ({ st with freeMetaRing := st.freeMetaRing ++ [m] } : MallocngState).initDone = 0 →
      ({ st with freeMetaRing := st.freeMetaRing ++ [m] } : MallocngState).freeMetaRing = [] ∧
      ({ st with freeMetaRing := st.freeMetaRing ++ [m] } : MallocngState).availMetaCount = 0 ∧
      ({ st with freeMetaRing := st.freeMetaRing ++ [m] } : MallocngState).availMetaAreas = 0 ∧
      ({ st with freeMetaRing := st.freeMetaRing ++ [m] } : MallocngState).metaAllocShift = 0 ∧
      ({ st with freeMetaRing := st.freeMetaRing ++ [m] } : MallocngState).metaAreas = [] ∧
      ({ st with freeMetaRing := st.freeMetaRing ++ [m] } : MallocngState).groups = [] ∧
      ({ st with freeMetaRing := st.freeMetaRing ++ [m] } : MallocngState).activeRings = List.replicate 48 [] := by
    intro h0; change st.initDone = 0 at h0; rw [hinit] at h0; cases h0
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9',
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, ?_, ?_,
    h24, h25, ?_, h27, h28, h29, h30, h31, h32⟩, rfl, rfl⟩
  · rw [List.nodup_append]
    exact ⟨h22, by simp, fun a ha b hb hab => by simp at hb; subst hb; subst hab; exact hnot_free ha⟩
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact h23 x hx
    · simp at hx; subst hx; exact ⟨hm_ne, hma⟩
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact h26 x hx
    · simp at hx; subst hx; exact hnot_grp

theorem updateFreeCounters_inv {st : MallocngState}
    (hinv : MallocngStateInv st)
    {usage' : List (BitVec 64)} {unmapSeq' : List (BitVec 8)} {seq' : BitVec 8}
    (hu : usage'.length = 48) (hus : unmapSeq'.length = 32) :
    let st' : MallocngState := { st with usageByClass := usage', unmapSeq := unmapSeq', seq := seq' }
    MallocngStateInv st' ∧
    st'.allocTable = st.allocTable ∧
    (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum := by
  dsimp only
  obtain ⟨h1, h2, h3, h4, _, _, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩ := hinv
  exact ⟨⟨h1, h2, h3, h4, hu, hus, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩, rfl, rfl⟩

/-! ## 3. `activateNewHead_inv` (`nontrivial_free+0x264..+0x2c8`) -/

private theorem bv32_and_not_of_and_zero {x y : BitVec 32} (h : y &&& x = 0#32) :
    x &&& ~~~y = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hz : (y &&& x).getLsbD i = false := by rw [h]; simp
  rw [BitVec.getLsbD_and] at hz
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  simp only [hi, decide_true, Bool.true_and]
  cases hy : y.getLsbD i <;> cases hx : x.getLsbD i <;> simp_all

theorem activateNewHead_inv {st : MallocngState}
    (hinv : MallocngStateInv st)
    {sc gPos : Nat}
    (hsc : sc < 48)
    (hgPos : gPos < st.groups.length)
    {gid : Nat} {rest : List Nat}
    (hring : st.activeRings[sc]? = some (gid :: rest))
    (hgid : (st.groups[gPos]'hgPos).groupId = gid)
    (hav0 : (st.groups[gPos]'hgPos).availMask = 0#32) :
    let g := st.groups[gPos]'hgPos
    let st' := activateHeadGroupState st gPos g.activeIdx
    MallocngStateInv st' ∧
    st'.allocTable = st.allocTable ∧
    st'.metaAreas = st.metaAreas ∧
    st'.freeMetaRing = st.freeMetaRing ∧
    st'.groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr ∧
    (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum := by
  dsimp only
  let g := st.groups[gPos]'hgPos
  have hgw : GroupWf st g := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hlast_lt : g.lastIdx < 32 := hgw.2.2.2.2.2.1
  have hact_le : g.activeIdx ≤ g.lastIdx := hgw.2.2.2.2.2.2.1
  have hact_lt : g.activeIdx < 32 := by omega
  by_cases hne : (fullSlotMask32 g.activeIdx &&& g.freedMask) = 0#32
  · have hfm_eq : g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 g.activeIdx)) = g.freedMask := by
      rw [neg_two_shift_eq_not_fullSlotMask32 hact_lt]
      exact bv32_and_not_of_and_zero hne
    have hg'_eq : ({ g with
        activeIdx := g.activeIdx
        availMask := fullSlotMask32 g.activeIdx &&& g.freedMask
        freedMask := g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 g.activeIdx)) } : GroupDesc) = g := by
      rw [hne, hfm_eq, ← hav0]
    have hst'_eq : activateHeadGroupState st gPos g.activeIdx = st := by
      unfold activateHeadGroupState
      rw [List.getElem?_eq_getElem hgPos]
      dsimp only
      change { st with groups := st.groups.set gPos { g with
        activeIdx := g.activeIdx
        availMask := fullSlotMask32 g.activeIdx &&& g.freedMask
        freedMask := g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 g.activeIdx)) } } = st
      rw [hg'_eq, List.set_getElem_self hgPos]
    rw [hst'_eq]
    exact ⟨hinv, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨hinv', htab⟩ := activateHeadGroup_inv hinv hsc hgPos hring hgid hav0 (Nat.le_refl _) hact_le hne
    have hmeta : (activateHeadGroupState st gPos g.activeIdx).groups.map GroupDesc.metaAddr =
        st.groups.map GroupDesc.metaAddr := by
      unfold activateHeadGroupState; rw [List.getElem?_eq_getElem hgPos]; dsimp only
      exact map_set_eq_of_eq GroupDesc.metaAddr st.groups gPos hgPos _ rfl
    have hphys : ((activateHeadGroupState st gPos g.activeIdx).groups.map GroupDesc.physBytes).sum =
        (st.groups.map GroupDesc.physBytes).sum := by
      unfold activateHeadGroupState; rw [List.getElem?_eq_getElem hgPos]; dsimp only
      exact congrArg List.sum (map_set_eq_of_eq GroupDesc.physBytes st.groups gPos hgPos _ rfl)
    have hma_areas : (activateHeadGroupState st gPos g.activeIdx).metaAreas = st.metaAreas := by
      unfold activateHeadGroupState; rw [List.getElem?_eq_getElem hgPos]
    have hfm_ring : (activateHeadGroupState st gPos g.activeIdx).freeMetaRing = st.freeMetaRing := by
      unfold activateHeadGroupState; rw [List.getElem?_eq_getElem hgPos]
    exact ⟨hinv', htab, hma_areas, hfm_ring, hmeta, hphys⟩

/-! ## 4. Bit-Shift & Vacated-Slot `allocId` Helpers -/

theorem getLsbD_one_shift32 {idx : Nat} (hidx : idx < 32) (j : Nat) :
    (1#32 <<< idx).getLsbD j = decide (j = idx) := by
  by_cases hj32 : j < 32
  · have hfin : ∀ (a b : Fin 32), (1#32 <<< a.val).getLsbD b.val = decide (b.val = a.val) := by decide
    exact hfin ⟨idx, hidx⟩ ⟨j, hj32⟩
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp [show ¬(j = idx) by omega]

theorem shiftLeft_one_lt_pow32 {idx lastIdx : Nat} (hle : idx ≤ lastIdx) (hlt : lastIdx < 32) :
    (1#32 <<< idx).toNat < 2 ^ (lastIdx + 1) ∧ (1#32 <<< idx) ≠ 0#32 := by
  have hfin : ∀ (i j : Fin 32), i.val ≤ j.val →
      (1#32 <<< i.val).toNat < 2 ^ (j.val + 1) ∧ (1#32 <<< i.val) ≠ 0#32 := by decide
  exact hfin ⟨idx, by omega⟩ ⟨lastIdx, hlt⟩ hle

theorem or_one_shift_lt_pow32 {fm : BitVec 32} {idx lastIdx : Nat}
    (hfm : fm.toNat < 2 ^ (lastIdx + 1)) (hle : idx ≤ lastIdx) (_hlt : lastIdx < 32) :
    (fm ||| (1#32 <<< idx)).toNat < 2 ^ (lastIdx + 1) := by
  apply toNat_lt_pow32_of_getLsbD_false
  intro j hj1 hj2
  rw [BitVec.getLsbD_or, getLsbD_false_of_toNat_lt_pow32 hfm hj1, getLsbD_one_shift32 (by omega)]
  simp [show ¬(j = idx) by omega]

theorem and_or_one_shift_zero {av fm : BitVec 32} {idx : Nat} (hidx : idx < 32)
    (hdisj : av &&& fm = 0#32) (hav_idx : av.getLsbD idx = false) :
    av &&& (fm ||| (1#32 <<< idx)) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  have hz : (av &&& fm).getLsbD i = false := by rw [hdisj]; simp
  rw [BitVec.getLsbD_and] at hz
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or, getLsbD_one_shift32 hidx]
  by_cases hi_eq : i = idx
  · subst hi_eq; simp [hav_idx]
  · simp only [hi_eq, decide_false, Bool.or_false, BitVec.getLsbD_zero]; exact hz

theorem vacated_other_aid_lt {st : MallocngState} {gPos idx req off : Nat}
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (h30a : (((st.groups.set gPos { (st.groups[gPos]'hgPos) with
        slots := (st.groups[gPos]'hgPos).slots.set idx (.userAlloc st.nextAllocId req off) }).flatMap
      userAllocIds)).Nodup)
    {k j aid r2 o2 : Nat} (hk : k < st.groups.length)
    (hj : j < (st.groups[k]'hk).slots.length)
    (hsl_not_ua : ∀ a r o, (st.groups[gPos]'hgPos).slots[idx]'hidx ≠ .userAlloc a r o)
    (hsl : (st.groups[k]'hk).slots[j]'hj = .userAlloc aid r2 o2)
    (hle : aid < st.nextAllocId + 1) :
    aid < st.nextAllocId := by
  let g := st.groups[gPos]'hgPos
  let gw : GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  have hne_pair : ¬(k = gPos ∧ j = idx) := by
    rintro ⟨rfl, rfl⟩; exact hsl_not_ua aid r2 o2 hsl
  by_cases haid_eq : aid = st.nextAllocId
  · subst haid_eq
    have hin_idx : st.nextAllocId ∈ userAllocIds gw := by
      unfold userAllocIds
      exact List.mem_filterMap.mpr ⟨gw.slots[idx]'(by simp [gw, g, hidx]),
        List.getElem_mem _, by simp [gw, g]⟩
    by_cases hkg : k = gPos
    · subst hkg
      have hj_ne : j ≠ idx := fun h => hne_pair ⟨rfl, h⟩
      have hgnodup : (userAllocIds gw).Nodup := by
        have hm : k < (st.groups.set k gw).length := by simp [hk]
        have hgw_eq : (st.groups.set k gw)[k]'hm = gw := by simp
        obtain ⟨l1, l2, hl_eq⟩ := List.append_of_mem (a := gw) (hgw_eq ▸ List.getElem_mem hm)
        have hs : ((st.groups.set k gw).flatMap userAllocIds).Nodup := h30a
        rw [hl_eq, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hs
        exact (List.nodup_append.mp hs.2.1).1
      exact False.elim (hj_ne (nodup_filterMap_unique (a := st.nextAllocId) hgnodup
        (by simp [gw, g, hj]) (by simp [gw, g, hidx])
        (by simp [gw, g, List.getElem_set_ne (Ne.symm hj_ne), hsl])
        (by simp [gw, g])))
    · have hk_set : k < (st.groups.set gPos gw).length := by simp [hk]
      have hg_set : gPos < (st.groups.set gPos gw).length := by simp [hgPos]
      have hin_k : st.nextAllocId ∈ userAllocIds ((st.groups.set gPos gw)[k]'hk_set) := by
        simp only [List.getElem_set_ne (Ne.symm hkg)]
        exact List.mem_filterMap.mpr ⟨_, List.getElem_mem hj, by simp [hsl]⟩
      have hin_g : st.nextAllocId ∈ userAllocIds ((st.groups.set gPos gw)[gPos]'hg_set) := by
        simpa using hin_idx
      exact False.elim (hkg (nodup_flatMap_unique h30a hk_set hg_set hin_k hin_g))
  · omega

end VerifiedLibraries.Mallocng.Pure

end
