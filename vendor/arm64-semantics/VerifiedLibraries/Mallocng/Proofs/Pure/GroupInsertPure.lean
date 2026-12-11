/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotPure

/-!
# Pure Group-Insertion & Allocation-Commit Transitions (`VerifiedLibraries.Mallocng.Proofs.Pure.GroupInsertPure`)

Proves invariant preservation (`MallocngStateInv`) and `allocTable` evolution for:
1. `commitUserAlloc_inv`: committing a popped `.free` slot `(gPos, ctz32Pure g.availMask)` in a
   slotted group (`sc < 48`, `req < MMAP_THRESHOLD`) to `.userAlloc st.nextAllocId req off`,
2. `insertMmap63Group_inv`: appending an individual-`mmap` (`sc = MMAP_SC = 63`) group with a
   single `.userAlloc st.nextAllocId req off` slot,
3. `insertRootMmapGroup_inv`: appending a freshly `mmap`-allocated slotted group (`sc < 48`) onto
   an empty `activeRings[sc] = []`,
4. `insertNestedGroup_inv`: committing a parent `.free` slot to `.nestedGroup` and appending the
   freshly carved nested child group (`sc < pSc < 48`) onto an empty `activeRings[sc] = []`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. List, `userAllocIds` & `groupAllocHit` Surgery Helpers -/

theorem filterMap_set_eq_of_eq {α β : Type} (f : α → Option β)
    (xs : List α) (i : Nat) (hi : i < xs.length) (v : α)
    (heq : f v = f (xs[i]'hi)) :
    (xs.set i v).filterMap f = xs.filterMap f := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      have heq0 : f v = f x := heq
      simp only [List.set, List.filterMap, heq0]
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have heq' : f v = f (rest[j]'hj) := heq
      simp only [List.set, List.filterMap]
      cases f x <;> simp [ih j hj heq']

theorem filterMap_set_mem_sub {α β : Type} (f : α → Option β)
    (xs : List α) (i : Nat) (v : α) {y : β}
    (hy : y ∈ (xs.set i v).filterMap f) :
    y ∈ xs.filterMap f ∨ f v = some y := by
  induction xs generalizing i with
  | nil => simp at hy
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.set, List.filterMap] at hy
      cases hfv : f v with
      | none =>
        rw [hfv] at hy
        left
        simp only [List.filterMap]
        cases f x <;> simp [hy]
      | some b =>
        rw [hfv, List.mem_cons] at hy
        rcases hy with rfl | hrest
        · exact Or.inr rfl
        · left
          simp only [List.filterMap]
          cases f x <;> simp [hrest]
    | succ j =>
      simp only [List.set, List.filterMap] at hy ⊢
      cases hfx : f x with
      | none =>
        rw [hfx] at hy
        exact ih j hy
      | some b =>
        rw [hfx, List.mem_cons] at hy
        rcases hy with rfl | hrest
        · exact Or.inl (List.mem_cons_self ..)
        · rcases ih j hrest with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2

theorem filterMap_set_nodup {α β : Type} (f : α → Option β)
    (xs : List α) (i : Nat) (hi : i < xs.length) (v : α) (newB : β)
    (hnodup : (xs.filterMap f).Nodup)
    (hcur : f (xs[i]'hi) = none)
    (hnew : f v = some newB)
    (hfresh : newB ∉ xs.filterMap f) :
    ((xs.set i v).filterMap f).Nodup := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      have hx_none : f x = none := hcur
      simp only [List.filterMap, hx_none] at hnodup hfresh
      simp only [List.set, List.filterMap, hnew, List.nodup_cons]
      exact ⟨hfresh, hnodup⟩
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      simp only [List.set, List.filterMap]
      cases hfx : f x with
      | none =>
        simp only [List.filterMap, hfx] at hnodup hfresh
        exact ih j hj hnodup hcur hfresh
      | some b =>
        simp only [List.filterMap, hfx, List.nodup_cons, List.mem_cons, not_or] at hnodup hfresh
        rw [List.nodup_cons]
        refine ⟨?_, ih j hj hnodup.2 hcur hfresh.2⟩
        intro hmem
        rcases filterMap_set_mem_sub f rest j v hmem with h1 | h2
        · exact hnodup.1 h1
        · rw [hnew] at h2
          injection h2 with hbeq
          exact hfresh.1 hbeq

theorem flatMap_set_mem_sub {α β : Type} (f : α → List β)
    (xs : List α) (i : Nat) (v : α) {y : β}
    (hy : y ∈ (xs.set i v).flatMap f) :
    y ∈ xs.flatMap f ∨ y ∈ f v := by
  induction xs generalizing i with
  | nil => simp at hy
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.set, List.flatMap_cons, List.mem_append] at hy ⊢
      rcases hy with hv | hr
      · exact Or.inr hv
      · exact Or.inl (Or.inr hr)
    | succ j =>
      simp only [List.set, List.flatMap_cons, List.mem_append] at hy ⊢
      rcases hy with hx | hr
      · exact Or.inl (Or.inl hx)
      · rcases ih j hr with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2

theorem flatMap_set_nodup {α β : Type} (f : α → List β)
    (xs : List α) (i : Nat) (hi : i < xs.length) (v : α) (newB : β)
    (hnodup : (xs.flatMap f).Nodup)
    (hsub : ∀ y ∈ f v, y ∈ f (xs[i]'hi) ∨ y = newB)
    (hv_nodup : (f v).Nodup)
    (hfresh : newB ∉ xs.flatMap f) :
    ((xs.set i v).flatMap f).Nodup := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, List.nodup_append, List.mem_append, not_or] at hnodup hfresh
      simp only [List.set, List.flatMap_cons, List.nodup_append]
      refine ⟨hv_nodup, hnodup.2.1, ?_⟩
      intro a ha_v b hb_r hab
      subst hab
      rcases hsub a ha_v with ha_x | rfl
      · exact hnodup.2.2 a ha_x a hb_r rfl
      · exact hfresh.2 hb_r
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      simp only [List.flatMap_cons, List.nodup_append, List.mem_append, not_or] at hnodup hfresh
      simp only [List.set, List.flatMap_cons, List.nodup_append]
      refine ⟨hnodup.1, ih j hj hnodup.2.1 hsub hfresh.2, ?_⟩
      intro a ha_x b hb_set hab
      subst hab
      rcases flatMap_set_mem_sub f rest j v hb_set with hb_r | hb_v
      · exact hnodup.2.2 a ha_x a hb_r rfl
      · rcases hsub a hb_v with ha_j | rfl
        · have ha_r : a ∈ rest.flatMap f :=
            List.mem_flatMap.mpr ⟨rest[j]'hj, List.getElem_mem hj, ha_j⟩
          exact hnodup.2.2 a ha_x a ha_r rfl
        · exact hfresh.1 ha_x

theorem zipIdx_findSome_set_eq {α β : Type} (f : α × Nat → Option β)
    (xs : List α) (i k : Nat) (hi : i < xs.length) (v : α)
    (heq : f (v, k + i) = f (xs[i]'hi, k + i)) :
    ((xs.set i v).zipIdx k).findSome? f = (xs.zipIdx k).findSome? f := by
  induction xs generalizing i k with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      have hk0 : k + 0 = k := Nat.add_zero k
      have heq0 : f (v, k) = f (x, k) := by simpa [hk0] using heq
      simp only [List.set, List.zipIdx_cons, List.findSome?_cons, heq0]
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      simp only [List.set, List.zipIdx_cons, List.findSome?_cons]
      cases f (x, k) with
      | some b => rfl
      | none =>
        have hk1 : (k + 1) + j = k + (j + 1) := by omega
        exact ih j (k + 1) hj (by simpa [hk1] using heq)

theorem zipIdx_findSome_set_hit {α β : Type} (f : α × Nat → Option β)
    (xs : List α) (i k : Nat) (hi : i < xs.length) (v : α) (res : β)
    (hnone : ∀ j (hj : j < i), f (xs[j]'(by omega), k + j) = none)
    (hhit : f (v, k + i) = some res) :
    ((xs.set i v).zipIdx k).findSome? f = some res := by
  induction xs generalizing i k with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      have hk0 : k + 0 = k := Nat.add_zero k
      have hhit0 : f (v, k) = some res := by simpa [hk0] using hhit
      simp only [List.set, List.zipIdx_cons, List.findSome?_cons, hhit0]
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have hx0 : f (x, k) = none := by simpa using hnone 0 (by omega)
      simp only [List.set, List.zipIdx_cons, List.findSome?_cons, hx0]
      have hk1 : (k + 1) + j = k + (j + 1) := by omega
      apply ih j (k + 1) hj
      · intro m hm
        have hm1 : (k + 1) + m = k + (m + 1) := by omega
        simpa [hm1] using hnone (m + 1) (by omega)
      · simpa [hk1] using hhit

theorem findSome_set_eq {α β : Type} (f : α → Option β)
    (xs : List α) (i : Nat) (hi : i < xs.length) (v : α)
    (heq : f v = f (xs[i]'hi)) :
    (xs.set i v).findSome? f = xs.findSome? f := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      have heq0 : f v = f x := heq
      simp only [List.set, List.findSome?_cons, heq0]
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      simp only [List.set, List.findSome?_cons]
      cases f x with
      | some b => rfl
      | none => exact ih j hj heq

theorem findSome_set_hit {α β : Type} (f : α → Option β)
    (xs : List α) (i : Nat) (hi : i < xs.length) (v : α) (res : β)
    (hnone : ∀ j (hj : j < i), f (xs[j]'(by omega)) = none)
    (hhit : f v = some res) :
    (xs.set i v).findSome? f = some res := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => simp only [List.set, List.findSome?_cons, hhit]
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have hx0 : f x = none := hnone 0 (by omega)
      simp only [List.set, List.findSome?_cons, hx0]
      exact ih j hj (fun m hm => hnone (m + 1) (by omega))

theorem groupAllocHit_none_of_ge {st : MallocngState} {g : GroupDesc} {aid : Nat}
    (hwf : GroupWf st g) (hge : st.nextAllocId ≤ aid) :
    groupAllocHit g aid = none := by
  unfold groupAllocHit
  rw [List.findSome?_eq_none_iff]
  intro ⟨sl, idx⟩ hmem
  rw [List.mem_zipIdx_iff_getElem?] at hmem
  have hmem' : g.slots[idx]? = some sl := by simpa using hmem
  obtain ⟨hidx, hsl_eq⟩ := List.getElem?_eq_some_iff.mp hmem'
  have hw24 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
  rw [hsl_eq] at hw24
  cases sl with
  | free _ => rfl
  | nestedGroup _ _ _ => rfl
  | userAlloc aid0 req0 off0 =>
    have haid_lt : aid0 < st.nextAllocId := hw24.2.1
    have hne : (aid0 == aid) = false := beq_false_of_ne (by omega)
    simp [hne]

theorem userAllocIds_lt_nextAllocId {st : MallocngState} {g : GroupDesc} {aid : Nat}
    (hwf : GroupWf st g) (hmem : aid ∈ userAllocIds g) :
    aid < st.nextAllocId := by
  unfold userAllocIds at hmem
  rw [List.mem_filterMap] at hmem
  obtain ⟨sl, hsl_mem, hsl_eq⟩ := hmem
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsl_mem
  have hw24 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
  cases hsl : g.slots[idx] with
  | free _ => simp [hsl] at hsl_eq
  | nestedGroup _ _ _ => simp [hsl] at hsl_eq
  | userAlloc aid0 req0 off0 =>
    rw [hsl] at hw24 hsl_eq
    simp only [Option.some.injEq] at hsl_eq
    subst hsl_eq
    exact hw24.2.1

theorem find_set_metaAddr (groups : List GroupDesc) (i : Nat) (hi : i < groups.length)
    (v : GroupDesc) (hgid : v.groupId = (groups[i]'hi).groupId)
    (hma : v.metaAddr = (groups[i]'hi).metaAddr) (id : Nat) :
    (match (groups.set i v).find? (fun x => x.groupId == id) with
     | some x => x.metaAddr | none => 0#64) =
    (match groups.find? (fun x => x.groupId == id) with
     | some x => x.metaAddr | none => 0#64) := by
  induction groups generalizing i with
  | nil => simp at hi
  | cons g gs ih =>
    cases i with
    | zero =>
      have hgid0 : v.groupId = g.groupId := hgid
      have hma0 : v.metaAddr = g.metaAddr := hma
      simp only [List.set, List.find?_cons, hgid0]
      cases g.groupId == id
      · rfl
      · exact hma0
    | succ j =>
      have hj : j < gs.length := by simpa using hi
      simp only [List.set, List.find?_cons]
      cases g.groupId == id
      · exact ih j hj hgid hma
      · rfl

/-! ## 2. Committing a Slotted User Allocation (`commitUserAlloc_inv`) -/

/-- State update committing slot `ctz32Pure g.availMask` of `g = st.groups[gPos]` to `.userAlloc`. -/
def commitUserAllocState (st : MallocngState) (gPos : Nat) (g' : GroupDesc) : MallocngState :=
  { st with
    groups := st.groups.set gPos g'
    nextAllocId := st.nextAllocId + 1 }

/-- Committing slot `idx = ctz32Pure g.availMask` (`g.sc < 48`, `g.availMask ≠ 0#32`,
    `req < MMAP_THRESHOLD`, `off ≤ 255`, `16 * off + req + 4 ≤ g.stride`) to
    `.userAlloc st.nextAllocId req off` preserves `MallocngStateInv` and updates `allocTable`
    exclusively at fresh key `st.nextAllocId`. -/
theorem commitUserAlloc_inv {st : MallocngState} {gPos req off : Nat}
    (hinv : MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hsc : (st.groups[gPos]'hgPos).sc < 48)
    (hmask_ne : (st.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hreq_lt : req < MMAP_THRESHOLD)
    (hoff_le : off ≤ 255)
    (hfit : 16 * off + req + 4 ≤ (st.groups[gPos]'hgPos).stride) :
    let g := st.groups[gPos]'hgPos
    let idx := ctz32Pure g.availMask
    let g' : GroupDesc := { g with
      availMask := popLowestBit32 g.availMask
      slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
    let st' := commitUserAllocState st gPos g'
    let info : BlockInfo := {
      ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
      reqSize := req
      groupId := g.groupId
      slotIdx := idx
      offUnits := off
      sc := g.sc
      mapPages := g.mapPages }
    ∃ (hidx : idx < g.slots.length) (hdr3 : Option (BitVec 8 × BitVec 16)),
      g.slots[idx]'hidx = .free hdr3 ∧
      MallocngStateInv st' ∧
      st.allocTable st.nextAllocId = none ∧
      st'.allocTable = (fun k =>
        if k = st.nextAllocId then some (encodeBlockInfo info) else st.allocTable k) := by
  intro g idx g' st' info
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩ := hinv
  have hgw : GroupWf st g := h27 g (List.getElem_mem hgPos)
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17,
    w18, w19, w20, w21, w22, w23, w24⟩ := hgw
  obtain ⟨hidx_act, hidx_last, _, hbit_idx, _, hdisj', hlt_act, hlt_last, hor_idx, hor_other⟩ :=
    popLowestBit32_props hmask_ne w7 w6 w19 w18
  have hidx_len : idx < g.slots.length := by
    rw [w17]
    dsimp only [idx, g] at hidx_last ⊢
    omega
  -- Prove `g.slots[idx]` was `.free hdr3`:
  have hfree_slot : ∃ hdr3, g.slots[idx]'hidx_len = .free hdr3 := by
    have hw_idx := w24 idx hidx_len
    have hbs_true : (((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx)) = true := by
      rw [BitVec.getLsbD_or]
      dsimp only [idx, g] at hbit_idx ⊢
      rw [hbit_idx]
      simp
    cases hsl : g.slots[idx] with
    | free hdr3 => exact ⟨hdr3, rfl⟩
    | userAlloc _ _ _ =>
      rw [hsl] at hw_idx
      exact False.elim (by rw [hbs_true] at hw_idx; exact Bool.noConfusion hw_idx.1)
    | nestedGroup _ _ _ =>
      rw [hsl] at hw_idx
      exact False.elim (by rw [hbs_true] at hw_idx; exact Bool.noConfusion hw_idx.1)
  obtain ⟨hdr3, hslot_eq⟩ := hfree_slot
  -- Freshness of `st.nextAllocId` across all groups in `st`:
  have hall_none : ∀ g0 ∈ st.groups, groupAllocHit g0 st.nextAllocId = none :=
    fun g0 hg0 => groupAllocHit_none_of_ge (h27 g0 hg0) (Nat.le_refl _)
  have htbl_fresh : st.allocTable st.nextAllocId = none := by
    unfold MallocngState.allocTable
    have hfs : st.groups.findSome? (groupAllocHit · st.nextAllocId) = none :=
      List.findSome?_eq_none_iff.mpr hall_none
    rw [hfs]
    simp
  -- Equality of `groupId` / `metaAddr` / `physBytes` maps:
  have hgid_map : st'.groups.map GroupDesc.groupId = st.groups.map GroupDesc.groupId := by
    change (st.groups.set gPos g').map GroupDesc.groupId = _
    rw [List.map_set]
    have heq : g'.groupId = (st.groups.map GroupDesc.groupId)[gPos]'(by simp [hgPos]) := by
      rw [List.getElem_map]
    rw [heq]
    exact List.set_getElem_self (by simp [hgPos])
  have hmeta_map : st'.groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr := by
    change (st.groups.set gPos g').map GroupDesc.metaAddr = _
    rw [List.map_set]
    have heq : g'.metaAddr = (st.groups.map GroupDesc.metaAddr)[gPos]'(by simp [hgPos]) := by
      rw [List.getElem_map]
    rw [heq]
    exact List.set_getElem_self (by simp [hgPos])
  have hphys_map : st'.groups.map GroupDesc.physBytes = st.groups.map GroupDesc.physBytes := by
    change (st.groups.set gPos g').map GroupDesc.physBytes = _
    rw [List.map_set]
    have heq : g'.physBytes = (st.groups.map GroupDesc.physBytes)[gPos]'(by simp [hgPos]) := by
      rw [List.getElem_map]; rfl
    rw [heq]
    exact List.set_getElem_self (by simp [hgPos])
  -- Helper mapping any `cg ∈ st.groups` to a matching group in `st'.groups` with identical geometry:
  have hcg_lift : ∀ cg ∈ st.groups, ∃ cg' ∈ st'.groups,
      cg'.groupId = cg.groupId ∧ cg'.sc = cg.sc ∧ cg'.mapPages = cg.mapPages ∧
      cg'.parentSlot = cg.parentSlot ∧ cg'.nestingDepth = cg.nestingDepth ∧
      cg'.groupAddr = cg.groupAddr ∧ cg'.nestedBytes = cg.nestedBytes := by
    intro cg hcg
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcg
    by_cases hk_eq : k = gPos
    · subst hk_eq
      refine ⟨g', ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hlen' : k < st'.groups.length := by simp [st', commitUserAllocState, hk]
      have hget' : st'.groups[k]'hlen' = g' := by simp [st', commitUserAllocState]
      rw [← hget']
      exact List.getElem_mem hlen'
    · refine ⟨st.groups[k]'hk, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hlen' : k < st'.groups.length := by simp [st', commitUserAllocState, hk]
      have hget' : st'.groups[k]'hlen' = st.groups[k]'hk := by
        simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hk_eq)]
      rw [← hget']
      exact List.getElem_mem hlen'
  -- `w23` active-bump uniqueness transfers to `st'.groups`:
  have hw23_lift : ∀ g0 ∈ st.groups, g0.sc < 48 → g0.activeIdx < g0.lastIdx →
      ∀ g2 ∈ st'.groups, g2.sc = g0.sc → g2.activeIdx < g2.lastIdx → g2.groupId = g0.groupId := by
    intro g0 hg0 hsc0 hact0 g2 hg2 hsc2 hact2
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg2
    have hk_st : k < st.groups.length := by simpa [st', commitUserAllocState] using hk
    have hw0 := (h27 g0 hg0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsc0 hact0
    by_cases hk_eq : k = gPos
    · subst hk_eq
      have hget_g' : st'.groups[k]'hk = g' := by simp [st', commitUserAllocState]
      rw [hget_g'] at hsc2 hact2 ⊢
      exact hw0 g (List.getElem_mem hk_st) hsc2 hact2
    · have hget_ne : st'.groups[k]'hk = st.groups[k]'hk_st := by
        simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hk_eq)]
      rw [hget_ne] at hsc2 hact2 ⊢
      exact hw0 (st.groups[k]'hk_st) (List.getElem_mem hk_st) hsc2 hact2
  -- `GroupWf st' g'`:
  have hgw' : GroupWf st' g' := by
    have hstride_ge : sizeClassStride g.sc ≤ g.stride := w14 hsc (Or.inl hmask_ne)
    refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
      fun _ _ => hstride_ge, w15, w16, by simp [g', w17],
      hdisj', hlt_act, hlt_last, w21, w22,
      fun hsc' hact' => hw23_lift g (List.getElem_mem hgPos) hsc' hact', ?_⟩
    intro j hj
    have hj_old : j < g.slots.length := by simpa [g'] using hj
    by_cases hj_eq : j = idx
    · subst hj_eq
      have hget_set : g'.slots[idx]'hj = SlotStatus.userAlloc st.nextAllocId req off := by
        simp [g']
      rw [hget_set]
      have hbs_false : (((g'.availMask ||| g'.freedMask).getLsbD idx) || decide (g'.activeIdx < idx)) = false := by
        change (((popLowestBit32 g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx)) = false
        dsimp only [idx, g] at hor_idx hidx_act ⊢
        rw [hor_idx]
        simp [show ¬ (st.groups[gPos].activeIdx < ctz32Pure st.groups[gPos].availMask) by omega]
      refine ⟨hbs_false, by simp [st', commitUserAllocState], hoff_le, hfit,
        fun hge => False.elim (by omega),
        fun hsc_mm => False.elim (by dsimp only [g', g, MMAP_SC] at hsc_mm; omega)⟩
    · have hget_set : g'.slots[j]'hj = g.slots[j]'hj_old := by
        simp [g', List.getElem_set_ne (Ne.symm hj_eq)]
      rw [hget_set]
      have hor_j : (g'.availMask ||| g'.freedMask).getLsbD j = (g.availMask ||| g.freedMask).getLsbD j :=
        hor_other j (by dsimp only [idx, g] at hj_eq; exact hj_eq)
      have hw_j := w24 j hj_old
      dsimp only at hw_j ⊢
      change (let bitSet := ((g'.availMask ||| g'.freedMask).getLsbD j) || decide (g.activeIdx < j); _)
      rw [hor_j]
      cases hsl : g.slots[j]'hj_old with
      | free _ => rw [hsl] at hw_j; exact hw_j
      | userAlloc aid0 req0 off0 =>
        rw [hsl] at hw_j
        exact ⟨hw_j.1, by simp [st', commitUserAllocState]; omega, hw_j.2.2.1, hw_j.2.2.2.1,
          hw_j.2.2.2.2.1, hw_j.2.2.2.2.2⟩
      | nestedGroup cgid0 preq0 off0 =>
        rw [hsl] at hw_j
        obtain ⟨hb0, hsc0, hoff0, hfit0, cg, hcg_mem, hcg1, hcg2, hcg3, hcg4, hcg5, hcg6, hcg7⟩ := hw_j
        obtain ⟨cg', hcg'_mem, e1, e2, e3, e4, e5, e6, e7⟩ := hcg_lift cg hcg_mem
        exact ⟨hb0, hsc0, hoff0, hfit0, cg', hcg'_mem,
          e1.trans hcg1, by rw [e2]; exact hcg2, e3.trans hcg3, e4.trans hcg4,
          e5.trans hcg5, e6.trans hcg6, hcg7.trans e7.symm⟩
  -- `GroupWf st' g2` for all `g2 ∈ st'.groups`:
  have h27' : ∀ g2 ∈ st'.groups, GroupWf st' g2 := by
    intro g2 hg2
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg2
    have hk_st : k < st.groups.length := by simpa [st', commitUserAllocState] using hk
    by_cases hk_eq : k = gPos
    · subst hk_eq
      have hget_g' : st'.groups[k]'hk = g' := by simp [st', commitUserAllocState]
      rw [hget_g']
      exact hgw'
    · have hget_ne : st'.groups[k]'hk = st.groups[k]'hk_st := by
        simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hk_eq)]
      rw [hget_ne]
      let gk := st.groups[k]'hk_st
      obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17,
        u18, u19, u20, u21, u22, _, u24⟩ := h27 gk (List.getElem_mem hk_st)
      refine ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17,
        u18, u19, u20, u21, u22,
        fun hsc_k hact_k => hw23_lift gk (List.getElem_mem hk_st) hsc_k hact_k, ?_⟩
      intro j hj
      have uj := u24 j hj
      dsimp only at uj ⊢
      cases hsl : gk.slots[j]'hj with
      | free _ => rw [hsl] at uj; exact uj
      | userAlloc aid0 req0 off0 =>
        rw [hsl] at uj
        exact ⟨uj.1, by simp [st', commitUserAllocState]; omega, uj.2.2.1, uj.2.2.2.1,
          uj.2.2.2.2.1, uj.2.2.2.2.2⟩
      | nestedGroup cgid0 preq0 off0 =>
        rw [hsl] at uj
        obtain ⟨hb0, hsc0, hoff0, hfit0, cg, hcg_mem, hcg1, hcg2, hcg3, hcg4, hcg5, hcg6, hcg7⟩ := uj
        obtain ⟨cg', hcg'_mem, e1, e2, e3, e4, e5, e6, e7⟩ := hcg_lift cg hcg_mem
        exact ⟨hb0, hsc0, hoff0, hfit0, cg', hcg'_mem,
          e1.trans hcg1, by rw [e2]; exact hcg2, e3.trans hcg3, e4.trans hcg4,
          e5.trans hcg5, e6.trans hcg6, hcg7.trans e7.symm⟩
  -- `find?` by `groupId` produces the same `metaAddr` in `st'.groups` as in `st.groups`:
  have hfind_meta : ∀ gid : Nat,
      (match st'.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) =
      (match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64) :=
    find_set_metaAddr st.groups gPos hgPos g' rfl rfl
  -- Prove `MallocngStateInv st'`:
  have hinv' : MallocngStateInv st' := by
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, ?_, ?_, ?_, h27', ?_, ?_, ?_, ?_,
      ⟨h32.1,
        fun gx hgx hsc0 => by
          rcases List.mem_or_eq_of_mem_set hgx with hin | rfl
          · exact h32.2.1 gx hin hsc0
          · exact h32.2.1 g (List.getElem_mem hgPos) hsc0,
        fun gx hgx h48 hl0 hmp => by
          rcases List.mem_or_eq_of_mem_set hgx with hin | rfl
          · exact h32.2.2.1 gx hin h48 hl0 hmp
          · exact h32.2.2.1 g (List.getElem_mem hgPos) h48 hl0 hmp,
        fun gx hgx h48 => by
          rcases List.mem_or_eq_of_mem_set hgx with hin | rfl
          · exact h32.2.2.2 gx hin h48
          · exact h32.2.2.2 g (List.getElem_mem hgPos) h48⟩⟩
    · intro hz
      have hnil := (h9 hz).2.2.2.2.2.1
      rw [hnil] at hgPos
      simp at hgPos
    · rw [hgid_map]; exact h24
    · rw [hmeta_map]; exact h25
    · rw [hmeta_map]; exact h26
    · -- `parentSlot` witness:
      intro cg hcg pid pidx hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcg
      have hk_st : k < st.groups.length := by simpa [st', commitUserAllocState] using hk
      have hp_st : (st.groups[k]'hk_st).parentSlot = some (pid, pidx) := by
        by_cases hk_eq : k = gPos
        · subst hk_eq; simpa [st', commitUserAllocState, g'] using hp
        · simpa [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hk_eq)] using hp
      have hcid_eq : (st'.groups[k]'hk).groupId = (st.groups[k]'hk_st).groupId := by
        by_cases hk_eq : k = gPos
        · subst hk_eq; simp [st', commitUserAllocState, g', g]
        · simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hk_eq)]
      obtain ⟨pg, hpg_mem, hpg_id, hpidx_lt, preq0, off0, hpg_slot⟩ :=
        h28 (st.groups[k]'hk_st) (List.getElem_mem hk_st) pid pidx hp_st
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hpg_mem
      have hm' : m < st'.groups.length := by simp [st', commitUserAllocState, hm]
      by_cases hm_eq : m = gPos
      · subst hm_eq
        have hpidx_ne : pidx ≠ idx := by
          intro heq
          subst heq
          dsimp only [g] at hslot_eq
          rw [hslot_eq] at hpg_slot
          exact SlotStatus.noConfusion hpg_slot
        have hg'_mem : g' ∈ st'.groups := by
          have hget_m : st'.groups[m]'hm' = g' := by simp [st', commitUserAllocState]
          rw [← hget_m]
          exact List.getElem_mem hm'
        refine ⟨g', hg'_mem,
          hpg_id, by simpa [g', g] using hpidx_lt, preq0, off0, ?_⟩
        simp only [g', g, List.getElem_set_ne (Ne.symm hpidx_ne), hcid_eq]
        exact hpg_slot
      · have hget_m : st'.groups[m]'hm' = st.groups[m]'hm := by
          simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hm_eq)]
        refine ⟨st'.groups[m]'hm', List.getElem_mem hm', ?_, ?_, preq0, off0, ?_⟩
        · rw [hget_m]; exact hpg_id
        · rw [hget_m]; exact hpidx_lt
        · simp only [hget_m, hcid_eq]; exact hpg_slot
    · -- `activeRings`:
      intro sc0 hsc0
      have hr0 := h29 sc0 hsc0
      dsimp only at hr0 ⊢
      refine ⟨hr0.1, ?_, ?_, ?_⟩
      · intro gid hgid
        obtain ⟨gx, hgx_mem, hgx_id, hgx_sc⟩ := hr0.2.1 gid hgid
        obtain ⟨gx', hgx'_mem, e1, e2, _⟩ := hcg_lift gx hgx_mem
        exact ⟨gx', hgx'_mem, e1.trans hgx_id, e2.trans hgx_sc⟩
      · intro gid hgid gx' hgx'_mem hgx'_id
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx'_mem
        have hk_st : k < st.groups.length := by simpa [st', commitUserAllocState] using hk
        by_cases hk_eq : k = gPos
        · subst hk_eq
          have hget_g' : st'.groups[k]'hk = g' := by simp [st', commitUserAllocState]
          rw [hget_g'] at hgx'_id
          have hg_zero := (hr0.2.2.1 gid hgid g (List.getElem_mem hk_st) hgx'_id).1
          exact False.elim (hmask_ne hg_zero)
        · have hget_ne : st'.groups[k]'hk = st.groups[k]'hk_st := by
            simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hk_eq)]
          rw [hget_ne] at hgx'_id ⊢
          exact hr0.2.2.1 gid hgid (st.groups[k]'hk_st) (List.getElem_mem hk_st) hgx'_id
      · intro i hi gx' hgx'_mem hgx'_id
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx'_mem
        have hk_st : k < st.groups.length := by simpa [st', commitUserAllocState] using hk
        have hprev_eq : (st'.groups[k]'hk).prevMeta = (st.groups[k]'hk_st).prevMeta ∧
            (st'.groups[k]'hk).nextMeta = (st.groups[k]'hk_st).nextMeta ∧
            (st.groups[k]'hk_st).groupId = (st'.groups[k]'hk).groupId := by
          by_cases hk_eq : k = gPos
          · subst hk_eq; simp [st', commitUserAllocState, g', g]
          · simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hk_eq)]
        have hlinks := hr0.2.2.2 i hi (st.groups[k]'hk_st) (List.getElem_mem hk_st)
          (hprev_eq.2.2.trans hgx'_id)
        have hmap_eq :
            List.map (fun gid => match st'.groups.find? (fun x => x.groupId == gid) with
              | some x => x.metaAddr | none => 0#64) (st.activeRings[sc0]'hsc0) =
            List.map (fun gid => match st.groups.find? (fun x => x.groupId == gid) with
              | some x => x.metaAddr | none => 0#64) (st.activeRings[sc0]'hsc0) :=
          List.map_congr_left (fun gid _ => hfind_meta gid)
        let rAddrs' := List.map (fun gid => match st'.groups.find? (fun x => x.groupId == gid) with
          | some x => x.metaAddr | none => 0#64) (st.activeRings[sc0]'hsc0)
        change (st'.groups[k]'hk).prevMeta = ringPrev rAddrs' i ∧
          (st'.groups[k]'hk).nextMeta = ringNext rAddrs' i
        dsimp only [rAddrs']
        rw [hprev_eq.1, hprev_eq.2.1, hmap_eq]
        exact hlinks
    · -- `hunq`: `(st'.groups.flatMap userAllocIds).Nodup` & unqueued groups:
      refine ⟨?_, ?_⟩
      · -- `Nodup` of `flatMap userAllocIds`:
        have hfresh_id : st.nextAllocId ∉ st.groups.flatMap userAllocIds := by
          intro hmem
          rw [List.mem_flatMap] at hmem
          obtain ⟨gx, hgx_mem, haid_mem⟩ := hmem
          have hlt := userAllocIds_lt_nextAllocId (h27 gx hgx_mem) haid_mem
          omega
        let fm : SlotStatus → Option Nat := fun sl =>
          match sl with | .userAlloc aid _ _ => some aid | _ => none
        have hg_nodup : (userAllocIds g).Nodup := by
          have hsub_nodup := h30.1
          obtain ⟨l1, l2, hl_eq⟩ := List.append_of_mem (a := g) (List.getElem_mem hgPos)
          rw [hl_eq, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hsub_nodup
          exact (List.nodup_append.mp hsub_nodup.2.1).1
        have hg'_nodup : (userAllocIds g').Nodup := by
          unfold userAllocIds at hg_nodup ⊢
          apply filterMap_set_nodup fm g.slots idx hidx_len (.userAlloc st.nextAllocId req off) st.nextAllocId
            hg_nodup (by simp [fm, hslot_eq]) rfl
          intro hmem
          apply hfresh_id
          exact List.mem_flatMap.mpr ⟨g, List.getElem_mem hgPos, hmem⟩
        have hg'_sub : ∀ y ∈ userAllocIds g', y ∈ userAllocIds g ∨ y = st.nextAllocId := by
          intro y hy
          unfold userAllocIds at hy ⊢
          rcases filterMap_set_mem_sub fm g.slots idx (.userAlloc st.nextAllocId req off) hy with h1 | h2
          · exact Or.inl h1
          · simp only [fm, Option.some.injEq] at h2
            exact Or.inr h2.symm
        exact flatMap_set_nodup userAllocIds st.groups gPos hgPos g' st.nextAllocId
          h30.1 hg'_sub hg'_nodup hfresh_id
      · intro gx' hgx'_mem hunq_gx'
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx'_mem
        have hk_st : k < st.groups.length := by simpa [st', commitUserAllocState] using hk
        by_cases hk_eq : k = gPos
        · subst hk_eq
          have hget_g' : st'.groups[k]'hk = g' := by simp [st', commitUserAllocState]
          rw [hget_g'] at hunq_gx'
          have hunq_g := h30.2 g (List.getElem_mem hk_st) hunq_gx'
          exact False.elim (hmask_ne (hunq_g.2.2 hsc).1)
        · have hget_ne : st'.groups[k]'hk = st.groups[k]'hk_st := by
            simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hk_eq)]
          rw [hget_ne] at hunq_gx' ⊢
          exact h30.2 (st.groups[k]'hk_st) (List.getElem_mem hk_st) hunq_gx'
    · rw [hphys_map]; exact h31
  -- Finally, prove `st'.allocTable` update equation:
  refine ⟨hidx_len, hdr3, hslot_eq, hinv', htbl_fresh, ?_⟩
  funext k
  let fSlot : Nat → SlotStatus × Nat → Option (List (BitVec 8)) := fun allocId (sl, sidx) =>
    match sl with
    | .userAlloc aid req0 off0 =>
      if aid == allocId then
        let p := g.slotAddr sidx + BitVec.ofNat 64 (16 * off0)
        some (encodeBlockInfo {
          ptr := p, reqSize := req0, groupId := g.groupId,
          slotIdx := sidx, offUnits := off0, sc := g.sc, mapPages := g.mapPages })
      else none
    | _ => none
  by_cases hk_eq : k = st.nextAllocId
  · subst hk_eq
    simp only [↓reduceIte]
    unfold MallocngState.allocTable
    have hg'_hit : groupAllocHit g' st.nextAllocId = some (encodeBlockInfo info) := by
      unfold groupAllocHit
      change ((g.slots.set idx (.userAlloc st.nextAllocId req off)).zipIdx 0).findSome?
        (fSlot st.nextAllocId) = some (encodeBlockInfo info)
      apply zipIdx_findSome_set_hit (fSlot st.nextAllocId) g.slots idx 0 hidx_len
        (.userAlloc st.nextAllocId req off) (encodeBlockInfo info)
      · intro j hj
        have hj_len : j < g.slots.length := by omega
        have hw_j := w24 j hj_len
        cases hsl : g.slots[j]'hj_len with
        | free _ => rfl
        | nestedGroup _ _ _ => rfl
        | userAlloc aid0 req0 off0 =>
          rw [hsl] at hw_j
          have hne : (aid0 == st.nextAllocId) = false := beq_false_of_ne (by omega)
          dsimp only [fSlot]
          rw [hne]
          rfl
      · dsimp only [fSlot, info]
        simp
    have hfs_hit : st'.groups.findSome? (groupAllocHit · st.nextAllocId) = some (encodeBlockInfo info) := by
      apply findSome_set_hit (groupAllocHit · st.nextAllocId) st.groups gPos hgPos g' (encodeBlockInfo info)
      · intro j hj
        exact hall_none (st.groups[j]'(by omega)) (List.getElem_mem (by omega))
      · exact hg'_hit
    rw [hfs_hit]
  · simp only [hk_eq, ↓reduceIte]
    unfold MallocngState.allocTable
    have hg'_eq : groupAllocHit g' k = groupAllocHit g k := by
      unfold groupAllocHit
      change ((g.slots.set idx (.userAlloc st.nextAllocId req off)).zipIdx 0).findSome? (fSlot k) =
        (g.slots.zipIdx 0).findSome? (fSlot k)
      apply zipIdx_findSome_set_eq (fSlot k) g.slots idx 0 hidx_len (.userAlloc st.nextAllocId req off)
      have hne : (st.nextAllocId == k) = false := beq_false_of_ne (Ne.symm hk_eq)
      dsimp only [fSlot]
      rw [hne, hslot_eq]
      rfl
    have hfs_eq : st'.groups.findSome? (groupAllocHit · k) = st.groups.findSome? (groupAllocHit · k) :=
      findSome_set_eq (groupAllocHit · k) st.groups gPos hgPos g' hg'_eq
    rw [hfs_eq]
    cases st.groups.findSome? (groupAllocHit · k) with
    | some bs => rfl
    | none =>
      by_cases hlt1 : k < st.nextAllocId
      · simp [hlt1, show k < st'.nextAllocId by simp [st', commitUserAllocState]; omega]
      · simp [hlt1, show ¬ (k < st'.nextAllocId) by simp [st', commitUserAllocState]; omega]

/-! ## 3. Individual-`mmap` (`sc = MMAP_SC = 63`) Group Insertion (`insertMmap63Group_inv`) -/

theorem filterMap_replicate_none {α β : Type} (f : α → Option β) (n : Nat) (a : α)
    (h : f a = none) :
    (List.replicate n a).filterMap f = [] := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, h, ih]

theorem zipIdx_findSome_replicate_none {α β : Type} (f : α × Nat → Option β)
    (n k : Nat) (a : α) (h : ∀ j, f (a, j) = none) :
    ((List.replicate n a).zipIdx k).findSome? f = none := by
  induction n generalizing k with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, h k, ih (k + 1)]

theorem find_append_of_lt {gs : List GroupDesc} {newG : GroupDesc} {gid : Nat}
    (hall : ∀ g ∈ gs, g.groupId < newG.groupId)
    (hlt : gid < newG.groupId) :
    (gs ++ [newG]).find? (fun x => x.groupId == gid) =
      gs.find? (fun x => x.groupId == gid) := by
  induction gs with
  | nil =>
    have hne : (newG.groupId == gid) = false := beq_false_of_ne (by omega)
    simp [hne]
  | cons g rest ih =>
    simp only [List.cons_append, List.find?_cons]
    cases g.groupId == gid with
    | true => rfl
    | false => exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))

theorem find_append_new {gs : List GroupDesc} {newG : GroupDesc}
    (hall : ∀ g ∈ gs, g.groupId < newG.groupId) :
    (gs ++ [newG]).find? (fun x => x.groupId == newG.groupId) = some newG := by
  induction gs with
  | nil => simp
  | cons g rest ih =>
    have hg_lt : g.groupId < newG.groupId := hall g (List.mem_cons_self ..)
    have hne : (g.groupId == newG.groupId) = false := beq_false_of_ne (by omega)
    simp only [List.cons_append, List.find?_cons, hne]
    exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))

/-- Newly allocated `sc = MMAP_SC = 63` single-slot group descriptor. -/
def mkMmap63Group (st : MallocngState) (metaAddr groupAddr : BitVec 64)
    (mapPages req off : Nat) : GroupDesc where
  groupId := st.nextGroupId
  metaAddr := metaAddr
  groupAddr := groupAddr
  prevMeta := 0#64
  nextMeta := 0#64
  availMask := 0#32
  freedMask := 0#32
  lastIdx := 0
  freeable := true
  sc := MMAP_SC
  mapPages := mapPages
  activeIdx := 0
  parentSlot := none
  nestedBytes := 0
  nestingDepth := 0
  slots := [SlotStatus.userAlloc st.nextAllocId req off]

/-- State update appending an `sc = MMAP_SC = 63` group and advancing `nextGroupId` & `nextAllocId`. -/
def insertMmap63GroupState (st : MallocngState) (newG : GroupDesc) : MallocngState :=
  { st with
    groups := st.groups ++ [newG]
    nextGroupId := st.nextGroupId + 1
    nextAllocId := st.nextAllocId + 1 }

/-- Appending an individual-`mmap` (`sc = MMAP_SC = 63`) group preserves `MallocngStateInv`
    and inserts `encodeBlockInfo info` at fresh key `st.nextAllocId` in `allocTable`. -/
theorem insertMmap63Group_inv {st : MallocngState}
    {metaAddr groupAddr : BitVec 64} {mapPages req off : Nat}
    (hinv : MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hmeta_nz : metaAddr ≠ 0#64)
    (hmeta_carved : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
      metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hmeta_not_free : metaAddr ∉ st.freeMetaRing)
    (hmeta_fresh : metaAddr ∉ st.groups.map GroupDesc.metaAddr)
    (hgrp_nz : groupAddr ≠ 0#64)
    (hgrp_min : PURE_MMAP_MIN_ADDR ≤ groupAddr.toNat)
    (hgrp_pg : groupAddr.toNat % 4096 = 0)
    (hgrp_va : groupAddr.toNat + mapPages * 4096 ≤ PURE_USER_VA_LIMIT)
    (hmp_pos : 0 < mapPages)
    (hoff_le : off ≤ 255)
    (hfit : 16 * off + req + 4 ≤ groupStride MMAP_SC 0 mapPages)
    (hslack : mapPages * 4096 - (16 + 16 * off + req + 4) < 4096)
    (hphys : 4096 * st.metaAreas.length +
      (st.groups.map GroupDesc.physBytes).sum + mapPages * 4096 ≤ MAX_HEAP_PHYS_INIT) :
    let newG := mkMmap63Group st metaAddr groupAddr mapPages req off
    let st' := insertMmap63GroupState st newG
    let info : BlockInfo := {
      ptr := newG.slotAddr 0 + BitVec.ofNat 64 (16 * off)
      reqSize := req
      groupId := st.nextGroupId
      slotIdx := 0
      offUnits := off
      sc := MMAP_SC
      mapPages := mapPages }
    MallocngStateInv st' ∧
    st.allocTable st.nextAllocId = none ∧
    st'.allocTable = (fun k =>
      if k = st.nextAllocId then some (encodeBlockInfo info) else st.allocTable k) := by
  intro newG st' info
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, _, h32⟩ := hinv
  have hall_none : ∀ g0 ∈ st.groups, groupAllocHit g0 st.nextAllocId = none :=
    fun g0 hg0 => groupAllocHit_none_of_ge (h27 g0 hg0) (Nat.le_refl _)
  have htbl_fresh : st.allocTable st.nextAllocId = none := by
    unfold MallocngState.allocTable
    rw [List.findSome?_eq_none_iff.mpr hall_none]
    simp
  have hnew_wf : GroupWf st' newG := by
    have hstride_mm : newG.stride = mapPages * 4096 - 16 := groupStride_mmap
    refine ⟨by simp [st', insertMmap63GroupState, newG, mkMmap63Group],
      hmeta_nz, hmeta_carved, hgrp_nz, by dsimp only [newG, mkMmap63Group]; omega,
      by dsimp only [newG, mkMmap63Group]; omega, by dsimp only [newG, mkMmap63Group]; omega, rfl, Or.inr rfl,
      fun _ => ⟨rfl, hmp_pos, rfl⟩,
      ⟨fun _ => hmp_pos, fun _ => rfl⟩,
      fun _ => ⟨rfl, hgrp_min, hgrp_pg, by rw [hstride_mm]; dsimp only [newG, mkMmap63Group]; omega, hgrp_va⟩,
      fun hz => False.elim (by dsimp only [newG, mkMmap63Group] at hz; omega),
      fun hlt => False.elim (by dsimp only [newG, mkMmap63Group, MMAP_SC] at hlt; omega),
      Or.inr rfl,
      ⟨fun hlt => False.elim (by dsimp only [newG, mkMmap63Group, MMAP_SC] at hlt; omega),
        by dsimp only [newG, mkMmap63Group]; omega⟩,
      rfl, by simp [newG, mkMmap63Group], by simp [newG, mkMmap63Group],
      by simp [newG, mkMmap63Group], by simp [newG, mkMmap63Group],
      fun _ hgt hle => False.elim (by dsimp only [newG, mkMmap63Group] at hgt hle; omega),
      fun hlt => False.elim (by dsimp only [newG, mkMmap63Group, MMAP_SC] at hlt; omega), ?_⟩
    intro idx hidx
    have hidx0 : idx = 0 := by simp [newG, mkMmap63Group] at hidx; omega
    subst hidx0
    have hsl0 : newG.slots[0]'hidx = SlotStatus.userAlloc st.nextAllocId req off := rfl
    rw [hsl0]
    have hbs : (((newG.availMask ||| newG.freedMask).getLsbD 0) || decide (newG.activeIdx < 0)) = false := by
      simp [newG, mkMmap63Group]
    exact ⟨hbs, by simp [st', insertMmap63GroupState], hoff_le, hfit,
      fun _ => rfl, fun _ => hslack⟩
  have h27' : ∀ g2 ∈ st'.groups, GroupWf st' g2 := by
    intro g2 hg2
    rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hg2
    rcases hg2 with hg2_old | rfl
    · obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17,
        u18, u19, u20, u21, u22, u23, u24⟩ := h27 g2 hg2_old
      refine ⟨by simp [st', insertMmap63GroupState]; omega,
        u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17,
        u18, u19, u20, u21, u22, ?_, ?_⟩
      · intro hsc_old hact_old gx hgx_mem hgx_sc hgx_act
        rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hgx_mem
        rcases hgx_mem with hgx_old | rfl
        · exact u23 hsc_old hact_old gx hgx_old hgx_sc hgx_act
        · exfalso; dsimp only [newG, mkMmap63Group, MMAP_SC] at hgx_sc; omega
      · intro j hj
        have uj := u24 j hj
        dsimp only at uj ⊢
        cases hsl : g2.slots[j]'hj with
        | free _ => rw [hsl] at uj; exact uj
        | userAlloc aid0 req0 off0 =>
          rw [hsl] at uj
          exact ⟨uj.1, by simp [st', insertMmap63GroupState]; omega, uj.2.2.1, uj.2.2.2.1,
            uj.2.2.2.2.1, uj.2.2.2.2.2⟩
        | nestedGroup cgid0 preq0 off0 =>
          rw [hsl] at uj
          obtain ⟨hb0, hsc0, hoff0, hfit0, cg, hcg_mem, hcg_rest⟩ := uj
          exact ⟨hb0, hsc0, hoff0, hfit0, cg,
            List.mem_append_left [newG] hcg_mem, hcg_rest⟩
    · exact hnew_wf
  have hall_gid_lt : ∀ g0 ∈ st.groups, g0.groupId < newG.groupId :=
    fun g0 hg0 => (h27 g0 hg0).1
  have hinv' : MallocngStateInv st' := by
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8,
      fun hz => False.elim (by simp [st', insertMmap63GroupState, hinit] at hz),
      h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, ?_, ?_, ?_, h27', ?_, ?_, ?_, ?_,
      ⟨h32.1,
        fun gx hgx hsc0 => by
          rcases List.mem_append.mp hgx with hin | hnew
          · exact h32.2.1 gx hin hsc0
          · simp only [List.mem_singleton] at hnew; subst hnew
            simp [newG, mkMmap63Group, MMAP_SC] at hsc0,
        fun gx hgx h48 hl0 hmp => by
          rcases List.mem_append.mp hgx with hin | hnew
          · exact h32.2.2.1 gx hin h48 hl0 hmp
          · simp only [List.mem_singleton] at hnew; subst hnew
            simp [newG, mkMmap63Group, MMAP_SC] at h48,
        fun gx hgx h48 => by
          rcases List.mem_append.mp hgx with hin | hnew
          · exact h32.2.2.2 gx hin h48
          · simp only [List.mem_singleton] at hnew; subst hnew
            simp [newG, mkMmap63Group, MMAP_SC] at h48⟩⟩
    · -- `groupId` Nodup:
      change ((st.groups ++ [newG]).map GroupDesc.groupId).Nodup
      rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨h24, by simp, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rw [List.mem_singleton] at hy
      rw [List.mem_map] at hx
      obtain ⟨g0, hg0, rfl⟩ := hx
      have hlt := hall_gid_lt g0 hg0
      omega
    · -- `metaAddr` Nodup:
      change ((st.groups ++ [newG]).map GroupDesc.metaAddr).Nodup
      rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨h25, by simp, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rw [List.mem_singleton] at hy
      subst hy
      exact hmeta_fresh hx
    · -- `freeMetaRing` disjoint from `metaAddr`:
      intro m hm hmem
      change m ∈ (st.groups ++ [newG]).map GroupDesc.metaAddr at hmem
      rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h_old | rfl
      · exact h26 m hm h_old
      · exact hmeta_not_free hm
    · -- `parentSlot` witness:
      intro cg hcg pid pidx hp
      rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hcg
      rcases hcg with hcg_old | rfl
      · obtain ⟨pg, hpg_mem, hpg_id, hpidx_lt, preq0, off0, hpg_slot⟩ := h28 cg hcg_old pid pidx hp
        exact ⟨pg, List.mem_append_left [newG] hpg_mem, hpg_id, hpidx_lt, preq0, off0, hpg_slot⟩
      · simp [newG, mkMmap63Group] at hp
    · -- `activeRings`:
      intro sc0 hsc0
      have hr0 := h29 sc0 hsc0
      dsimp only at hr0 ⊢
      refine ⟨hr0.1, ?_, ?_, ?_⟩
      · intro gid hgid
        obtain ⟨gx, hgx_mem, hgx_id, hgx_sc⟩ := hr0.2.1 gid hgid
        exact ⟨gx, List.mem_append_left [newG] hgx_mem, hgx_id, hgx_sc⟩
      · intro gid hgid gx hgx_mem hgx_id
        rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hgx_mem
        rcases hgx_mem with hgx_old | rfl
        · exact hr0.2.2.1 gid hgid gx hgx_old hgx_id
        · obtain ⟨g0, hg0_mem, hg0_id, _⟩ := hr0.2.1 gid (List.mem_of_mem_drop hgid)
          have hlt := hall_gid_lt g0 hg0_mem
          omega
      · intro i hi gx hgx_mem hgx_id
        rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hgx_mem
        rcases hgx_mem with hgx_old | rfl
        · have hlinks := hr0.2.2.2 i hi gx hgx_old hgx_id
          have hmap_eq :
              List.map (fun gid => match (st.groups ++ [newG]).find? (fun x => x.groupId == gid) with
                | some x => x.metaAddr | none => 0#64) (st.activeRings[sc0]'hsc0) =
              List.map (fun gid => match st.groups.find? (fun x => x.groupId == gid) with
                | some x => x.metaAddr | none => 0#64) (st.activeRings[sc0]'hsc0) := by
            apply List.map_congr_left
            intro gid hgid
            obtain ⟨g0, hg0_mem, rfl, _⟩ := hr0.2.1 gid hgid
            rw [find_append_of_lt hall_gid_lt (hall_gid_lt g0 hg0_mem)]
          let rAddrs' := List.map (fun gid => match st'.groups.find? (fun x => x.groupId == gid) with
            | some x => x.metaAddr | none => 0#64) (st.activeRings[sc0]'hsc0)
          change gx.prevMeta = ringPrev rAddrs' i ∧ gx.nextMeta = ringNext rAddrs' i
          dsimp only [rAddrs', st', insertMmap63GroupState]
          rw [hmap_eq]
          exact hlinks
        · have hi_st : i < (st.activeRings[sc0]'hsc0).length := hi
          obtain ⟨g0, hg0_mem, hg0_id, _⟩ := hr0.2.1 ((st.activeRings[sc0]'hsc0)[i]'hi_st) (List.getElem_mem hi_st)
          have hlt := hall_gid_lt g0 hg0_mem
          have heq_id : g0.groupId = newG.groupId := hg0_id.trans hgx_id.symm
          omega
    · -- `hunq`:
      refine ⟨?_, ?_⟩
      · change ((st.groups ++ [newG]).flatMap userAllocIds).Nodup
        rw [List.flatMap_append, List.flatMap_singleton]
        have hnew_ids : userAllocIds newG = [st.nextAllocId] := rfl
        rw [hnew_ids, List.nodup_append]
        refine ⟨h30.1, by simp, ?_⟩
        intro x hx y hy hxy
        subst hxy
        rw [List.mem_singleton] at hy; subst hy
        rw [List.mem_flatMap] at hx
        obtain ⟨gx, hgx_mem, hx_mem⟩ := hx
        have hlt := userAllocIds_lt_nextAllocId (h27 gx hgx_mem) hx_mem
        omega
      · intro gx hgx_mem hunq_gx
        rw [show st'.groups = st.groups ++ [newG] from rfl, List.mem_append, List.mem_singleton] at hgx_mem
        rcases hgx_mem with hgx_old | rfl
        · exact h30.2 gx hgx_old hunq_gx
        · exact ⟨rfl, rfl, fun hlt => False.elim (by dsimp only [newG, mkMmap63Group, MMAP_SC] at hlt; omega)⟩
    · -- `hphys`:
      change 4096 * st.metaAreas.length + ((st.groups ++ [newG]).map GroupDesc.physBytes).sum ≤ MAX_HEAP_PHYS_INIT
      rw [List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil]
      dsimp only [newG, mkMmap63Group, GroupDesc.physBytes]
      omega
  refine ⟨hinv', htbl_fresh, ?_⟩
  funext k
  by_cases hk_eq : k = st.nextAllocId
  · subst hk_eq
    simp only [↓reduceIte]
    unfold MallocngState.allocTable
    change (match (st.groups ++ [newG]).findSome? (groupAllocHit · st.nextAllocId) with
      | some bs => some bs | none => if st.nextAllocId < st'.nextAllocId then some [] else none) =
      some (encodeBlockInfo info)
    rw [List.findSome?_append, List.findSome?_eq_none_iff.mpr hall_none]
    have hhit : groupAllocHit newG st.nextAllocId = some (encodeBlockInfo info) := by
      simp [groupAllocHit, newG, mkMmap63Group, info]
    simp [hhit]
  · simp only [hk_eq, ↓reduceIte]
    unfold MallocngState.allocTable
    change (match (st.groups ++ [newG]).findSome? (groupAllocHit · k) with
      | some bs => some bs | none => if k < st'.nextAllocId then some [] else none) = _
    have hmiss : groupAllocHit newG k = none := by
      have hne : (st.nextAllocId == k) = false := beq_false_of_ne (Ne.symm hk_eq)
      unfold groupAllocHit
      change (([SlotStatus.userAlloc st.nextAllocId req off]).zipIdx 0).findSome? _ = none
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.findSome?_cons, List.findSome?_nil]
      rw [hne]
      rfl
    rw [List.findSome?_append]
    simp only [List.findSome?_cons, List.findSome?_nil, hmiss, Option.or_none]
    cases st.groups.findSome? (groupAllocHit · k) with
    | some bs => rfl
    | none =>
      by_cases hlt1 : k < st.nextAllocId
      · simp [hlt1, show k < st'.nextAllocId by simp [st', insertMmap63GroupState]; omega]
      · simp [hlt1, show ¬ (k < st'.nextAllocId) by simp [st', insertMmap63GroupState]; omega]

end VerifiedLibraries.Mallocng.Pure

end
