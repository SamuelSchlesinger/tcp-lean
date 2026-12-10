/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolBudget
import VerifiedLibraries.Mallocng.Proofs.Pure.FreePure

/-!
# Pure Allocation-ID & `tempTable` Counting Lemmas (`VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolIds`)

Pure live `userAllocIds` / `allocTable` correspondence, `nonTempUserAllocSlotsAt`, `liveTempCount`,
and step lemmas across `AllocSlotStepTrace`, `commitUserAlloc`, `insertMmap63`, `tombstone`,
`inPlaceResize`, and `mremapResize`.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Live `userAllocIds`, `allocTable` Correspondence, & `tempTable` Counts -/

@[expose] def allUserAllocIds (st : MallocngState) : List Nat := st.groups.flatMap userAllocIds

@[expose] def userAllocIdsAt (st : MallocngState) (sc : Nat) : List Nat :=
  (st.groups.filter (·.sc == sc)).flatMap userAllocIds

@[expose] def nonTempUserAllocSlotsAt (st : MallocngState)
    (tempTable : Nat → Option (List (BitVec 8))) (sc : Nat) : Nat :=
  ((userAllocIdsAt st sc).filter (fun aid => !(tempTable aid).isSome)).length

@[expose] def liveTempCount (st : MallocngState) (tempTable : Nat → Option (List (BitVec 8))) : Nat :=
  ((allUserAllocIds st).filter (fun aid => (tempTable aid).isSome)).length

@[expose] def userAllocSlotsAt (st : MallocngState) (sc : Nat) : Nat :=
  ((st.groups.filter (·.sc == sc)).map GroupDesc.userAllocCount).sum

theorem nodup_len_le_of_sub {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, _, hnd, hsub => by
    rw [List.nodup_cons] at hnd; obtain ⟨l1, l2, rfl⟩ := List.append_of_mem (hsub x (List.mem_cons_self ..))
    have hih := nodup_len_le_of_sub hnd.2 (ys := l1 ++ l2) fun z hz => List.mem_append.mpr
      ((List.mem_append.mp (hsub z (List.mem_cons_of_mem x hz))).elim Or.inl fun hc =>
        (List.mem_cons.mp hc).elim (fun h => False.elim (hnd.1 (h ▸ hz))) Or.inr)
    simp only [List.length_append, List.length_cons] at hih ⊢; omega

theorem nodup_filter_of_nodup {α : Type} (p : α → Bool) {xs : List α} (hnd : xs.Nodup) :
    (xs.filter p).Nodup := hnd.sublist List.filter_sublist

theorem flatMap_filter_sublist {α β : Type} (p : α → Bool) (f : α → List β) :
    ∀ (xs : List α), ((xs.filter p).flatMap f).Sublist (xs.flatMap f)
  | [] => List.Sublist.slnil
  | x :: xs => by
    simp only [List.filter_cons, List.flatMap_cons]
    cases p x with
    | false => exact (flatMap_filter_sublist p f xs).trans (List.sublist_append_right _ _)
    | true => exact List.Sublist.append (List.Sublist.refl (f x)) (flatMap_filter_sublist p f xs)

theorem userAllocIdsAt_nodup {st : MallocngState} (sc : Nat) (hnd : (allUserAllocIds st).Nodup) :
    (userAllocIdsAt st sc).Nodup :=
  hnd.sublist (flatMap_filter_sublist (fun g : GroupDesc => g.sc == sc) userAllocIds st.groups)

theorem userAllocIdsAt_mem_all {st : MallocngState} {sc aid : Nat} (hm : aid ∈ userAllocIdsAt st sc) :
    aid ∈ allUserAllocIds st :=
  (flatMap_filter_sublist (fun g : GroupDesc => g.sc == sc) userAllocIds st.groups).subset hm

theorem userAllocIds_length_eq_count (g : GroupDesc) : (userAllocIds g).length = g.userAllocCount := by
  unfold userAllocIds GroupDesc.userAllocCount; induction g.slots with
  | nil => rfl
  | cons sl _ ih =>
    cases sl <;>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons, slotUserAllocCount,
        List.length_cons, ih] <;> omega

theorem userAllocIdsAt_length_eq (st : MallocngState) (sc : Nat) :
    (userAllocIdsAt st sc).length = userAllocSlotsAt st sc := by
  unfold userAllocIdsAt userAllocSlotsAt; induction (st.groups.filter (·.sc == sc)) with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons, List.length_append, userAllocIds_length_eq_count, ih]

theorem allUserAllocIds_length_eq_reqs (st : MallocngState) :
    (allUserAllocIds st).length = (st.groups.map (fun g => (groupUserAllocReqs g).length)).sum := by
  unfold allUserAllocIds
  induction st.groups with
  | nil => rfl
  | cons g tl ih =>
    rw [List.flatMap_cons, List.length_append, userAllocIds_length_eq_count,
      userAllocCount_eq_reqs_length, List.map_cons, List.sum_cons, ih]

theorem userAllocSlotsAt_le_all_length (st : MallocngState) (sc : Nat) :
    userAllocSlotsAt st sc ≤ (allUserAllocIds st).length := by
  rw [← userAllocIdsAt_length_eq]
  exact (flatMap_filter_sublist (fun g : GroupDesc => g.sc == sc) userAllocIds st.groups).length_le

theorem filter_len_partition {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.length = (xs.filter p).length + (xs.filter (fun x => !p x)).length
  | [] => rfl
  | x :: xs => by have := filter_len_partition p xs; cases hp : p x <;> simp [hp] <;> omega

theorem userAllocSlotsAt_le_nonTemp_add_temp {st : MallocngState}
    (tempTable : Nat → Option (List (BitVec 8))) (sc : Nat) (hnd : (allUserAllocIds st).Nodup) :
    userAllocSlotsAt st sc ≤ nonTempUserAllocSlotsAt st tempTable sc + liveTempCount st tempTable := by
  rw [← userAllocIdsAt_length_eq, filter_len_partition (fun aid => (tempTable aid).isSome)]
  have hle := nodup_len_le_of_sub (ys := (allUserAllocIds st).filter (fun aid => (tempTable aid).isSome))
    (nodup_filter_of_nodup _ (userAllocIdsAt_nodup sc hnd)) fun aid hm => by
      rw [List.mem_filter] at hm ⊢; exact ⟨userAllocIdsAt_mem_all hm.1, hm.2⟩
  unfold nonTempUserAllocSlotsAt liveTempCount; omega

private theorem decodeBlockInfo_sc_len (b : BlockInfo) :
    (encodeBlockInfo b).length = 56 ∧ (decodeBlockInfo (encodeBlockInfo b)).sc = b.sc % (2 ^ 64) := by
  have hsc : Arm64.word64OfBytesLE (encodeBlockInfo b) 40 = BitVec.ofNat 64 b.sc := by
    unfold encodeBlockInfo; simp only [List.append_assoc]
    exact AtomSep.Pure.word64OfBytesLE_leBytes64 (BitVec.ofNat 64 b.sc)
  exact ⟨by unfold encodeBlockInfo Arm64.leBytes64; rfl,
    by unfold decodeBlockInfo; dsimp only []; rw [hsc, BitVec.toNat_ofNat]⟩

private theorem findSome_some_iff_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {v : β}, l.findSome? f = some v → ∃ x ∈ l, f x = some v
  | [], _, h => nomatch h
  | x :: _, _, h => by
    unfold List.findSome? at h
    cases hfx : f x with
    | some _ => rw [hfx] at h; injection h with hw; subst hw; exact ⟨x, List.mem_cons_self .., hfx⟩
    | none =>
      rw [hfx] at h; obtain ⟨y, hy, hfy⟩ := findSome_some_iff_mem h
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

private theorem groupAllocHit_some_props {g : GroupDesc} {aid : Nat} {bs : List (BitVec 8)}
    (hhit : groupAllocHit g aid = some bs) :
    aid ∈ userAllocIds g ∧ bs.length = 56 ∧ (decodeBlockInfo bs).sc = g.sc % (2 ^ 64) := by
  obtain ⟨⟨sl, k⟩, hmem, hfk⟩ := findSome_some_iff_mem hhit
  obtain ⟨hk, hsl_eq⟩ := List.getElem?_eq_some_iff.mp (by simpa using List.mem_zipIdx_iff_getElem?.mp hmem)
  dsimp only [] at hfk
  cases hsl : g.slots[k]'hk with
  | free _ | nestedGroup _ _ _ => rw [hsl] at hsl_eq; subst hsl_eq; nomatch hfk
  | userAlloc id0 req off =>
    rw [hsl] at hsl_eq; subst hsl_eq
    by_cases heq : id0 == aid
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hfk; cases eq_of_beq heq
      obtain ⟨hlen, hsc⟩ := decodeBlockInfo_sc_len {
        ptr := g.slotAddr k + BitVec.ofNat 64 (16 * off), reqSize := req,
        groupId := g.groupId, slotIdx := k, offUnits := off, sc := g.sc, mapPages := g.mapPages }
      exact ⟨by unfold userAllocIds; rw [List.mem_filterMap]
                exact ⟨.userAlloc aid req off, hsl ▸ List.getElem_mem hk, rfl⟩,
        hfk ▸ hlen, hfk ▸ hsc⟩
    · simp [heq] at hfk

private theorem groupAllocHit_isSome_of_mem {g : GroupDesc} {aid : Nat} (hm : aid ∈ userAllocIds g) :
    ∃ bs, groupAllocHit g aid = some bs := by
  unfold userAllocIds at hm; obtain ⟨sl, hsl_mem, hsl_fn⟩ := List.mem_filterMap.mp hm
  cases sl with
  | free _ | nestedGroup _ _ _ => nomatch hsl_fn
  | userAlloc id0 req off =>
    injection hsl_fn with hid; subst hid; obtain ⟨idx, hidx, hsl_idx⟩ := List.getElem_of_mem hsl_mem
    unfold groupAllocHit
    cases h : g.slots.zipIdx.findSome? _ with
    | some bs => exact ⟨bs, rfl⟩
    | none =>
      have hall := List.findSome?_eq_none_iff.mp h (.userAlloc id0 req off, idx)
        (List.mem_zipIdx_iff_getElem?.mpr (by simp [hidx, hsl_idx]))
      simp at hall

theorem allocTable_live_iff {st : MallocngState} (hinv : MallocngStateInv st) (aid : Nat) :
    (aid ∈ allUserAllocIds st ↔ ∃ bs, st.allocTable aid = some bs ∧ bs.length = 56) ∧
    (∀ c ≤ MMAP_SC, aid ∈ userAllocIdsAt st c ↔
      ∃ bs, st.allocTable aid = some bs ∧ bs.length = 56 ∧ (decodeBlockInfo bs).sc = c) := by
  have hnd := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hgwf := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsc_lt : ∀ g ∈ st.groups, g.sc < 2 ^ 64 := fun g hg => by
    have h := (hgwf g hg).2.2.2.2.2.2.2.2.1; unfold MMAP_SC at h; omega
  refine ⟨⟨fun hm => ?_, ?_⟩, fun c _ => ⟨fun hm => ?_, ?_⟩⟩
  · obtain ⟨g, hg, haid⟩ := List.mem_flatMap.mp hm; obtain ⟨bs0, hhit0⟩ := groupAllocHit_isSome_of_mem haid
    unfold MallocngState.allocTable
    cases hfs : st.groups.findSome? (groupAllocHit · aid) with
    | none => have hnone := List.findSome?_eq_none_iff.mp hfs g hg; rw [hhit0] at hnone; nomatch hnone
    | some bs => obtain ⟨_, _, hhit1⟩ := findSome_some_iff_mem hfs; exact ⟨bs, rfl, (groupAllocHit_some_props hhit1).2.1⟩
  · rintro ⟨bs, htbl, hlen⟩; unfold MallocngState.allocTable at htbl
    cases hfs : st.groups.findSome? (groupAllocHit · aid) with
    | none =>
      rw [hfs] at htbl; dsimp only [] at htbl
      by_cases hlt : aid < st.nextAllocId <;> simp [hlt] at htbl
      subst htbl; nomatch hlen
    | some _ =>
      rw [hfs] at htbl; injection htbl with he; subst he
      obtain ⟨g1, hg1, hhit1⟩ := findSome_some_iff_mem hfs
      exact List.mem_flatMap.mpr ⟨g1, hg1, (groupAllocHit_some_props hhit1).1⟩
  · obtain ⟨g, hg_f, haid⟩ := List.mem_flatMap.mp hm
    have hg := (List.mem_filter.mp hg_f).1; have hg_sc : g.sc = c := beq_iff_eq.mp (List.mem_filter.mp hg_f).2
    obtain ⟨bs0, hhit0⟩ := groupAllocHit_isSome_of_mem haid; unfold MallocngState.allocTable
    cases hfs : st.groups.findSome? (groupAllocHit · aid) with
    | none => have hnone := List.findSome?_eq_none_iff.mp hfs g hg; rw [hhit0] at hnone; nomatch hnone
    | some bs =>
      obtain ⟨g1, hg1, hhit1⟩ := findSome_some_iff_mem hfs; obtain ⟨haid1, hlen1, hsc1⟩ := groupAllocHit_some_props hhit1
      obtain ⟨i0, hi0, rfl⟩ := List.getElem_of_mem hg; obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hg1
      cases nodup_flatMap_unique hnd hi1 hi0 haid1 haid
      rw [Nat.mod_eq_of_lt (hsc_lt _ hg)] at hsc1; exact ⟨bs, rfl, hlen1, hsc1.trans hg_sc⟩
  · rintro ⟨bs, htbl, hlen, hdsc⟩; unfold MallocngState.allocTable at htbl
    cases hfs : st.groups.findSome? (groupAllocHit · aid) with
    | none =>
      rw [hfs] at htbl; dsimp only [] at htbl
      by_cases hlt : aid < st.nextAllocId <;> simp [hlt] at htbl
      subst htbl; nomatch hlen
    | some _ =>
      rw [hfs] at htbl; injection htbl with he; subst he
      obtain ⟨g1, hg1, hhit1⟩ := findSome_some_iff_mem hfs
      obtain ⟨haid1, _, hsc1⟩ := groupAllocHit_some_props hhit1
      rw [Nat.mod_eq_of_lt (hsc_lt g1 hg1)] at hsc1
      exact List.mem_flatMap.mpr ⟨g1, List.mem_filter.mpr ⟨hg1, beq_iff_eq.mpr (hsc1.symm.trans hdsc)⟩, haid1⟩

theorem nodup_filter_len_eq {α : Type} [DecidableEq α] {xs ys : List α}
    (p q : α → Bool) (hnd_x : xs.Nodup) (hnd_y : ys.Nodup)
    (heqv : ∀ x, x ∈ xs ∧ p x = true ↔ x ∈ ys ∧ q x = true) :
    (xs.filter p).length = (ys.filter q).length :=
  Nat.le_antisymm
    (nodup_len_le_of_sub (nodup_filter_of_nodup p hnd_x) fun x hx =>
      List.mem_filter.mpr ((heqv x).mp (List.mem_filter.mp hx)))
    (nodup_len_le_of_sub (nodup_filter_of_nodup q hnd_y) fun x hx =>
      List.mem_filter.mpr ((heqv x).mpr (List.mem_filter.mp hx)))

theorem nodup_filter_len_insert {α : Type} [DecidableEq α] {xs ys : List α} {a : α}
    (p q : α → Bool) (hnd_x : xs.Nodup) (hnd_y : ys.Nodup) (hfresh : a ∉ xs)
    (hmem : ∀ x, x ∈ ys ↔ x = a ∨ x ∈ xs) (hagree : ∀ x, x ≠ a → q x = p x) :
    (ys.filter q).length = (xs.filter p).length + (if q a then 1 else 0) := by
  let tgt := if q a then a :: xs.filter p else xs.filter p
  have hnd_tgt : tgt.Nodup := by
    dsimp only [tgt]; cases hqa : q a <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact nodup_filter_of_nodup p hnd_x
    · exact List.nodup_cons.mpr ⟨fun hm => hfresh (List.mem_filter.mp hm).1, nodup_filter_of_nodup p hnd_x⟩
  have hlen_tgt : tgt.length = (xs.filter p).length + (if q a then 1 else 0) := by
    dsimp only [tgt]; cases q a <;> simp <;> omega
  rw [← hlen_tgt]
  refine Nat.le_antisymm (nodup_len_le_of_sub (nodup_filter_of_nodup q hnd_y) fun x hx => ?_)
    (nodup_len_le_of_sub hnd_tgt fun x hx => ?_)
  · obtain ⟨hxy, hqx⟩ := List.mem_filter.mp hx; dsimp only [tgt]
    rcases (hmem x).mp hxy with rfl | hxx
    · simp [hqx]
    · have hpx : p x = true := (hagree x (fun h => hfresh (h ▸ hxx))).symm.trans hqx
      cases q a <;> simp [List.mem_filter.mpr ⟨hxx, hpx⟩]
  · dsimp only [tgt] at hx
    cases hqa : q a with
    | false =>
      simp only [hqa, Bool.false_eq_true, ↓reduceIte, List.mem_filter] at hx
      exact List.mem_filter.mpr ⟨(hmem x).mpr (Or.inr hx.1), (hagree x (fun h => hfresh (h ▸ hx.1))).trans hx.2⟩
    | true =>
      simp only [hqa, ↓reduceIte, List.mem_cons, List.mem_filter] at hx
      exact hx.elim (fun h => h ▸ List.mem_filter.mpr ⟨(hmem a).mpr (Or.inl rfl), hqa⟩) fun ⟨hxx, hpx⟩ =>
        List.mem_filter.mpr ⟨(hmem x).mpr (Or.inr hxx), (hagree x (fun h => hfresh (h ▸ hxx))).trans hpx⟩

theorem nodup_filter_len_erase {α : Type} [DecidableEq α] {xs ys : List α} {a : α}
    (p q : α → Bool) (hnd_x : xs.Nodup) (hnd_y : ys.Nodup) (hin : a ∈ xs)
    (hmem : ∀ x, x ∈ ys ↔ x ∈ xs ∧ x ≠ a) (hagree : ∀ x, x ≠ a → q x = p x) :
    (ys.filter q).length + (if p a then 1 else 0) = (xs.filter p).length := by
  have hsym := nodup_filter_len_insert q p hnd_y hnd_x (fun hy => ((hmem a).mp hy).2 rfl)
    (fun x => ⟨fun hx => if h : x = a then Or.inl h else Or.inr ((hmem x).mpr ⟨hx, h⟩),
      fun h => h.elim (· ▸ hin) fun hy => ((hmem x).mp hy).1⟩) (fun x hne => (hagree x hne).symm)
  omega

private theorem userAllocIds_replicate_free :
    ∀ n, (List.replicate n (SlotStatus.free none)).filterMap
      (fun sl => match sl with | .userAlloc aid _ _ => some aid | _ => none) = []
  | 0 => rfl
  | n + 1 => userAllocIds_replicate_free n

private theorem slab_filterMap_set_eq_of_eq {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) {i : Nat} (hi : i < xs.length) (v : α),
      f v = f (xs[i]'hi) → (xs.set i v).filterMap f = xs.filterMap f
  | [], _, hi, _, _ => nomatch hi
  | _ :: _, 0, _, _, hv => by simp [List.filterMap_cons, hv]
  | _ :: xs, _ + 1, hi, v, hv =>
    by simp [List.filterMap_cons, slab_filterMap_set_eq_of_eq f xs (Nat.lt_of_succ_lt_succ hi) v hv]

private theorem flatMap_eq_flatten_map {α β : Type} (f : α → List β) (xs : List α) :
    xs.flatMap f = (xs.map f).flatten := by
  induction xs with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, ih]

theorem filter_set_map_eq {α β : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (v : α) (p : α → Bool) (f : α → β) (hp : p v = p (xs[i]'hi)) (hf : f v = f (xs[i]'hi)) :
    ((xs.set i v).filter p).map f = (xs.filter p).map f := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x _ ih =>
    cases i with
    | zero =>
      dsimp only [List.set, List.filter, List.getElem_cons_zero] at hp hf ⊢
      rw [hp]; cases p x <;> simp [hf]
    | succ _ =>
      dsimp only [List.set, List.filter]
      cases p x <;> simp [ih (Nat.lt_of_succ_lt_succ hi) hp hf]

/-! ## 2. Step Lemmas for `allUserAllocIds` & `userAllocIdsAt` -/

theorem GroupsSlotRel_userAllocIds_eq {gs0 gs1 : List GroupDesc} (h : GroupsSlotRel gs0 gs1) :
    gs1.flatMap userAllocIds = gs0.flatMap userAllocIds ∧
    ∀ c, (gs1.filter (·.sc == c)).flatMap userAllocIds = (gs0.filter (·.sc == c)).flatMap userAllocIds := by
  have htrue : ∀ xs : List GroupDesc, xs.filter (fun _ => true) = xs := fun xs => by
    induction xs with | nil => rfl | cons _ _ ih => simp [ih]
  refine ⟨?_, fun c => ?_⟩
  · have hm := h.filter_map_eq (fun _ => true) userAllocIds fun _ _ _ _ _ _ _ e6 =>
      ⟨rfl, by unfold userAllocIds; rw [e6]⟩
    rw [htrue, htrue] at hm; rw [flatMap_eq_flatten_map, flatMap_eq_flatten_map, hm]
  · have hm := h.filter_map_eq (·.sc == c) userAllocIds fun _ _ _ e2 _ _ _ e6 =>
      ⟨by rw [e2], by unfold userAllocIds; rw [e6]⟩
    rw [flatMap_eq_flatten_map, flatMap_eq_flatten_map, hm]

theorem AllocSlotStepTrace_userAllocIds_eq {sc req : Nat} {st0 st1 : MallocngState}
    (htr : AllocSlotStepTrace sc req st0 st1) :
    allUserAllocIds st1 = allUserAllocIds st0 ∧ ∀ c, userAllocIdsAt st1 c = userAllocIdsAt st0 c := by
  induction htr with
  | reuse hgrps _ _ => exact GroupsSlotRel_userAllocIds_eq hgrps
  | @rootMmap _ _ _ _ _ _ _ newG _ _ _ _ hng hprev hgrps' _ _ _ _ =>
    have hnew_nil : userAllocIds newG = [] := by
      unfold userAllocIds; rw [hng.2.2]; exact userAllocIds_replicate_free _
    obtain ⟨hm_all, hm_at⟩ := GroupsSlotRel_userAllocIds_eq hprev
    refine ⟨by unfold allUserAllocIds; rw [hgrps', List.flatMap_append, List.flatMap_singleton,
      hnew_nil, List.append_nil, hm_all], fun c => ?_⟩
    unfold userAllocIdsAt; rw [hgrps', List.filter_append, List.flatMap_append]
    have hf : ([newG].filter (·.sc == c)).flatMap userAllocIds = [] := by
      simp only [List.filter_cons, List.filter_nil]; split <;> simp [hnew_nil]
    rw [hf, List.append_nil, hm_at c]
  | @nested _ _ _ _ _ pPos pIdx _ _ st3 _ pHdr3 pg' childG _ _ _ _ _ _ hrel2 _ _ _ hcom ih =>
    obtain ⟨hpPos, _, hpIdx, hpfree, _, hpg_sc, _, _, _, hpg_sl, _, _, _, hch_sl, hgrps', _, _⟩ := hcom
    have hp_fe := Option.some.inj ((List.getElem?_eq_getElem hpIdx).symm.trans hpfree)
    have hpg_ids : userAllocIds pg' = userAllocIds (st3.groups[pPos]'hpPos) := by
      unfold userAllocIds; rw [hpg_sl]; exact slab_filterMap_set_eq_of_eq _ _ hpIdx _ (by rw [hp_fe])
    have hch_nil : userAllocIds childG = [] := by
      unfold userAllocIds; rw [hch_sl]; exact userAllocIds_replicate_free _
    obtain ⟨h20_all, h20_at⟩ := GroupsSlotRel_userAllocIds_eq hrel2.1
    refine ⟨by unfold allUserAllocIds; rw [hgrps', List.flatMap_append, List.flatMap_singleton,
        hch_nil, List.append_nil, flatMap_eq_flatten_map,
        map_set_eq_of_eq userAllocIds _ _ hpPos _ hpg_ids, ← flatMap_eq_flatten_map]
               exact ih.1.trans h20_all,
      fun c => ?_⟩
    unfold userAllocIdsAt; rw [hgrps', List.filter_append, List.flatMap_append]
    have hf : ([childG].filter (·.sc == c)).flatMap userAllocIds = [] := by
      simp only [List.filter_cons, List.filter_nil]; split <;> simp [hch_nil]
    rw [hf, List.append_nil, flatMap_eq_flatten_map,
      filter_set_map_eq st3.groups hpPos pg' (·.sc == c) userAllocIds (by rw [hpg_sc]) hpg_ids,
      ← flatMap_eq_flatten_map]
    exact (ih.2 c).trans (h20_at c)

private theorem slots_set_free_decomp :
    ∀ (slots : List SlotStatus) {idx : Nat} (hidx : idx < slots.length)
      {hdr3 : Option (BitVec 8 × BitVec 16)} (aid req off : Nat), slots[idx]'hidx = .free hdr3 →
      ∃ pre post,
        (slots.filterMap fun sl => match sl with | .userAlloc id0 _ _ => some id0 | _ => none) = pre ++ post ∧
        ((slots.set idx (.userAlloc aid req off)).filterMap
          fun sl => match sl with | .userAlloc id0 _ _ => some id0 | _ => none) = pre ++ aid :: post
  | [], _, hidx, _, _, _, _, _ => nomatch hidx
  | _ :: _, 0, _, _, _, _, _, hfree => by
    dsimp only [List.getElem_cons_zero] at hfree; subst hfree; exact ⟨[], _, rfl, rfl⟩
  | sl :: tl, _ + 1, hidx, _, aid, req, off, hfree => by
    obtain ⟨pre, post, h1, h2⟩ := slots_set_free_decomp tl (Nat.lt_of_succ_lt_succ hidx) aid req off hfree
    cases sl with
    | free _ | nestedGroup _ _ _ => exact ⟨pre, post, h1, h2⟩
    | userAlloc id0 _ _ => exact ⟨id0 :: pre, post, by simp [h1], by simp [h2]⟩

private theorem groups_set_decomp :
    ∀ (gs : List GroupDesc) {gPos : Nat} (hgPos : gPos < gs.length) (g' : GroupDesc)
      {aid : Nat} {preG postG : List Nat},
      g'.sc = (gs[gPos]'hgPos).sc →
      userAllocIds (gs[gPos]'hgPos) = preG ++ postG →
      userAllocIds g' = preG ++ aid :: postG →
      (∃ pre post, gs.flatMap userAllocIds = pre ++ post ∧
        (gs.set gPos g').flatMap userAllocIds = pre ++ aid :: post) ∧
      (∀ c, c ≠ (gs[gPos]'hgPos).sc →
        ((gs.set gPos g').filter (·.sc == c)).flatMap userAllocIds =
          (gs.filter (·.sc == c)).flatMap userAllocIds) ∧
      (∃ preC postC, (gs.filter (·.sc == (gs[gPos]'hgPos).sc)).flatMap userAllocIds = preC ++ postC ∧
        ((gs.set gPos g').filter (·.sc == (gs[gPos]'hgPos).sc)).flatMap userAllocIds = preC ++ aid :: postC)
  | [], _, hgPos, _, _, _, _, _, _, _ => nomatch hgPos
  | g0 :: tl, 0, _, _, _, preG, postG, hsc, hg0_ids, hg'_ids => by
    dsimp only [List.getElem_cons_zero, List.set] at hsc hg0_ids hg'_ids ⊢
    exact ⟨⟨preG, postG ++ tl.flatMap userAllocIds, by simp [List.flatMap_cons, hg0_ids, List.append_assoc],
        by simp [List.flatMap_cons, hg'_ids, List.append_assoc]⟩,
      fun c hne => by simp [hsc, beq_false_of_ne (Ne.symm hne)],
      ⟨preG, postG ++ (tl.filter (·.sc == g0.sc)).flatMap userAllocIds,
        by simp [List.flatMap_cons, hg0_ids, List.append_assoc],
        by simp [hsc, List.flatMap_cons, hg'_ids, List.append_assoc]⟩⟩
  | g0 :: tl, i + 1, hgPos, g', _, _, _, hsc, hg0_ids, hg'_ids => by
    have hi : i < tl.length := Nat.lt_of_succ_lt_succ hgPos
    obtain ⟨⟨pre, post, ha1, ha2⟩, hne_c, ⟨preC, postC, hc1, hc2⟩⟩ :=
      groups_set_decomp tl hi g' hsc hg0_ids hg'_ids
    dsimp only [List.getElem_cons_succ, List.set] at hne_c hc1 hc2 ⊢
    refine ⟨⟨userAllocIds g0 ++ pre, post, by simp [List.flatMap_cons, ha1, List.append_assoc],
        by simp [List.flatMap_cons, ha2, List.append_assoc]⟩,
      fun c hne => by
        simp only [List.filter_cons]
        cases (g0.sc == c) <;> simp [List.flatMap_cons, hne_c c hne], ?_⟩
    by_cases hb : (g0.sc == (tl[i]'hi).sc) = true
    · exact ⟨userAllocIds g0 ++ preC, postC,
        by simp [hb, List.flatMap_cons, hc1, List.append_assoc],
        by simp [hb, List.flatMap_cons, hc2, List.append_assoc]⟩
    · exact ⟨preC, postC, by simp [Bool.eq_false_iff.mpr hb, hc1], by simp [Bool.eq_false_iff.mpr hb, hc2]⟩

theorem commitUserAlloc_ids_iff {stInt : MallocngState} {gPos idx allocId req off : Nat}
    {hdr3 : Option (BitVec 8 × BitVec 16)} {g' : GroupDesc} {stOut : MallocngState}
    (hgPos : gPos < stInt.groups.length) (hidx : idx < (stInt.groups[gPos]'hgPos).slots.length)
    (hfree : (stInt.groups[gPos]'hgPos).slots[idx]'hidx = .free hdr3)
    (hg'_sc : g'.sc = (stInt.groups[gPos]'hgPos).sc)
    (hg'_sl : g'.slots = (stInt.groups[gPos]'hgPos).slots.set idx (.userAlloc allocId req off))
    (hstOut : stOut.groups = stInt.groups.set gPos g') (hndOut : (allUserAllocIds stOut).Nodup) :
    allocId ∉ allUserAllocIds stInt ∧
    (∀ x, x ∈ allUserAllocIds stOut ↔ x = allocId ∨ x ∈ allUserAllocIds stInt) ∧
    (∀ c x, x ∈ userAllocIdsAt stOut c ↔
      (c = (stInt.groups[gPos]'hgPos).sc ∧ x = allocId) ∨ x ∈ userAllocIdsAt stInt c) := by
  obtain ⟨preG, postG, hg0_ids, hg'_ids0⟩ := slots_set_free_decomp _ hidx allocId req off hfree
  have hg'_ids : userAllocIds g' = preG ++ allocId :: postG := by
    unfold userAllocIds; rw [hg'_sl]; exact hg'_ids0
  obtain ⟨⟨pre, post, ha1, ha2⟩, hne_c, ⟨preC, postC, hc1, hc2⟩⟩ :=
    groups_set_decomp stInt.groups hgPos g' hg'_sc hg0_ids hg'_ids
  have hall_in : allUserAllocIds stInt = pre ++ post := ha1
  have hall_out : allUserAllocIds stOut = pre ++ allocId :: post := by
    unfold allUserAllocIds; rw [hstOut]; exact ha2
  have hfresh : allocId ∉ allUserAllocIds stInt := by
    rw [hall_out, List.nodup_append] at hndOut; rw [hall_in, List.mem_append]
    exact fun h => h.elim (fun hp => hndOut.2.2 _ hp _ (List.mem_cons_self ..) rfl)
      (List.nodup_cons.mp hndOut.2.1).1
  refine ⟨hfresh, fun x => ?_, fun c x => ?_⟩
  · rw [hall_out, hall_in]; simp only [List.mem_append, List.mem_cons]
    exact ⟨fun h => h.elim (Or.inr ∘ Or.inl) (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inr)),
      fun h => h.elim (Or.inr ∘ Or.inl) (fun hm => hm.elim Or.inl (Or.inr ∘ Or.inr))⟩
  · by_cases hc : c = (stInt.groups[gPos]'hgPos).sc
    · subst hc; unfold userAllocIdsAt; rw [hstOut, hc2, hc1]
      simp only [List.mem_append, List.mem_cons, true_and]
      exact ⟨fun h => h.elim (Or.inr ∘ Or.inl) (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inr)),
        fun h => h.elim (Or.inr ∘ Or.inl) (fun hm => hm.elim Or.inl (Or.inr ∘ Or.inr))⟩
    · unfold userAllocIdsAt; rw [hstOut, hne_c c hc]
      exact ⟨Or.inr, fun h => h.elim (fun h1 => absurd h1.1 hc) id⟩

theorem insertMmap63_ids_iff {st stOut : MallocngState} {newG : GroupDesc} {allocId req off : Nat}
    (hsc63 : newG.sc = MMAP_SC) (hsl : newG.slots = [.userAlloc allocId req off])
    (hgrps : stOut.groups = st.groups ++ [newG]) (hndOut : (allUserAllocIds stOut).Nodup) :
    allocId ∉ allUserAllocIds st ∧
    (∀ x, x ∈ allUserAllocIds stOut ↔ x = allocId ∨ x ∈ allUserAllocIds st) ∧
    (∀ c x, x ∈ userAllocIdsAt stOut c ↔ (c = MMAP_SC ∧ x = allocId) ∨ x ∈ userAllocIdsAt st c) := by
  have hnew_ids : userAllocIds newG = [allocId] := by unfold userAllocIds; rw [hsl]; rfl
  have hall_out : allUserAllocIds stOut = allUserAllocIds st ++ [allocId] := by
    unfold allUserAllocIds; rw [hgrps, List.flatMap_append, List.flatMap_singleton, hnew_ids]
  have hfresh : allocId ∉ allUserAllocIds st := fun hm => by
    rw [hall_out, List.nodup_append] at hndOut
    exact hndOut.2.2 allocId hm allocId (List.mem_singleton.mpr rfl) rfl
  refine ⟨hfresh, fun x => by rw [hall_out, List.mem_append, List.mem_singleton, Or.comm], fun c x => ?_⟩
  unfold userAllocIdsAt; rw [hgrps, List.filter_append, List.flatMap_append]
  by_cases hc : c = MMAP_SC
  · subst hc; simp [hsc63, hnew_ids, Or.comm]
  · simp only [List.filter_cons, beq_false_of_ne (hsc63 ▸ Ne.symm hc), Bool.false_eq_true, ↓reduceIte,
      List.filter_nil, List.flatMap_nil, List.append_nil]
    exact ⟨Or.inr, fun h => h.elim (fun h1 => absurd h1.1 hc) id⟩

theorem tombstone_ids_iff {st stOut : MallocngState} {allocId : Nat}
    (hinv : MallocngStateInv st) (hinvOut : MallocngStateInv stOut)
    (htbl : stOut.allocTable = fun k => if k = allocId then some [] else st.allocTable k) :
    (∀ x, x ∈ allUserAllocIds stOut ↔ x ∈ allUserAllocIds st ∧ x ≠ allocId) ∧
    (∀ c ≤ MMAP_SC, ∀ x, x ∈ userAllocIdsAt stOut c ↔ x ∈ userAllocIdsAt st c ∧ x ≠ allocId) := by
  refine ⟨fun x => ?_, fun c hc x => ?_⟩
  · rw [(allocTable_live_iff hinvOut x).1, (allocTable_live_iff hinv x).1, htbl]
    by_cases hx : x = allocId <;> simp [hx]
  · rw [(allocTable_live_iff hinvOut x).2 c hc, (allocTable_live_iff hinv x).2 c hc, htbl]
    by_cases hx : x = allocId <;> simp [hx]

private theorem slots_set_same_id :
    ∀ (slots : List SlotStatus) {idx : Nat} (hidx : idx < slots.length)
      {aid oldReq off : Nat} (newReq : Nat),
      slots[idx]'hidx = .userAlloc aid oldReq off →
      ((slots.set idx (.userAlloc aid newReq off)).filterMap
        fun sl => match sl with | .userAlloc id0 _ _ => some id0 | _ => none) =
      (slots.filterMap fun sl => match sl with | .userAlloc id0 _ _ => some id0 | _ => none)
  | [], _, hidx, _, _, _, _, _ => nomatch hidx
  | _ :: tl, 0, _, _, _, _, _, hsl => by
    dsimp only [List.getElem_cons_zero] at hsl; subst hsl; rfl
  | _ :: tl, _ + 1, hidx, _, _, _, newReq, hsl => by
    simp [List.filterMap_cons, slots_set_same_id tl (Nat.lt_of_succ_lt_succ hidx) newReq hsl]

theorem inPlaceResize_ids_eq {st : MallocngState} {gPos idx allocId oldReq newReq off : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off) :
    let stOut := inPlaceResizeState st gPos idx allocId newReq off
    allUserAllocIds stOut = allUserAllocIds st ∧ ∀ c, userAllocIdsAt stOut c = userAllocIdsAt st c := by
  intro stOut
  let g' : GroupDesc :=
    { (st.groups[gPos]'hgPos) with slots := (st.groups[gPos]'hgPos).slots.set idx (.userAlloc allocId newReq off) }
  have hstOut : stOut.groups = st.groups.set gPos g' := by simp [stOut, inPlaceResizeState, hgPos, g']
  have hids : userAllocIds g' = userAllocIds (st.groups[gPos]'hgPos) := slots_set_same_id _ hidx newReq hsl
  exact ⟨by unfold allUserAllocIds; rw [hstOut, flatMap_eq_flatten_map,
      map_set_eq_of_eq userAllocIds _ _ hgPos g' hids, ← flatMap_eq_flatten_map],
    fun c => by unfold userAllocIdsAt; rw [hstOut, flatMap_eq_flatten_map,
      filter_set_map_eq st.groups hgPos g' (·.sc == c) userAllocIds rfl hids, ← flatMap_eq_flatten_map]⟩

theorem mremapResize_ids_eq {st : MallocngState} {gPos allocId oldReq newReq off : Nat}
    {newGroupAddr : BitVec 64} {newPages : Nat} (hgPos : gPos < st.groups.length)
    (hlen1 : (st.groups[gPos]'hgPos).slots.length = 1) (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off) :
    let stOut := mremapResizeState st gPos newGroupAddr newPages allocId newReq off
    allUserAllocIds stOut = allUserAllocIds st ∧ ∀ c, userAllocIdsAt stOut c = userAllocIdsAt st c := by
  intro stOut
  let g' := mremapResizeGroup (st.groups[gPos]'hgPos) newGroupAddr newPages allocId newReq off
  have hstOut : stOut.groups = st.groups.set gPos g' := by simp [stOut, mremapResizeState, hgPos, g']
  have hids0 : userAllocIds (st.groups[gPos]'hgPos) = [allocId] := by
    unfold userAllocIds
    cases hs : (st.groups[gPos]'hgPos).slots with
    | nil => rw [hs] at hlen1; nomatch hlen1
    | cons s0 rest =>
      have hr : rest = [] := by rw [hs] at hlen1; simpa using hlen1
      subst hr; have hs0 : s0 = .userAlloc allocId oldReq off := by simpa [hs] using hsl
      subst hs0; rfl
  have hids : userAllocIds g' = userAllocIds (st.groups[gPos]'hgPos) := by rw [hids0]; rfl
  exact ⟨by unfold allUserAllocIds; rw [hstOut, flatMap_eq_flatten_map,
      map_set_eq_of_eq userAllocIds _ _ hgPos g' hids, ← flatMap_eq_flatten_map],
    fun c => by unfold userAllocIdsAt; rw [hstOut, flatMap_eq_flatten_map,
      filter_set_map_eq st.groups hgPos g' (·.sc == c) userAllocIds rfl hids, ← flatMap_eq_flatten_map]⟩

theorem groupWf_slot {st : MallocngState} {g : GroupDesc} (hgw : GroupWf st g) :
    ∀ (idx : Nat) (hidx : idx < g.slots.length),
      let bitSet := ((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx)
      match g.slots[idx]'hidx with
      | .free _ => bitSet = true
      | .userAlloc aid req off =>
          bitSet = false ∧ aid < st.nextAllocId ∧ off ≤ 255 ∧ 16 * off + req + 4 ≤ g.stride ∧
          (MMAP_THRESHOLD ≤ req → g.sc = MMAP_SC) ∧
          (g.sc = MMAP_SC → (g.mapPages * 4096) - (16 + 16 * off + req + 4) < 4096)
      | .nestedGroup cgid preq off =>
          bitSet = false ∧ g.sc < 48 ∧ off ≤ 255 ∧ 16 * off + preq + 4 ≤ g.stride ∧
          ∃ cg ∈ st.groups, cg.groupId = cgid ∧ cg.sc < g.sc ∧ cg.mapPages = 0 ∧
            cg.parentSlot = some (g.groupId, idx) ∧ cg.nestingDepth = g.nestingDepth + 1 ∧
            cg.groupAddr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) ∧ preq = cg.nestedBytes :=
  hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem mem_of_mem_zipIdx {α : Type} :
    ∀ (xs : List α) (n : Nat) {p : α × Nat}, p ∈ xs.zipIdx n → p.1 ∈ xs
  | [], _, _, h => nomatch h
  | x :: tl, n, _, h => (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self ..)
      (List.mem_cons_of_mem x ∘ mem_of_mem_zipIdx tl (n + 1))

theorem allocTable_isSome_iff_lt_nextAllocId {st : MallocngState}
    (hinv : MallocngStateInv st) (aid : Nat) :
    (st.allocTable aid).isSome = true ↔ aid < st.nextAllocId := by
  have hgw_all := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun hs => ?_, fun hlt => by
    unfold MallocngState.allocTable; cases st.groups.findSome? (groupAllocHit · aid) <;> simp [hlt]⟩
  unfold MallocngState.allocTable at hs
  cases hfs : st.groups.findSome? (groupAllocHit · aid) with
  | none =>
    rw [hfs] at hs; dsimp only [] at hs
    by_cases hlt : aid < st.nextAllocId <;> simp [hlt] at hs; exact hlt
  | some bs =>
    obtain ⟨g, hg, hhit⟩ := List.exists_of_findSome?_eq_some hfs
    obtain ⟨⟨sl, _⟩, hmem_z, hhit_sl⟩ := List.exists_of_findSome?_eq_some hhit
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_of_mem_zipIdx g.slots 0 hmem_z)
    have hw := groupWf_slot (hgw_all g hg) k hk
    cases hsl_k : g.slots[k]'hk with
    | free _ | nestedGroup _ _ _ => rw [hsl_k] at hhit_sl; nomatch hhit_sl
    | userAlloc id0 _ _ =>
      rw [hsl_k] at hhit_sl hw
      by_cases heq : (id0 == aid) = true
      · cases eq_of_beq heq; exact hw.2.1
      · simp [heq] at hhit_sl

theorem nextAllocId_le_of_allocTable_dom {st stOut : MallocngState}
    (hinv : MallocngStateInv st) (hinvOut : MallocngStateInv stOut)
    (hdom : ∀ k, (st.allocTable k).isSome = true → (stOut.allocTable k).isSome = true) :
    st.nextAllocId ≤ stOut.nextAllocId := by
  cases hn : st.nextAllocId with
  | zero => exact Nat.zero_le _
  | succ m =>
    have h1 := (allocTable_isSome_iff_lt_nextAllocId hinv m).mpr (by omega)
    have h2 := (allocTable_isSome_iff_lt_nextAllocId hinvOut m).mp (hdom m h1); omega

end VerifiedLibraries.Mallocng.Pure

end
