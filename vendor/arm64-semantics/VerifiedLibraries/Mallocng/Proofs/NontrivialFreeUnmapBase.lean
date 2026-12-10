/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeQueue
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeErasePure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedErasePure

/-! # Consolidation Invariants, `free_meta` Push & Mmap Collapse (`NontrivialFreeUnmapBase`) -/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

theorem unlinkAndEraseNestedGroupState_eq_eraseNestedGroupState :
    Pure.unlinkAndEraseNestedGroupState = Pure.eraseNestedGroupState := rfl

theorem pushFreeMetaState_sc0_act {st : Pure.MallocngState} {m : BitVec 64} (h : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.pushFreeMetaState st m).groups, g.sc = 0 → g.activeIdx = g.lastIdx := h
theorem pushFreeMetaState_last0_sc {st : Pure.MallocngState} {m : BitVec 64} (h : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ (Pure.pushFreeMetaState st m).groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := h
theorem pushFreeMetaState_sc48_stride {st : Pure.MallocngState} {m : BitVec 64} (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.pushFreeMetaState st m).groups, g.sc < 48 → g.stride < 2 ^ 31 := h
theorem updateFreeCountersState_sc0_act {st : Pure.MallocngState} {usage' : List (BitVec 64)} {unmapSeq' bounces' : List (BitVec 8)} {seq' : BitVec 8}
    (h : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ ({ st with usageByClass := usage', unmapSeq := unmapSeq', bounces := bounces', seq := seq' } : Pure.MallocngState).groups, g.sc = 0 → g.activeIdx = g.lastIdx := h
theorem updateFreeCountersState_last0_sc {st : Pure.MallocngState} {usage' : List (BitVec 64)} {unmapSeq' bounces' : List (BitVec 8)} {seq' : BitVec 8}
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ ({ st with usageByClass := usage', unmapSeq := unmapSeq', bounces := bounces', seq := seq' } : Pure.MallocngState).groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := h
theorem updateFreeCountersState_sc48_stride {st : Pure.MallocngState} {usage' : List (BitVec 64)} {unmapSeq' bounces' : List (BitVec 8)} {seq' : BitVec 8}
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ ({ st with usageByClass := usage', unmapSeq := unmapSeq', bounces := bounces', seq := seq' } : Pure.MallocngState).groups, g.sc < 48 → g.stride < 2 ^ 31 := h
theorem activateHeadGroupState_sc48_stride {st : Pure.MallocngState} {gPos na : Nat}
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.activateHeadGroupState st gPos na).groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  unfold Pure.activateHeadGroupState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h48; rcases List.mem_or_eq_of_mem_set hgx with hin | rfl
    · exact h gx hin h48
    · exact h g0 (List.mem_of_getElem? hget) h48
theorem activateNewHeadState_sc0_act {st : Pure.MallocngState} {gPos : Nat} (hgPos : gPos < st.groups.length)
    (hact_le : (st.groups[gPos]'hgPos).activeIdx ≤ (st.groups[gPos]'hgPos).lastIdx) (h : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.activateHeadGroupState st gPos (st.groups[gPos]'hgPos).activeIdx).groups, g.sc = 0 → g.activeIdx = g.lastIdx :=
  activateHeadGroupState_sc0_act h hgPos (Nat.le_refl _) hact_le
theorem activateNewHeadState_last0_sc {st : Pure.MallocngState} {gPos : Nat} (hgPos : gPos < st.groups.length)
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ (Pure.activateHeadGroupState st gPos (st.groups[gPos]'hgPos).activeIdx).groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  unfold Pure.activateHeadGroupState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h48 hl0 hmp; rcases List.mem_or_eq_of_mem_set hgx with hin | rfl
    · exact h gx hin h48 hl0 hmp
    · exact h g0 (List.mem_of_getElem? hget) h48 hl0 hmp
theorem activateNewHeadState_sc48_stride {st : Pure.MallocngState} {gPos : Nat} (hgPos : gPos < st.groups.length)
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.activateHeadGroupState st gPos (st.groups[gPos]'hgPos).activeIdx).groups, g.sc < 48 → g.stride < 2 ^ 31 :=
  activateHeadGroupState_sc48_stride h
theorem vacateSlotState_sc0_act {st : Pure.MallocngState} {gPos idx : Nat} {hdr3 : BitVec 8 × BitVec 16} (h : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.vacateSlotState st gPos idx hdr3).groups, g.sc = 0 → g.activeIdx = g.lastIdx := by
  unfold Pure.vacateSlotState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h0; cases List.mem_or_eq_of_mem_set hgx with | inl hin => exact h gx hin h0 | inr hq => cases hq; exact h g0 (List.mem_of_getElem? hget) h0
theorem vacateSlotState_last0_sc {st : Pure.MallocngState} {gPos idx : Nat} {hdr3 : BitVec 8 × BitVec 16}
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ (Pure.vacateSlotState st gPos idx hdr3).groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  unfold Pure.vacateSlotState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h48 hl0 hmp; cases List.mem_or_eq_of_mem_set hgx with
    | inl hin => exact h gx hin h48 hl0 hmp | inr hq => cases hq; exact h g0 (List.mem_of_getElem? hget) h48 hl0 hmp
theorem vacateSlotState_sc48_stride {st : Pure.MallocngState} {gPos idx : Nat} {hdr3 : BitVec 8 × BitVec 16} (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.vacateSlotState st gPos idx hdr3).groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  unfold Pure.vacateSlotState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h48; cases List.mem_or_eq_of_mem_set hgx with | inl hin => exact h gx hin h48 | inr hq => cases hq; exact h g0 (List.mem_of_getElem? hget) h48
theorem markVacatedSlotFreedState_sc0_act {st : Pure.MallocngState} {gPos idx : Nat} (h : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.markVacatedSlotFreedState st gPos idx).groups, g.sc = 0 → g.activeIdx = g.lastIdx := by
  unfold Pure.markVacatedSlotFreedState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h0; cases List.mem_or_eq_of_mem_set hgx with | inl hin => exact h gx hin h0 | inr hq => cases hq; exact h g0 (List.mem_of_getElem? hget) h0
theorem markVacatedSlotFreedState_sc48_stride {st : Pure.MallocngState} {gPos idx : Nat} (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.markVacatedSlotFreedState st gPos idx).groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  unfold Pure.markVacatedSlotFreedState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h48; cases List.mem_or_eq_of_mem_set hgx with | inl hin => exact h gx hin h48 | inr hq => cases hq; exact h g0 (List.mem_of_getElem? hget) h48
theorem enqueueVacatedGroupState_sc0_act {st : Pure.MallocngState} {gPos idx : Nat}
    (h : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.enqueueVacatedGroupState st gPos idx).groups, g.sc = 0 → g.activeIdx = g.lastIdx := by
  unfold Pure.enqueueVacatedGroupState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h0; obtain ⟨gy, hgy_mem, rfl⟩ := List.mem_map.mp hgx
    unfold Pure.enqueueGroupMap at h0 ⊢; by_cases heq1 : gy.groupId == g0.groupId
    · simp only [heq1, ↓reduceIte] at h0 ⊢; exact h gy hgy_mem h0
    · simp only [heq1, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; revert h0
      cases (List.idxOf? gy.groupId (st.activeRings.getD g0.sc [] ++ [g0.groupId])) <;> exact h gy hgy_mem
theorem enqueueVacatedGroupState_sc48_stride {st : Pure.MallocngState} {gPos idx : Nat}
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.enqueueVacatedGroupState st gPos idx).groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  unfold Pure.enqueueVacatedGroupState; cases hget : st.groups[gPos]? with | none => exact h | some g0 =>
    dsimp only; intro gx hgx h48; obtain ⟨gy, hgy_mem, rfl⟩ := List.mem_map.mp hgx
    unfold Pure.enqueueGroupMap at h48 ⊢; by_cases heq1 : gy.groupId == g0.groupId
    · simp only [heq1, ↓reduceIte] at h48 ⊢; exact h gy hgy_mem h48
    · simp only [heq1, Bool.false_eq_true, ↓reduceIte] at h48 ⊢; revert h48
      cases (List.idxOf? gy.groupId (st.activeRings.getD g0.sc [] ++ [g0.groupId])) <;> exact h gy hgy_mem

theorem dequeueGroupMap_fields (gid0 : Nat) (addrs : List (BitVec 64)) (ids : List Nat) (gx : Pure.GroupDesc) :
    (Pure.dequeueGroupMap gid0 addrs ids gx).sc = gx.sc ∧ (Pure.dequeueGroupMap gid0 addrs ids gx).activeIdx = gx.activeIdx ∧
    (Pure.dequeueGroupMap gid0 addrs ids gx).lastIdx = gx.lastIdx ∧ (Pure.dequeueGroupMap gid0 addrs ids gx).mapPages = gx.mapPages ∧
    (Pure.dequeueGroupMap gid0 addrs ids gx).stride = gx.stride := by
  unfold Pure.dequeueGroupMap Pure.GroupDesc.stride; by_cases h1 : gx.groupId == gid0
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]; cases List.idxOf? gx.groupId ids <;> simp

private theorem mem_erase_opt_dequeue {gs : List Pure.GroupDesc} {gPos gid0 : Nat} {optRIdx : Option Nat}
    {addrs : List (BitVec 64)} {ids : List Nat} {P : Pure.GroupDesc → Prop}
    (hP_eq : ∀ a b : Pure.GroupDesc, a.sc = b.sc → a.activeIdx = b.activeIdx → a.lastIdx = b.lastIdx → a.mapPages = b.mapPages → a.stride = b.stride → P b → P a)
    (hgs : ∀ g ∈ gs, P g) :
    ∀ g ∈ (match optRIdx with | none => Pure.eraseAt gs gPos | some _ => (Pure.eraseAt gs gPos).map (Pure.dequeueGroupMap gid0 addrs ids)), P g := by
  cases optRIdx with
  | none => exact fun gx hgx => hgs gx ((Pure.eraseAt_sublist gs gPos).subset hgx)
  | some _ =>
    intro gx hgx; obtain ⟨gy, hgy, rfl⟩ := List.mem_map.mp hgx; obtain ⟨h1, h2, h3, h4, h5⟩ := dequeueGroupMap_fields gid0 addrs ids gy
    exact hP_eq _ gy h1 h2 h3 h4 h5 (hgs gy ((Pure.eraseAt_sublist gs gPos).subset hgy))

theorem unlinkAndEraseMmapGroupState_sc0_act {st : Pure.MallocngState} {gPos : Nat} {optRIdx : Option Nat} {usage' : List (BitVec 64)}
    (hsc0_act : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.unlinkAndEraseMmapGroupState st gPos optRIdx usage').groups, g.sc = 0 → g.activeIdx = g.lastIdx := by
  unfold Pure.unlinkAndEraseMmapGroupState; cases st.groups[gPos]? with | none => exact hsc0_act | some g =>
    cases optRIdx <;> dsimp only
    · exact mem_erase_opt_dequeue (optRIdx := none) (gid0 := 0) (addrs := []) (ids := [])
        (fun _ _ h1 h2 h3 _ _ hp h0 => by rw [h2, h3]; exact hp (h1 ▸ h0)) hsc0_act
    · exact mem_erase_opt_dequeue (optRIdx := some 0)
        (fun _ _ h1 h2 h3 _ _ hp h0 => by rw [h2, h3]; exact hp (h1 ▸ h0)) hsc0_act
theorem unlinkAndEraseMmapGroupState_last0_sc {st : Pure.MallocngState} {gPos : Nat} {optRIdx : Option Nat} {usage' : List (BitVec 64)}
    (hlast0_sc : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ (Pure.unlinkAndEraseMmapGroupState st gPos optRIdx usage').groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  unfold Pure.unlinkAndEraseMmapGroupState; cases st.groups[gPos]? with | none => exact hlast0_sc | some g =>
    cases optRIdx <;> dsimp only
    · exact mem_erase_opt_dequeue (optRIdx := none) (gid0 := 0) (addrs := []) (ids := [])
        (fun _ _ h1 _ h3 h4 _ hp h48 hl0 hmp => by rw [h1, h4]; exact hp (h1 ▸ h48) (h3 ▸ hl0) (h4 ▸ hmp)) hlast0_sc
    · exact mem_erase_opt_dequeue (optRIdx := some 0)
        (fun _ _ h1 _ h3 h4 _ hp h48 hl0 hmp => by rw [h1, h4]; exact hp (h1 ▸ h48) (h3 ▸ hl0) (h4 ▸ hmp)) hlast0_sc
theorem unlinkAndEraseMmapGroupState_sc48_stride {st : Pure.MallocngState} {gPos : Nat} {optRIdx : Option Nat} {usage' : List (BitVec 64)}
    (hsc48_stride : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.unlinkAndEraseMmapGroupState st gPos optRIdx usage').groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  unfold Pure.unlinkAndEraseMmapGroupState; cases st.groups[gPos]? with | none => exact hsc48_stride | some g =>
    cases optRIdx <;> dsimp only
    · exact mem_erase_opt_dequeue (optRIdx := none) (gid0 := 0) (addrs := []) (ids := [])
        (fun _ _ h1 _ _ _ h5 hp h48 => by rw [h5]; exact hp (h1 ▸ h48)) hsc48_stride
    · exact mem_erase_opt_dequeue (optRIdx := some 0)
        (fun _ _ h1 _ _ _ h5 hp h48 => by rw [h5]; exact hp (h1 ▸ h48)) hsc48_stride
theorem unlinkAndEraseNestedGroupState_sc0_act {st : Pure.MallocngState} {gPos pPos pidx : Nat}
    {phdr3 : BitVec 8 × BitVec 16} {optRIdx : Option Nat} {usage' : List (BitVec 64)} (hsc0_act : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.unlinkAndEraseNestedGroupState st gPos pPos pidx phdr3 optRIdx usage').groups, g.sc = 0 → g.activeIdx = g.lastIdx := by
  unfold Pure.unlinkAndEraseNestedGroupState; cases st.groups[gPos]? with | none => exact hsc0_act | some g =>
    cases h2 : st.groups[pPos]? with | none => exact hsc0_act | some pg =>
      have hset : ∀ gx ∈ st.groups.set pPos { pg with slots := pg.slots.set pidx (.free (some phdr3)) },
          gx.sc = 0 → gx.activeIdx = gx.lastIdx := by
        intro gx hgx h0; rcases List.mem_or_eq_of_mem_set hgx with hin | rfl
        · exact hsc0_act gx hin h0
        · exact hsc0_act pg (List.mem_of_getElem? h2) h0
      cases optRIdx <;> dsimp only
      · exact mem_erase_opt_dequeue (optRIdx := none) (gid0 := 0) (addrs := []) (ids := [])
          (fun _ _ h1 h2' h3 _ _ hp h0 => by rw [h2', h3]; exact hp (h1 ▸ h0)) hset
      · exact mem_erase_opt_dequeue (optRIdx := some 0)
          (fun _ _ h1 h2' h3 _ _ hp h0 => by rw [h2', h3]; exact hp (h1 ▸ h0)) hset
theorem unlinkAndEraseNestedGroupState_last0_sc {st : Pure.MallocngState} {gPos pPos pidx : Nat}
    {phdr3 : BitVec 8 × BitVec 16} {optRIdx : Option Nat} {usage' : List (BitVec 64)}
    (hlast0_sc : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ (Pure.unlinkAndEraseNestedGroupState st gPos pPos pidx phdr3 optRIdx usage').groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  unfold Pure.unlinkAndEraseNestedGroupState; cases st.groups[gPos]? with | none => exact hlast0_sc | some g =>
    cases h2 : st.groups[pPos]? with | none => exact hlast0_sc | some pg =>
      have hset : ∀ gx ∈ st.groups.set pPos { pg with slots := pg.slots.set pidx (.free (some phdr3)) },
          gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)) := by
        intro gx hgx h48 hl0 hmp; rcases List.mem_or_eq_of_mem_set hgx with hin | rfl
        · exact hlast0_sc gx hin h48 hl0 hmp
        · exact hlast0_sc pg (List.mem_of_getElem? h2) h48 hl0 hmp
      cases optRIdx <;> dsimp only
      · exact mem_erase_opt_dequeue (optRIdx := none) (gid0 := 0) (addrs := []) (ids := [])
          (fun _ _ h1 _ h3 h4 _ hp h48 hl0 hmp => by rw [h1, h4]; exact hp (h1 ▸ h48) (h3 ▸ hl0) (h4 ▸ hmp)) hset
      · exact mem_erase_opt_dequeue (optRIdx := some 0)
          (fun _ _ h1 _ h3 h4 _ hp h48 hl0 hmp => by rw [h1, h4]; exact hp (h1 ▸ h48) (h3 ▸ hl0) (h4 ▸ hmp)) hset
theorem unlinkAndEraseNestedGroupState_sc48_stride {st : Pure.MallocngState} {gPos pPos pidx : Nat}
    {phdr3 : BitVec 8 × BitVec 16} {optRIdx : Option Nat} {usage' : List (BitVec 64)}
    (hsc48_stride : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.unlinkAndEraseNestedGroupState st gPos pPos pidx phdr3 optRIdx usage').groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  unfold Pure.unlinkAndEraseNestedGroupState; cases st.groups[gPos]? with | none => exact hsc48_stride | some g =>
    cases h2 : st.groups[pPos]? with | none => exact hsc48_stride | some pg =>
      have hset : ∀ gx ∈ st.groups.set pPos { pg with slots := pg.slots.set pidx (.free (some phdr3)) },
          gx.sc < 48 → gx.stride < 2 ^ 31 := by
        intro gx hgx h48; rcases List.mem_or_eq_of_mem_set hgx with hin | rfl
        · exact hsc48_stride gx hin h48
        · exact hsc48_stride pg (List.mem_of_getElem? h2) h48
      cases optRIdx <;> dsimp only
      · exact mem_erase_opt_dequeue (optRIdx := none) (gid0 := 0) (addrs := []) (ids := [])
          (fun _ _ h1 _ _ _ h5 hp h48 => by rw [h5]; exact hp (h1 ▸ h48)) hset
      · exact mem_erase_opt_dequeue (optRIdx := some 0)
          (fun _ _ h1 _ _ _ h5 hp h48 => by rw [h5]; exact hp (h1 ▸ h48)) hset

/-! ## 2. `free_meta` Tail Push (`+0x224 .. +0x254`, `+0x418 .. +0x420` -> `+0x490`) -/

theorem bupd_left_u {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) := Entails.trans (sepConj_mono h Entails.rfl) (bupd_frame_r Q R)
theorem bupd_both_u {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) : (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) := Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q1 Q2)
theorem ptsTo_pair64_u (addr : BitVec 64) (dq : Dfrac) (v0 v1 : BitVec 64) (R : SepProp) :
    (ptsToU64 addr dq v0 ∗ ptsToU64 (addr + 8#64) dq v1 ∗ R) = (ptsTo addr dq (leBytes64 v0 ++ leBytes64 v1) ∗ R) := by rw [← sepConj_assoc, ← ptsTo_pair64]
theorem reaches_with_regs_u {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp} {rb' : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : let rb1 := rb'; Reaches onExit pc (ctx ∗ regsOwn rb1 ∗ R) post) : Reaches onExit pc (ctx ∗ regsOwn rb' ∗ R) post := h
theorem cs_eta {rb0 rb rb' : MachineRegs} (hcs : NontrivialFreeCalleeSaved rb0 rb)
    (hsp : rb'.sp = rb.sp := by rfl) (h21 : rb'.x21 = rb.x21 := by rfl) (h22 : rb'.x22 = rb.x22 := by rfl)
    (h23 : rb'.x23 = rb.x23 := by rfl) (h24 : rb'.x24 = rb.x24 := by rfl) (h25 : rb'.x25 = rb.x25 := by rfl)
    (h26 : rb'.x26 = rb.x26 := by rfl) (h27 : rb'.x27 = rb.x27 := by rfl) (h28 : rb'.x28 = rb.x28 := by rfl)
    (hs : rb'.simd = (etaRegs rb).simd := by rfl) : NontrivialFreeCalleeSaved rb0 rb' :=
  NontrivialFreeCalleeSaved.of_eq hcs hsp h21 h22 h23 h24 h25 h26 h27 h28 (hs.trans (AtomSep.SimdRegs.eta_eq rb.simd).symm)
theorem sepList_pos_split {α : Type} (f : α → SepProp) (xs : List α) {i : Nat} (hi : i < xs.length) (v : α) :
    sepList f xs = (f (xs[i]'hi) ∗ sepList f (Pure.eraseAt xs i)) ∧
    (f v ∗ sepList f (Pure.eraseAt xs i)) = sepList f (xs.set i v) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero => simp [Pure.eraseAt]
    | succ j =>
      obtain ⟨h1, h2⟩ := ih (Nat.lt_of_succ_lt_succ hi)
      simp only [List.getElem_cons_succ, Pure.eraseAt_succ, List.set_cons_succ, sepList_cons]
      exact ⟨by rw [h1]; ac_rfl, by rw [← h2]; ac_rfl⟩

private def freeMetaPushFrameSep (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState) (physBudget slotsBudget : Nat) : SepProp :=
  let c := pl.atomAddr malloc_contextAtomId
  ptsToU64 c .full st.secret ∗ ptsToU32 (c + 0x08#64) .full (BitVec.ofNat 32 st.initDone) ∗ ptsToU32 (c + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  ptsTo (c + 0x18#64) .full (leBytes64 st.availMeta ++ leBytes64 (BitVec.ofNat 64 st.availMetaCount)) ∗
  ptsTo (c + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 st.availMetaAreas) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) ∗
  ptsToU64 (c + 0x38#64) .full st.metaAreaHead ∗ ptsToU64 (c + 0x40#64) .full st.metaAreaTail ∗ ptsToU64 (c + 0x48#64) .full st.availMetaAreaBrk ∗
  mallocCtxArraysSep c st ∗ ptsToU64 (c + 0x398#64) .full st.ctxBrk ∗ brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗ sepList (metaAreaSep st.secret) st.metaAreas ∗ physMem physBudget ∗ vaSlotsAt vg slotsBudget
private theorem allocMetaStateSep_eq_pushFrame {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState) (physBudget slotsBudget : Nat) :
    allocMetaStateSepAt vg pl st physBudget slotsBudget = (ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x10#64) .full (st.freeMetaRing.headD 0#64) ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗ freeMetaPushFrameSep vg pl st physBudget slotsBudget) := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  unfold allocMetaStateSepAt freeMetaPushFrameSep; rw [mallocCtxSep_eq_arrays, hmca]; dsimp only; sep_perm
private theorem freeMetaPushFrameSep_push {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState) (m : BitVec 64) (physBudget slotsBudget : Nat) :
    freeMetaPushFrameSep vg pl (Pure.pushFreeMetaState st m) physBudget slotsBudget = freeMetaPushFrameSep vg pl st physBudget slotsBudget := by
  unfold freeMetaPushFrameSep Pure.pushFreeMetaState; dsimp only
  rw [mallocCtxArraysSep_congr _ (st := st) (st' := { st with freeMetaRing := st.freeMetaRing ++ [m] }) rfl rfl rfl rfl rfl rfl]
attribute [irreducible] freeMetaPushFrameSep
private theorem groupMetaOnlySep_as_pairs (g : Pure.GroupDesc) (hm_lim : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT) :
    groupMetaOnlySep g = (ptsTo g.metaAddr .full (leBytes64 g.prevMeta ++ leBytes64 g.nextMeta) ∗
      ptsTo (g.metaAddr + 16#64) .full (leBytes64 g.groupAddr ++ (leBytes32 g.availMask ++ leBytes32 g.freedMask)) ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm16 : (g.metaAddr + 16#64).toNat = g.metaAddr.toNat + 16 := by rw [BitVec.toNat_add]; change (g.metaAddr.toNat + 16) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have hm24 : (g.metaAddr + 24#64).toNat = g.metaAddr.toNat + 24 := by rw [BitVec.toNat_add]; change (g.metaAddr.toNat + 24) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have hp32 : ptsTo (g.metaAddr + 24#64) .full (leBytes32 g.availMask ++ leBytes32 g.freedMask) =
      (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask) := by
    unfold ptsToU32
    rw [ptsTo_append (by simp), show (g.metaAddr + 24#64) + BitVec.ofNat 64 (leBytes32 g.availMask).length = g.metaAddr + 28#64 by simp [BitVec.add_assoc]]
  have hp16 : ptsTo (g.metaAddr + 16#64) .full (leBytes64 g.groupAddr ++ (leBytes32 g.availMask ++ leBytes32 g.freedMask)) =
      (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsTo (g.metaAddr + 24#64) .full (leBytes32 g.availMask ++ leBytes32 g.freedMask)) := by
    unfold ptsToU64
    rw [ptsTo_append (by simp), show (g.metaAddr + 16#64) + BitVec.ofNat 64 (leBytes64 g.groupAddr).length = g.metaAddr + 24#64 by simp [BitVec.add_assoc]]
  unfold groupMetaOnlySep; rw [ptsTo_pair64 g.metaAddr .full g.prevMeta g.nextMeta, hp16, hp32]; ac_rfl
private theorem collapse_meta_tail24 (m : BitVec 64) (hm_lim : m.toNat + 40 ≤ USER_VA_LIMIT) :
    (ptsTo (m + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ ptsToU64 (m + 32#64) .full 0#64) ⊢ |==> ptsToUninit (m + 16#64) 24 := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm16 : (m + 16#64).toNat = m.toNat + 16 := by rw [BitVec.toNat_add]; change (m.toNat + 16) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  refine Entails.trans (bupd_both_u (ptsTo_uninit_of_full (m + 16#64) _) (ptsTo_uninit_of_full (m + 32#64) (leBytes64 0#64))) (bupd_mono ?_)
  change (ptsToUninit (m + 16#64) 16 ∗ ptsToUninit (m + 32#64) 8) ⊢ _
  rw [show m + 32#64 = (m + 16#64) + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl, ← ptsToUninit_add (by omega)]; exact Entails.rfl
private theorem exists_mid_last {α : Type} (x : α) (xs : List α) : ∃ (mid : List α) (last : α), x :: xs = mid ++ [last] := by
  induction xs generalizing x with
  | nil => exact ⟨[], x, rfl⟩
  | cons y ys ih => obtain ⟨mid, last, h⟩ := ih y; exact ⟨x :: mid, last, by rw [h]; rfl⟩
private theorem sepList_freeMeta_mid_append (h : BitVec 64) (mid : List (BitVec 64)) (last m : BitVec 64) :
    ∀ (sfx : List (BitVec 64)) (k : Nat), k + sfx.length = mid.length →
      sepList (freeMetaNodeSep ((h :: (mid ++ [last])) ++ [m])) (sfx.zipIdx (k + 1)) = sepList (freeMetaNodeSep (h :: (mid ++ [last]))) (sfx.zipIdx (k + 1)) := by
  intro sfx; induction sfx with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro k hlen; rw [List.zipIdx_cons, sepList_cons, sepList_cons]
    have hne : (h :: (mid ++ [last])) ≠ [] := by simp
    have hk_lt : k + 1 < (h :: (mid ++ [last])).length := by simp at hlen ⊢; omega
    have hk_ne : (k + 1) + 1 ≠ (h :: (mid ++ [last])).length := by simp at hlen ⊢; omega
    have hnode : freeMetaNodeSep ((h :: (mid ++ [last])) ++ [m]) (x, k + 1) = freeMetaNodeSep (h :: (mid ++ [last])) (x, k + 1) := by
      simp only [freeMetaNodeSep, Pure.ringPrev_append_old hne hk_lt, Pure.ringNext_append_old hne hk_lt,
          Nat.add_one_ne_zero, ↓reduceIte, ite_eq_right_iff.mpr (fun h1 => absurd h1 hk_ne)]
    rw [hnode, show k + 1 + 1 = (k + 1) + 1 from rfl, ih (k + 1) (by simp at hlen; omega)]
private theorem freeMeta_append_ge2 (h : BitVec 64) (mid : List (BitVec 64)) (last m : BitVec 64) :
    let ring := h :: (mid ++ [last]); let ring' := ring ++ [m]
    (sepList (freeMetaNodeSep ring) ring.zipIdx =
      (ptsToU64 h .full last ∗ ptsToU64 (h + 8#64) .full (Pure.ringNext ring 0) ∗ ptsToUninit (h + 16#64) 24 ∗
       sepList (freeMetaNodeSep ring) (mid.zipIdx 1) ∗ ptsToU64 last .full (Pure.ringPrev ring (mid.length + 1)) ∗ ptsToU64 (last + 8#64) .full h ∗ ptsToUninit (last + 16#64) 24)) ∧
    ((ptsToU64 h .full m ∗ ptsToU64 (h + 8#64) .full (Pure.ringNext ring 0) ∗ ptsToUninit (h + 16#64) 24 ∗
      sepList (freeMetaNodeSep ring) (mid.zipIdx 1) ∗ ptsToU64 last .full (Pure.ringPrev ring (mid.length + 1)) ∗ ptsToU64 (last + 8#64) .full m ∗ ptsToUninit (last + 16#64) 24 ∗
      ptsToU64 m .full last ∗ ptsToU64 (m + 8#64) .full h ∗ ptsToUninit (m + 16#64) 24) = sepList (freeMetaNodeSep ring') ring'.zipIdx) := by
  intro ring ring'; have hne : ring ≠ [] := by simp [ring]
  have hz1 : ring.zipIdx = (h, 0) :: (mid.zipIdx 1 ++ [(last, mid.length + 1)]) := by dsimp only [ring]; rw [List.zipIdx_cons, List.zipIdx_append]; simp [Nat.add_comm]
  have hz2 : ring'.zipIdx = (h, 0) :: (mid.zipIdx 1 ++ [(last, mid.length + 1), (m, mid.length + 2)]) := by
    rw [show ring' = h :: (mid ++ [last, m]) by simp [ring', ring], List.zipIdx_cons, List.zipIdx_append]
    simp only [List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add]
    rw [show 1 + mid.length = mid.length + 1 by omega, show mid.length + 1 + 1 = mid.length + 2 by omega]
  have Happ : ((h :: mid) ++ [last])[mid.length + 1]? = some last := by rw [List.getElem?_append_right (by simp)]; simp
  have hp0 : Pure.ringPrev ring 0 = last := by
    change Pure.ringPrev (h :: (mid ++ [last])) 0 = last; unfold Pure.ringPrev
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_append, List.length_nil, Nat.zero_add]
    rw [show (mid.length + 1 + 1 - 1) % (mid.length + 1 + 1) = mid.length + 1 from Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD]
    change Option.getD (((h :: mid) ++ [last])[mid.length + 1]?) 0#64 = last; rw [Happ]; rfl
  have hn_last : Pure.ringNext ring (mid.length + 1) = h := by
    change Pure.ringNext (h :: (mid ++ [last])) (mid.length + 1) = h; unfold Pure.ringNext
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_append, List.length_nil, Nat.zero_add]
    rw [show (mid.length + 1 + 1) % (mid.length + 1 + 1) = 0 from Nat.mod_self _]; simp
  refine ⟨by rw [hz1, sepList_cons, sepList_append, sepList_cons, sepList_nil, sepConj_emp]; unfold freeMetaNodeSep; dsimp only; rw [hp0, hn_last]; simp only [sepConj_assoc], ?_⟩
  rw [hz2, sepList_cons, sepList_append, sepList_cons, sepList_cons, sepList_nil, sepConj_emp, sepList_freeMeta_mid_append h mid last m mid 0 (by simp)]
  unfold freeMetaNodeSep; dsimp only [ring', Nat.zero_add]
  rw [Pure.ringPrev_append_old hne (by simp [ring]), Pure.ringNext_append_old hne (by simp [ring]),
      Pure.ringPrev_append_old hne (by simp [ring]), Pure.ringNext_append_old hne (by simp [ring]),
      show mid.length + 2 = ring.length by simp [ring], Pure.ringPrev_append_new, Pure.ringNext_append_new]
  have hgd_last : ring.getD (ring.length - 1) 0#64 = last := by
    rw [List.getD_eq_getElem?_getD, show ring.length - 1 = mid.length + 1 by simp [ring]]
    change Option.getD (((h :: mid) ++ [last])[mid.length + 1]?) 0#64 = last; rw [Happ]; rfl
  simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add,
      show ¬(0 + 1 = ring.length) by simp [ring],
      show ¬(mid.length + 1 = 0) by omega, show ¬(ring.isEmpty = true) by simp [ring],
      hgd_last, show ring.getD 0 0#64 = h by simp [ring]]
  dsimp only [ring]; simp only [sepConj_assoc]
theorem meta_off16_32_align {m : BitVec 64} (hm_al : m.toNat % 8 = 0) (hm_lim : m.toNat + 40 ≤ USER_VA_LIMIT) :
    ((m + 16#64).toNat % 8 = 0 ∧ (m + 16#64).toNat + 16 ≤ 2 ^ 64) ∧ ((m + 32#64).toNat % 8 = 0 ∧ (m + 32#64).toNat + 8 ≤ 2 ^ 64) := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have h16 : (m + 16#64).toNat = m.toNat + 16 := by rw [BitVec.toNat_add]; change (m.toNat + 16) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have h32 : (m + 32#64).toNat = m.toNat + 32 := by rw [BitVec.toNat_add]; change (m.toNat + 32) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨⟨by rw [h16]; omega, by rw [h16]; omega⟩, ⟨by rw [h32]; omega, by rw [h32]; omega⟩⟩

/-- Cut-point `+0x224 .. +0x254` / `+0x418 .. +0x420` -> `+0x490`: zeroes `[m..m+40)` and appends `m` onto `freeMetaRing`. -/
theorem nontrivialFree_push_meta_224 {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {st : Pure.MallocngState} {g : Pure.GroupDesc}
    {physBudget slotsBudget : Nat} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl) (hcs : NontrivialFreeCalleeSaved rb0 rb)
    (hinv : Pure.MallocngStateInv st) (hinit1 : st.initDone = 1) (hm_ne : g.metaAddr ≠ 0#64)
    (hma : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hnot_free : g.metaAddr ∉ st.freeMetaRing) (hnot_grp : g.metaAddr ∉ st.groups.map Pure.GroupDesc.metaAddr)
    (hx19 : rb.x19 = g.metaAddr) (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId))
    (h_epilogue : ∀ rb1 : MachineRegs, NontrivialFreeCalleeSaved rb0 rb1 → rb1.x0 = rb.x0 → rb1.x1 = rb.x1 →
      let st' := Pure.pushFreeMetaState st g.metaAddr
      Pure.MallocngStateInv st' → st'.allocTable = st.allocTable → st'.metaAreas = st.metaAreas →
      (st'.groups.map Pure.GroupDesc.physBytes).sum = (st.groups.map Pure.GroupDesc.physBytes).sum →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x490#64)
        (ctx ∗ regsOwn rb1 ∗ allocMetaStateSepAt vg pl st' physBudget slotsBudget ∗ sepList (groupSepAt vg) st'.groups ∗ F) post) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x224#64)
      (ctx ∗ regsOwn rb ∗ groupMetaOnlySep g ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups ∗ F) post := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl; let ctxAddr := pl.atomAddr malloc_contextAtomId
  have ⟨ma0, hma0_mem, k0, hk0_lt, hma0_eq⟩ := hma; have hma0_wf := inv_metaAreas_wf hinv ma0 hma0_mem
  have hgeom := Pure.carvedSlot_geometry hma0_wf.2.1 hma0_wf.2.2.1 hma0_wf.2.2.2.1 (Nat.lt_of_lt_of_le hk0_lt hma0_wf.2.2.2.2)
  have hm_al : g.metaAddr.toNat % 8 = 0 := hma0_eq ▸ hgeom.2.2.1; have hm_lim : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT := hma0_eq ▸ hgeom.2.2.2.2
  obtain ⟨hm_b8, hm_b16, hm_8al, hm_8b8, _, _⟩ := metaAddr_off_bounds hm_al hm_lim
  obtain ⟨hm16_al, hm32_al⟩ := meta_off16_32_align hm_al hm_lim
  have hc10_al : (ctxAddr + 0x10#64).toNat % 8 = 0 ∧ (ctxAddr + 0x10#64).toNat + 8 ≤ 2 ^ 64 := by
    dsimp only [ctxAddr]; rw [← hmca]
    exact ⟨ctxAddr_off_align8 0x10 hpl.ctx_align hpl.ctx_bound (by decide) (by decide), ctxAddr_off_bound 0x10 8 hpl.ctx_bound (by decide)⟩
  obtain ⟨hinv', htbl', hphys'⟩ := Pure.pushFreeMeta_inv hinv hinit1 hm_ne hma hnot_free hnot_grp
  let st' := Pure.pushFreeMetaState st g.metaAddr
  have hfin : ∀ (rb1 : MachineRegs) (RNodes : SepProp), NontrivialFreeCalleeSaved rb0 rb1 → rb1.x0 = rb.x0 → rb1.x1 = rb.x1 →
      (ptsToU64 (ctxAddr + 0x10#64) .full (st'.freeMetaRing.headD 0#64) ∗ RNodes ∗ ptsToUninit (g.metaAddr + 16#64) 24 ⊢
        ptsToU64 (ctxAddr + 0x10#64) .full (st'.freeMetaRing.headD 0#64) ∗ sepList (freeMetaNodeSep st'.freeMetaRing) st'.freeMetaRing.zipIdx) →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x490#64)
        (ctx ∗ regsOwn rb1 ∗ ptsToU64 (ctxAddr + 0x10#64) .full (st'.freeMetaRing.headD 0#64) ∗ RNodes ∗
          (ptsTo (g.metaAddr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ ptsToU64 (g.metaAddr + 32#64) .full 0#64) ∗
          freeMetaPushFrameSep vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups ∗ F) post := by
    intro rb1 RNodes hcs1 hx0_1 hx1_1 hr_ent
    refine Reaches.bupd_left (Entails.trans (Q := (ptsTo (g.metaAddr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ ptsToU64 (g.metaAddr + 32#64) .full 0#64) ∗
        (ctx ∗ regsOwn rb1 ∗ ptsToU64 (ctxAddr + 0x10#64) .full (st'.freeMetaRing.headD 0#64) ∗ RNodes ∗ freeMetaPushFrameSep vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups ∗ F))
      (by sep_frame) (bupd_left_u (collapse_meta_tail24 g.metaAddr hm_lim))) ?_
    refine Reaches.mono_pre ?_ (h_epilogue rb1 hcs1 hx0_1 hx1_1 hinv' htbl' rfl hphys')
    rw [allocMetaStateSep_eq_pushFrame pl st' physBudget slotsBudget, freeMetaPushFrameSep_push]
    exact Entails.trans (by sep_frame : _ ⊢ (ptsToU64 (ctxAddr + 0x10#64) .full (st'.freeMetaRing.headD 0#64) ∗ RNodes ∗ ptsToUninit (g.metaAddr + 16#64) 24) ∗
      (ctx ∗ regsOwn rb1 ∗ freeMetaPushFrameSep vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st'.groups ∗ F))
      (Entails.trans (sepConj_mono hr_ent Entails.rfl) (by sep_frame))
  have hm_geom : ∀ x ∈ st.freeMetaRing, x ≠ 0#64 ∧ x.toNat % 8 = 0 ∧ x.toNat + 40 ≤ USER_VA_LIMIT := fun x hx => by
    rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmwf, _, hfwf, _⟩
    obtain ⟨hx_ne, mx, hmx, kx, hkx, rfl⟩ := hfwf x hx; have mw := hmwf mx hmx
    have g2 := Pure.carvedSlot_geometry mw.2.1 mw.2.2.1 mw.2.2.2.1 (Nat.lt_of_lt_of_le hkx mw.2.2.2.2); exact ⟨hx_ne, g2.2.2.1, g2.2.2.2.2⟩
  rw [groupMetaOnlySep_as_pairs g hm_lim, allocMetaStateSep_eq_pushFrame pl st physBudget slotsBudget,
      show rb = { etaRegs rb with x19 := g.metaAddr, x20 := Arm64.Obj.pageOf ctxAddr } by
        dsimp only [etaRegs, ctxAddr]; conv => lhs; rw [MachineRegs.eta_eq rb, hx19, hx20, AtomSep.SimdRegs.eta_eq rb.simd]]
  sym_step; rw [hpl.sym_malloc_context, hmca, add_pageOf_lo12Of]; sym_steps 4
  rcases hring : st.freeMetaRing with _ | ⟨h, tail⟩
  · sym_steps 4; rw [ptsTo_pair64 g.metaAddr .full g.metaAddr g.metaAddr]; refine reaches_with_regs_u ?_; intro rb1
    have hst'_r : st'.freeMetaRing = [g.metaAddr] := by simp [st', Pure.pushFreeMetaState, hring]
    refine Reaches.mono_pre (by rw [hst'_r]; dsimp only [List.headD]; sep_frame)
      (hfin rb1 (ptsToU64 g.metaAddr .full g.metaAddr ∗ ptsToU64 (g.metaAddr + 8#64) .full g.metaAddr) (cs_eta hcs) rfl rfl ?_)
    rw [hst'_r]; dsimp only [List.headD, List.zipIdx, sepList, freeMetaNodeSep]
    rw [show Pure.ringPrev [g.metaAddr] 0 = g.metaAddr by simp [Pure.ringPrev], show Pure.ringNext [g.metaAddr] 0 = g.metaAddr by simp [Pure.ringNext]]; sep_frame
  · obtain ⟨hh_ne, hh_al, hh_lim⟩ := hm_geom h (by rw [hring]; exact List.mem_cons_self)
    obtain ⟨hh_b8, _, hh_8al, hh_8b8, _, _⟩ := metaAddr_off_bounds hh_al hh_lim
    dsimp only [List.headD]; sym_branch hz2
    · exact absurd (eq_of_beq (by simpa using hz2)) hh_ne
    · rw [ptsTo_pair64 g.metaAddr .full 0#64 0#64]
      rcases tail with _ | ⟨m1, rest⟩
      · dsimp only [List.zipIdx, sepList, freeMetaNodeSep]
        rw [show Pure.ringPrev [h] 0 = h by simp [Pure.ringPrev], show Pure.ringNext [h] 0 = h by simp [Pure.ringNext]]
        sym_steps 7; refine reaches_with_regs_u ?_; intro rb1
        have hst'_r : st'.freeMetaRing = [h, g.metaAddr] := by simp [st', Pure.pushFreeMetaState, hring]
        refine Reaches.mono_pre (by rw [hst'_r]; dsimp only [List.headD]; sep_frame)
          (hfin rb1 (ptsToU64 h .full g.metaAddr ∗ ptsToU64 (h + 8#64) .full g.metaAddr ∗ ptsToUninit (h + 16#64) 24 ∗
              ptsToU64 g.metaAddr .full h ∗ ptsToU64 (g.metaAddr + 8#64) .full h) (cs_eta hcs) rfl rfl ?_)
        rw [hst'_r]; dsimp only [List.headD, List.zipIdx, sepList, freeMetaNodeSep]
        rw [show Pure.ringPrev [h, g.metaAddr] 0 = g.metaAddr by simp [Pure.ringPrev], show Pure.ringNext [h, g.metaAddr] 0 = g.metaAddr by simp [Pure.ringNext],
            show Pure.ringPrev [h, g.metaAddr] 1 = h by simp [Pure.ringPrev], show Pure.ringNext [h, g.metaAddr] 1 = h by simp [Pure.ringNext]]; sep_frame
      · obtain ⟨mid, last, hml⟩ := exists_mid_last m1 rest; rw [hml]
        obtain ⟨_, hl_al, hl_lim⟩ := hm_geom last (by rw [hring, hml]; simp)
        obtain ⟨_, _, hl_8al, hl_8b8, _, _⟩ := metaAddr_off_bounds hl_al hl_lim
        obtain ⟨hpre_ge2, hpost_ge2⟩ := freeMeta_append_ge2 h mid last g.metaAddr
        rw [hpre_ge2]; sym_steps 7; refine reaches_with_regs_u ?_; intro rb1
        have hst'_r : st'.freeMetaRing = (h :: (mid ++ [last])) ++ [g.metaAddr] := by simp [st', Pure.pushFreeMetaState, hring, hml]
        refine Reaches.mono_pre (by rw [hst'_r]; dsimp only [List.cons_append, List.headD]; sep_frame)
          (hfin rb1 (ptsToU64 h .full g.metaAddr ∗ ptsToU64 (h + 8#64) .full (Pure.ringNext (h :: (mid ++ [last])) 0) ∗ ptsToUninit (h + 16#64) 24 ∗
              sepList (freeMetaNodeSep (h :: (mid ++ [last]))) (mid.zipIdx 1) ∗
              ptsToU64 last .full (Pure.ringPrev (h :: (mid ++ [last])) (mid.length + 1)) ∗ ptsToU64 (last + 8#64) .full g.metaAddr ∗ ptsToUninit (last + 16#64) 24 ∗
              ptsToU64 g.metaAddr .full last ∗ ptsToU64 (g.metaAddr + 8#64) .full h) (cs_eta hcs) rfl rfl ?_)
        rw [hst'_r, ← hpost_ge2]; dsimp only [List.cons_append, List.headD]; sep_frame

/-! ## 3. Mmap-Group Spatial Collapse & `unmap_seq` Counter Update (`+0x1e0 .. +0x220`, `+0x2dc .. +0x300`) -/
private def unmapSeqFrameSep (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState) (physBudget slotsBudget : Nat) : SepProp :=
  let c := pl.atomAddr malloc_contextAtom.id
  mallocCtxHeadSep c st ∗ ptsToU32 (c + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗ mallocCtxMidSep c st ∗
  mallocCtxActiveSep c st ∗ mallocCtxUsageSep c st ∗ mallocCtxBouncesSep c st ∗ mallocCtxTailSepAt vg c st physBudget slotsBudget
private theorem allocMetaStateSep_eq_unmapSeq {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState) (physBudget slotsBudget : Nat) :
    allocMetaStateSepAt vg pl st physBudget slotsBudget = (mallocCtxUnmapSep (pl.atomAddr malloc_contextAtom.id) st ∗
      ptsTo (pl.atomAddr malloc_contextAtom.id + 0x390#64) .full [st.seq] ∗ unmapSeqFrameSep vg pl st physBudget slotsBudget) := by
  rw [allocMetaStateSep_eq_slotFields]; unfold unmapSeqFrameSep; dsimp only
  generalize pl.atomAddr malloc_contextAtom.id = c; ac_rfl
private theorem unmapSeqFrameSep_congr {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState)
    (us' : List (BitVec 8)) (seq' : BitVec 8) (physBudget slotsBudget : Nat) :
    unmapSeqFrameSep vg pl { st with unmapSeq := us', seq := seq' } physBudget slotsBudget = unmapSeqFrameSep vg pl st physBudget slotsBudget := by
  let st' : Pure.MallocngState := { st with unmapSeq := us', seq := seq' }; unfold unmapSeqFrameSep; dsimp only
  rw [mallocCtxHeadSep_congr _ (st := st') (st' := st) rfl rfl, mallocCtxMidSep_congr _ (st := st') (st' := st) rfl rfl rfl rfl rfl rfl rfl rfl,
      mallocCtxActiveSep_congr _ (st := st') (st' := st) rfl rfl, mallocCtxUsageSep_congr _ (st := st') (st' := st) rfl,
      mallocCtxBouncesSep_congr _ (st := st') (st' := st) rfl, mallocCtxTailSep_congr _ (st := st') (st' := st) rfl rfl rfl rfl rfl rfl rfl rfl]
attribute [irreducible] unmapSeqFrameSep
private theorem mallocCtxUnmapSep_set (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    {idx : Nat} (hidx : idx < 32) (hlen : st.unmapSeq.length = 32) (v : BitVec 8) :
    (ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + idx)) .full [v] ∗ mallocCtxUnmapRestSep ctxAddr st idx) =
      mallocCtxUnmapSep ctxAddr { st with unmapSeq := st.unmapSeq.set idx v } := by
  let st' : Pure.MallocngState := { st with unmapSeq := st.unmapSeq.set idx v }
  have hi_u : idx < st.unmapSeq.length := by omega
  rw [mallocCtxUnmapSep_extract ctxAddr st' hidx, show st'.unmapSeq.getD idx 0#8 = v by simp [st', List.getD_eq_getElem?_getD, List.getElem?_set_self hi_u]]
  congr 1; unfold mallocCtxUnmapRestSep
  have hcongr : ∀ l : List Nat, idx ∉ l →
      sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full [st.unmapSeq.getD i 0#8]) l =
      sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full [st'.unmapSeq.getD i 0#8]) l := by
    intro l hnot; induction l with
    | nil => rfl
    | cons x xs ih =>
      have hne : idx ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
      simp only [sepList_cons, show st'.unmapSeq.getD x 0#8 = st.unmapSeq.getD x 0#8 by simp [st', List.getD_eq_getElem?_getD, List.getElem?_set_ne hne],
        ih (fun hm => hnot (List.mem_cons_of_mem x hm))]
  refine hcongr _ fun hmem => ?_
  rcases List.mem_append.mp hmem with ht | hd <;> (obtain ⟨j, hj, heq⟩ := List.getElem_of_mem ‹_›; simp at hj heq; omega)
theorem packMetaFlags_mask_hi52 (lastIdx : Nat) (freeable : Bool) (sc mapPages : Nat) (hmp : mapPages * 4096 < 2 ^ 64) :
    Pure.packMetaFlags lastIdx freeable sc mapPages &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (mapPages * 4096) := by
  have hl : ∀ i : Fin 32, BitVec.ofNat 64 i.val &&& 0xfffffffffffff000#64 = 0#64 := by decide
  have hf : ∀ b : Bool, (if b then 0x20#64 else 0#64) &&& 0xfffffffffffff000#64 = 0#64 := by decide
  have hs : ∀ s : Fin 64, (BitVec.ofNat 64 s.val <<< 6) &&& 0xfffffffffffff000#64 = 0#64 := by decide
  have hhi : ∀ x : BitVec 64, (x <<< 12) &&& 0xfffffffffffff000#64 = x <<< 12 := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases h12 : i < 12
    · simp [hi, h12]
    · simp [hi, h12, (show ∀ k : Fin 64, ¬(k.val < 12) → (0xfffffffffffff000#64).getLsbD k.val = true by decide) ⟨i, hi⟩ h12]
  unfold Pure.packMetaFlags; rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, BitVec.and_or_distrib_right,
    hl ⟨lastIdx % 32, Nat.mod_lt _ (by decide)⟩, hf freeable, hs ⟨sc % 64, Nat.mod_lt _ (by decide)⟩, hhi]; simp only [BitVec.zero_or]
  have hmp1 : mapPages < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, show 2 ^ 12 = 4096 by decide,
    Nat.mod_eq_of_lt hmp1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmp]
private theorem sc_sub7_cases {sc : Nat} (hsc : sc < 48 ∨ sc = Pure.MMAP_SC) :
    (BitVec.truncate 32 (BitVec.ofNat 64 sc) - BitVec.truncate 32 7#64 ≤ BitVec.truncate 32 0x1f#64 ∧
      7 ≤ sc ∧ sc < 39 ∧ BitVec.truncate 32 (BitVec.ofNat 64 sc) - BitVec.truncate 32 7#64 = BitVec.ofNat 32 (sc - 7)) ∨
    (¬(BitVec.truncate 32 (BitVec.ofNat 64 sc) - BitVec.truncate 32 7#64 ≤ BitVec.truncate 32 0x1f#64) ∧ (sc < 7 ∨ 39 ≤ sc)) := by
  rcases hsc with h48 | rfl
  · exact (show ∀ k : Fin 48, (BitVec.truncate 32 (BitVec.ofNat 64 k.val) - BitVec.truncate 32 7#64 ≤ BitVec.truncate 32 0x1f#64 ∧ 7 ≤ k.val ∧ k.val < 39 ∧
      BitVec.truncate 32 (BitVec.ofNat 64 k.val) - BitVec.truncate 32 7#64 = BitVec.ofNat 32 (k.val - 7)) ∨
      (¬(BitVec.truncate 32 (BitVec.ofNat 64 k.val) - BitVec.truncate 32 7#64 ≤ BitVec.truncate 32 0x1f#64) ∧ (k.val < 7 ∨ 39 ≤ k.val)) by decide) ⟨sc, h48⟩
  · exact Or.inr ⟨by decide, Or.inr (by decide)⟩
private theorem step_zero_unmap_seq_2e8 {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 : MachineRegs} {st : Pure.MallocngState} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl) :
    ∀ (rem idx : Nat), idx + rem = 32 → 1 ≤ rem → ∀ (F : SepProp) (rb : MachineRegs), NontrivialFreeCalleeSaved rb0 rb →
      rb.x1 = pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + idx) → rb.x2 = pl.atomAddr malloc_contextAtom.id + 0x370#64 →
      (∀ rb' : MachineRegs, NontrivialFreeCalleeSaved rb0 rb' → rb'.x0 = rb.x0 → rb'.x19 = rb.x19 → rb'.x20 = rb.x20 →
        Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x2f4#64)
          (ctx ∗ regsOwn rb' ∗ sepList (fun j => ptsTo (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + j)) .full [0#8]) (List.range' idx rem) ∗ F) post) →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x2e8#64)
        (ctx ∗ regsOwn rb ∗ sepList (fun j => ptsTo (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + j)) .full [st.unmapSeq.getD j 0#8]) (List.range' idx rem) ∗ F) post := by
  intro rem; induction rem with
  | zero => intro _ _ h0; omega
  | succ r ih =>
    intro idx hsum _ F rb hcs hx1 hx2 hcont; let ctxAddr := pl.atomAddr malloc_contextAtom.id
    have h1_bnd : (ctxAddr + BitVec.ofNat 64 (0x350 + idx)).toNat + 1 ≤ 2 ^ 64 :=
      ctxAddr_off_bound (0x350 + idx) 1 hpl.ctx_bound (by omega)
    rw [show rb = { etaRegs rb with x1 := ctxAddr + BitVec.ofNat 64 (0x350 + idx), x2 := ctxAddr + 0x370#64 } by
      dsimp only [etaRegs, ctxAddr]; conv => lhs; rw [MachineRegs.eta_eq rb, hx1, hx2, AtomSep.SimdRegs.eta_eq rb.simd]]
    cases r with
    | zero =>
      have hidx31 : idx = 31 := by omega
      subst hidx31; dsimp only [List.range', sepList, ctxAddr] at h1_bnd hcont ⊢; sym_steps 3
      refine reaches_with_regs_u ?_; intro rb1
      exact Reaches.mono_pre (by sep_frame) (hcont rb1 (cs_eta hcs) rfl rfl rfl)
    | succ r' =>
      rw [List.range'_succ, sepList_cons] at hcont ⊢; dsimp only [ctxAddr] at h1_bnd; sym_steps 2
      rw [show (0x350 + idx + 1 : Nat) = 0x350 + (idx + 1) by omega]
      have hc_bnd := hpl.ctx_bound; have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
      have h370_lt : (pl.atomAddr malloc_contextAtom.id).toNat + 0x370 < 2 ^ 64 := by omega
      have hne_addr : pl.atomAddr malloc_contextAtom.id + 0x370#64 ≠ pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + (idx + 1)) := fun heq => by
        have ht1 : (pl.atomAddr malloc_contextAtom.id + 0x370#64).toNat = (pl.atomAddr malloc_contextAtom.id).toNat + 0x370 := by
          rw [BitVec.toNat_add]; change ((pl.atomAddr malloc_contextAtom.id).toNat + 0x370) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt h370_lt
        have ht2 : (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + (idx + 1))).toNat = (pl.atomAddr malloc_contextAtom.id).toNat + (0x350 + (idx + 1)) := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have ht := congrArg BitVec.toNat heq; omega
      sym_branch hbr
      · refine reaches_with_regs_u ?_; intro rb1
        refine Reaches.mono_pre (by sep_frame) (ih (idx + 1) (by omega) (by omega)
          (ptsTo (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x350 + idx)) .full [0#8] ∗ F) rb1 (cs_eta hcs) rfl rfl ?_)
        intro rb' hcs' hx0 hx19 hx20; exact Reaches.mono_pre (by sep_frame) (hcont rb' hcs' hx0 hx19 hx20)
      · exact absurd (bne_eq_false_iff_eq.mp hbr) hne_addr

/-- Cut-point `+0x1e0 .. +0x220` (+ `+0x2dc .. +0x300` `unmap_seq` wraparound reset) -> `+0x224`:
    updates `ctx.seq` and `ctx.unmap_seq`, collapses the `mmap` group, and chains to `nontrivialFree_push_meta_224`. -/
theorem nontrivialFree_mmap_collapse_1e0 {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {st1 : Pure.MallocngState} {g : Pure.GroupDesc}
    {physBudget slotsBudget : Nat} {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl) (hcs : NontrivialFreeCalleeSaved rb0 rb)
    (hinv1 : Pure.MallocngStateInv st1) (hinit1 : st1.initDone = 1)
    (hm_ne : g.metaAddr ≠ 0#64) (hma : ∃ ma ∈ st1.metaAreas, ∃ k < ma.carvedSlots, g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hnot_free : g.metaAddr ∉ st1.freeMetaRing) (hnot_grp : g.metaAddr ∉ st1.groups.map Pure.GroupDesc.metaAddr)
    (hmap : 0 < g.mapPages) (hfit : 16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096) (h4 : 4 ≤ g.stride)
    (hg_ne : g.groupAddr ≠ 0#64) (hg_al : g.groupAddr.toNat % 4096 = 0) (hg_lim : g.groupAddr.toNat + g.mapPages * 4096 ≤ USER_VA_LIMIT)
    (hsl_len : g.slots.length = g.lastIdx + 1) (hfree : ∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3)
    (hsc_cases : g.sc < 48 ∨ g.sc = Pure.MMAP_SC) (hx19 : rb.x19 = g.metaAddr) (hx0 : rb.x0 = BitVec.ofNat 64 g.sc)
    (h_epilogue : ∀ (rb1 : MachineRegs) (st' : Pure.MallocngState), NontrivialFreeCalleeSaved rb0 rb1 →
      Pure.MallocngStateInv st' → st'.allocTable = st1.allocTable → st'.metaAreas = st1.metaAreas →
      st'.groups = st1.groups → st'.freeMetaRing = st1.freeMetaRing ++ [g.metaAddr] →
      st'.nextGroupId = st1.nextGroupId → st'.availMetaCount = st1.availMetaCount →
      (∀ k, Pure.PoolStructInvWithInFlight st1 (k + 1) → Pure.PoolStructInvWithInFlight st' k) →
      (st'.groups.map Pure.GroupDesc.physBytes).sum = (st1.groups.map Pure.GroupDesc.physBytes).sum →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x490#64)
        (ctx ∗ regsOwn rb1 ∗ nontrivialFreeUnmapPayloadAt vg g.mapPages rb1.x0 rb1.x1 ∗
          allocMetaStateSepAt vg pl st' physBudget slotsBudget ∗ sepList (groupSepAt vg) st'.groups ∗ F) post) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x1e0#64)
      (ctx ∗ regsOwn rb ∗ groupSepAt vg g ∗ allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗ sepList (groupSepAt vg) st1.groups ∗ F) post := by
  let ctxAddr := pl.atomAddr malloc_contextAtom.id; have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have h390_bnd : (ctxAddr + 0x390#64).toNat + 1 ≤ 2 ^ 64 := ctxAddr_off_bound 0x390 1 hpl.ctx_bound (by omega)
  have ⟨ma0, hma0_mem, k0, hk0_lt, hma0_eq⟩ := hma; have hma0_wf := inv_metaAreas_wf hinv1 ma0 hma0_mem
  have hgeom := Pure.carvedSlot_geometry hma0_wf.2.1 hma0_wf.2.2.1 hma0_wf.2.2.2.1 (Nat.lt_of_lt_of_le hk0_lt hma0_wf.2.2.2.2)
  obtain ⟨⟨hm16_al1, _⟩, hm32_al⟩ := meta_off16_32_align (hma0_eq ▸ hgeom.2.2.1) (hma0_eq ▸ hgeom.2.2.2.2)
  have hm16_al8 : (g.metaAddr + 16#64).toNat % 8 = 0 ∧ (g.metaAddr + 16#64).toNat + 8 ≤ 2 ^ 64 := ⟨hm16_al1, by omega⟩
  refine Reaches.bupd_left (Entails.trans (Q := groupSepAt vg g ∗ (ctx ∗ regsOwn rb ∗
      allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗ sepList (groupSepAt vg) st1.groups ∗ F))
    (by sep_frame) (bupd_left_u (collapseAllFreeMmapGroup_sep g hmap hfit h4 (by omega) hsl_len hfree))) ?_
  have h_from_1fc : ∀ (rb2 : MachineRegs) (us2 : List (BitVec 8)) (seq2 : BitVec 8),
      us2.length = 32 → NontrivialFreeCalleeSaved rb0 rb2 →
      rb2.x19 = g.metaAddr → rb2.x20 = Arm64.Obj.pageOf ctxAddr → rb2.x0 = BitVec.ofNat 64 g.sc →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x1fc#64)
        (ctx ∗ regsOwn rb2 ∗ groupMetaOnlySep g ∗ ptsToUninit g.groupAddr (g.mapPages * 4096) ∗ anonRange g.groupAddr (g.mapPages * 4096) ∗ vmaTokenAt vg g.groupAddr (g.mapPages * 4096) ∗
          mallocCtxUnmapSep ctxAddr { st1 with unmapSeq := us2, seq := seq2 } ∗ ptsTo (ctxAddr + 0x390#64) .full [seq2] ∗
          unmapSeqFrameSep vg pl st1 physBudget slotsBudget ∗ sepList (groupSepAt vg) st1.groups ∗ F) post := by
    intro rb2 us2 seq2 hus2 hcs2 hx19_2 hx20_2 hx0_2
    let st2 : Pure.MallocngState := { st1 with unmapSeq := us2, seq := seq2 }
    have h_from_218 : ∀ (rb3 : MachineRegs) (us3 : List (BitVec 8)),
        us3.length = 32 → NontrivialFreeCalleeSaved rb0 rb3 → rb3.x19 = g.metaAddr → rb3.x20 = Arm64.Obj.pageOf ctxAddr →
        Reaches onExit (pl.atomAddr nontrivial_freeAtom.id + 0x218#64)
          (ctx ∗ regsOwn rb3 ∗ groupMetaOnlySep g ∗ ptsToUninit g.groupAddr (g.mapPages * 4096) ∗ anonRange g.groupAddr (g.mapPages * 4096) ∗ vmaTokenAt vg g.groupAddr (g.mapPages * 4096) ∗
            mallocCtxUnmapSep ctxAddr { st1 with unmapSeq := us3, seq := seq2 } ∗ ptsTo (ctxAddr + 0x390#64) .full [seq2] ∗
            unmapSeqFrameSep vg pl st1 physBudget slotsBudget ∗ sepList (groupSepAt vg) st1.groups ∗ F) post := by
      intro rb3 us3 hus3 hcs3 hx19_3 hx20_3
      let st3 : Pure.MallocngState := { st1 with unmapSeq := us3, seq := seq2 }
      obtain ⟨hinv3, htbl3, hphys3⟩ := Pure.updateFreeCounters_inv hinv1 hinv1.2.2.2.2.1 hus3 (seq' := seq2)
      rw [show rb3 = { etaRegs rb3 with x19 := g.metaAddr, x20 := Arm64.Obj.pageOf ctxAddr } by
        dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb3, hx19_3, hx20_3, AtomSep.SimdRegs.eta_eq rb3.simd]]
      unfold groupMetaOnlySep; sym_steps 3; rw [packMetaFlags_mask_hi52 g.lastIdx g.freeable g.sc g.mapPages (by omega)]
      refine reaches_with_regs_u ?_; intro rb4
      refine Reaches.mono_pre ?_ (nontrivialFree_push_meta_224 (F := nontrivialFreeUnmapPayloadAt vg g.mapPages rb4.x0 rb4.x1 ∗ F)
        (rb := rb4) (st := st3) hpl hcode (cs_eta hcs3) hinv3 hinit1 hm_ne hma hnot_free hnot_grp rfl rfl
        fun rb5 hcs5 hx0_5 hx1_5 hinv5 htbl5 hma5 hphys5 =>
          Reaches.mono_pre (by rw [← hx0_5, ← hx1_5]; sep_frame)
            (h_epilogue rb5 _ hcs5 hinv5 (htbl5.trans htbl3) hma5 rfl rfl rfl rfl
              (fun k hp1 => (Pure.PoolStructInvWithInFlight_returnFreeMeta g.metaAddr
                (Pure.PoolStructInvWithInFlight_of_aux_eq (st' := st3) hp1 rfl rfl rfl rfl rfl rfl).1).1)
              (hphys5.trans hphys3)))
      rw [allocMetaStateSep_eq_unmapSeq pl st3, unmapSeqFrameSep_congr pl st1 us3 seq2]; dsimp only [st3, rb4, etaRegs, ctxAddr]
      have hpay : (ptsToUninit g.groupAddr (g.mapPages * 4096) ∗ anonRange g.groupAddr (g.mapPages * 4096) ∗ vmaTokenAt vg g.groupAddr (g.mapPages * 4096)) ⊢
          nontrivialFreeUnmapPayloadAt vg g.mapPages g.groupAddr (BitVec.ofNat 64 (g.mapPages * 4096)) := by
        unfold nontrivialFreeUnmapPayloadAt; rw [beq_eq_false_iff_ne.mpr (by omega : g.mapPages ≠ 0)]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact pure_sepConj_intro_left ⟨trivial, hg_ne, hg_al, hg_lim, by omega⟩ Entails.rfl
      unfold groupMetaOnlySep
      exact Entails.trans (Q := (ptsToUninit g.groupAddr (g.mapPages * 4096) ∗ anonRange g.groupAddr (g.mapPages * 4096) ∗ vmaTokenAt vg g.groupAddr (g.mapPages * 4096)) ∗
          (ctx ∗ regsOwn rb4 ∗ (ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
            ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
            ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) ∗
            (mallocCtxUnmapSep (pl.atomAddr malloc_contextAtom.id) { st1 with unmapSeq := us3, seq := seq2 } ∗
              ptsTo (pl.atomAddr malloc_contextAtom.id + 0x390#64) .full [seq2] ∗ unmapSeqFrameSep vg pl st1 physBudget slotsBudget) ∗ sepList (groupSepAt vg) st1.groups ∗ F))
        (by dsimp only [rb4, etaRegs, ctxAddr]; sep_frame) (Entails.trans (sepConj_mono hpay Entails.rfl) (by dsimp only [rb4, etaRegs, ctxAddr]; sep_frame))
    rw [show rb2 = { etaRegs rb2 with x0 := BitVec.ofNat 64 g.sc, x19 := g.metaAddr, x20 := Arm64.Obj.pageOf ctxAddr } by
      dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb2, hx0_2, hx19_2, hx20_2, AtomSep.SimdRegs.eta_eq rb2.simd]]
    sym_steps 2
    rcases sc_sub7_cases hsc_cases with ⟨hle, _, _, hsub_eq⟩ | ⟨hnule, _⟩
    · sym_branch hhi_br
      · have hnot : ¬(BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - BitVec.truncate 32 7#64 ≤ BitVec.truncate 32 0x1f#64) := by simpa using hhi_br
        exact absurd hle hnot
      · have hidx_lt : g.sc - 7 < 32 := by omega
        have hadj350 : (ctxAddr + BitVec.ofNat 64 (g.sc - 7)) + 0x350#64 = ctxAddr + BitVec.ofNat 64 (0x350 + (g.sc - 7)) := by
          rw [BitVec.add_assoc, (by decide : ∀ m : Fin 32, BitVec.ofNat 64 m.val + 0x350#64 = BitVec.ofNat 64 (0x350 + m.val)) ⟨g.sc - 7, hidx_lt⟩]
        have hb350 : ((ctxAddr + BitVec.ofNat 64 (g.sc - 7)) + 0x350#64).toNat + 1 ≤ 2 ^ 64 := by
          rw [hadj350]; exact ctxAddr_off_bound (0x350 + (g.sc - 7)) 1 hpl.ctx_bound (by omega)
        rw [mallocCtxUnmapSep_extract ctxAddr st2 hidx_lt, ← hadj350]; sym_step; rw [hpl.sym_malloc_context, add_pageOf_lo12Of]; sym_step
        rw [show BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - BitVec.truncate 32 7#64) = BitVec.ofNat 64 (g.sc - 7) by
          rw [hsub_eq]; exact (show ∀ k : Fin 32, BitVec.signExtend 64 (BitVec.ofNat 32 k.val) = BitVec.ofNat 64 k.val by decide) ⟨g.sc - 7, hidx_lt⟩]
        generalize hptr3_eq : ctxAddr + BitVec.ofNat 64 (g.sc - 7) = ptr3 at hb350 ⊢
        sym_steps 2; rw [← hptr3_eq, hadj350, show BitVec.truncate 8 (BitVec.zeroExtend 64 seq2) = seq2 by simp]; refine reaches_with_regs_u ?_; intro rb3
        refine Reaches.mono_pre ?_ (h_from_218 rb3 (us2.set (g.sc - 7) seq2) (by simp [hus2]) (cs_eta hcs2) rfl rfl)
        have hset := mallocCtxUnmapSep_set ctxAddr st2 hidx_lt hus2 seq2; dsimp only [st2] at hset ⊢; rw [← hset]; sep_frame
    · sym_branch hhi_br
      · refine reaches_with_regs_u ?_; intro rb3
        exact Reaches.mono_pre (by sep_frame) (h_from_218 rb3 us2 hus2 (cs_eta hcs2) rfl rfl)
      · exact absurd (by simpa using hhi_br) hnule
  rw [allocMetaStateSep_eq_unmapSeq pl st1 physBudget slotsBudget,
      show rb = { etaRegs rb with x0 := BitVec.ofNat 64 g.sc, x19 := g.metaAddr } by
        dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx0, hx19, AtomSep.SimdRegs.eta_eq rb.simd]]
  sym_step; rw [hpl.sym_malloc_context]; sym_step; rw [hpl.sym_malloc_context, add_pageOf_lo12Of]; sym_steps 2
  sym_branch hseq_ff
  · sym_steps 3; rw [add_pageOf_lo12Of, show pl.resolveTarget (TargetRef.sym "__malloc_context" false) 848 = ctxAddr + BitVec.ofNat 64 (0x350 + 0) by
      simp [LinkPlacement.resolveTarget, hpl.sym_malloc_context, ctxAddr]]
    unfold mallocCtxUnmapSep; rw [show List.range 32 = List.range' 0 32 by decide]
    let F_zero : SepProp := groupMetaOnlySep g ∗ ptsToUninit g.groupAddr (g.mapPages * 4096) ∗ anonRange g.groupAddr (g.mapPages * 4096) ∗ vmaTokenAt vg g.groupAddr (g.mapPages * 4096) ∗
      ptsTo (ctxAddr + 0x390#64) .full [st1.seq] ∗ unmapSeqFrameSep vg pl st1 physBudget slotsBudget ∗ sepList (groupSepAt vg) st1.groups ∗ F
    refine reaches_with_regs_u ?_; intro rb_z0
    refine Reaches.mono_pre (by dsimp only [F_zero]; sep_frame)
      (step_zero_unmap_seq_2e8 (st := st1) hpl hcode 32 0 rfl (by decide) F_zero rb_z0 (cs_eta hcs) rfl rfl
        fun rb_z1 hcs_z1 hx0_z hx19_z hx20_z => ?_)
    have hx20_z' : rb_z1.x20 = Arm64.Obj.pageOf ctxAddr := hx20_z
    rw [show rb_z1 = { etaRegs rb_z1 with x0 := BitVec.ofNat 64 g.sc, x19 := g.metaAddr, x20 := Arm64.Obj.pageOf ctxAddr } by
      dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb_z1, hx0_z, hx19_z, hx20_z', AtomSep.SimdRegs.eta_eq rb_z1.simd]]
    dsimp only [F_zero]; sym_step; rw [hpl.sym_malloc_context, add_pageOf_lo12Of]; sym_steps 3
    rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 from rfl]; refine reaches_with_regs_u ?_; intro rb_z2
    refine Reaches.mono_pre ?_ (h_from_1fc rb_z2 (List.replicate 32 0#8) 1#8 (by simp) (cs_eta hcs_z1) rfl rfl rfl)
    unfold mallocCtxUnmapSep; dsimp only; rw [show List.range 32 = List.range' 0 32 by decide]
    have hg : ∀ i, (List.replicate 32 0#8).getD i 0#8 = 0#8 := fun i => by
      by_cases h : i < 32
      · exact (show ∀ k : Fin 32, (List.replicate 32 0#8).getD k.val 0#8 = 0#8 by decide) ⟨i, h⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    simp only [hg]; sep_frame
  · sym_steps 2
    rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 st1.seq + BitVec.truncate 32 1#64)) = st1.seq + 1#8 by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]]
    refine reaches_with_regs_u ?_; intro rb2
    exact Reaches.mono_pre (by unfold mallocCtxUnmapSep; sep_frame) (h_from_1fc rb2 st1.unmapSeq (st1.seq + 1#8) hinv1.2.2.2.2.2.1 (cs_eta hcs) rfl rfl rfl)

end VerifiedLibraries.Mallocng
end
