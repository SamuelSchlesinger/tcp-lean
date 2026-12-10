/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Mallocng.Proofs.Pure.Constants
public import VerifiedLibraries.Mallocng.Proofs.Pure.SizeClass
public import VerifiedLibraries.Mallocng.Proofs.Pure.Enframe
public import VerifiedLibraries.Mallocng.Proofs.Pure.Model
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocMetaPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask
public import VerifiedLibraries.Mallocng.Proofs.Pure.GroupInsertPure

/-!
# Pure `free` & `nontrivial_free` Transitions (`VerifiedLibraries.Mallocng.Proofs.Pure.FreePure`)

Pure ghost-token lookup, circular-ring append/erase arithmetic, vacated-slot intermediate state,
and `MallocngStateInv` preservation across `__libc_free` and recursive `nontrivial_free`.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Ghost Block-Token Lookup (`lookupUserAlloc`) & Vacated-Slot Invariant -/

private theorem findSome_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {v : β}, l.findSome? f = some v → ∃ x ∈ l, f x = some v
  | [], _, h => nomatch h
  | x :: xs, v, h => by
    simp only [List.findSome?_cons] at h
    cases hfx : f x with
    | some w => rw [hfx] at h; injection h with hw; subst hw; exact ⟨x, List.mem_cons_self .., hfx⟩
    | none =>
      rw [hfx] at h
      obtain ⟨y, hy, hfy⟩ := findSome_some_mem h
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

private theorem groupAllocHit_some_elim {g : GroupDesc} {allocId : Nat} {bs : List (BitVec 8)}
    (hhit : groupAllocHit g allocId = some bs) :
    ∃ (idx : Nat) (hidx : idx < g.slots.length) (req off : Nat),
      g.slots[idx]'hidx = .userAlloc allocId req off ∧
      bs = encodeBlockInfo {
        ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * off), reqSize := req,
        groupId := g.groupId, slotIdx := idx, offUnits := off, sc := g.sc, mapPages := g.mapPages } := by
  obtain ⟨⟨sl, k⟩, hmem, hfk⟩ := findSome_some_mem hhit
  rw [List.mem_zipIdx_iff_getElem?] at hmem
  obtain ⟨hk', hsl_eq⟩ := List.getElem?_eq_some_iff.mp (by simpa using hmem)
  dsimp only at hfk
  cases hsl : g.slots[k]'hk' with
  | free _ => rw [hsl] at hsl_eq; subst hsl_eq; nomatch hfk
  | nestedGroup _ _ _ => rw [hsl] at hsl_eq; subst hsl_eq; nomatch hfk
  | userAlloc aid req off =>
    rw [hsl] at hsl_eq; subst hsl_eq
    by_cases heq : aid == allocId
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hfk
      cases eq_of_beq heq
      exact ⟨k, hk', req, off, hsl, hfk.symm⟩
    · simp [heq] at hfk

private theorem decodeBlockInfo_ptr_req (b : BlockInfo) :
    (decodeBlockInfo (encodeBlockInfo b)).ptr = b.ptr ∧
    (decodeBlockInfo (encodeBlockInfo b)).reqSize = b.reqSize % (2 ^ 64) := by
  have hp : (Arm64.word64OfBytesLE (encodeBlockInfo b) 0) = b.ptr := by
    unfold encodeBlockInfo
    simp only [List.append_assoc]
    change Arm64.word64OfBytesLE (Arm64.leBytes64 b.ptr) 0 = b.ptr
    exact AtomSep.Pure.word64OfBytesLE_leBytes64 b.ptr
  have hr : (Arm64.word64OfBytesLE (encodeBlockInfo b) 8) = BitVec.ofNat 64 b.reqSize := by
    unfold encodeBlockInfo
    simp only [List.append_assoc]
    change Arm64.word64OfBytesLE (Arm64.leBytes64 (BitVec.ofNat 64 b.reqSize)) 0 =
      BitVec.ofNat 64 b.reqSize
    exact AtomSep.Pure.word64OfBytesLE_leBytes64 (BitVec.ofNat 64 b.reqSize)
  unfold decodeBlockInfo
  dsimp only
  rw [hp, hr, BitVec.toNat_ofNat]
  exact ⟨rfl, rfl⟩

theorem groupStride_lt_pow64 {st : MallocngState} {g : GroupDesc} (hgw : GroupWf st g) :
    g.stride < 2 ^ 64 := by
  have h12 := hgw.2.2.2.2.2.2.2.2.2.2.2.1
  have h13 := hgw.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases hmp : 0 < g.mapPages
  · have ⟨_, _, _, hle, hlim⟩ := h12 hmp
    have hpow : PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
    have h1 : 1 * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right _ (by omega)
    omega
  · have hmp0 : g.mapPages = 0 := by omega
    have ⟨hle, _, _⟩ := h13 hmp0
    have h1 : 1 * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right _ (by omega)
    omega

/-- Resolves a live `ghostNatMapFrag γ allocId .full (encodeBlockInfo info)` lookup against
    `MallocngStateInv st` (with `info.reqSize < 2 ^ 64` from `MallocngBlock`) to the unique
    `(gPos, idx)` user-allocated slot in `st.groups`. -/
theorem lookupUserAlloc {st : MallocngState} {allocId : Nat} {info : BlockInfo}
    (hinv : MallocngStateInv st)
    (hreq_lt : info.reqSize < 2 ^ 64)
    (htbl : st.allocTable allocId = some (encodeBlockInfo info)) :
    ∃ (gPos idx : Nat) (hgPos : gPos < st.groups.length),
      let g := st.groups[gPos]'hgPos
      ∃ (hidx : idx < g.slots.length) (off : Nat),
        st.initDone = 1 ∧
        g.slots[idx]'hidx = .userAlloc allocId info.reqSize off ∧
        info.ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) ∧
        GroupWf st g := by
  unfold MallocngState.allocTable at htbl
  cases hfind : st.groups.findSome? (groupAllocHit · allocId) with
  | none =>
    rw [hfind] at htbl
    by_cases hlt : allocId < st.nextAllocId
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at htbl
      have hlen := congrArg List.length htbl
      simp at hlen
    · simp [hlt] at htbl
  | some bs =>
    rw [hfind, Option.some.injEq] at htbl; subst htbl
    obtain ⟨gx, hgx_mem, hhit⟩ := findSome_some_mem hfind
    obtain ⟨gPos, hgPos, rfl⟩ := List.getElem_of_mem hgx_mem
    obtain ⟨idx, hidx, req, off, hsl, henc⟩ := groupAllocHit_some_elim hhit
    let g := st.groups[gPos]'hgPos
    have hgw : GroupWf st g := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
    have hw_idx := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
    rw [hsl] at hw_idx
    have hstr_lt : g.stride < 2 ^ 64 := groupStride_lt_pow64 hgw
    have hreq2_lt : req < 2 ^ 64 := by have := hw_idx.2.2.2.1; omega
    have hd1 := decodeBlockInfo_ptr_req info
    have hd2 := decodeBlockInfo_ptr_req {
      ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * off), reqSize := req,
      groupId := g.groupId, slotIdx := idx, offUnits := off, sc := g.sc, mapPages := g.mapPages }
    rw [henc] at hd1
    have hreq_eq : req = info.reqSize := by
      have hm := hd2.2.symm.trans hd1.2; dsimp only at hm
      rwa [Nat.mod_eq_of_lt hreq2_lt, Nat.mod_eq_of_lt hreq_lt] at hm
    subst hreq_eq
    have hinit1 : st.initDone = 1 := by
      have hle1 := hinv.1
      by_cases h0 : st.initDone = 0
      · have hemp := (hinv.2.2.2.2.2.2.2.2.1 h0).2.2.2.2.2.1; rw [hemp] at hgPos; nomatch hgPos
      · omega
    exact ⟨gPos, idx, hgPos, hidx, off, hinit1, hsl, hd1.1.symm.trans hd2.1, hgw⟩

/-- Auxiliary witness state placing a fresh `.userAlloc st.nextAllocId req off` at `(gPos, idx)`
    so `VacatedSlotState` reuses `MallocngStateInv` directly without duplicating its 32 clauses. -/
def withDummyUserAlloc (st : MallocngState) (gPos idx req off : Nat) : MallocngState :=
  match st.groups[gPos]? with
  | none => st
  | some g =>
      { st with
        nextAllocId := st.nextAllocId + 1
        groups := st.groups.set gPos
          { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) } }

/-- Intermediate state at entry to `nontrivial_free(g.metaAddr, idx)` (or `__libc_free+0x228`),
    where slot `idx` of `g = st.groups[gPos]` has already been spatially converted to
    `.free (some hdr3)` prior to setting bit `idx` of `freedMask` or freeing `g`. -/
def VacatedSlotState (st : MallocngState) (gPos idx : Nat) : Prop :=
  ∃ (hgPos : gPos < st.groups.length),
    let g := st.groups[gPos]'hgPos
    ∃ (hidx : idx < g.slots.length) (hdr3 : BitVec 8 × BitVec 16) (req off : Nat),
      g.slots[idx]'hidx = .free (some hdr3) ∧
      MallocngStateInv (withDummyUserAlloc st gPos idx req off)

theorem VacatedSlotState.groupWf_wit {st : MallocngState} {gPos idx : Nat}
    (hvac : VacatedSlotState st gPos idx) :
    ∃ (hgPos : gPos < st.groups.length),
      let g := st.groups[gPos]'hgPos
      ∃ (hidx : idx < g.slots.length) (hdr3 : BitVec 8 × BitVec 16),
        st.initDone = 1 ∧
        g.slots[idx]'hidx = .free (some hdr3) ∧
        idx ≤ g.activeIdx ∧
        g.activeIdx ≤ g.lastIdx ∧
        g.lastIdx < 32 ∧
        g.slots.length = g.lastIdx + 1 ∧
        g.availMask.getLsbD idx = false ∧
        g.freedMask.getLsbD idx = false ∧
        (g.availMask &&& g.freedMask) = 0#32 := by
  obtain ⟨hgPos, hidx, hdr3, req, off, hsl, hinv⟩ := hvac
  let stw := withDummyUserAlloc st gPos idx req off
  have hgw_eq : stw.groups.length = st.groups.length := by
    simp [stw, withDummyUserAlloc, hgPos]
  have hgPos_w : gPos < stw.groups.length := hgw_eq ▸ hgPos
  have hinit1 : st.initDone = 1 := by
    have hle1 : st.initDone ≤ 1 := by
      simpa [stw, withDummyUserAlloc, hgPos] using hinv.1
    by_cases h0 : st.initDone = 0
    · have h0w : stw.initDone = 0 := by simp [stw, withDummyUserAlloc, hgPos, h0]
      have hemp := (hinv.2.2.2.2.2.2.2.2.1 h0w).2.2.2.2.2.1
      rw [hemp] at hgPos_w
      nomatch hgPos_w
    · omega
  have hgw : GroupWf stw (stw.groups[gPos]'hgPos_w) :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hgPos_w)
  have hgw_self : stw.groups[gPos]'hgPos_w =
      { (st.groups[gPos]'hgPos) with
        slots := (st.groups[gPos]'hgPos).slots.set idx (.userAlloc st.nextAllocId req off) } := by
    simp [stw, withDummyUserAlloc, hgPos]
  rw [hgw_self] at hgw
  have hidx_w : idx < ((st.groups[gPos]'hgPos).slots.set idx (.userAlloc st.nextAllocId req off)).length := by
    simpa using hidx
  have hw24 := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx_w
  simp only [List.getElem_set_self] at hw24
  have hbs : (((st.groups[gPos]'hgPos).availMask ||| (st.groups[gPos]'hgPos).freedMask).getLsbD idx ||
      decide ((st.groups[gPos]'hgPos).activeIdx < idx)) = false := hw24.1
  rw [Bool.or_eq_false_iff, BitVec.getLsbD_or, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbs
  exact ⟨hgPos, hidx, hdr3, hinit1, hsl, by omega, hgw.2.2.2.2.2.2.1, hgw.2.2.2.2.2.1,
    by simpa using hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hbs.1.1, hbs.1.2, hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem map_set_eq_of_eq {α β : Type} (f : α → β) (xs : List α)
    (i : Nat) (hi : i < xs.length) (v : α) (heq : f v = f (xs[i]'hi)) :
    (xs.set i v).map f = xs.map f := by
  rw [List.map_set]
  have hm : f v = (xs.map f)[i]'(by simp [hi]) := by rw [List.getElem_map]; exact heq
  rw [hm]
  exact List.set_getElem_self (by simp [hi])

private theorem filterMap_set_none_nodup {α β : Type} (f : α → Option β)
    (xs : List α) (i : Nat) (v : α)
    (hnodup : (xs.filterMap f).Nodup) (hnone : f v = none) :
    ((xs.set i v).filterMap f).Nodup := by
  induction xs generalizing i with
  | nil => exact hnodup
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.set, List.filterMap, hnone]
      cases hfx : f x with
      | none => simpa [List.filterMap, hfx] using hnodup
      | some b =>
        simp only [List.filterMap, hfx, List.nodup_cons] at hnodup
        exact hnodup.2
    | succ j =>
      simp only [List.set, List.filterMap]
      cases hfx : f x with
      | none =>
        simp only [List.filterMap, hfx] at hnodup
        exact ih j hnodup
      | some b =>
        simp only [List.filterMap, hfx, List.nodup_cons] at hnodup ⊢
        refine ⟨fun hm => ?_, ih j hnodup.2⟩
        rcases filterMap_set_mem_sub f rest j v hm with h1 | h2
        · exact hnodup.1 h1
        · rw [hnone] at h2; nomatch h2

private theorem filterMap_set_replace_nodup {α β : Type} (f : α → Option β)
    (xs : List α) (i : Nat) (hi : i < xs.length) (v v0 : α) (newB : β)
    (hnodup : (xs.filterMap f).Nodup)
    (hv0 : f v0 = none) (hnew : f v = some newB) (hfresh : newB ∉ xs.filterMap f) :
    ((xs.set i v).filterMap f).Nodup := by
  have h1 : ((xs.set i v0).filterMap f).Nodup := filterMap_set_none_nodup f xs i v0 hnodup hv0
  have hlen : i < (xs.set i v0).length := by simpa using hi
  have hcur : f ((xs.set i v0)[i]'hlen) = none := by simp [hv0]
  have hfr2 : newB ∉ (xs.set i v0).filterMap f := by
    intro hm
    rcases filterMap_set_mem_sub f xs i v0 hm with hm1 | hm2
    · exact hfresh hm1
    · rw [hv0] at hm2; nomatch hm2
  have h2 := filterMap_set_nodup f (xs.set i v0) i hlen v newB h1 hcur hnew hfr2
  simpa using h2

theorem nodup_filterMap_unique {α β : Type} {f : α → Option β} {xs : List α}
    (hnd : (xs.filterMap f).Nodup) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    {a : β} (hfi : f (xs[i]'hi) = some a) (hfj : f (xs[j]'hj) = some a) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x rest ih =>
    cases i <;> cases j
    · rfl
    · rename_i j'
      have hx : f x = some a := hfi
      simp only [List.filterMap, hx, List.nodup_cons] at hnd
      exact False.elim (hnd.1 (List.mem_filterMap.mpr
        ⟨rest[j']'(by simpa using hj), List.getElem_mem _, hfj⟩))
    · rename_i i'
      have hx : f x = some a := hfj
      simp only [List.filterMap, hx, List.nodup_cons] at hnd
      exact False.elim (hnd.1 (List.mem_filterMap.mpr
        ⟨rest[i']'(by simpa using hi), List.getElem_mem _, hfi⟩))
    · rename_i i' j'
      have hnd' : (rest.filterMap f).Nodup := by
        simp only [List.filterMap] at hnd
        cases hfx : f x <;> simp [hfx] at hnd
        · exact hnd
        · exact hnd.2
      exact congrArg Nat.succ (ih hnd' (by simpa using hi) (by simpa using hj) hfi hfj)

theorem nodup_flatMap_unique {α β : Type} {f : α → List β} {xs : List α}
    (hnd : (xs.flatMap f).Nodup) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    {a : β} (hfi : a ∈ f (xs[i]'hi)) (hfj : a ∈ f (xs[j]'hj)) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    cases i <;> cases j
    · rfl
    · rename_i j'
      exact False.elim (hnd.2.2 a hfi a
        (List.mem_flatMap.mpr ⟨rest[j']'(by simpa using hj), List.getElem_mem _, hfj⟩) rfl)
    · rename_i i'
      exact False.elim (hnd.2.2 a hfj a
        (List.mem_flatMap.mpr ⟨rest[i']'(by simpa using hi), List.getElem_mem _, hfi⟩) rfl)
    · rename_i i' j'
      exact congrArg Nat.succ (ih hnd.2.1 (by simpa using hi) (by simpa using hj) hfi hfj)

/-- Spatial conversion of `g.slots[idx]` from `.userAlloc allocId req off` to `.free (some hdr3)`
    establishes `VacatedSlotState` and tombstones `allocId` in `allocTable`. -/
def vacateSlotState (st : MallocngState) (gPos idx : Nat) (hdr3 : BitVec 8 × BitVec 16) :
    MallocngState :=
  match st.groups[gPos]? with
  | none => st
  | some g =>
      { st with groups := st.groups.set gPos { g with slots := g.slots.set idx (.free (some hdr3)) } }

theorem vacateUserAlloc_inv {st : MallocngState} {gPos idx allocId req off : Nat}
    (hdr3 : BitVec 8 × BitVec 16)
    (hinv : MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off) :
    let st1 := vacateSlotState st gPos idx hdr3
    VacatedSlotState st1 gPos idx ∧
    st1.allocTable = (fun k' => if k' = allocId then some [] else st.allocTable k') ∧
    (st1.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum := by
  dsimp only
  let g := st.groups[gPos]'hgPos
  let g1 : GroupDesc := { g with slots := g.slots.set idx (.free (some hdr3)) }
  let gw : GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  let st' := commitUserAllocState st gPos gw
  have hst1_eq : vacateSlotState st gPos idx hdr3 = { st with groups := st.groups.set gPos g1 } := by
    simp [vacateSlotState, hgPos, g, g1]
  rw [hst1_eq]
  have hphys : (({ st with groups := st.groups.set gPos g1 } : MallocngState).groups.map GroupDesc.physBytes).sum =
      (st.groups.map GroupDesc.physBytes).sum := by
    dsimp only; rw [map_set_eq_of_eq GroupDesc.physBytes st.groups gPos hgPos g1 rfl]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, ⟨h30a, h30b⟩, h31, h32⟩ := hinv
  have hgw_orig : GroupWf st g := h27 g (List.getElem_mem hgPos)
  have hw_idx := hgw_orig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
  dsimp only [g] at hw_idx; rw [hsl] at hw_idx
  have haid_lt : allocId < st.nextAllocId := hw_idx.2.1
  refine ⟨?_, ?_, hphys⟩
  · have hgPos1 : gPos < (st.groups.set gPos g1).length := by simp [hgPos]
    have hidx1 : idx < ((st.groups.set gPos g1)[gPos]'hgPos1).slots.length := by simp [g1, g, hidx]
    refine ⟨hgPos1, hidx1, hdr3, req, off, by simp [g1, g], ?_⟩
    have hstw_eq : withDummyUserAlloc { st with groups := st.groups.set gPos g1 } gPos idx req off = st' := by
      simp [withDummyUserAlloc, hgPos, g1, gw, st', commitUserAllocState]
    rw [hstw_eq]
    have hgid_map := map_set_eq_of_eq GroupDesc.groupId st.groups gPos hgPos gw rfl
    have hmeta_map := map_set_eq_of_eq GroupDesc.metaAddr st.groups gPos hgPos gw rfl
    have hphys_map := map_set_eq_of_eq GroupDesc.physBytes st.groups gPos hgPos gw rfl
    have hcg_lift : ∀ cg ∈ st.groups, ∃ cg' ∈ st'.groups,
        cg'.groupId = cg.groupId ∧ cg'.sc = cg.sc ∧ cg'.mapPages = cg.mapPages ∧
        cg'.parentSlot = cg.parentSlot ∧ cg'.nestingDepth = cg.nestingDepth ∧
        cg'.groupAddr = cg.groupAddr ∧ cg'.nestedBytes = cg.nestedBytes := by
      intro cg hcg; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcg
      have hk' : k < st'.groups.length := by simp [st', commitUserAllocState, hk]
      by_cases hk_eq : k = gPos
      · subst hk_eq; have hg' : st'.groups[k]'hk' = gw := by simp [st', commitUserAllocState]
        exact ⟨gw, hg' ▸ List.getElem_mem hk', rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hg' : st'.groups[k]'hk' = st.groups[k]'hk := by
          simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hk_eq)]
        exact ⟨st.groups[k]'hk, hg' ▸ List.getElem_mem hk', rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hw23_lift : ∀ g0 ∈ st.groups, g0.sc < 48 → g0.activeIdx < g0.lastIdx →
        ∀ g2 ∈ st'.groups, g2.sc = g0.sc → g2.activeIdx < g2.lastIdx → g2.groupId = g0.groupId := by
      intro g0 hg0 hsc0 hact0 g2 hg2 hsc2 hact2
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg2
      have hk_st : k < st.groups.length := by simpa [st', commitUserAllocState] using hk
      have hw0 := (h27 g0 hg0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsc0 hact0
      by_cases hk_eq : k = gPos
      · subst hk_eq; have hg' : st'.groups[k]'hk = gw := by simp [st', commitUserAllocState]
        rw [hg'] at hsc2 hact2 ⊢; exact hw0 g (List.getElem_mem hk_st) hsc2 hact2
      · have hg' : st'.groups[k]'hk = st.groups[k]'hk_st := by
          simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hk_eq)]
        rw [hg'] at hsc2 hact2 ⊢; exact hw0 _ (List.getElem_mem hk_st) hsc2 hact2
    have h27' : ∀ g2 ∈ st'.groups, GroupWf st' g2 := by
      intro g2 hg2; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg2
      have hk_st : k < st.groups.length := by simpa [st', commitUserAllocState] using hk
      by_cases hk_eq : k = gPos
      · subst hk_eq; have hg' : st'.groups[k]'hk = gw := by simp [st', commitUserAllocState]
        rw [hg']
        obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17,
          w18, w19, w20, w21, w22, _, w24⟩ := hgw_orig
        refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16,
          by simp [gw, w17], w18, w19, w20, w21, w22,
          fun hsc' hact' => hw23_lift g (List.getElem_mem hgPos) hsc' hact', ?_⟩
        intro j hj; have hj_old : j < g.slots.length := by simpa [gw] using hj
        by_cases hj_eq : j = idx
        · subst hj_eq; have hgs : gw.slots[j]'hj = .userAlloc st.nextAllocId req off := by simp [gw]
          rw [hgs]; exact ⟨hw_idx.1, by simp [st', commitUserAllocState], hw_idx.2.2.1,
            hw_idx.2.2.2.1, hw_idx.2.2.2.2.1, hw_idx.2.2.2.2.2⟩
        · have hgs : gw.slots[j]'hj = g.slots[j]'hj_old := by
            simp [gw, List.getElem_set_ne (Ne.symm hj_eq)]
          rw [hgs]; have hw_j := w24 j hj_old; dsimp only at hw_j ⊢
          cases hsj : g.slots[j]'hj_old with
          | free _ => rw [hsj] at hw_j; exact hw_j
          | userAlloc aid0 r0 o0 =>
            rw [hsj] at hw_j; exact ⟨hw_j.1, by simp [st', commitUserAllocState]; omega,
              hw_j.2.2.1, hw_j.2.2.2.1, hw_j.2.2.2.2.1, hw_j.2.2.2.2.2⟩
          | nestedGroup cgid0 preq0 off0 =>
            rw [hsj] at hw_j; obtain ⟨b1, b2, b3, b4, cg, hcg, c1, c2, c3, c4, c5, c6, c7⟩ := hw_j
            obtain ⟨cg', hcg', e1, e2, e3, e4, e5, e6, e7⟩ := hcg_lift cg hcg
            exact ⟨b1, b2, b3, b4, cg', hcg', e1.trans c1, e2 ▸ c2, e3.trans c3, e4.trans c4,
              e5.trans c5, e6.trans c6, c7.trans e7.symm⟩
      · have hg' : st'.groups[k]'hk = st.groups[k]'hk_st := by
          simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hk_eq)]
        rw [hg']; let gk := st.groups[k]'hk_st
        obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17,
          u18, u19, u20, u21, u22, _, u24⟩ := h27 gk (List.getElem_mem hk_st)
        refine ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17,
          u18, u19, u20, u21, u22, fun hsc_k hact_k => hw23_lift gk (List.getElem_mem hk_st) hsc_k hact_k, ?_⟩
        intro j hj; have uj := u24 j hj; dsimp only at uj ⊢
        cases hsj : gk.slots[j]'hj with
        | free _ => rw [hsj] at uj; exact uj
        | userAlloc aid0 r0 o0 =>
          rw [hsj] at uj; exact ⟨uj.1, by simp [st', commitUserAllocState]; omega,
            uj.2.2.1, uj.2.2.2.1, uj.2.2.2.2.1, uj.2.2.2.2.2⟩
        | nestedGroup cgid0 preq0 off0 =>
          rw [hsj] at uj; obtain ⟨b1, b2, b3, b4, cg, hcg, c1, c2, c3, c4, c5, c6, c7⟩ := uj
          obtain ⟨cg', hcg', e1, e2, e3, e4, e5, e6, e7⟩ := hcg_lift cg hcg
          exact ⟨b1, b2, b3, b4, cg', hcg', e1.trans c1, e2 ▸ c2, e3.trans c3, e4.trans c4,
            e5.trans c5, e6.trans c6, c7.trans e7.symm⟩
    have hgeom_gw : ∀ gx ∈ st'.groups, ∃ g0 ∈ st.groups,
        gx.sc = g0.sc ∧ gx.activeIdx = g0.activeIdx ∧ gx.lastIdx = g0.lastIdx ∧
        gx.mapPages = g0.mapPages ∧ gx.stride = g0.stride := by
      intro gx hgx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx
      have hk_st : k < st.groups.length := by simpa [st', commitUserAllocState] using hk
      by_cases hk_eq : k = gPos
      · subst hk_eq; have hg' : st'.groups[k]'hk = gw := by simp [st', commitUserAllocState]
        rw [hg']; exact ⟨g, List.getElem_mem hk_st, rfl, rfl, rfl, rfl, rfl⟩
      · have hg' : st'.groups[k]'hk = st.groups[k]'hk_st := by
          simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hk_eq)]
        rw [hg']; exact ⟨st.groups[k]'hk_st, List.getElem_mem hk_st, rfl, rfl, rfl, rfl, rfl⟩
    have hfind_meta := find_set_metaAddr st.groups gPos hgPos gw rfl rfl
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8,
      fun hz => False.elim (by have hnil := (h9 hz).2.2.2.2.2.1; rw [hnil] at hgPos; simp at hgPos),
      h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
      hgid_map ▸ h24, hmeta_map ▸ h25, hmeta_map ▸ h26, h27', ?_, ?_, ⟨?_, ?_⟩,
      hphys_map.symm ▸ h31,
      ⟨h32.1,
        fun gx hgx hsc0 => by
          obtain ⟨g0, hg0, es, ea, el, _, _⟩ := hgeom_gw gx hgx
          rw [ea, el]; exact h32.2.1 g0 hg0 (es ▸ hsc0),
        fun gx hgx h48 hl0 hmp0 => by
          obtain ⟨g0, hg0, es, _, el, em, _⟩ := hgeom_gw gx hgx
          rw [es, em]; exact h32.2.2.1 g0 hg0 (es ▸ h48) (el ▸ hl0) (em ▸ hmp0),
        fun gx hgx h48 => by
          obtain ⟨g0, hg0, es, _, _, _, estr⟩ := hgeom_gw gx hgx
          rw [estr]; exact h32.2.2.2 g0 hg0 (es ▸ h48)⟩⟩
    · intro cg hcg pid pidx hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcg
      have hk_st : k < st.groups.length := by simpa [st', commitUserAllocState] using hk
      have hp_st : (st.groups[k]'hk_st).parentSlot = some (pid, pidx) ∧
          (st'.groups[k]'hk).groupId = (st.groups[k]'hk_st).groupId := by
        by_cases hk_eq : k = gPos
        · subst hk_eq; simp [st', commitUserAllocState, gw, g] at hp ⊢; exact hp
        · simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hk_eq)] at hp ⊢; exact hp
      obtain ⟨pg, hpg_mem, hpg_id, hpidx_lt, preq0, off0, hpg_slot⟩ :=
        h28 _ (List.getElem_mem hk_st) pid pidx hp_st.1
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hpg_mem
      have hm' : m < st'.groups.length := by simp [st', commitUserAllocState, hm]
      by_cases hm_eq : m = gPos
      · subst hm_eq
        have hpidx_ne : pidx ≠ idx := by intro heq; subst heq; rw [hsl] at hpg_slot; nomatch hpg_slot
        have hget_m : st'.groups[m]'hm' = gw := by simp [st', commitUserAllocState]
        refine ⟨gw, hget_m ▸ List.getElem_mem hm', hpg_id, by simpa [gw, g] using hpidx_lt, preq0, off0, ?_⟩
        simp only [gw, g, List.getElem_set_ne (Ne.symm hpidx_ne), hp_st.2]; exact hpg_slot
      · have hget_m : st'.groups[m]'hm' = st.groups[m]'hm := by
          simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hm_eq)]
        exact ⟨st'.groups[m]'hm', List.getElem_mem hm', hget_m ▸ hpg_id, hget_m ▸ hpidx_lt,
          preq0, off0, by simp only [hget_m, hp_st.2]; exact hpg_slot⟩
    · intro sc0 hsc0
      have hr0 := h29 sc0 hsc0; dsimp only at hr0 ⊢
      refine ⟨hr0.1, ?_, ?_, ?_⟩
      · intro gid hgid; obtain ⟨gx, hgx_mem, hgx_id, hgx_sc⟩ := hr0.2.1 gid hgid
        obtain ⟨gx', hgx'_mem, e1, e2, _⟩ := hcg_lift gx hgx_mem
        exact ⟨gx', hgx'_mem, e1.trans hgx_id, e2.trans hgx_sc⟩
      · intro gid hgid gx' hgx'_mem hgx'_id; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx'_mem
        have hk_st : k < st.groups.length := by simpa [st', commitUserAllocState] using hk
        by_cases hk_eq : k = gPos
        · subst hk_eq; have hg' : st'.groups[k]'hk = gw := by simp [st', commitUserAllocState]
          rw [hg'] at hgx'_id ⊢; exact hr0.2.2.1 gid hgid g (List.getElem_mem hk_st) hgx'_id
        · have hg' : st'.groups[k]'hk = st.groups[k]'hk_st := by
            simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hk_eq)]
          rw [hg'] at hgx'_id ⊢; exact hr0.2.2.1 gid hgid _ (List.getElem_mem hk_st) hgx'_id
      · intro i hi gx' hgx'_mem hgx'_id; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx'_mem
        have hk_st : k < st.groups.length := by simpa [st', commitUserAllocState] using hk
        have hprev_eq : (st'.groups[k]'hk).prevMeta = (st.groups[k]'hk_st).prevMeta ∧
            (st'.groups[k]'hk).nextMeta = (st.groups[k]'hk_st).nextMeta ∧
            (st.groups[k]'hk_st).groupId = (st'.groups[k]'hk).groupId := by
          by_cases hk_eq : k = gPos
          · subst hk_eq; simp [st', commitUserAllocState, gw, g]
          · simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hk_eq)]
        have hlinks := hr0.2.2.2 i hi _ (List.getElem_mem hk_st) (hprev_eq.2.2.trans hgx'_id)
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
        dsimp only [rAddrs']; rw [hprev_eq.1, hprev_eq.2.1, hmap_eq]; exact hlinks
    · have hfresh_all : st.nextAllocId ∉ st.groups.flatMap userAllocIds := by
        intro hm; rw [List.mem_flatMap] at hm; obtain ⟨gx, hgx, hmx⟩ := hm
        exact Nat.lt_irrefl _ (userAllocIds_lt_nextAllocId (h27 gx hgx) hmx)
      apply flatMap_set_nodup userAllocIds st.groups gPos hgPos gw st.nextAllocId h30a
      · intro y hy; unfold userAllocIds at hy
        rcases filterMap_set_mem_sub _ g.slots idx (.userAlloc st.nextAllocId req off) hy with h1 | h2
        · exact Or.inl h1
        · simp at h2; exact Or.inr h2.symm
      · have hgnodup : (userAllocIds g).Nodup := by
          obtain ⟨l1, l2, hl_eq⟩ := List.append_of_mem (a := g) (List.getElem_mem hgPos)
          have hs := h30a; rw [hl_eq, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hs
          exact (List.nodup_append.mp hs.2.1).1
        exact filterMap_set_replace_nodup _ g.slots idx hidx
          (.userAlloc st.nextAllocId req off) (.free none) st.nextAllocId
          hgnodup rfl rfl (fun hm => hfresh_all (List.mem_flatMap.mpr ⟨g, List.getElem_mem hgPos, hm⟩))
      · exact hfresh_all
    · intro gx hgx hunq; obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hgx
      have hm_st : m < st.groups.length := by simpa [st', commitUserAllocState] using hm
      by_cases hm_eq : m = gPos
      · subst hm_eq; have hg' : st'.groups[m]'hm = gw := by simp [st', commitUserAllocState]
        rw [hg'] at hunq ⊢; exact h30b g (List.getElem_mem hm_st) hunq
      · have hg' : st'.groups[m]'hm = st.groups[m]'hm_st := by
          simp [st', commitUserAllocState, List.getElem_set_ne (Ne.symm hm_eq)]
        rw [hg'] at hunq ⊢; exact h30b _ (List.getElem_mem hm_st) hunq
  · funext k'
    by_cases hk : k' = allocId
    · subst k'; simp only [↓reduceIte]; unfold MallocngState.allocTable; dsimp only
      have hnone_all : ((st.groups.set gPos g1).findSome? (groupAllocHit · allocId)) = none := by
        rw [List.findSome?_eq_none_iff]; intro gx hgx
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hgx
        have hm0 : m < st.groups.length := by simpa using hm
        unfold groupAllocHit; rw [List.findSome?_eq_none_iff]; intro ⟨sl, j⟩ hmem
        rw [List.mem_zipIdx_iff_getElem?] at hmem
        obtain ⟨hj, hsl_eq⟩ := List.getElem?_eq_some_iff.mp (by simpa using hmem)
        by_cases hmg : m = gPos
        · subst hmg
          have hgm : (st.groups.set m g1)[m]'hm = g1 := by simp
          have hj0 : j < g.slots.length := by rw [hgm] at hj; simpa [g1] using hj
          by_cases hj_eq : j = idx
          · subst hj_eq
            have hsj : ((st.groups.set m g1)[m]'hm).slots[j]'hj = .free (some hdr3) := by simp [hgm, g1]
            rw [hsj] at hsl_eq; subst hsl_eq; rfl
          · have hsj : ((st.groups.set m g1)[m]'hm).slots[j]'hj = g.slots[j]'hj0 := by
              simp [hgm, g1, List.getElem_set_ne (Ne.symm hj_eq)]
            rw [hsj] at hsl_eq
            cases hsl2 : g.slots[j]'hj0 with
            | free _ => rw [hsl2] at hsl_eq; subst hsl_eq; rfl
            | nestedGroup _ _ _ => rw [hsl2] at hsl_eq; subst hsl_eq; rfl
            | userAlloc aid2 r2 o2 =>
              rw [hsl2] at hsl_eq; subst hsl_eq
              have hgnodup : (userAllocIds g).Nodup := by
                obtain ⟨l1, l2, hl_eq⟩ := List.append_of_mem (a := g) (List.getElem_mem hm0)
                have hs := h30a; rw [hl_eq, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hs
                exact (List.nodup_append.mp hs.2.1).1
              have hne_aid : aid2 ≠ allocId := fun heq => hj_eq (nodup_filterMap_unique (a := allocId) hgnodup hj0 hidx
                (by simp [hsl2, heq]) (by simp [g, hsl]))
              simp [beq_false_of_ne hne_aid]
        · have hgm : (st.groups.set gPos g1)[m]'hm = st.groups[m]'hm0 := by
            simp [List.getElem_set_ne (Ne.symm hmg)]
          have hj0 : j < (st.groups[m]'hm0).slots.length := by rw [hgm] at hj; exact hj
          have hsj : ((st.groups.set gPos g1)[m]'hm).slots[j]'hj = (st.groups[m]'hm0).slots[j]'hj0 := by
            simp [hgm]
          rw [hsj] at hsl_eq
          cases hsl2 : (st.groups[m]'hm0).slots[j]'hj0 with
          | free _ => rw [hsl2] at hsl_eq; subst hsl_eq; rfl
          | nestedGroup _ _ _ => rw [hsl2] at hsl_eq; subst hsl_eq; rfl
          | userAlloc aid2 r2 o2 =>
            rw [hsl2] at hsl_eq; subst hsl_eq
            have hne_aid : aid2 ≠ allocId := by
              intro heq; subst heq
              have hm_in : aid2 ∈ userAllocIds (st.groups[m]'hm0) :=
                List.mem_filterMap.mpr ⟨_, List.getElem_mem hj0, by simp [hsl2]⟩
              have hg_in : aid2 ∈ userAllocIds (st.groups[gPos]'hgPos) :=
                List.mem_filterMap.mpr ⟨_, List.getElem_mem hidx, by simp [hsl]⟩
              exact hmg (nodup_flatMap_unique h30a hm0 hgPos hm_in hg_in)
            simp [beq_false_of_ne hne_aid]
      simp [hnone_all, haid_lt]
    · simp only [hk, ↓reduceIte]; unfold MallocngState.allocTable; dsimp only
      have hhit_eq : groupAllocHit g1 k' = groupAllocHit g k' := by
        unfold groupAllocHit
        exact zipIdx_findSome_set_eq
          (fun p : SlotStatus × Nat =>
            match p.1 with
            | .userAlloc aid req off =>
                if aid == k' then some (encodeBlockInfo {
                  ptr := g.slotAddr p.2 + BitVec.ofNat 64 (16 * off), reqSize := req,
                  groupId := g.groupId, slotIdx := p.2, offUnits := off, sc := g.sc, mapPages := g.mapPages })
                else none
            | _ => none)
          g.slots idx 0 hidx (.free (some hdr3))
          (by dsimp only [Nat.zero_add, g]; rw [hsl]; simp [beq_false_of_ne (Ne.symm hk)])
      rw [findSome_set_eq (groupAllocHit · k') st.groups gPos hgPos g1 hhit_eq]

end VerifiedLibraries.Mallocng.Pure
end
