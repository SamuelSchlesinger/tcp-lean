/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.Model

/-!
# Pure Transition & Invariant-Preservation Lemmas for `__malloc_alloc_meta`

Proves pure state-invariant preservation (`MallocngStateInv`) and fresh-slot postconditions
(`AllocMetaPostPure`) across all four paths of `__malloc_alloc_meta`:
1. `initSecret` (`init_done = 0 -> 1`),
2. `popFreeMeta` (`free_meta_head != 0` circular ring dequeue for 1-, 2-, and 3+-node rings),
3. `carveAvailMeta` (`avail_meta_count > 0` fast bump carve),
4. `appendMetaArea` (`mprotect` / `SYS_brk` / `mmap` new `4096`-byte `meta_area` page + first carve).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Pure Postcondition `AllocMetaPostPure` & Carved-Slot Address Geometry -/

/-- Monotonicity of `metaAreas` across `alloc_slot` / `__malloc_alloc_meta`: existing meta-areas
    keep their `base` and never shrink `carvedSlots`. -/
def AllocSlotMetaMono (st st' : MallocngState) : Prop :=
  ∀ ma ∈ st.metaAreas, ∃ ma' ∈ st'.metaAreas,
    ma'.base = ma.base ∧ ma.carvedSlots ≤ ma'.carvedSlots

theorem AllocSlotMetaMono.refl (st : MallocngState) : AllocSlotMetaMono st st :=
  fun ma hma => ⟨ma, hma, rfl, Nat.le_refl _⟩

theorem AllocSlotMetaMono.trans {st1 st2 st3 : MallocngState}
    (h12 : AllocSlotMetaMono st1 st2) (h23 : AllocSlotMetaMono st2 st3) :
    AllocSlotMetaMono st1 st3 := fun ma1 hma1 => by
  obtain ⟨ma2, hma2, hb12, hc12⟩ := h12 ma1 hma1
  obtain ⟨ma3, hma3, hb23, hc23⟩ := h23 ma2 hma2
  exact ⟨ma3, hma3, hb23.trans hb12, Nat.le_trans hc12 hc23⟩

/-- Pure postcondition relating pre-state `st` and post-state `st'` of `__malloc_alloc_meta`,
    returning a fresh `40`-byte `struct meta` slot `m`. -/
def AllocMetaPostPure (st st' : MallocngState) (m : BitVec 64) : Prop :=
  MallocngStateInv st' ∧
  st'.initDone = 1 ∧
  st'.groups = st.groups ∧
  st'.activeRings = st.activeRings ∧
  st'.usageByClass = st.usageByClass ∧
  st'.unmapSeq = st.unmapSeq ∧
  st'.bounces = st.bounces ∧
  st'.seq = st.seq ∧
  st'.mmapCounter = st.mmapCounter ∧
  st'.nextGroupId = st.nextGroupId ∧
  st'.nextAllocId = st.nextAllocId ∧
  m ≠ 0#64 ∧
  m.toNat % 8 = 0 ∧
  PURE_MMAP_MIN_ADDR ≤ m.toNat ∧
  m.toNat + 40 ≤ PURE_USER_VA_LIMIT ∧
  (∃ ma ∈ st'.metaAreas, ∃ k < ma.carvedSlots,
    m = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
  m ∉ st'.freeMetaRing ∧
  (m ∉ st'.groups.map GroupDesc.metaAddr ∧
    st'.metaAreas.length ≤ st.metaAreas.length + 1 ∧
    AllocSlotMetaMono st st')

theorem AllocMetaPostPure.metaAreas_length_le {st st' : MallocngState} {m : BitVec 64}
    (h : AllocMetaPostPure st st' m) :
    st'.metaAreas.length ≤ st.metaAreas.length + 1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem AllocMetaPostPure.metaMono {st st' : MallocngState} {m : BitVec 64}
    (h : AllocMetaPostPure st st' m) :
    AllocSlotMetaMono st st' :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem lim_lt_pow64 {x : Nat} (h : x ≤ PURE_USER_VA_LIMIT) : x < 2 ^ 64 := by
  have h1 : PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
  omega

private theorem bv_add_small_toNat {base : BitVec 64} {off : Nat}
    (h : base.toNat + off ≤ PURE_USER_VA_LIMIT) :
    (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
  have h1 : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lim_lt_pow64 (by omega))
  rw [BitVec.toNat_add, h1]
  exact Nat.mod_eq_of_lt (lim_lt_pow64 h)

/-- Every carved slot `ma.base + (24 + 40 * k)` (`k < 101`) inside a valid `4096`-byte `meta_area`
    page is non-null, `8`-byte aligned, and strictly within `[PURE_MMAP_MIN_ADDR, PURE_USER_VA_LIMIT - 40]`,
    with `m.toNat = ma.base.toNat + (24 + 40 * k)`. -/
theorem carvedSlot_geometry {base : BitVec 64} {k : Nat}
    (hpg : base.toNat % 4096 = 0)
    (hmin : PURE_MMAP_MIN_ADDR ≤ base.toNat)
    (hlim : base.toNat + 4096 ≤ PURE_USER_VA_LIMIT)
    (hk : k < META_AREA_NSLOTS) :
    let m := base + BitVec.ofNat 64 (24 + 40 * k)
    m.toNat = base.toNat + (24 + 40 * k) ∧
    m ≠ 0#64 ∧
    m.toNat % 8 = 0 ∧
    PURE_MMAP_MIN_ADDR ≤ m.toNat ∧
    m.toNat + 40 ≤ PURE_USER_VA_LIMIT := by
  intro m
  have hns : META_AREA_NSLOTS = 101 := rfl
  have hpmin : PURE_MMAP_MIN_ADDR = 65536 := rfl
  have htoNat : m.toNat = base.toNat + (24 + 40 * k) :=
    bv_add_small_toNat (by omega)
  refine ⟨htoNat, ?_, ?_, ?_, ?_⟩
  · intro hzero
    have hz : m.toNat = 0 := by rw [hzero]; rfl
    omega
  · rw [htoNat]; omega
  · rw [htoNat]; omega
  · rw [htoNat]; omega

/-- Two carved slots `base1 + (24 + 40 * k1)` and `base2 + (24 + 40 * k2)` (`k1, k2 < 101`) are equal
    only if `base1 = base2` and `k1 = k2`. -/
theorem carvedSlot_inj {base1 base2 : BitVec 64} {k1 k2 : Nat}
    (hpg1 : base1.toNat % 4096 = 0) (hlim1 : base1.toNat + 4096 ≤ PURE_USER_VA_LIMIT)
    (hpg2 : base2.toNat % 4096 = 0) (hlim2 : base2.toNat + 4096 ≤ PURE_USER_VA_LIMIT)
    (hk1 : k1 < META_AREA_NSLOTS) (hk2 : k2 < META_AREA_NSLOTS)
    (heq : base1 + BitVec.ofNat 64 (24 + 40 * k1) = base2 + BitVec.ofNat 64 (24 + 40 * k2)) :
    base1 = base2 ∧ k1 = k2 := by
  have hns : META_AREA_NSLOTS = 101 := rfl
  have hn1 : (base1 + BitVec.ofNat 64 (24 + 40 * k1)).toNat = base1.toNat + (24 + 40 * k1) :=
    bv_add_small_toNat (by omega)
  have hn2 : (base2 + BitVec.ofNat 64 (24 + 40 * k2)).toNat = base2.toNat + (24 + 40 * k2) :=
    bv_add_small_toNat (by omega)
  have hnat : base1.toNat + (24 + 40 * k1) = base2.toNat + (24 + 40 * k2) := by
    rw [← hn1, heq, hn2]
  have hb_eq : base1.toNat = base2.toNat := by omega
  exact ⟨BitVec.eq_of_toNat_eq hb_eq, by omega⟩

private theorem nodup_map_eq {α β : Type} {f : α → β} {l : List α}
    (hnodup : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hfeq : f x = f y) :
    x = y := by
  induction l with
  | nil => nomatch hx
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exfalso; exact hnodup.1 (hfeq ▸ List.mem_map_of_mem hy')
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exfalso; exact hnodup.1 (hfeq.symm ▸ List.mem_map_of_mem hx')
      · exact ih hnodup.2 hx' hy'

private theorem mem_set_self {α : Type} {l : List α} {i : Nat} (hi : i < l.length) (v : α) :
    v ∈ l.set i v :=
  List.mem_iff_getElem.mpr ⟨i, by simp [hi], List.getElem_set_self (h := by simp [hi])⟩

/-! ## 2. Transition 1: `initSecret` (`init_done == 0 -> 1`) -/

def initSecret (st : MallocngState) (sec : BitVec 64) : MallocngState :=
  { st with secret := sec, initDone := 1 }

theorem initSecret_fields {st : MallocngState} (hinv : MallocngStateInv st) (h0 : st.initDone = 0) :
    st.freeMetaRing = [] ∧
    st.availMetaCount = 0 ∧
    st.availMetaAreas = 0 ∧
    st.metaAllocShift = 0 ∧
    st.metaAreas = [] ∧
    st.groups = [] ∧
    st.activeRings = List.replicate 48 [] :=
  hinv.2.2.2.2.2.2.2.2.1 h0

theorem initSecret_inv {st : MallocngState} (hinv : MallocngStateInv st)
    (h0 : st.initDone = 0) (sec : BitVec 64) :
    MallocngStateInv (initSecret st sec) := by
  have hf := initSecret_fields hinv h0
  rcases hinv with ⟨_, hmmap, havc, hsh, husg, hunm, hbnc, hact, _,
    hav_pos, hava_pos, hbmin, hblim, hble, hbcur, hbrk0, hbrkne,
    htail_iff, hlast, hma_nd, hma_wf, hfm_nd, hfm_wf,
    hgid_nd, hgma_nd, hfm_disj, _, hpar, hrings, hunqueued, hphys, hsh_lb⟩
  unfold MallocngStateInv initSecret
  dsimp only
  refine ⟨Nat.le_refl 1, hmmap, havc, hsh, husg, hunm, hbnc, hact,
    fun h => by omega,
    hav_pos, hava_pos, hbmin, hblim, hble, hbcur, hbrk0, hbrkne,
    htail_iff, hlast, hma_nd, hma_wf, hfm_nd, hfm_wf,
    hgid_nd, hgma_nd, hfm_disj, ?_, hpar, hrings, hunqueued, hphys, hsh_lb⟩
  intro g hg
  rw [hf.2.2.2.2.2.1] at hg
  nomatch hg

theorem AllocMetaPostPure_of_initSecret {st st' : MallocngState} {sec m : BitVec 64}
    (h : AllocMetaPostPure (initSecret st sec) st' m) :
    AllocMetaPostPure st st' m :=
  h

/-! ## 3. Transition 2: `popFreeMeta` (`freeMetaRing = m :: rest`) -/

theorem ringPrev_singleton (m : BitVec 64) : ringPrev [m] 0 = m := by
  simp [ringPrev, List.getD]

theorem ringNext_singleton (m : BitVec 64) : ringNext [m] 0 = m := by
  simp [ringNext, List.getD]

theorem ringPrev_pair_0 (m m1 : BitVec 64) : ringPrev [m, m1] 0 = m1 := by
  simp [ringPrev, List.getD]

theorem ringNext_pair_0 (m m1 : BitVec 64) : ringNext [m, m1] 0 = m1 := by
  simp [ringNext, List.getD]

theorem ringPrev_pair_1 (m m1 : BitVec 64) : ringPrev [m, m1] 1 = m := by
  simp [ringPrev, List.getD]

theorem ringNext_pair_1 (m m1 : BitVec 64) : ringNext [m, m1] 1 = m := by
  simp [ringNext, List.getD]

theorem ringPrev_three_0 (m m1 : BitVec 64) (mid : List (BitVec 64)) (mLast : BitVec 64) :
    ringPrev (m :: m1 :: (mid ++ [mLast])) 0 = mLast := by
  unfold ringPrev
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
    List.length_append, List.length_nil, Nat.zero_add]
  have hmod : (mid.length + 1 + 1 + 1 - 1) % (mid.length + 1 + 1 + 1) = mid.length + 2 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  change (mid ++ [mLast]).getD mid.length 0#64 = mLast
  simp [List.getD]

theorem ringNext_three_0 (m m1 : BitVec 64) (tail : List (BitVec 64)) :
    ringNext (m :: m1 :: tail) 0 = m1 := by
  unfold ringNext
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
  have hmod : (0 + 1) % (tail.length + 1 + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  rfl

theorem ringPrev_three_1 (m m1 : BitVec 64) (mid : List (BitVec 64)) (mLast : BitVec 64) :
    ringPrev (m :: m1 :: (mid ++ [mLast])) 1 = m := by
  unfold ringPrev
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
    List.length_append, List.length_nil, Nat.zero_add]
  have hlen : 1 + (mid.length + 1 + 1 + 1) - 1 = mid.length + 1 + 1 + 1 := by omega
  rw [hlen, Nat.mod_self]
  rfl

theorem ringNext_three_1 (m m1 : BitVec 64) (mid : List (BitVec 64)) (mLast : BitVec 64) :
    ringNext (m :: m1 :: (mid ++ [mLast])) 1 = ringNext (m1 :: (mid ++ [mLast])) 0 := by
  unfold ringNext
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
    List.length_append, List.length_nil]
  have hm1 : (1 + 1) % (mid.length + 1 + 1 + 1) = 2 := Nat.mod_eq_of_lt (by omega)
  have hm0 : (0 + 1) % (mid.length + 1 + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  rw [hm1, hm0]
  rfl

theorem ringPrev_three_head_rest (m1 : BitVec 64) (mid : List (BitVec 64)) (mLast : BitVec 64) :
    ringPrev (m1 :: (mid ++ [mLast])) 0 = mLast := by
  unfold ringPrev
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
    List.length_append, List.length_nil, Nat.zero_add]
  have hm : (mid.length + 1 + 1 - 1) % (mid.length + 1 + 1) = mid.length + 1 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hm]
  change (mid ++ [mLast]).getD mid.length 0#64 = mLast
  simp [List.getD]

theorem ringPrev_three_last (m m1 : BitVec 64) (mid : List (BitVec 64)) (mLast : BitVec 64) :
    ringPrev (m :: m1 :: (mid ++ [mLast])) (mid.length + 2) =
      ringPrev (m1 :: (mid ++ [mLast])) (mid.length + 1) := by
  unfold ringPrev
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
    List.length_append, List.length_nil]
  have h1 : (mid.length + 2 + (mid.length + 1 + 1 + 1) - 1) % (mid.length + 1 + 1 + 1) =
      mid.length + 1 := by
    have heq : mid.length + 2 + (mid.length + 1 + 1 + 1) - 1 =
        (mid.length + 1) + 1 * (mid.length + 1 + 1 + 1) := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : (mid.length + 1 + (mid.length + 1 + 1) - 1) % (mid.length + 1 + 1) = mid.length := by
    have heq : mid.length + 1 + (mid.length + 1 + 1) - 1 =
        mid.length + 1 * (mid.length + 1 + 1) := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  rfl

theorem ringNext_three_last_old (m m1 : BitVec 64) (mid : List (BitVec 64)) (mLast : BitVec 64) :
    ringNext (m :: m1 :: (mid ++ [mLast])) (mid.length + 2) = m := by
  unfold ringNext
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
    List.length_append, List.length_nil]
  have h : mid.length + 2 + 1 = mid.length + 1 + 1 + 1 := by omega
  rw [h, Nat.mod_self]
  rfl

theorem ringNext_three_last_new (m1 : BitVec 64) (mid : List (BitVec 64)) (mLast : BitVec 64) :
    ringNext (m1 :: (mid ++ [mLast])) (mid.length + 1) = m1 := by
  unfold ringNext
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
    List.length_append, List.length_nil]
  rw [Nat.mod_self]
  rfl

theorem ringPrev_three_mid (m m1 : BitVec 64) (mid : List (BitVec 64)) (mLast : BitVec 64)
    {j : Nat} (hj : j < mid.length) :
    ringPrev (m :: m1 :: (mid ++ [mLast])) (j + 2) =
      ringPrev (m1 :: (mid ++ [mLast])) (j + 1) := by
  unfold ringPrev
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
    List.length_append, List.length_nil]
  have h1 : (j + 2 + (mid.length + 1 + 1 + 1) - 1) % (mid.length + 1 + 1 + 1) = j + 1 := by
    have heq : j + 2 + (mid.length + 1 + 1 + 1) - 1 =
        (j + 1) + 1 * (mid.length + 1 + 1 + 1) := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : (j + 1 + (mid.length + 1 + 1) - 1) % (mid.length + 1 + 1) = j := by
    have heq : j + 1 + (mid.length + 1 + 1) - 1 =
        j + 1 * (mid.length + 1 + 1) := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  rfl

theorem ringNext_three_mid (m m1 : BitVec 64) (mid : List (BitVec 64)) (mLast : BitVec 64)
    {j : Nat} (hj : j < mid.length) :
    ringNext (m :: m1 :: (mid ++ [mLast])) (j + 2) =
      ringNext (m1 :: (mid ++ [mLast])) (j + 1) := by
  unfold ringNext
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
    List.length_append, List.length_nil]
  have h1 : (j + 2 + 1) % (mid.length + 1 + 1 + 1) = j + 3 := Nat.mod_eq_of_lt (by omega)
  have h2 : (j + 1 + 1) % (mid.length + 1 + 1) = j + 2 := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  rfl

theorem popFreeMeta_post {st : MallocngState} {m : BitVec 64} {rest : List (BitVec 64)}
    (hinv : MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = m :: rest) :
    AllocMetaPostPure st { st with freeMetaRing := rest } m := by
  rcases hinv with ⟨hinit_le, hmmap, havc, hsh, husg, hunm, hbnc, hact, _,
    hav_pos, hava_pos, hbmin, hblim, hble, hbcur, hbrk0, hbrkne,
    htail_iff, hlast, hma_nd, hma_wf, hfm_nd, hfm_wf,
    hgid_nd, hgma_nd, hfm_disj, hg_wf, hpar, hrings, hunqueued, hphys, hsh_lb⟩
  rw [hring] at hfm_nd
  have hm_not_rest : m ∉ rest := (List.nodup_cons.mp hfm_nd).1
  have hrest_nd : rest.Nodup := (List.nodup_cons.mp hfm_nd).2
  have hm_mem : m ∈ st.freeMetaRing := by rw [hring]; exact List.mem_cons_self
  obtain ⟨hm_ne0, ma, hma_mem, k, hk_lt, hm_eq⟩ := hfm_wf m hm_mem
  obtain ⟨_, hma_pg, hma_min, hma_lim, hma_cs⟩ := hma_wf ma hma_mem
  have hgeom := carvedSlot_geometry hma_pg hma_min hma_lim (Nat.lt_of_lt_of_le hk_lt hma_cs)
  rw [← hm_eq] at hgeom
  have hm_not_grp : m ∉ st.groups.map GroupDesc.metaAddr := hfm_disj m hm_mem
  have hinv' : MallocngStateInv { st with freeMetaRing := rest } := by
    unfold MallocngStateInv
    dsimp only
    refine ⟨hinit_le, hmmap, havc, hsh, husg, hunm, hbnc, hact,
      fun h0 => by omega,
      hav_pos, hava_pos, hbmin, hblim, hble, hbcur, hbrk0, hbrkne,
      htail_iff, hlast, hma_nd, hma_wf, hrest_nd,
      fun x hx => hfm_wf x (by rw [hring]; exact List.mem_cons_of_mem m hx),
      hgid_nd, hgma_nd,
      fun x hx => hfm_disj x (by rw [hring]; exact List.mem_cons_of_mem m hx),
      hg_wf, hpar, hrings, hunqueued, hphys, hsh_lb⟩
  exact ⟨hinv', hinit, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hm_ne0, hgeom.2.2.1, hgeom.2.2.2.1, hgeom.2.2.2.2,
    ⟨ma, hma_mem, k, hk_lt, hm_eq⟩, hm_not_rest,
    ⟨hm_not_grp, Nat.le_succ _, AllocSlotMetaMono.refl st⟩⟩

/-! ## 4. Transition 3: `carveAvailMeta` (`freeMetaRing = []`, `0 < availMetaCount`) -/

def carveAvailMetaState (st : MallocngState) (idx : Nat) (ma' : MetaAreaDesc) : MallocngState :=
  { st with
    availMeta := st.availMeta + 40#64
    availMetaCount := st.availMetaCount - 1
    metaAreas := st.metaAreas.set idx ma' }

/-- When `0 < st.availMetaCount`, locates the unique active `meta_area` index `idx` and proves
    that bumping `carvedSlots` by `1` preserves `MallocngStateInv` and `AllocMetaPostPure`. -/
theorem carveAvailMeta_exists {st : MallocngState}
    (hinv : MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (hav : 0 < st.availMetaCount) :
    ∃ (idx : Nat) (hidx : idx < st.metaAreas.length),
      let ma := st.metaAreas[idx]'hidx
      let ma' : MetaAreaDesc := { ma with carvedSlots := ma.carvedSlots + 1 }
      st.availMeta = ma.base + BitVec.ofNat 64 (24 + 40 * ma.carvedSlots) ∧
      ma.carvedSlots < META_AREA_NSLOTS ∧
      40 * (META_AREA_NSLOTS - ma.carvedSlots) =
        16 + 24 + 40 * (META_AREA_NSLOTS - (ma.carvedSlots + 1)) ∧
      AllocMetaPostPure st (carveAvailMetaState st idx ma') st.availMeta := by
  rcases hinv with ⟨hinit_le, hmmap, havc, hsh, husg, hunm, hbnc, hact, _,
    hav_pos, hava_pos, hbmin, hblim, hble, hbcur, hbrk0, hbrkne,
    htail_iff, hlast, hma_nd, hma_wf, hfm_nd, _,
    hgid_nd, hgma_nd, hfm_disj, hg_wf, hpar, hrings, hunqueued, hphys, hsh_lb⟩
  obtain ⟨hm_ne0, hm_al8, hm_ge24, hm_le4096, ma0, hma0_mem, hma0_base, hma0_off, hma0_sum⟩ :=
    hav_pos hav
  obtain ⟨idx, hidx, hma_eq⟩ := List.mem_iff_getElem.mp hma0_mem
  refine ⟨idx, hidx, ?_⟩
  dsimp only
  rw [hma_eq]
  obtain ⟨hma_ne0, hma_pg, hma_min, hma_lim, hma_cs⟩ := hma_wf ma0 hma0_mem
  have hns : META_AREA_NSLOTS = 101 := rfl
  have hk_lt : ma0.carvedSlots < META_AREA_NSLOTS := by omega
  have hm_base_nat : ma0.base.toNat = st.availMeta.toNat - st.availMeta.toNat % 4096 := by
    have hsub_le : st.availMeta.toNat - st.availMeta.toNat % 4096 ≤ st.availMeta.toNat :=
      Nat.sub_le _ _
    have hlt64 : st.availMeta.toNat - st.availMeta.toNat % 4096 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt hsub_le st.availMeta.isLt
    rw [hma0_base, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hm_nat_decomp : st.availMeta.toNat = ma0.base.toNat + (24 + 40 * ma0.carvedSlots) := by
    have hmod_le : st.availMeta.toNat % 4096 ≤ st.availMeta.toNat := Nat.mod_le _ _
    omega
  have hm_eq : st.availMeta = ma0.base + BitVec.ofNat 64 (24 + 40 * ma0.carvedSlots) := by
    apply BitVec.eq_of_toNat_eq
    rw [hm_nat_decomp, bv_add_small_toNat (by omega)]
  have hgeom := carvedSlot_geometry hma_pg hma_min hma_lim hk_lt
  rw [← hm_eq] at hgeom
  have hrem_split :
      40 * (META_AREA_NSLOTS - ma0.carvedSlots) =
        16 + 24 + 40 * (META_AREA_NSLOTS - (ma0.carvedSlots + 1)) := by omega
  let ma' : MetaAreaDesc := { ma0 with carvedSlots := ma0.carvedSlots + 1 }
  have hmap_base_eq :
      (st.metaAreas.set idx ma').map MetaAreaDesc.base = st.metaAreas.map MetaAreaDesc.base := by
    rw [List.map_set]
    have hbase_same : ma'.base = (st.metaAreas.map MetaAreaDesc.base)[idx]'(by simp [hidx]) := by
      simp [ma', hma_eq]
    rw [hbase_same, List.set_getElem_self]
  have hold_carved : ∀ x : BitVec 64,
      (∃ ma1 ∈ st.metaAreas, ∃ k < ma1.carvedSlots, x = ma1.base + BitVec.ofNat 64 (24 + 40 * k)) →
      (∃ ma2 ∈ st.metaAreas.set idx ma', ∃ k < ma2.carvedSlots,
        x = ma2.base + BitVec.ofNat 64 (24 + 40 * k)) := by
    rintro x ⟨ma1, hma1, k, hk, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hma1
    by_cases hji : j = idx
    · subst hji
      rw [hma_eq] at hk ⊢
      exact ⟨ma', mem_set_self hidx ma', k, by dsimp [ma']; omega, rfl⟩
    · refine ⟨st.metaAreas[j]'hj, ?_, k, hk, rfl⟩
      have hj' : j < (st.metaAreas.set idx ma').length := by simp [hj]
      have hget : (st.metaAreas.set idx ma')[j]'hj' = st.metaAreas[j]'hj :=
        List.getElem_set_ne (Ne.symm hji) hj'
      exact hget ▸ List.getElem_mem hj'
  have hm_fresh_grp : st.availMeta ∉ st.groups.map GroupDesc.metaAddr := by
    intro hmem
    obtain ⟨g, hg, hg_eq⟩ := List.mem_map.mp hmem
    obtain ⟨_, _, ⟨ma1, hma1, k, hk, hg_ma⟩, _⟩ := hg_wf g hg
    have heq_slot : ma1.base + BitVec.ofNat 64 (24 + 40 * k) =
        ma0.base + BitVec.ofNat 64 (24 + 40 * ma0.carvedSlots) := by
      rw [← hg_ma, hg_eq, hm_eq]
    obtain ⟨_, hma1_pg, _, hma1_lim, hma1_cs⟩ := hma_wf ma1 hma1
    obtain ⟨hbase_eq, _⟩ := carvedSlot_inj hma1_pg hma1_lim hma_pg hma_lim
      (Nat.lt_of_lt_of_le hk hma1_cs) hk_lt heq_slot
    have hma1_eq : ma1 = ma0 := nodup_map_eq hma_nd hma1 hma0_mem hbase_eq
    subst hma1_eq
    omega
  have hmprot_set :
      mprotectMetaCount (st.metaAreas.set idx ma') = mprotectMetaCount st.metaAreas := by
    have hfm_eq : ma'.fromMmap = (st.metaAreas[idx]'hidx).fromMmap := by
      simp [ma', hma_eq]
    have haux : ∀ (as : List MetaAreaDesc) (i : Nat) (hi : i < as.length) (x : MetaAreaDesc),
        x.fromMmap = (as[i]'hi).fromMmap →
        mprotectMetaCount (as.set i x) = mprotectMetaCount as := by
      intro as
      induction as with
      | nil => intro _ hi; nomatch hi
      | cons hd tl ih =>
        intro i hi x hx
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hx
          unfold mprotectMetaCount
          simp only [List.set_cons_zero, List.filter_cons, hx]
          cases hd.fromMmap <;> rfl
        | succ k =>
          have hk : k < tl.length := Nat.lt_of_succ_lt_succ hi
          have hih := ih k hk x (by simpa using hx)
          unfold mprotectMetaCount at hih ⊢
          simp only [List.set_cons_succ, List.filter_cons]
          cases hd.fromMmap <;> simp [hih]
    exact haux st.metaAreas idx hidx ma' hfm_eq
  have hinv' : MallocngStateInv (carveAvailMetaState st idx ma') := by
    unfold MallocngStateInv carveAvailMetaState
    dsimp only
    refine ⟨hinit_le, hmmap, (by omega), hsh, husg, hunm, hbnc, hact,
      (fun h0 => by omega),
      ?_, hava_pos, hbmin, hblim, hble, (by simpa using hbcur),
      (fun h0 => by obtain ⟨hemp, _, _⟩ := hbrk0 h0; rw [hemp] at hidx; nomatch hidx),
      hbrkne, ?_, ?_, ?_, ?_, hfm_nd,
      (fun x hx => by rw [hring] at hx; nomatch hx),
      hgid_nd, hgma_nd, hfm_disj, ?_, hpar, hrings, hunqueued,
      (by simpa using hphys), ⟨by rw [hmprot_set]; exact hsh_lb.1, hsh_lb.2⟩⟩
    · intro hav'
      have hav_gt1 : 1 < st.availMetaCount := by omega
      have hnext_nat : (st.availMeta + 40#64).toNat =
          ma0.base.toNat + (24 + 40 * (ma0.carvedSlots + 1)) := by
        rw [BitVec.toNat_add, hm_nat_decomp]
        change (ma0.base.toNat + (24 + 40 * ma0.carvedSlots) + 40) % 2 ^ 64 = _
        rw [Nat.mod_eq_of_lt (lim_lt_pow64 (by omega))]
        omega
      have hoff_lt : 24 + 40 * (ma0.carvedSlots + 1) < 4096 := by omega
      have hmod4096 : (st.availMeta + 40#64).toNat % 4096 = 24 + 40 * (ma0.carvedSlots + 1) := by
        rw [hnext_nat]
        have hdiv : ma0.base.toNat = ma0.base.toNat / 4096 * 4096 :=
          (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hma_pg)).symm
        rw [hdiv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff_lt]
      refine ⟨?_, ?_, (by rw [hmod4096]; omega), (by rw [hmod4096]; omega),
        ⟨ma', mem_set_self hidx ma', ?_, ?_, ?_⟩⟩
      · intro hz
        have hzn : (st.availMeta + 40#64).toNat = 0 := by rw [hz]; rfl
        omega
      · rw [hnext_nat]; omega
      · dsimp only [ma']
        rw [hmod4096, hnext_nat]
        have hsub : ma0.base.toNat + (24 + 40 * (ma0.carvedSlots + 1)) -
            (24 + 40 * (ma0.carvedSlots + 1)) = ma0.base.toNat := by omega
        rw [hsub]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ma0.base.isLt]
      · dsimp only [ma']; omega
      · dsimp only [ma']; omega
    · constructor
      · intro hset_nil
        have hlen0 : (st.metaAreas.set idx ma').length = 0 := by rw [hset_nil]; rfl
        rw [List.length_set] at hlen0
        omega
      · intro htail0
        have hemp := htail_iff.mpr htail0
        rw [hemp] at hidx; nomatch hidx
    · intro x hx
      rw [List.getLast?_eq_getElem?, List.length_set] at hx
      have hlast_old : st.metaAreas.getLast? = some (st.metaAreas[st.metaAreas.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      obtain ⟨hl_base, hl_next⟩ := hlast _ hlast_old
      by_cases hlast_idx : st.metaAreas.length - 1 = idx
      · rw [hlast_idx, List.getElem?_set_self hidx] at hx
        injection hx with hx_eq; subst hx_eq
        simp only [hlast_idx, hma_eq] at hl_base hl_next
        exact ⟨hl_base, hl_next⟩
      · rw [List.getElem?_set_ne (Ne.symm hlast_idx), List.getElem?_eq_getElem (by omega)] at hx
        injection hx with hx_eq; subst hx_eq
        exact ⟨hl_base, hl_next⟩
    · rw [hmap_base_eq]; exact hma_nd
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      have hj_old : j < st.metaAreas.length := by simpa using hj
      by_cases hji : j = idx
      · subst hji
        rw [List.getElem_set_self]
        exact ⟨hma_ne0, hma_pg, hma_min, hma_lim, by dsimp [ma']; omega⟩
      · rw [List.getElem_set_ne (Ne.symm hji)]
        exact hma_wf _ (List.getElem_mem hj_old)
    · intro g hg
      have hwf := hg_wf g hg
      exact ⟨hwf.1, hwf.2.1, hold_carved g.metaAddr hwf.2.2.1, hwf.2.2.2⟩
  refine ⟨hm_eq, hk_lt, hrem_split,
    hinv', hinit, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hm_ne0, hgeom.2.2.1, hgeom.2.2.2.1, hgeom.2.2.2.2,
    ⟨ma', mem_set_self hidx ma', ma0.carvedSlots, (by dsimp [ma']; omega), hm_eq⟩,
    (by change st.availMeta ∉ st.freeMetaRing; rw [hring]; intro h; nomatch h),
    ⟨hm_fresh_grp, by simp [carveAvailMetaState], fun ma1 hma1 => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hma1
      by_cases hji : j = idx
      · subst hji
        exact ⟨ma', mem_set_self hidx ma', by simp [ma', hma_eq], by dsimp [ma']; rw [hma_eq]; omega⟩
      · have hj' : j < (st.metaAreas.set idx ma').length := by simp [hj]
        have hget : (st.metaAreas.set idx ma')[j]'hj' = st.metaAreas[j]'hj :=
          List.getElem_set_ne (Ne.symm hji) hj'
        exact ⟨st.metaAreas[j]'hj, hget ▸ List.getElem_mem hj', rfl, Nat.le_refl _⟩⟩⟩

/-! ## 5. Transition 4: `appendMetaArea` (`0x2a0 .. 0x2f4` + `0x26c .. 0x288`) & `SYS_brk` / Shift Helpers -/

/-- When `st.availMetaAreas = 0` under `MallocngStateInv`, `st.metaAllocShift ≤ 23` (so
    `4096 * (2 <<< st.metaAllocShift) ≤ 2 ^ 36`), because `metaAllocShift = 24` would require
    `33,554,406` allocated `meta_area` pages (`> 127.99 GiB > MAX_HEAP_PHYS_INIT = 120 GiB`)! -/
theorem metaAllocShift_le_23_of_avail0 {st : MallocngState}
    (hinv : MallocngStateInv st) (hav0 : st.availMetaAreas = 0) :
    st.metaAllocShift ≤ 23 := by
  rcases hinv with ⟨_, _, _, hsh24, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hphys, ⟨hlb, _⟩⟩
  by_cases hlt : st.metaAllocShift ≤ 23
  · exact hlt
  · exfalso
    have heq24 : st.metaAllocShift = 24 := by omega
    have hge := hlb (by omega)
    rw [heq24, hav0] at hge
    have hm_le := mprotectMetaCount_le_length st.metaAreas
    have hpow25 : (2 : Nat) ^ 25 - 2 - 2 * 24 = 33554382 := by decide
    have hmax : MAX_HEAP_PHYS_INIT = 128849018880 := by decide
    omega

/-- Bitwise page-up alignment in `__malloc_alloc_meta+0x1b4..0x1c0`:
    `((-x0) &&& 4095#64) + x0 = BitVec.ofNat 64 ((x0.toNat + 4095) / 4096 * 4096)`. -/
theorem brk_alignUp4096_bv {x0 : BitVec 64} (hlim : x0.toNat + 4096 ≤ PURE_USER_VA_LIMIT) :
    let aligned := (x0.toNat + 4095) / 4096 * 4096
    (((-x0) &&& 4095#64) + x0) = BitVec.ofNat 64 aligned ∧
    aligned % 4096 = 0 ∧
    x0.toNat ≤ aligned ∧
    aligned ≤ x0.toNat + 4095 := by
  intro aligned
  have hand : ((-x0) &&& 4095#64).toNat = (-x0).toNat % 4096 := by
    rw [BitVec.toNat_and]
    change (-x0).toNat &&& (2 ^ 12 - 1) = (-x0).toNat % 4096
    exact Nat.and_two_pow_sub_one_eq_mod (-x0).toNat 12
  have hneg_mod : (-x0).toNat % 4096 = (4096 - x0.toNat % 4096) % 4096 := by
    rw [BitVec.toNat_neg]
    by_cases hx0 : x0.toNat = 0
    · simp [hx0]
    · have hlt64 : x0.toNat < 2 ^ 64 := x0.isLt
      have hpos64 : 2 ^ 64 - x0.toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hpos64]
      have hdiv64 : (2 : Nat) ^ 64 = 4096 * (2 ^ 52) := by decide
      omega
  have hsum : ((-x0) &&& 4095#64).toNat + x0.toNat = aligned := by
    rw [hand, hneg_mod]
    dsimp only [aligned]
    omega
  have hal_lt64 : aligned < 2 ^ 64 := lim_lt_pow64 (by dsimp [aligned]; omega)
  refine ⟨?_, by dsimp [aligned]; omega, by dsimp [aligned]; omega, by dsimp [aligned]; omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hsum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hal_lt64]

/-- Append a newly mapped/unprotected `4096`-byte `meta_area` page `p` (disjoint from existing
    `st.metaAreas`) and carve its first `40`-byte `struct meta` slot `m = p + 24#64`. -/
def appendMetaAreaState (st : MallocngState) (p : BitVec 64) (fromMmap : Bool)
    (newAvailAreas newShift : Nat) (newCtxBrk newBrkCur : BitVec 64)
    (vgTag : Nat := 0) : MallocngState :=
  let newMa : MetaAreaDesc :=
    { base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := vgTag }
  let newMetaAreas :=
    match st.metaAreas.getLast? with
    | none => [newMa]
    | some lastMa =>
        st.metaAreas.take (st.metaAreas.length - 1) ++ [{ lastMa with next := p }, newMa]
  { st with
    availMeta := p + 64#64
    availMetaCount := 100
    availMetaAreas := newAvailAreas
    metaAllocShift := newShift
    metaAreaHead := if st.metaAreaTail == 0#64 then p else st.metaAreaHead
    metaAreaTail := p
    availMetaAreaBrk := p + 4096#64
    ctxBrk := newCtxBrk
    brkCur := newBrkCur
    metaAreas := newMetaAreas }

private theorem append_areas_props (areas : List MetaAreaDesc) (p : BitVec 64)
    (fromMmap : Bool) (vgTag : Nat := 0) :
    let newMa : MetaAreaDesc :=
      { base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := vgTag }
    let out :=
      match areas.getLast? with
      | none => [newMa]
      | some lastMa => areas.take (areas.length - 1) ++ [{ lastMa with next := p }, newMa]
    out.length = areas.length + 1 ∧
    mprotectMetaCount out = mprotectMetaCount areas + (if fromMmap then 1 else 0) ∧
    out.map MetaAreaDesc.base = areas.map MetaAreaDesc.base ++ [p] ∧
    out.getLast? = some newMa ∧
    newMa ∈ out ∧
    (∀ ma1 ∈ areas, ∃ ma2 ∈ out, ma2.base = ma1.base ∧ ma2.carvedSlots = ma1.carvedSlots) ∧
    (∀ ma' ∈ out, (ma' = newMa) ∨
      (∃ ma ∈ areas, ma'.base = ma.base ∧ ma'.carvedSlots = ma.carvedSlots)) := by
  intro newMa out
  cases hgl : areas.getLast? with
  | none =>
    have hemp : areas = [] := List.getLast?_eq_none_iff.mp hgl
    subst hemp
    simp only [out, List.getLast?_nil]
    refine ⟨rfl, ?_, rfl, rfl, List.mem_singleton.mpr rfl,
      (fun _ h => by cases h),
      (fun ma' h => Or.inl (List.mem_singleton.mp h))⟩
    unfold mprotectMetaCount
    cases fromMmap <;> rfl
  | some lastMa =>
    have hlen_pos : 0 < areas.length := by
      cases areas with
      | nil => simp at hgl
      | cons _ _ => simp
    have hsplit_old : areas = areas.take (areas.length - 1) ++ [lastMa] := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hgl
      injection hgl with hlast_eq
      rw [← hlast_eq]
      conv => lhs; rw [← List.take_append_drop (areas.length - 1) areas]
      congr 1
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp only [List.getElem_drop]
        have hi0 : i = 0 := by simp at h2; omega
        subst hi0; simp
    have hlen_take : (areas.take (areas.length - 1)).length = areas.length - 1 :=
      List.length_take_of_le (by omega)
    have hout_eq : out = areas.take (areas.length - 1) ++ [{ lastMa with next := p }, newMa] := by
      simp [out, hgl]
    rw [hout_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hlen_take]; omega
    · conv => rhs; rw [hsplit_old]
      rw [mprotectMetaCount_append, mprotectMetaCount_append]
      have hlast_mc : mprotectMetaCount [{ lastMa with next := p }, newMa] =
          mprotectMetaCount [lastMa] + (if fromMmap then 1 else 0) := by
        unfold mprotectMetaCount
        dsimp only [newMa]
        cases hfl : lastMa.fromMmap <;> cases fromMmap <;> simp [hfl]
      rw [hlast_mc, Nat.add_assoc]
    · conv => rhs; rw [hsplit_old]
      simp [List.map_append, newMa]
    · have hassoc : areas.take (areas.length - 1) ++ [{ lastMa with next := p }, newMa] =
          (areas.take (areas.length - 1) ++ [{ lastMa with next := p }]) ++ [newMa] := by
        simp [List.append_assoc]
      rw [hassoc]
      exact List.getLast?_concat
    · simp
    · intro ma1 hma1
      rw [hsplit_old, List.mem_append, List.mem_singleton] at hma1
      rcases hma1 with htake | hma1_eq
      · exact ⟨ma1, List.mem_append_left _ htake, rfl, rfl⟩
      · rw [hma1_eq]
        exact ⟨{ lastMa with next := p }, (by simp), rfl, rfl⟩
    · intro ma' hma'
      rw [List.mem_append] at hma'
      rcases hma' with htake | htwo
      · right
        refine ⟨ma', ?_, rfl, rfl⟩
        rw [hsplit_old]; exact List.mem_append_left _ htake
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
        rcases htwo with rfl | rfl
        · right
          refine ⟨lastMa, ?_, rfl, rfl⟩
          rw [hsplit_old]; simp
        · exact Or.inl rfl

theorem appendMetaArea_post {st : MallocngState} {p : BitVec 64} {fromMmap : Bool}
    {newAvailAreas newShift : Nat} {newCtxBrk newBrkCur : BitVec 64} {vgTag : Nat}
    (hinv : MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (hp_pg : p.toNat % 4096 = 0)
    (hp_min : PURE_MMAP_MIN_ADDR ≤ p.toNat)
    (hp_lim : p.toNat + 4096 + 4096 * newAvailAreas ≤ PURE_USER_VA_LIMIT)
    (hp_fresh : ∀ ma ∈ st.metaAreas, p ≠ ma.base)
    (hsh_le : newShift ≤ 24)
    (hbrk_ge : st.brkStart.toNat ≤ newBrkCur.toNat)
    (hbrk_le : newBrkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1))
    (hctx_nz : newCtxBrk ≠ 0#64)
    (hctx_wf : newCtxBrk ≠ -1#64 → newCtxBrk = newBrkCur ∧ newCtxBrk.toNat % 4096 = 0)
    (hphys_new : 4096 * (st.metaAreas.length + 1) +
      (st.groups.map GroupDesc.physBytes).sum ≤ MAX_HEAP_PHYS_INIT)
    (hsh_lb_new : 0 < newShift →
      (2 ^ (newShift + 1) - 2 - 2 * newShift) ≤
        (mprotectMetaCount st.metaAreas + (if fromMmap then 1 else 0)) + newAvailAreas) :
    AllocMetaPostPure st
      (appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur vgTag)
      (p + 24#64) := by
  rcases hinv with ⟨_, hmmap, _, _, husg, hunm, hbnc, hact, _,
    _, _, hbmin, hblim, _, _, _, _,
    _, _, hma_nd, hma_wf, hfm_nd, _,
    hgid_nd, hgma_nd, hfm_disj, hg_wf, hpar, hrings, hunqueued, _, ⟨_, h32_grp⟩⟩
  have hp_ne0 : p ≠ 0#64 := by
    intro hz; have hzn : p.toNat = 0 := by rw [hz]; rfl
    have : PURE_MMAP_MIN_ADDR = 65536 := rfl
    omega
  obtain ⟨hlen', hmprot', hmap', hlast', hnew_mem, hold_lift, hmem_cases⟩ :=
    append_areas_props st.metaAreas p fromMmap vgTag
  let newMa : MetaAreaDesc :=
    { base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := vgTag }
  have hnd' : ((appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur vgTag).metaAreas.map
      MetaAreaDesc.base).Nodup := by
    dsimp only [appendMetaAreaState]
    rw [hmap', List.nodup_append]
    refine ⟨hma_nd, by simp, ?_⟩
    intro x hx y hy heq
    rw [List.mem_singleton.mp hy] at heq
    obtain ⟨ma, hma, rfl⟩ := List.mem_map.mp hx
    exact hp_fresh ma hma heq.symm
  have hgeom := carvedSlot_geometry hp_pg hp_min (by omega) (k := 0) (by decide)
  have hm_fresh_grp : (p + 24#64) ∉ st.groups.map GroupDesc.metaAddr := by
    intro hmem
    obtain ⟨g, hg, hg_eq⟩ := List.mem_map.mp hmem
    obtain ⟨_, _, ⟨ma1, hma1, k, hk, hg_ma⟩, _⟩ := hg_wf g hg
    obtain ⟨_, hma1_pg, _, hma1_lim, hma1_cs⟩ := hma_wf ma1 hma1
    have heq_slot : ma1.base + BitVec.ofNat 64 (24 + 40 * k) =
        p + BitVec.ofNat 64 (24 + 40 * 0) := by
      change _ = p + 24#64
      rw [← hg_ma, hg_eq]
    obtain ⟨hb_eq, _⟩ := carvedSlot_inj hma1_pg hma1_lim hp_pg (by omega)
      (Nat.lt_of_lt_of_le hk hma1_cs) (by decide) heq_slot
    exact hp_fresh ma1 hma1 hb_eq.symm
  have hinv' : MallocngStateInv
      (appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur vgTag) := by
    unfold MallocngStateInv appendMetaAreaState
    dsimp only
    refine ⟨(by omega), hmmap, (by decide), hsh_le, husg, hunm, hbnc, hact,
      (fun h0 => by omega),
      ?_, ?_, hbmin, hblim, hbrk_ge,
      (by rw [hlen']; exact hbrk_le),
      (fun h0 => absurd h0 hctx_nz),
      (fun ⟨_, hne1⟩ => hctx_wf hne1),
      ?_, ?_, hnd', ?_, hfm_nd,
      (fun x hx => by rw [hring] at hx; nomatch hx),
      hgid_nd, hgma_nd, hfm_disj, ?_, hpar, hrings, hunqueued,
      (by rw [hlen']; exact hphys_new),
      ⟨by rw [hmprot']; exact hsh_lb_new, h32_grp⟩⟩
    · intro _
      have hp64_nat : (p + 64#64).toNat = p.toNat + 64 := by
        rw [BitVec.toNat_add]
        change (p.toNat + 64) % 2 ^ 64 = p.toNat + 64
        exact Nat.mod_eq_of_lt (lim_lt_pow64 (by omega))
      have hmod64 : (p + 64#64).toNat % 4096 = 64 := by
        rw [hp64_nat]
        have hdiv : p.toNat = p.toNat / 4096 * 4096 :=
          (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hp_pg)).symm
        rw [hdiv, Nat.add_comm, Nat.add_mul_mod_self_right]
      refine ⟨?_, ?_, (by rw [hmod64]; omega), (by rw [hmod64]; omega),
        ⟨newMa, hnew_mem, ?_, (by dsimp only [newMa]; rw [hmod64]),
          rfl⟩⟩
      · intro hz
        have hzn : (p + 64#64).toNat = 0 := by rw [hz]; rfl
        omega
      · rw [hp64_nat]; omega
      · dsimp only [newMa]
        rw [hmod64, hp64_nat, Nat.add_sub_cancel]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt p.isLt]
    · intro hav'
      have hp4096_nat : (p + 4096#64).toNat = p.toNat + 4096 := by
        rw [BitVec.toNat_add]
        change (p.toNat + 4096) % 2 ^ 64 = p.toNat + 4096
        exact Nat.mod_eq_of_lt (lim_lt_pow64 (by omega))
      rw [hp4096_nat]
      exact ⟨by omega, by omega, by omega⟩
    · constructor
      · intro hemp'
        have hz : (match st.metaAreas.getLast? with
          | none => [newMa]
          | some lastMa => st.metaAreas.take (st.metaAreas.length - 1) ++
              [{ lastMa with next := p }, newMa]).length = 0 := by rw [hemp']; rfl
        rw [hlen'] at hz
        omega
      · intro htail0
        exact absurd htail0 hp_ne0
    · intro x hx
      rw [hlast'] at hx
      injection hx with hx_eq; subst hx_eq
      exact ⟨rfl, rfl⟩
    · intro ma' hma'
      rcases hmem_cases ma' hma' with rfl | ⟨ma, hma, hb, hcs⟩
      · dsimp only [newMa]
        have hns : META_AREA_NSLOTS = 101 := rfl
        exact ⟨hp_ne0, hp_pg, hp_min, (by omega), (by omega)⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hma_wf ma hma
        rw [hb, hcs]
        exact ⟨h1, h2, h3, h4, h5⟩
    · intro g hg
      have hwf := hg_wf g hg
      refine ⟨hwf.1, hwf.2.1, ?_, hwf.2.2.2⟩
      obtain ⟨ma1, hma1, k, hk, hg_eq⟩ := hwf.2.2.1
      obtain ⟨ma2, hma2, hb2, hcs2⟩ := hold_lift ma1 hma1
      exact ⟨ma2, hma2, k, hcs2 ▸ hk, hb2 ▸ hg_eq⟩
  exact ⟨hinv', hinit, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2.1, hgeom.2.2.2.2,
    ⟨newMa, hnew_mem, 0, (by dsimp [newMa]; omega), rfl⟩,
    (by change (p + 24#64) ∉ st.freeMetaRing; rw [hring]; intro h; nomatch h),
    ⟨hm_fresh_grp, by dsimp only [appendMetaAreaState]; rw [hlen']; omega, fun ma1 hma1 => by
      obtain ⟨ma2, hma2, hb2, hcs2⟩ := hold_lift ma1 hma1
      exact ⟨ma2, hma2, hb2, by omega⟩⟩⟩

end VerifiedLibraries.Mallocng.Pure
end
