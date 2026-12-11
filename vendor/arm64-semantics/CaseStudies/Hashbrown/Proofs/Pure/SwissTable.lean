/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import CaseStudies.Hashbrown.Proofs.Pure.Defs
public import CaseStudies.Hashbrown.Proofs.Pure.ControlGroup
public import CaseStudies.Hashbrown.Proofs.Pure.CliModel

/-!
# Pure `SwissTable` Probe Completeness, Capacity, & Invariant Preservation (`CaseStudies.Hashbrown.Proofs.Pure.SwissTable`)

Pure mathematical theory for `hashbrown` v0.17.1 (`RawTable<(u64, u64)>` with `FxBuildHasher` and
8-byte AArch64 NEON control groups):

1. **Non-vacuity witness & `SwissTableInv` projections** (`SwissTableInv_empty`, bucket-count
   partition, guaranteed `.empty` bucket existence, key uniqueness, and `items = m.length`),
2. **Triangular probe completeness mod `2^n` & guaranteed probe termination** (`triNum`,
   `probeGroupPos_succ`, `triNum_surj_mod_pow2`, `four_window_covers_bucket`,
   `ge_eight_covers_bucket`, `SwissTableInv_first_empty_group`,
   `SwissTableInv_first_special_group`),
3. **`capacityToBuckets`, `fullCapacity`, & AArch64 `umulh + clz` equivalence**
   (`capacityToBuckets_spec`, `capacityToBuckets_spec_of_le_4096`, `capacityToBuckets_double`,
   `hwCapacityToBucketsSmall_eq`, `hwCapacityToBucketsLarge_eq`),
4. **Pure operation soundness & preservation (`SwissTableInv` + `RefinesAssocMap`)**:
   - `new`, `with_capacity`, and `clear` (both `items = 0` fast-path and `memset` path),
   - `lookup` (`get` and `contains_key` hit/miss soundness + inner bitmask loop helper),
   - `remove` (`tz + lz ≤ 7` `.empty` erasure pigeonhole proof + `tz + lz ≥ 8` `.deleted`
     tombstone proof),
   - `insert` (`insert_overwrite`, `insert_vacant`, and `buckets = 4` `tbz` fallback),
   - `reserve_rehash` (`RehashInPlaceInv` monotone finalized-slot transitions and `resize` scan
     corollaries via `RefinesAssocMap_congr_lookup`).

Imports **only** `ProofLib.Pure` and `CaseStudies.Hashbrown.Proofs.Pure.*` (`pure-import-boundary`
compliant — zero ISA, `Process`, `Spec.Top`, or separation-logic imports).
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown.Pure

private theorem ite_pos {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

private theorem ite_neg {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

private theorem replicate_append {α : Type _} :
    ∀ (m n : Nat) (x : α), List.replicate m x ++ List.replicate n x = List.replicate (m + n) x
  | 0, _, _ => by simp
  | m + 1, n, x => by
    rw [List.replicate_succ, Nat.succ_add, List.replicate_succ, List.cons_append,
        replicate_append m n x]

/-! ## 1. Non-Vacuity Witness, Bucket Partition, & `SwissTableInv` Projections -/

/-- Non-vacuity witness for `SwissTableInv`: an unallocated table `[]` with `growthLeft = 0` and
    `items = 0` satisfies `SwissTableInv`. -/
theorem SwissTableInv_empty : SwissTableInv [] 0 0 :=
  Or.inl ⟨rfl, rfl, rfl⟩

/-- Alias recognized by `lean-sig inv-audit` (`<Name>_init`). -/
theorem SwissTableInv_init : SwissTableInv [] 0 0 :=
  SwissTableInv_empty

/-- Every `BucketEntry` is in exactly one of the three states `.empty`, `.full`, or `.deleted`. -/
theorem countP_bucketEntry_partition (entries : List BucketEntry) :
    entries.countP BucketEntry.isEmpty +
      entries.countP BucketEntry.isFull +
      entries.countP BucketEntry.isDeleted = entries.length := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    cases hd <;>
      simp [List.countP_cons, List.length_cons,
        BucketEntry.isEmpty, BucketEntry.isFull, BucketEntry.isDeleted] <;>
      omega

/-- For every valid power-of-two table size `2^k` (`2 ≤ k`), `fullCapacity (2^k) < 2^k` so at least
    one `.empty` bucket is always maintained. -/
theorem fullCapacity_lt_pow2 {k : Nat} (hk2 : 2 ≤ k) :
    fullCapacity (2 ^ k) < 2 ^ k := by
  unfold fullCapacity
  by_cases hk3 : k ≤ 3
  · have hk_cases : k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl <;> simp
  · have hk4 : 4 ≤ k := by omega
    have hsplit : 2 ^ k = 8 * 2 ^ (k - 3) := by
      have hk_eq : k = 3 + (k - 3) := by omega
      conv => lhs; rw [hk_eq, Nat.pow_add]
    have hp_pos : 2 ≤ 2 ^ (k - 3) := by
      have h1 : 2 ^ 1 ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hgt8 : ¬ (2 ^ k = 0) ∧ ¬ (2 ^ k ≤ 8) := by omega
    rw [ite_neg hgt8.1, ite_neg hgt8.2]
    omega

/-- Exact `fullCapacity` formula computed from `buckets = 2^k` in `hashbrown_with_capacity` and
    `reserve_rehash` (`cmp buckets, #9; csel (buckets - 1), ((buckets / 8) * 8 - buckets / 8), lo`). -/
theorem fullCapacity_of_buckets {k : Nat} (hk2 : 2 ≤ k) :
    fullCapacity (2 ^ k) =
      if 2 ^ k < 9 then 2 ^ k - 1 else (2 ^ k / 8) * 8 - (2 ^ k / 8) := by
  unfold fullCapacity
  have hge4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
  by_cases hlt9 : 2 ^ k < 9
  · have hle8 : 2 ^ k ≤ 8 := by omega
    have hne0 : ¬ (2 ^ k = 0) := by omega
    rw [ite_neg hne0, ite_pos hle8, ite_pos hlt9]
  · have hnle8 : ¬ (2 ^ k ≤ 8) := by omega
    have hne0 : ¬ (2 ^ k = 0) := by omega
    rw [ite_neg hne0, ite_neg hnle8, ite_neg hlt9]
    omega

/-- Exact `fullCapacity` formula computed from `mask = 2^k - 1` in `hashbrown_clear` and
    `reserve_rehash` (`cmp mask, #8; csel mask, (((mask + 1) / 8) * 8 - (mask + 1) / 8), lo`). -/
theorem fullCapacity_of_mask {k : Nat} (hk2 : 2 ≤ k) :
    fullCapacity (2 ^ k) =
      if 2 ^ k - 1 < 8 then 2 ^ k - 1
      else (((2 ^ k - 1) + 1) / 8) * 8 - ((2 ^ k - 1) + 1) / 8 := by
  have hge4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
  have h1 : (2 ^ k - 1) + 1 = 2 ^ k := by omega
  rw [h1, fullCapacity_of_buckets hk2]
  by_cases h : 2 ^ k < 9
  · have h' : 2 ^ k - 1 < 8 := by omega
    rw [ite_pos h, ite_pos h']
  · have h' : ¬ (2 ^ k - 1 < 8) := by omega
    rw [ite_neg h, ite_neg h']

/-- Deallocation byte size identity `(mask <<< 4) + mask + 25 = tableAllocBytes buckets` used by
    `hashbrown_drop` (`0x225c30..0x225c44`). -/
theorem drop_dealloc_bytes {buckets : Nat} (hb : 1 ≤ buckets) :
    16 * (buckets - 1) + (buckets - 1) + 25 = tableAllocBytes buckets := by
  unfold tableAllocBytes
  omega

/-- Deallocation byte size identity `mask + (buckets <<< 4) + 9 = tableAllocBytes buckets` used by
    `reserve_rehash` (`0x225abc..0x225acc`). -/
theorem rehash_dealloc_bytes {buckets : Nat} (hb : 1 ≤ buckets) :
    (buckets - 1) + 16 * buckets + 9 = tableAllocBytes buckets := by
  unfold tableAllocBytes
  omega

/-- Bitwise `x &&& (2^k - 1)` reduces modulo `2^k` for `k ≤ 63`. -/
theorem and_bucketMask_toNat (x : BitVec 64) {k : Nat} (hk : k ≤ 63) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow_le : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) hk
  have hmask : BitVec.ofNat 64 (2 ^ k - 1) = (BitVec.allOnes k).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_allOnes]
  rw [hmask]
  have heq : x &&& (BitVec.allOnes k).setWidth 64 = (x.setWidth k).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    by_cases hik : i < k
    · simp only [hi, hik, decide_true, Bool.true_and, Bool.and_true]
    · simp only [hi, hik, decide_false, Bool.false_and, Bool.and_false]
  rw [heq, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have hlt : x.toNat % 2 ^ k < 2 ^ 64 := by
    have := Nat.mod_lt x.toNat hpow_pos
    omega
  exact Nat.mod_eq_of_lt hlt

theorem SwissTableInv_of_nil {growthLeft items : Nat}
    (hinv : SwissTableInv [] growthLeft items) :
    growthLeft = 0 ∧ items = 0 := by
  rcases hinv with ⟨_, h1, h2⟩ | ⟨k, hk2, _, hlen, _⟩
  · exact ⟨h1, h2⟩
  · have hge4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
    simp only [List.length_nil] at hlen
    omega

theorem SwissTableInv_buckets_shape {entries : List BucketEntry} {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items) (hne : entries ≠ []) :
    entries.length = 4 ∨ 8 ≤ entries.length := by
  rcases hinv with ⟨ rfl, _ ⟩ | ⟨k, hk2, _, hlen, _⟩
  · exact False.elim (hne rfl)
  · by_cases hk : k = 2
    · subst hk; left; omega
    · right
      have hk3 : 3 ≤ k := by omega
      have hge8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk3
      omega

theorem SwissTableInv_items_eq_countP_full {entries : List BucketEntry} {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items) :
    items = entries.countP BucketEntry.isFull := by
  rcases hinv with ⟨rfl, _, rfl⟩ | ⟨_, _, _, _, hitems, _⟩
  · rfl
  · exact hitems

theorem SwissTableInv_items_eq_length {entries : List BucketEntry} {growthLeft items : Nat}
    {m : AssocMap} (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m) :
    items = m.length := by
  rw [SwissTableInv_items_eq_countP_full hinv, href.2.1]

theorem SwissTableInv_items_eq_zero_iff {entries : List BucketEntry} {growthLeft items : Nat}
    {m : AssocMap} (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m) :
    (items == 0) = m.isEmpty := by
  rw [SwissTableInv_items_eq_length hinv href]
  cases m <;> rfl

theorem entries_ne_nil_of_items_pos {entries : List BucketEntry} {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items) (hpos : 0 < items) :
    entries ≠ [] := by
  intro hnil
  subst hnil
  have ⟨_, hi⟩ := SwissTableInv_of_nil hinv
  omega

theorem entries_ne_nil_of_growthLeft_pos {entries : List BucketEntry} {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items) (hpos : 0 < growthLeft) :
    entries ≠ [] := by
  intro hnil
  subst hnil
  have ⟨hg, _⟩ := SwissTableInv_of_nil hinv
  omega

/-- Every allocated `SwissTable` (`entries ≠ []`) strictly maintains at least one `.empty` bucket. -/
theorem SwissTableInv_countP_empty_pos {entries : List BucketEntry} {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items) (hne : entries ≠ []) :
    0 < entries.countP BucketEntry.isEmpty := by
  rcases hinv with ⟨rfl, _⟩ | ⟨k, hk2, _, hlen, hitems, hcap, _⟩
  · exact False.elim (hne rfl)
  · have hpart := countP_bucketEntry_partition entries
    have hlt := fullCapacity_lt_pow2 hk2
    omega

private theorem exists_of_countP_pos {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, 0 < xs.countP p → ∃ idx : Nat, idx < xs.length ∧ ∃ x : α, xs[idx]? = some x ∧ p x = true
  | [], h => by simp at h
  | hd :: tl, h => by
    by_cases hp : p hd = true
    · exact ⟨0, by simp, hd, rfl, hp⟩
    · simp only [List.countP_cons, hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨idx, hlt, x, hx, hpx⟩ := exists_of_countP_pos h
      exact ⟨idx + 1, by simp; omega, x, hx, hpx⟩

/-- Every allocated `SwissTable` (`entries ≠ []`) has an in-bounds index `idx < entries.length`
    holding `BucketEntry.empty`. -/
theorem SwissTableInv_exists_empty {entries : List BucketEntry} {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items) (hne : entries ≠ []) :
    ∃ idx : Nat, idx < entries.length ∧ entries[idx]? = some BucketEntry.empty := by
  obtain ⟨idx, hlt, x, hx, hpx⟩ := exists_of_countP_pos (SwissTableInv_countP_empty_pos hinv hne)
  cases x with
  | empty => exact ⟨idx, hlt, hx⟩
  | deleted => simp [BucketEntry.isEmpty] at hpx
  | full _ _ => simp [BucketEntry.isEmpty] at hpx

/-- Key uniqueness across buckets when `(entries.filterMap BucketEntry.key?).Nodup`. -/
theorem nodup_filterMap_key?_unique :
    ∀ {entries : List BucketEntry},
      (entries.filterMap BucketEntry.key?).Nodup →
      ∀ {i j : Nat} {k v₁ v₂ : BitVec 64},
        entries[i]? = some (.full k v₁) →
        entries[j]? = some (.full k v₂) →
        i = j ∧ v₁ = v₂
  | [], _, _, _, _, _, _, hi, _ => by simp at hi
  | hd :: tl, hnd, i, j, k, v₁, v₂, hi, hj => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero] at hi
      injection hi with hhd
      subst hhd
      simp only [List.filterMap_cons, BucketEntry.key?] at hnd
      cases hnd with
      | cons hnotmem _ =>
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero] at hj
          injection hj with hfull
          injection hfull with _ hv
          exact ⟨rfl, hv⟩
        | succ j' =>
          simp only [List.getElem?_cons_succ] at hj
          have hmem : BucketEntry.full k v₂ ∈ tl := List.mem_of_getElem? hj
          have hkmem : k ∈ tl.filterMap BucketEntry.key? :=
            List.mem_filterMap.mpr ⟨.full k v₂, hmem, rfl⟩
          exact False.elim (hnotmem k hkmem rfl)
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hi
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero] at hj
        injection hj with hhd
        subst hhd
        simp only [List.filterMap_cons, BucketEntry.key?] at hnd
        cases hnd with
        | cons hnotmem _ =>
          have hmem : BucketEntry.full k v₁ ∈ tl := List.mem_of_getElem? hi
          have hkmem : k ∈ tl.filterMap BucketEntry.key? :=
            List.mem_filterMap.mpr ⟨.full k v₁, hmem, rfl⟩
          exact False.elim (hnotmem k hkmem rfl)
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hj
        have hnd_tl : (tl.filterMap BucketEntry.key?).Nodup := by
          cases hd <;> simp only [List.filterMap_cons, BucketEntry.key?] at hnd
          · exact hnd
          · exact hnd
          · cases hnd with | cons _ htl => exact htl
        have ⟨hij, hv⟩ := nodup_filterMap_key?_unique hnd_tl hi hj
        exact ⟨congrArg Nat.succ hij, hv⟩

/-! ### Deriving `(entries.filterMap BucketEntry.key?).Nodup` Automatically from `RefinesAssocMap` -/

private theorem assocLookup_of_mem_nodup :
    ∀ {m : AssocMap},
      (m.map Prod.fst).Nodup →
      ∀ {k v : BitVec 64}, (k, v) ∈ m → assocLookup k m = some v
  | [], _, _, _, hmem => by simp at hmem
  | (k₀, v₀) :: tl, hnd, k, v, hmem => by
    simp only [List.map_cons] at hnd
    cases hnd with
    | cons hnotmem htl =>
      simp only [List.mem_cons] at hmem
      rcases hmem with heq | htl_mem
      · injection heq with hk hv
        subst hk hv
        simp [assocLookup]
      · have hne : k₀ ≠ k := by
          intro heq
          subst heq
          have hk_in : k₀ ∈ tl.map Prod.fst := List.mem_map.mpr ⟨(k₀, v), htl_mem, rfl⟩
          exact hnotmem k₀ hk_in rfl
        have hbeq : (k₀ == k) = false := beq_false_of_ne hne
        simp only [assocLookup, hbeq]
        exact assocLookup_of_mem_nodup htl htl_mem

private theorem nodup_insert_mid {α : Type} {x : α} :
    ∀ {pre suf : List α}, (pre ++ suf).Nodup → x ∉ pre ++ suf → (pre ++ x :: suf).Nodup
  | [], suf, hnd, hx => by
    simp only [List.nil_append] at hnd hx ⊢
    exact List.Pairwise.cons (fun _ ha heq => hx (heq ▸ ha)) hnd
  | a :: pre', suf, hnd, hx => by
    simp only [List.cons_append] at hnd hx ⊢
    cases hnd with
    | cons ha hrest =>
      have hax : a ≠ x := by
        intro heq; subst heq; exact hx (by simp)
      have hx' : x ∉ pre' ++ suf := by
        intro hm; exact hx (List.mem_cons_of_mem a hm)
      apply List.Pairwise.cons
      · intro z hz
        simp only [List.mem_append, List.mem_cons] at hz
        rcases hz with hp | rfl | hs
        · exact ha z (List.mem_append_left suf hp)
        · exact hax
        · exact ha z (List.mem_append_right pre' hs)
      · exact nodup_insert_mid hrest hx'

private theorem nodup_of_subset_le_length {α : Type} :
    ∀ {ms ks : List α},
      ms.Nodup →
      (∀ x ∈ ms, x ∈ ks) →
      ks.length ≤ ms.length →
      ks.Nodup ∧ (∀ z ∈ ks, z ∈ ms)
  | [], ks, _, _, hlen => by
    cases ks with
    | nil => exact ⟨List.Pairwise.nil, fun _ h => h⟩
    | cons _ _ => simp only [List.length_cons, List.length_nil] at hlen; omega
  | x :: tl, ks, hnd, hsub, hlen => by
    cases hnd with
    | cons hxnot htl =>
      have hx_in : x ∈ ks := hsub x (by simp)
      obtain ⟨pre, suf, rfl⟩ := List.mem_iff_append.mp hx_in
      have hlen' : (pre ++ suf).length ≤ tl.length := by
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      have hsub' : ∀ y ∈ tl, y ∈ pre ++ suf := by
        intro y hy
        have hyx : y ≠ x := fun heq => hxnot y hy heq.symm
        have hy_ks : y ∈ pre ++ x :: suf := hsub y (List.mem_cons_of_mem x hy)
        simp only [List.mem_append, List.mem_cons] at hy_ks ⊢
        rcases hy_ks with hp | rfl | hs
        · exact Or.inl hp
        · exact False.elim (hyx rfl)
        · exact Or.inr hs
      obtain ⟨hnd_ps, hmem_ps⟩ := nodup_of_subset_le_length htl hsub' hlen'
      have hx_not_ps : x ∉ pre ++ suf := by
        intro hxin
        exact hxnot x (hmem_ps x hxin) rfl
      refine ⟨nodup_insert_mid hnd_ps hx_not_ps, ?_⟩
      intro z hz
      simp only [List.mem_append, List.mem_cons] at hz ⊢
      rcases hz with hp | rfl | hs
      · exact Or.inr (hmem_ps z (List.mem_append_left suf hp))
      · exact Or.inl rfl
      · exact Or.inr (hmem_ps z (List.mem_append_right pre hs))

theorem length_filterMap_key?_eq_countP_isFull :
    ∀ (entries : List BucketEntry),
      (entries.filterMap BucketEntry.key?).length = entries.countP BucketEntry.isFull
  | [] => rfl
  | hd :: tl => by
    cases hd <;>
      simp [List.filterMap_cons, List.countP_cons, BucketEntry.key?, BucketEntry.isFull,
        length_filterMap_key?_eq_countP_isFull tl] <;>
      omega

/-- Any `entries` satisfying `RefinesAssocMap entries m` automatically has pairwise-distinct
    `.full` keys (`(entries.filterMap BucketEntry.key?).Nodup`). -/
theorem nodup_filterMap_key?_of_RefinesAssocMap {entries : List BucketEntry} {m : AssocMap}
    (href : RefinesAssocMap entries m) :
    (entries.filterMap BucketEntry.key?).Nodup := by
  have hlen : (entries.filterMap BucketEntry.key?).length ≤ (m.map Prod.fst).length := by
    rw [length_filterMap_key?_eq_countP_isFull, href.2.1, List.length_map]
    exact Nat.le_refl _
  have hsub : ∀ k ∈ m.map Prod.fst, k ∈ entries.filterMap BucketEntry.key? := by
    intro k hk
    obtain ⟨⟨k', v⟩, hkv_mem, hkfst⟩ := List.mem_map.mp hk
    dsimp only at hkfst
    subst hkfst
    have hlook : assocLookup k' m = some v := assocLookup_of_mem_nodup href.1 hkv_mem
    obtain ⟨idx, hidx⟩ := (href.2.2 k' v).mp hlook
    exact List.mem_filterMap.mpr ⟨.full k' v, List.mem_of_getElem? hidx, rfl⟩
  exact (nodup_of_subset_le_length href.1 hsub hlen).1

/-! ## 2. Triangular Probe Completeness (`2^n`) & Guaranteed Probe Termination -/

/-- `s`-th triangular number `s * (s + 1) / 2` (`0, 1, 3, 6, 10, ...`). -/
def triNum (s : Nat) : Nat :=
  s * (s + 1) / 2

private theorem mul_succ_mod_two : ∀ (s : Nat), (s * (s + 1)) % 2 = 0
  | 0 => rfl
  | s + 1 => by
    have heq : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
      have h1 : (s + 1) * (s + 2) = (s + 1) * s + (s + 1) * 2 := Nat.left_distrib (s + 1) s 2
      have h2 : (s + 1) * s = s * (s + 1) := Nat.mul_comm (s + 1) s
      omega
    have ih := mul_succ_mod_two s
    rw [heq]
    omega

theorem two_mul_triNum (s : Nat) : 2 * triNum s = s * (s + 1) := by
  unfold triNum
  have := mul_succ_mod_two s
  omega

theorem triNum_succ (s : Nat) : triNum (s + 1) = triNum s + (s + 1) := by
  have h1 := two_mul_triNum (s + 1)
  have h2 := two_mul_triNum s
  have h3 : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
    have ha : (s + 1) * (s + 2) = (s + 1) * s + (s + 1) * 2 := Nat.left_distrib (s + 1) s 2
    have hb : (s + 1) * s = s * (s + 1) := Nat.mul_comm (s + 1) s
    omega
  rw [h3, ← h2] at h1
  omega

theorem probeGroupPos_eq_triNum (hash : BitVec 64) (buckets step : Nat) :
    probeGroupPos hash buckets step = (hash.toNat + 8 * triNum step) % buckets := by
  unfold probeGroupPos
  have h := two_mul_triNum step
  have h4 : 4 * step * (step + 1) = 8 * triNum step := by
    have ha : 4 * step * (step + 1) = 4 * (step * (step + 1)) := Nat.mul_assoc 4 step (step + 1)
    omega
  rw [h4]

@[simp] theorem probeGroupPos_zero (hash : BitVec 64) (buckets : Nat) :
    probeGroupPos hash buckets 0 = hash.toNat % buckets := by
  simp [probeGroupPos]

/-- Exact probe-step recurrence matching `ProbeSeq::move_next` (`stride += 8; pos = (pos + stride) & mask`). -/
theorem probeGroupPos_succ (hash : BitVec 64) (buckets step : Nat) :
    probeGroupPos hash buckets (step + 1) =
      (probeGroupPos hash buckets step + 8 * (step + 1)) % buckets := by
  rw [probeGroupPos_eq_triNum, probeGroupPos_eq_triNum, triNum_succ]
  have hdist : 8 * (triNum step + (step + 1)) = 8 * triNum step + 8 * (step + 1) :=
    Nat.left_distrib 8 (triNum step) (step + 1)
  rw [hdist, ← Nat.add_assoc, Nat.mod_add_mod]

/-- Register-level `BitVec 64` step identity `((pos + stride) &&& mask).toNat = probeGroupPos hash (2^k) (step + 1)`. -/
theorem probeGroupPos_succ_bv (hash : BitVec 64) {k step : Nat}
    (hk : k ≤ 30) (hstep : step < 2 ^ k) :
    ((BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) step) + BitVec.ofNat 64 (8 * (step + 1))) &&&
      BitVec.ofNat 64 (2 ^ k - 1)).toNat =
      probeGroupPos hash (2 ^ k) (step + 1) := by
  rw [and_bucketMask_toNat _ (by omega), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hpos_lt : probeGroupPos hash (2 ^ k) step < 2 ^ k :=
    Nat.mod_lt _ (Nat.two_pow_pos k)
  have hsum_lt : probeGroupPos hash (2 ^ k) step % 2 ^ 64 + 8 * (step + 1) % 2 ^ 64 < 2 ^ 64 := by
    have h1 : probeGroupPos hash (2 ^ k) step % 2 ^ 64 = probeGroupPos hash (2 ^ k) step :=
      Nat.mod_eq_of_lt (by omega)
    have h2 : 8 * (step + 1) % 2 ^ 64 = 8 * (step + 1) := Nat.mod_eq_of_lt (by omega)
    omega
  rw [Nat.mod_eq_of_lt hsum_lt,
      Nat.mod_eq_of_lt (by omega : probeGroupPos hash (2 ^ k) step < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * (step + 1) < 2 ^ 64),
      ← probeGroupPos_succ]

private theorem triNum_mirror_identity (s a : Nat) :
    triNum (s + 2 * a + 1) = triNum s + (s + a + 1) * (2 * a + 1) := by
  have h1 := two_mul_triNum (s + 2 * a + 1)
  have h2 := two_mul_triNum s
  have hpoly :
      (s + 2 * a + 1) * (s + 2 * a + 2) = s * (s + 1) + 2 * ((s + a + 1) * (2 * a + 1)) := by
    have e1 : (s + 2 * a + 1) * (s + 2 * a + 2) =
        s * (s + 2 * a + 2) + (2 * a + 1) * (s + 2 * a + 2) := by
      rw [Nat.add_assoc s (2 * a) 1, Nat.right_distrib]
    have e2 : s * (s + 2 * a + 2) = s * (s + 1) + s * (2 * a + 1) := by
      have : s + 2 * a + 2 = (s + 1) + (2 * a + 1) := by omega
      rw [this, Nat.left_distrib]
    have e3 : s * (2 * a + 1) + (2 * a + 1) * (s + 2 * a + 2) =
        (2 * s + 2 * a + 2) * (2 * a + 1) := by
      rw [Nat.mul_comm (2 * a + 1) (s + 2 * a + 2), ← Nat.right_distrib]
      have : s + (s + 2 * a + 2) = 2 * s + 2 * a + 2 := by omega
      rw [this]
    have e4 : (2 * s + 2 * a + 2) * (2 * a + 1) = 2 * ((s + a + 1) * (2 * a + 1)) := by
      have : 2 * s + 2 * a + 2 = 2 * (s + a + 1) := by omega
      rw [this, Nat.mul_assoc]
    omega
  rw [hpoly, ← h2] at h1
  omega

private theorem mod_two_mul (x P : Nat) (hP : 0 < P) :
    x % (2 * P) = P * ((x / P) % 2) + x % P := by
  have hdiv : x = P * (x / P) + x % P := (Nat.div_add_mod x P).symm
  have hq : x / P = 2 * ((x / P) / 2) + (x / P) % 2 := (Nat.div_add_mod (x / P) 2).symm
  have hrem_lt : x % P < P := Nat.mod_lt x hP
  have hbit_lt : (x / P) % 2 < 2 := Nat.mod_lt (x / P) (by omega)
  have hlt : P * ((x / P) % 2) + x % P < 2 * P := by
    by_cases hb : (x / P) % 2 = 0
    · rw [hb]; omega
    · have hb1 : (x / P) % 2 = 1 := by omega
      rw [hb1]; omega
  have hx_eq : x = (P * ((x / P) % 2) + x % P) + (2 * P) * ((x / P) / 2) := by
    rw [hq] at hdiv
    rw [Nat.left_distrib, ← Nat.mul_assoc, Nat.mul_comm P 2] at hdiv
    omega
  conv => lhs; rw [hx_eq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- **Triangular Probe Completeness (`2^n`)**: For every `n` and residue `r`, there exists a step
    `s < 2^n` with `triNum s % 2^n = r % 2^n`. -/
theorem triNum_surj_mod_pow2 :
    ∀ (n r : Nat), ∃ s : Nat, s < 2 ^ n ∧ triNum s % 2 ^ n = r % 2 ^ n
  | 0, r => ⟨0, by omega, by simp [Nat.mod_one]⟩
  | n + 1, r => by
    obtain ⟨s₀, hs₀, hmod₀⟩ := triNum_surj_mod_pow2 n r
    let P := 2 ^ n
    have hP_pos : 0 < P := Nat.two_pow_pos n
    have hpow_succ : 2 ^ (n + 1) = 2 * P := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow_succ]
    by_cases hpar : (triNum s₀ / P) % 2 = (r / P) % 2
    · refine ⟨s₀, by omega, ?_⟩
      rw [mod_two_mul (triNum s₀) P hP_pos, mod_two_mul r P hP_pos, hpar, hmod₀]
    · let a := P - 1 - s₀
      have hP_eq : P = s₀ + a + 1 := by omega
      let s₁ := s₀ + 2 * a + 1
      have hs₁_lt : s₁ < 2 * P := by omega
      have htri₁ : triNum s₁ = triNum s₀ + P * (2 * a + 1) := by
        have hm := triNum_mirror_identity s₀ a
        rw [← hP_eq] at hm
        exact hm
      have hmod₁_P : triNum s₁ % P = r % P := by
        rw [htri₁, Nat.add_mul_mod_self_left, hmod₀]
      have hdiv₁ : triNum s₁ / P = triNum s₀ / P + (2 * a + 1) := by
        rw [htri₁, Nat.add_comm (triNum s₀), Nat.mul_add_div hP_pos, Nat.add_comm]
      have hpar₁ : (triNum s₁ / P) % 2 = (r / P) % 2 := by
        rw [hdiv₁]
        omega
      refine ⟨s₁, hs₁_lt, ?_⟩
      rw [mod_two_mul (triNum s₁) P hP_pos, mod_two_mul r P hP_pos, hpar₁, hmod₁_P]

/-- For `buckets = 4`, EVERY group window `[pos, pos + 8)` (`pos < 4`) contains `TAG_EMPTY` at
    padding lane `4 - pos < 8`. -/
theorem four_window_has_empty {entries : List BucketEntry} {pos : Nat}
    (hb : entries.length = 4) (hpos : pos < 4) :
    4 - pos < 8 ∧ groupLaneByte entries pos (4 - pos) = TAG_EMPTY := by
  refine ⟨by omega, ?_⟩
  exact groupLaneByte_of_four_pad hb (by omega) (by omega)

/-- For `buckets = 4`, EVERY group window `[pos, pos + 8)` (`pos < 4`) covers every bucket
    `idx < 4` at a non-padding lane `lane < 8`. -/
theorem four_window_covers_bucket {entries : List BucketEntry} {pos idx : Nat}
    (hb : entries.length = 4) (hpos : pos < 4) (hidx : idx < 4) :
    let lane := if pos ≤ idx then idx - pos else idx + 8 - pos
    lane < 8 ∧
    ¬ (4 ≤ pos + lane ∧ pos + lane < 8) ∧
    (pos + lane) % 4 = idx ∧
    groupLaneByte entries pos lane = (entries[idx]'(by omega)).ctrlByte := by
  dsimp only
  by_cases hle : pos ≤ idx
  · rw [ite_pos hle]
    have hsum : pos + (idx - pos) = idx := by omega
    have hmod : (pos + (idx - pos)) % 4 = idx := by omega
    have hpad : ¬ (4 ≤ pos + (idx - pos) ∧ pos + (idx - pos) < 8) := by omega
    refine ⟨by omega, hpad, hmod, ?_⟩
    rw [groupLaneByte_of_four_bucket hb hpad]
    congr 2
  · rw [ite_neg hle]
    have hsum : pos + (idx + 8 - pos) = idx + 8 := by omega
    have hmod : (pos + (idx + 8 - pos)) % 4 = idx := by omega
    have hpad : ¬ (4 ≤ pos + (idx + 8 - pos) ∧ pos + (idx + 8 - pos) < 8) := by omega
    refine ⟨by omega, hpad, hmod, ?_⟩
    rw [groupLaneByte_of_four_bucket hb hpad]
    congr 2

private theorem eight_mul_mod_eight_mul (t P : Nat) (hP : 0 < P) :
    (8 * t) % (8 * P) = 8 * (t % P) := by
  have ht : t = t % P + P * (t / P) := by
    have := (Nat.div_add_mod t P).symm
    omega
  have h8t : 8 * t = 8 * (t % P) + (8 * P) * (t / P) := by
    conv => lhs; rw [ht]
    rw [Nat.left_distrib, ← Nat.mul_assoc]
  have hlt : 8 * (t % P) < 8 * P := by
    have := Nat.mod_lt t hP
    omega
  rw [h8t, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- For `buckets = 2^k` (`3 ≤ k`, so `8 ∣ buckets`), the first `2^(k-3)` triangular probe groups
    cover every bucket `idx < 2^k`. -/
theorem ge_eight_covers_bucket (hash : BitVec 64) {k idx : Nat}
    (hk3 : 3 ≤ k) (hidx : idx < 2 ^ k) :
    ∃ step : Nat, step < 2 ^ (k - 3) ∧
      ∃ lane : Nat, lane < 8 ∧ (probeGroupPos hash (2 ^ k) step + lane) % 2 ^ k = idx := by
  let P := 2 ^ (k - 3)
  have hP_pos : 0 < P := Nat.two_pow_pos (k - 3)
  have hB : 2 ^ k = 8 * P := by
    have hk_eq : k = 3 + (k - 3) := by omega
    conv => lhs; rw [hk_eq, Nat.pow_add]
  let pos₀ := hash.toNat % (8 * P)
  have hpos₀ : pos₀ < 8 * P := Nat.mod_lt _ (by omega)
  let diff := (idx + 8 * P - pos₀) % (8 * P)
  have hdiff_lt : diff < 8 * P := Nat.mod_lt _ (by omega)
  let r := diff / 8
  let lane := diff % 8
  have hr_lt : r < P := by omega
  have hlane_lt : lane < 8 := Nat.mod_lt diff (by omega)
  obtain ⟨step, hstep_lt, htri_mod⟩ := triNum_surj_mod_pow2 (k - 3) r
  rw [Nat.mod_eq_of_lt hr_lt] at htri_mod
  refine ⟨step, hstep_lt, lane, hlane_lt, ?_⟩
  rw [hB, probeGroupPos_eq_triNum]
  have hstep_pos :
      (hash.toNat + 8 * triNum step) % (8 * P) = (pos₀ + 8 * r) % (8 * P) := by
    rw [Nat.add_mod, eight_mul_mod_eight_mul (triNum step) P hP_pos, htri_mod]
  rw [hstep_pos, Nat.mod_add_mod]
  have hr_lane : 8 * r + lane = diff := Nat.div_add_mod diff 8
  rw [Nat.add_assoc pos₀ (8 * r) lane, hr_lane]
  have hmod_sum : (pos₀ + diff) % (8 * P) = (pos₀ + (idx + 8 * P - pos₀)) % (8 * P) := by
    dsimp only [diff]
    rw [Nat.add_mod_mod]
  rw [hmod_sum]
  have hcancel : pos₀ + (idx + 8 * P - pos₀) = idx + 8 * P := by omega
  rw [hcancel, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem first_witness_le {P : Nat → Prop} :
    ∀ {bound : Nat}, (∃ s ≤ bound, P s) → ∃ s ≤ bound, P s ∧ ∀ t < s, ¬ P t
  | 0, ⟨s, hs, hps⟩ => by
    have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨0, Nat.le_refl 0, hps, fun _ ht => False.elim (by omega)⟩
  | bound + 1, ⟨s, hs, hps⟩ => by
    by_cases hex : ∃ s' ≤ bound, P s'
    · obtain ⟨s₀, hs₀, hps₀, hmin⟩ := first_witness_le hex
      exact ⟨s₀, by omega, hps₀, hmin⟩
    · have hs_eq : s = bound + 1 := by
        apply Classical.byContradiction
        intro hne
        exact hex ⟨s, by omega, hps⟩
      subst hs_eq
      refine ⟨bound + 1, Nat.le_refl _, hps, ?_⟩
      intro t ht hpt
      exact hex ⟨t, by omega, hpt⟩

/-- **Guaranteed Probe Termination (`TAG_EMPTY`)**: In any allocated `SwissTable`, probing from any
    `hash` reaches a first group `step ≤ entries.length / 8` (`step < entries.length`) containing
    `TAG_EMPTY` (with zero `TAG_EMPTY` bytes in all `s < step`). -/
theorem SwissTableInv_first_empty_group {entries : List BucketEntry} {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items) (hne : entries ≠ []) (hash : BitVec 64) :
    ∃ step : Nat,
      step ≤ entries.length / 8 ∧
      step < entries.length ∧
      (∃ lane : Nat, lane < 8 ∧
        groupLaneByte entries (probeGroupPos hash entries.length step) lane = TAG_EMPTY) ∧
      (∀ s l : Nat, s < step → l < 8 →
        groupLaneByte entries (probeGroupPos hash entries.length s) l ≠ TAG_EMPTY) := by
  have hex : ∃ step ≤ entries.length / 8,
      ∃ lane < 8, groupLaneByte entries (probeGroupPos hash entries.length step) lane = TAG_EMPTY := by
    rcases SwissTableInv_buckets_shape hinv hne with hb4 | hb8
    · have hpos : probeGroupPos hash entries.length 0 < 4 := by
        rw [hb4, probeGroupPos_zero]; exact Nat.mod_lt _ (by omega)
      have ⟨hl, hemp⟩ := four_window_has_empty hb4 hpos
      exact ⟨0, by omega, 4 - probeGroupPos hash entries.length 0, hl, hemp⟩
    · obtain ⟨idx, hidx_lt, hidx_emp⟩ := SwissTableInv_exists_empty hinv hne
      rcases hinv with ⟨rfl, _⟩ | ⟨k, _, _, hlen, _⟩
      · exact False.elim (hne rfl)
      · have hk3 : 3 ≤ k := by
          apply Classical.byContradiction
          intro hlt
          have hk2 : k ≤ 2 := by omega
          have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hk2
          omega
        have hidx_pow : idx < 2 ^ k := by rwa [← hlen]
        obtain ⟨step, hstep_lt, lane, hlane_lt, hcov⟩ := ge_eight_covers_bucket hash hk3 hidx_pow
        have hdiv : entries.length / 8 = 2 ^ (k - 3) := by
          have hk_eq : k = (k - 3) + 3 := by omega
          have hpow8 : 2 ^ k = 2 ^ (k - 3) * 8 := by
            conv => lhs; rw [hk_eq, Nat.pow_add]
          rw [hlen, hpow8, Nat.mul_div_cancel _ (by omega)]
        refine ⟨step, by omega, lane, hlane_lt, ?_⟩
        rw [groupLaneByte_of_ge_eight hb8]
        have hget : entries[idx]'hidx_lt = .empty := by
          rw [List.getElem?_eq_getElem hidx_lt] at hidx_emp
          injection hidx_emp
        have hget_eq :
            entries[(probeGroupPos hash entries.length step + lane) % entries.length]'(
              Nat.mod_lt _ (by omega)) = entries[idx]'hidx_lt := by
          congr 1
          rw [hlen]
          exact hcov
        rw [hget_eq, hget]
        rfl
  obtain ⟨step, hstep_le, hp, hmin⟩ := first_witness_le hex
  have hlen_pos : 4 ≤ entries.length := by
    rcases SwissTableInv_buckets_shape hinv hne with hb4 | hb8 <;> omega
  refine ⟨step, hstep_le, by omega, hp, ?_⟩
  intro s l hs hl heq
  exact hmin s hs ⟨l, hl, heq⟩

/-- **Guaranteed Probe Termination (`isSpecial`, sign-bit `1`)**: In any allocated `SwissTable`,
    probing from any `hash` reaches a first group `step ≤ entries.length / 8` (`step < entries.length`)
    containing a special byte (`getLsbD 7 = true`), with all earlier lanes non-special (`isFull`). -/
theorem SwissTableInv_first_special_group {entries : List BucketEntry} {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items) (hne : entries ≠ []) (hash : BitVec 64) :
    ∃ step : Nat,
      step ≤ entries.length / 8 ∧
      step < entries.length ∧
      (∃ lane : Nat, lane < 8 ∧
        (groupLaneByte entries (probeGroupPos hash entries.length step) lane).getLsbD 7 = true) ∧
      (∀ s l : Nat, s < step → l < 8 →
        (groupLaneByte entries (probeGroupPos hash entries.length s) l).getLsbD 7 = false) := by
  obtain ⟨step_e, hle_e, _, ⟨lane_e, hlane_e, hemp_e⟩, _⟩ :=
    SwissTableInv_first_empty_group hinv hne hash
  have hex : ∃ step ≤ entries.length / 8,
      ∃ lane < 8,
        (groupLaneByte entries (probeGroupPos hash entries.length step) lane).getLsbD 7 = true := by
    refine ⟨step_e, hle_e, lane_e, hlane_e, ?_⟩
    rw [hemp_e]; rfl
  obtain ⟨step, hstep_le, hp, hmin⟩ := first_witness_le hex
  have hlen_pos : 4 ≤ entries.length := by
    rcases SwissTableInv_buckets_shape hinv hne with hb4 | hb8 <;> omega
  refine ⟨step, hstep_le, by omega, hp, ?_⟩
  intro s l hs hl
  cases hb : (groupLaneByte entries (probeGroupPos hash entries.length s) l).getLsbD 7
  · rfl
  · exact False.elim (hmin s hs ⟨l, hl, hb⟩)

/-! ## 3. `capacityToBuckets`, `fullCapacity`, & AArch64 `umulh + clz` Equivalence -/

@[simp] theorem capacityToBuckets_zero : capacityToBuckets 0 = 0 := rfl
@[simp] theorem capacityToBuckets_one : capacityToBuckets 1 = 4 := rfl

private theorem fullCapacity_pow2_ge_five {j : Nat} (hj : 5 ≤ j) :
    fullCapacity (2 ^ j) = 7 * 2 ^ (j - 3) := by
  unfold fullCapacity
  have hj_eq : j = 3 + (j - 3) := by omega
  have hpow : 2 ^ j = 8 * 2 ^ (j - 3) := by
    conv => lhs; rw [hj_eq, Nat.pow_add]
  have hp_ge4 : 2 ^ 2 ≤ 2 ^ (j - 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hne0 : ¬ (2 ^ j = 0) := by omega
  have hnle8 : ¬ (2 ^ j ≤ 8) := by omega
  rw [ite_neg hne0, ite_neg hnle8]
  omega

private theorem nextPow2BucketsAux_spec :
    ∀ (fuel j cap : Nat),
      5 ≤ j →
      cap ≤ 7 * 2 ^ (j + fuel - 3) →
      ∃ k : Nat,
        j ≤ k ∧
        k ≤ j + fuel ∧
        nextPow2BucketsAux fuel (2 ^ j) cap = 2 ^ k ∧
        cap ≤ fullCapacity (2 ^ k) ∧
        (j < k → fullCapacity (2 ^ (k - 1)) < cap)
  | 0, j, cap, hj, hcap => by
    refine ⟨j, Nat.le_refl j, by omega, rfl, ?_, fun hlt => False.elim (by omega)⟩
    rw [fullCapacity_pow2_ge_five hj]
    have heq : j + 0 - 3 = j - 3 := by omega
    rw [heq] at hcap
    exact hcap
  | fuel + 1, j, cap, hj, hcap => by
    unfold nextPow2BucketsAux
    have hdiv7 : (2 ^ j / 8) * 7 = 7 * 2 ^ (j - 3) := by
      have hj_eq : j = 3 + (j - 3) := by omega
      have hpow : 2 ^ j = 8 * 2 ^ (j - 3) := by
        conv => lhs; rw [hj_eq, Nat.pow_add]
      omega
    by_cases hle : cap ≤ (2 ^ j / 8) * 7
    · rw [ite_pos hle]
      refine ⟨j, Nat.le_refl j, by omega, rfl, ?_, fun hlt => False.elim (by omega)⟩
      rw [fullCapacity_pow2_ge_five hj]
      omega
    · rw [ite_neg hle]
      have h2 : 2 * 2 ^ j = 2 ^ (j + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2]
      have hcap' : cap ≤ 7 * 2 ^ ((j + 1) + fuel - 3) := by
        have heq : (j + 1) + fuel - 3 = j + (fuel + 1) - 3 := by omega
        rw [heq]
        exact hcap
      obtain ⟨k, hjk, hkf, hout, hcap_le, hmin⟩ :=
        nextPow2BucketsAux_spec fuel (j + 1) cap (by omega) hcap'
      refine ⟨k, by omega, by omega, hout, hcap_le, ?_⟩
      intro hjk_lt
      by_cases hjk1 : k = j + 1
      · subst hjk1
        have heq : (j + 1) - 1 = j := by omega
        rw [heq, fullCapacity_pow2_ge_five hj]
        omega
      · exact hmin (by omega)

/-- Complete `capacityToBuckets` specification across all representable non-zero capacities
    `1 ≤ cap ≤ 7 * 2^27` (`fullCapacity (2^30)`). -/
theorem capacityToBuckets_spec {cap : Nat} (hpos : 1 ≤ cap) (hmax : cap ≤ 7 * 2 ^ 27) :
    ∃ k : Nat,
      2 ≤ k ∧
      k ≤ 30 ∧
      capacityToBuckets cap = 2 ^ k ∧
      cap ≤ fullCapacity (2 ^ k) ∧
      (2 < k → fullCapacity (2 ^ (k - 1)) < cap) := by
  unfold capacityToBuckets
  have hne0 : ¬ (cap = 0) := by omega
  rw [ite_neg hne0]
  by_cases h4 : cap < 4
  · rw [ite_pos h4]
    exact ⟨2, by omega, by omega, rfl, by simp [fullCapacity]; omega, fun h => False.elim (by omega)⟩
  · rw [ite_neg h4]
    by_cases h8 : cap < 8
    · rw [ite_pos h8]
      exact ⟨3, by omega, by omega, rfl, by simp [fullCapacity]; omega,
        fun _ => by simp [fullCapacity]; omega⟩
    · rw [ite_neg h8]
      by_cases h15 : cap < 15
      · rw [ite_pos h15]
        exact ⟨4, by omega, by omega, rfl, by simp [fullCapacity]; omega,
          fun _ => by simp [fullCapacity]; omega⟩
      · rw [ite_neg h15]
        have h32 : (32 : Nat) = 2 ^ 5 := rfl
        rw [h32]
        have hfuel_bound : cap ≤ 7 * 2 ^ (5 + 30 - 3) := by
          have hp : 2 ^ 27 ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        obtain ⟨k, hk5, _, hout, hle_cap, hmin⟩ := nextPow2BucketsAux_spec 30 5 cap (by omega) hfuel_bound
        have hk30 : k ≤ 30 := by
          apply Classical.byContradiction
          intro hgt
          have hk31 : 31 ≤ k := by omega
          have hlow := hmin (by omega)
          rw [fullCapacity_pow2_ge_five (by omega)] at hlow
          have hp : 2 ^ 27 ≤ 2 ^ (k - 1 - 3) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        refine ⟨k, by omega, hk30, hout, hle_cap, ?_⟩
        intro _
        by_cases hk_eq5 : k = 5
        · subst hk_eq5; simp [fullCapacity]; omega
        · exact hmin (by omega)

/-- Specialized `capacityToBuckets` bound for `with_capacity <cap>` (`1 ≤ cap ≤ 4096`):
    returns `2^k` with `2 ≤ k ≤ 13` (`4 .. 8192` buckets) and `cap ≤ fullCapacity (2^k)`. -/
theorem capacityToBuckets_spec_of_le_4096 {cap : Nat} (hpos : 1 ≤ cap) (hmax : cap ≤ 4096) :
    ∃ k : Nat,
      2 ≤ k ∧
      k ≤ 13 ∧
      capacityToBuckets cap = 2 ^ k ∧
      cap ≤ fullCapacity (2 ^ k) := by
  obtain ⟨k, hk2, _, hout, hle, hmin⟩ := capacityToBuckets_spec hpos (by omega)
  have hk13 : k ≤ 13 := by
    apply Classical.byContradiction
    intro hgt
    have hk14 : 14 ≤ k := by omega
    have hlow := hmin (by omega)
    rw [fullCapacity_pow2_ge_five (by omega)] at hlow
    have hp : 2 ^ 10 ≤ 2 ^ (k - 1 - 3) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact ⟨k, hk2, hk13, hout, hle⟩

/-- Doubling identity for `reserve_rehash`: requesting `fullCapacity (2^k) + 1` (`2 ≤ k ≤ 29`)
    doubles the bucket count to `2^(k + 1) = 2 * 2^k`. -/
theorem capacityToBuckets_double {k : Nat} (hk2 : 2 ≤ k) (hk29 : k ≤ 29) :
    capacityToBuckets (fullCapacity (2 ^ k) + 1) = 2 ^ (k + 1) := by
  by_cases hk4 : k ≤ 4
  · have hcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl <;> rfl
  · have hk5 : 5 ≤ k := by omega
    have hfc_k : fullCapacity (2 ^ k) = 7 * 2 ^ (k - 3) := fullCapacity_pow2_ge_five hk5
    have hmax : fullCapacity (2 ^ k) + 1 ≤ 7 * 2 ^ 27 := by
      rw [hfc_k]
      have hp : 2 ^ (k - 3) ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) (by omega)
      have hp_pos : 1 ≤ 2 ^ (k - 3) := Nat.two_pow_pos (k - 3)
      omega
    obtain ⟨k', hk'2, _, hout, hle, hmin⟩ := capacityToBuckets_spec (by omega) hmax
    have hk'_ge : k + 1 ≤ k' := by
      apply Classical.byContradiction
      intro hlt
      have hk'_le : k' ≤ k := by omega
      have hfc_le : fullCapacity (2 ^ k') ≤ fullCapacity (2 ^ k) := by
        by_cases hk'5 : 5 ≤ k'
        · rw [fullCapacity_pow2_ge_five hk'5, hfc_k]
          have hp : 2 ^ (k' - 3) ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        · have hsmall : fullCapacity (2 ^ k') ≤ 14 := by
            have hc : k' = 2 ∨ k' = 3 ∨ k' = 4 := by omega
            rcases hc with rfl | rfl | rfl <;> simp [fullCapacity]
          have hbig : 28 ≤ fullCapacity (2 ^ k) := by
            rw [hfc_k]
            have hp : 2 ^ 2 ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          omega
      omega
    have hk'_le : k' ≤ k + 1 := by
      have hlow := hmin (by omega)
      rw [fullCapacity_pow2_ge_five (by omega), hfc_k] at hlow
      apply Classical.byContradiction
      intro hgt
      have hk'_ge2 : k + 2 ≤ k' := by omega
      have hp : 2 * 2 ^ (k - 3) ≤ 2 ^ (k' - 1 - 3) := by
        have h1 : (k - 3) + 1 ≤ k' - 1 - 3 := by omega
        have h2 := Nat.pow_le_pow_right (by omega : 0 < 2) h1
        rw [Nat.pow_succ, Nat.mul_comm] at h2
        exact h2
      have hp_pos : 1 ≤ 2 ^ (k - 3) := Nat.two_pow_pos (k - 3)
      omega
    have heq : k' = k + 1 := by omega
    rw [heq] at hout
    exact hout

/-- Small-capacity AArch64 sequence (`1 ≤ cap < 15`) in `hashbrown_with_capacity` and
    `reserve_rehash`. -/
def hwCapacityToBucketsSmall (cap : BitVec 64) : BitVec 64 :=
  if BitVec.ult cap 4#64 then 4#64 else (cap &&& 8#64) + 8#64

private theorem hwCapacityToBucketsSmall_fin15 :
    ∀ c : Fin 15, 1 ≤ c.val →
      hwCapacityToBucketsSmall (BitVec.ofNat 64 c.val) =
        BitVec.ofNat 64 (capacityToBuckets c.val) := by
  decide +kernel

theorem hwCapacityToBucketsSmall_eq {cap : Nat} (hlo : 1 ≤ cap) (hhi : cap < 15) :
    hwCapacityToBucketsSmall (BitVec.ofNat 64 cap) = BitVec.ofNat 64 (capacityToBuckets cap) :=
  hwCapacityToBucketsSmall_fin15 ⟨cap, hhi⟩ hlo

/-- Large-capacity AArch64 `umulh + clz` sequence (`15 ≤ cap ≤ 7 * 2^27`) in
    `hashbrown_with_capacity` (`0x226010..0x226050`) and `reserve_rehash` (`0x2258e4..0x225924`). -/
def hwCapacityToBucketsLarge (cap : BitVec 64) : BitVec 64 :=
  let u : BitVec 64 := cap <<< 3
  let q : BitVec 64 := BitVec.ofNat 64 ((u.toNat * 0x2492492492492493) / 2 ^ 64)
  let d : BitVec 64 := ((q + ((u - q) >>> 1)) >>> 2) - 1#64
  (0xffffffffffffffff#64 >>> clz64 d) + 1#64

private theorem granlund_div7 {u : Nat} (hu : u < 2 ^ 64) :
    let q := (u * 0x2492492492492493) / 2 ^ 64
    (q + (u - q) / 2) / 4 = u / 7 := by
  dsimp only
  have hM : 0x2492492492492493 < 2 ^ 64 := by omega
  have hq_le : (u * 0x2492492492492493) / 2 ^ 64 ≤ u := by
    have hle : u * 0x2492492492492493 ≤ u * 2 ^ 64 := Nat.mul_le_mul_left u (by omega)
    have := Nat.div_le_div_right (c := 2 ^ 64) hle
    rwa [Nat.mul_div_cancel _ (by omega)] at this
  let q := (u * 0x2492492492492493) / 2 ^ 64
  have hstep1 : (q + (u - q) / 2) / 4 = (u + q) / 8 := by omega
  rw [hstep1]
  have hstep2 : u + q = (u * (2 ^ 64 + 0x2492492492492493)) / 2 ^ 64 := by
    have hdist : u * (2 ^ 64 + 0x2492492492492493) = u * 0x2492492492492493 + 2 ^ 64 * u := by
      rw [Nat.left_distrib, Nat.mul_comm u (2 ^ 64), Nat.add_comm]
    rw [hdist, Nat.add_mul_div_left _ _ (by omega)]
    omega
  rw [hstep2, Nat.div_div_eq_div_mul]
  let Q := u / 7
  let R := u % 7
  have hu_eq : u = 7 * Q + R := (Nat.div_add_mod u 7).symm
  have hR_lt : R < 7 := Nat.mod_lt u (by omega)
  have h7M : 7 * (2 ^ 64 + 0x2492492492492493) = 8 * 2 ^ 64 + 5 := by omega
  have hprod :
      u * (2 ^ 64 + 0x2492492492492493) =
        (2 ^ 64 * 8) * Q + (5 * Q + R * (2 ^ 64 + 0x2492492492492493)) := by
    conv => lhs; rw [hu_eq]
    rw [Nat.right_distrib, Nat.mul_comm 7 Q, Nat.mul_assoc Q 7 _, h7M, Nat.left_distrib]
    have hcomm : Q * (8 * 2 ^ 64) = (2 ^ 64 * 8) * Q := by
      rw [Nat.mul_comm 8 (2 ^ 64), Nat.mul_comm]
    rw [hcomm, Nat.mul_comm Q 5, Nat.add_assoc]
  have hrem_lt : 5 * Q + R * (2 ^ 64 + 0x2492492492492493) < 2 ^ 64 * 8 := by
    have hR_le : R ≤ 6 := by omega
    have hR_mul : R * (2 ^ 64 + 0x2492492492492493) ≤ 6 * (2 ^ 64 + 0x2492492492492493) :=
      Nat.mul_le_mul_right _ hR_le
    omega
  rw [hprod, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]

private theorem clz64_loop_of_topBit (bv : BitVec 64) {k : Nat}
    (hk1 : 1 ≤ k) (hset : bv.getLsbD (k - 1) = true) :
    ∀ m : Nat, k ≤ m → (∀ j : Nat, k ≤ j → j < m → bv.getLsbD j = false) →
      clz64.loop bv m = 64 - k
  | 0, hkm, _ => False.elim (by omega)
  | m' + 1, hkm, hzero => by
    unfold clz64.loop
    by_cases hm : m' + 1 = k
    · have hm' : m' = k - 1 := by omega
      rw [hm', hset]
      simp only [↓reduceIte]
      omega
    · have hkm' : k ≤ m' := by omega
      have hzf : bv.getLsbD m' = false := hzero m' hkm' (by omega)
      rw [hzf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact clz64_loop_of_topBit bv hk1 hset m' hkm' (fun j hkj hjm => hzero j hkj (by omega))

private theorem clz64_of_sandwiched {d k : Nat}
    (hk1 : 1 ≤ k) (hk63 : k ≤ 63) (hlo : 2 ^ (k - 1) ≤ d) (hhi : d < 2 ^ k) :
    clz64 (BitVec.ofNat 64 d) = 64 - k := by
  unfold clz64
  apply clz64_loop_of_topBit (BitVec.ofNat 64 d) hk1
  · rw [BitVec.getLsbD_ofNat]
    have hlt64 : decide (k - 1 < 64) = true := decide_eq_true (by omega)
    rw [hlt64, Bool.true_and]
    have hd_split : d = 2 ^ (k - 1) + (d - 2 ^ (k - 1)) := by omega
    have hrem_lt : d - 2 ^ (k - 1) < 2 ^ (k - 1) := by
      have htwo : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv => lhs; rw [hk_eq, Nat.pow_succ, Nat.mul_comm]
      omega
    rw [hd_split, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hrem_lt]
    rfl
  · omega
  · intro j hkj hj64
    rw [BitVec.getLsbD_ofNat]
    have hlt_j : d < 2 ^ j :=
      Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by omega) hkj)
    rw [Nat.testBit_lt_two_pow hlt_j, Bool.and_false]

private theorem allOnes_shr_add_one_fin64 :
    ∀ k : Fin 64, 1 ≤ k.val →
      (0xffffffffffffffff#64 >>> (64 - k.val)) + 1#64 = BitVec.ofNat 64 (2 ^ k.val) := by
  decide +kernel

private theorem hwCapLarge_u_eq {cap : Nat} (hmax : cap ≤ 7 * 2 ^ 27) :
    ((BitVec.ofNat 64 cap) <<< 3) = BitVec.ofNat 64 (8 * cap) ∧
    ((BitVec.ofNat 64 cap) <<< 3).toNat = 8 * cap := by
  have hcap_lt64 : cap < 2 ^ 64 := Nat.lt_of_le_of_lt hmax (by decide)
  have hu_lt64 : 8 * cap < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hmax) (by decide)
  have htoNat : ((BitVec.ofNat 64 cap) <<< 3).toNat = 8 * cap := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64,
        Nat.shiftLeft_eq]
    have hmul8 : cap * 2 ^ 3 = 8 * cap := Nat.mul_comm cap 8
    rw [hmul8]
    exact Nat.mod_eq_of_lt hu_lt64
  refine ⟨BitVec.eq_of_toNat_eq ?_, htoNat⟩
  rw [htoNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu_lt64]

private theorem bv64_granlund_step {uNat qNat : Nat}
    (hu_lt64 : uNat < 2 ^ 64)
    (hq_le_u : qNat ≤ uNat)
    (hge1 : 1 ≤ uNat / 7)
    (hdiv7 : (qNat + (uNat - qNat) / 2) / 4 = uNat / 7) :
    (((BitVec.ofNat 64 qNat + ((BitVec.ofNat 64 uNat - BitVec.ofNat 64 qNat) >>> 1)) >>> 2) - 1#64) =
      BitVec.ofNat 64 (uNat / 7 - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hu_toNat : (BitVec.ofNat 64 uNat).toNat = uNat := Nat.mod_eq_of_lt hu_lt64
  have hq_lt64 : qNat < 2 ^ 64 := Nat.lt_of_le_of_lt hq_le_u hu_lt64
  have hq_toNat : (BitVec.ofNat 64 qNat).toNat = qNat := Nat.mod_eq_of_lt hq_lt64
  have hsub_toNat : (BitVec.ofNat 64 uNat - BitVec.ofNat 64 qNat).toNat = uNat - qNat := by
    rw [BitVec.toNat_sub_of_le]
    · rw [hu_toNat, hq_toNat]
    · rw [BitVec.le_def, hu_toNat, hq_toNat]; exact hq_le_u
  have hshr1_toNat : ((BitVec.ofNat 64 uNat - BitVec.ofNat 64 qNat) >>> 1).toNat =
      (uNat - qNat) / 2 := by
    rw [BitVec.toNat_ushiftRight, hsub_toNat, Nat.shiftRight_eq_div_pow]
  have hadd_lt64 : qNat + (uNat - qNat) / 2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.add_le_add_left (Nat.div_le_self _ 2) qNat)
        (Nat.le_of_eq (Nat.add_sub_of_le hq_le_u)))
      hu_lt64
  have hadd_toNat :
      (BitVec.ofNat 64 qNat + ((BitVec.ofNat 64 uNat - BitVec.ofNat 64 qNat) >>> 1)).toNat =
        qNat + (uNat - qNat) / 2 := by
    rw [BitVec.toNat_add, hq_toNat, hshr1_toNat, Nat.mod_eq_of_lt hadd_lt64]
  have hshr2_toNat :
      ((BitVec.ofNat 64 qNat + ((BitVec.ofNat 64 uNat - BitVec.ofNat 64 qNat) >>> 1)) >>> 2).toNat =
        uNat / 7 := by
    rw [BitVec.toNat_ushiftRight, hadd_toNat, Nat.shiftRight_eq_div_pow]
    exact hdiv7
  have hdiv_lt64 : uNat / 7 - 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.div_le_self _ 7)) hu_lt64
  have hone_toNat : (1#64).toNat = 1 := rfl
  rw [BitVec.toNat_sub_of_le]
  · rw [hshr2_toNat, hone_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt64]
  · rw [BitVec.le_def, hshr2_toNat, hone_toNat]; exact hge1

private theorem hwCapLarge_d_eq {cap : Nat} (h15 : 15 ≤ cap) (hmax : cap ≤ 7 * 2 ^ 27) :
    let u : BitVec 64 := (BitVec.ofNat 64 cap) <<< 3
    let q : BitVec 64 := BitVec.ofNat 64 ((u.toNat * 0x2492492492492493) / 2 ^ 64)
    (((q + ((u - q) >>> 1)) >>> 2) - 1#64) = BitVec.ofNat 64 ((8 * cap) / 7 - 1) := by
  dsimp only
  obtain ⟨hu_bv, hu_toNat⟩ := hwCapLarge_u_eq hmax
  rw [hu_toNat, hu_bv]
  have hu_lt64 : 8 * cap < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hmax) (by decide)
  have hge1 : 1 ≤ (8 * cap) / 7 :=
    Nat.div_pos (Nat.le_trans (by decide : 7 ≤ 8 * 15) (Nat.mul_le_mul_left 8 h15)) (by decide)
  have hq_le_u : ((8 * cap) * 0x2492492492492493) / 2 ^ 64 ≤ 8 * cap := by
    have hle : (8 * cap) * 0x2492492492492493 ≤ (8 * cap) * 2 ^ 64 :=
      Nat.mul_le_mul_left _ (by decide)
    have := Nat.div_le_div_right (c := 2 ^ 64) hle
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  exact bv64_granlund_step hu_lt64 hq_le_u hge1 (granlund_div7 hu_lt64)

private theorem hwCapLarge_bounds {cap k : Nat}
    (h15 : 15 ≤ cap) (hk5 : 5 ≤ k)
    (hle_fc : cap ≤ 7 * 2 ^ (k - 3)) (hlow_fc : 7 * 2 ^ (k - 4) < cap) :
    2 ^ (k - 1) ≤ (8 * cap) / 7 - 1 ∧ (8 * cap) / 7 - 1 < 2 ^ k := by
  have hge1 : 1 ≤ (8 * cap) / 7 :=
    Nat.div_pos (Nat.le_trans (by decide : 7 ≤ 8 * 15) (Nat.mul_le_mul_left 8 h15)) (by decide)
  constructor
  · have hk_pow : 8 * 2 ^ (k - 4) = 2 ^ (k - 1) := by
      have hk_eq : k - 1 = 3 + (k - 4) := by omega
      conv => rhs; rw [hk_eq, Nat.pow_add]
    have hmul : (2 ^ (k - 1) + 1) * 7 ≤ 8 * cap := by
      clear hge1
      omega
    have hle_div : 2 ^ (k - 1) + 1 ≤ (8 * cap) / 7 := by
      have := Nat.div_le_div_right (c := 7) hmul
      rwa [Nat.mul_div_cancel _ (by decide : 0 < 7)] at this
    exact Nat.le_sub_one_of_lt hle_div
  · have hk_pow : 8 * 2 ^ (k - 3) = 2 ^ k := by
      have hk_eq : k = 3 + (k - 3) := by omega
      conv => rhs; rw [hk_eq, Nat.pow_add]
    have hmul : 8 * cap ≤ 2 ^ k * 7 := by
      clear hge1
      omega
    have hdiv_le : (8 * cap) / 7 ≤ 2 ^ k := by
      have := Nat.div_le_div_right (c := 7) hmul
      rwa [Nat.mul_div_cancel _ (by decide : 0 < 7)] at this
    exact Nat.lt_of_lt_of_le (Nat.sub_lt hge1 (by decide)) hdiv_le

/-- Exact equivalence between `hwCapacityToBucketsLarge` (`umulh` + `clz`) and `capacityToBuckets`
    across ALL `15 ≤ cap ≤ 7 * 2^27` (covering both `hashbrown_with_capacity` and
    `reserve_rehash` up to `2^30` buckets). -/
theorem hwCapacityToBucketsLarge_eq {cap : Nat} (h15 : 15 ≤ cap) (hmax : cap ≤ 7 * 2 ^ 27) :
    hwCapacityToBucketsLarge (BitVec.ofNat 64 cap) = BitVec.ofNat 64 (capacityToBuckets cap) := by
  obtain ⟨k, _, hk30, hout, hle_fc, hgt_fc⟩ := capacityToBuckets_spec (by omega) hmax
  have hk5 : 5 ≤ k := by
    apply Classical.byContradiction
    intro hlt
    have hcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl <;> simp [fullCapacity] at hle_fc <;> omega
  rw [fullCapacity_pow2_ge_five hk5] at hle_fc
  have hlow_fc : 7 * 2 ^ (k - 4) < cap := by
    have h := hgt_fc (by omega)
    by_cases hk5_eq : k = 5
    · subst hk5_eq; simp [fullCapacity] at h; exact h
    · rw [fullCapacity_pow2_ge_five (by omega)] at h
      have heq4 : k - 1 - 3 = k - 4 := by omega
      rwa [heq4] at h
  obtain ⟨hd_lo, hd_hi⟩ := hwCapLarge_bounds h15 hk5 hle_fc hlow_fc
  unfold hwCapacityToBucketsLarge
  dsimp only
  rw [hwCapLarge_d_eq h15 hmax, clz64_of_sandwiched (by omega) (by omega) hd_lo hd_hi, hout]
  have hk_lt64 : k < 64 := by omega
  have hk_ge1 : 1 ≤ (⟨k, hk_lt64⟩ : Fin 64).val := by dsimp; omega
  exact allOnes_shr_add_one_fin64 ⟨k, hk_lt64⟩ hk_ge1

/-! ## 4. Pure Operation Soundness & Preservation (`SwissTableInv` + `RefinesAssocMap`) -/

/-! ### 4.1 `withCapacity` & `clear` -/

theorem mirrorCtrlBytes_replicate_empty {k : Nat} (hk2 : 2 ≤ k) :
    mirrorCtrlBytes (2 ^ k) ((List.replicate (2 ^ k) BucketEntry.empty).map BucketEntry.ctrlByte) =
      List.replicate (2 ^ k + 8) TAG_EMPTY := by
  have hmap : (List.replicate (2 ^ k) BucketEntry.empty).map BucketEntry.ctrlByte =
      List.replicate (2 ^ k) TAG_EMPTY := by
    rw [List.map_replicate]; rfl
  rw [hmap]
  unfold mirrorCtrlBytes
  by_cases h4 : 2 ^ k = 4
  · rw [ite_pos h4, h4, replicate_append, replicate_append]
  · rw [ite_neg h4]
    have hk3 : 3 ≤ k := by
      apply Classical.byContradiction
      intro hlt
      have hk_eq2 : k = 2 := by omega
      subst hk_eq2; exact h4 rfl
    have hge8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk3
    rw [List.take_replicate, Nat.min_eq_left hge8, replicate_append]

theorem SwissTableInv_replicate_empty {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    SwissTableInv (List.replicate (2 ^ k) BucketEntry.empty) (fullCapacity (2 ^ k)) 0 := by
  right
  refine ⟨k, hk2, hk30, List.length_replicate, ?_, ?_, ?_, ?_⟩
  · rw [countP_isFull_replicate_empty]
  · rw [countP_isDeleted_replicate_empty]; omega
  · have hfm : (List.replicate (2 ^ k) BucketEntry.empty).filterMap BucketEntry.key? = [] := by
      induction (2 ^ k) with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, List.filterMap_cons]
        exact ih
    rw [hfm]
    exact List.Pairwise.nil
  · intro idx key val hget
    rw [List.getElem?_replicate] at hget
    split at hget <;> simp at hget

theorem SwissTableInv_clear_zero {entries : List BucketEntry} {growthLeft : Nat} {m : AssocMap}
    (hinv : SwissTableInv entries growthLeft 0) (href : RefinesAssocMap entries m) :
    m = [] ∧ RefinesAssocMap entries [] := by
  have hlen0 : m.length = 0 := (SwissTableInv_items_eq_length hinv href).symm
  have hm : m = [] := List.eq_nil_of_length_eq_zero hlen0
  subst hm
  exact ⟨rfl, href⟩

theorem SwissTableInv_clear_memset {entries : List BucketEntry} {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items) (hne : entries ≠ []) :
    let entries' := List.replicate entries.length BucketEntry.empty
    SwissTableInv entries' (fullCapacity entries.length) 0 ∧
    RefinesAssocMap entries' [] ∧
    entries'.length = entries.length ∧
    entries'.countP BucketEntry.isDeleted = 0 ∧
    mirrorCtrlBytes entries.length (entries'.map BucketEntry.ctrlByte) =
      List.replicate (entries.length + 8) TAG_EMPTY := by
  rcases hinv with ⟨rfl, _⟩ | ⟨k, hk2, hk30, hlen, _⟩
  · exact False.elim (hne rfl)
  · dsimp only
    rw [hlen]
    exact ⟨SwissTableInv_replicate_empty hk2 hk30,
      RefinesAssocMap_replicate_empty (2 ^ k),
      List.length_replicate,
      countP_isDeleted_replicate_empty (2 ^ k),
      mirrorCtrlBytes_replicate_empty hk2⟩

/-! ### 4.2 `lookup` (`hashbrown_get` & `hashbrown_contains_key`) -/

theorem assocLookup_eq_none_of_items_zero {entries : List BucketEntry} {growthLeft : Nat}
    {m : AssocMap} (hinv : SwissTableInv entries growthLeft 0) (href : RefinesAssocMap entries m)
    (k : BitVec 64) :
    assocLookup k m = none := by
  obtain ⟨rfl, _⟩ := SwissTableInv_clear_zero hinv href
  rfl

/-- Matching `h2Tag k` at lane `lane < 8` guarantees the lane is NOT `buckets = 4` padding and
    points to an initialized `.full k' v'` bucket (safe to read `(k', v')` from `BucketSlotOwn`). -/
theorem entry_full_of_groupLaneByte_eq_h2Tag {entries : List BucketEntry}
    {pos lane : Nat} {k : BitVec 64}
    (hb : entries.length = 4 ∨ 8 ≤ entries.length)
    (_hlane : lane < 8)
    (heq : groupLaneByte entries pos lane = h2Tag k) :
    ¬ (entries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8) ∧
    ∃ k' v' : BitVec 64,
      entries[(pos + lane) % entries.length]? = some (.full k' v') ∧
      h2Tag k' = h2Tag k := by
  have hnot_pad : ¬ (entries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8) := by
    rintro ⟨hb4, hlo, hhi⟩
    rw [groupLaneByte_of_four_pad hb4 hlo hhi] at heq
    exact h2Tag_ne_tagEmpty k heq.symm
  refine ⟨hnot_pad, ?_⟩
  have hlen_pos : 0 < entries.length := by rcases hb with h4 | h8 <;> omega
  have hmod_lt : (pos + lane) % entries.length < entries.length := Nat.mod_lt _ hlen_pos
  unfold groupLaneByte at heq
  dsimp only at heq
  rw [ite_neg hnot_pad, List.getElem?_eq_getElem hmod_lt] at heq
  dsimp only [Option.map, Option.getD] at heq
  obtain ⟨k', v', he_eq, hh2⟩ := isFull_of_ctrlByte_eq_h2Tag heq
  refine ⟨k', v', ?_, hh2⟩
  rw [List.getElem?_eq_getElem hmod_lt, he_eq]

theorem lookup_hit_sound {entries : List BucketEntry} {m : AssocMap}
    {idx : Nat} {k v : BitVec 64}
    (href : RefinesAssocMap entries m)
    (hget : entries[idx]? = some (.full k v)) :
    assocLookup k m = some v :=
  (href.2.2 k v).mpr ⟨idx, hget⟩

/-- Predicate asserting that no `h2Tag k`-matching lane in probe group `pos` holds key `k`. -/
def GroupNoKeyMatch (entries : List BucketEntry) (k : BitVec 64) (pos : Nat) : Prop :=
  ∀ lane : Nat, lane < 8 →
    groupLaneByte entries pos lane = h2Tag k →
    ∀ v : BitVec 64, entries[(pos + lane) % entries.length]? ≠ some (.full k v)

/-- Inner bitmask-loop exit: once `m8 = 0#8` and all cleared bits of `packMask8 (... == h2Tag k)`
    were verified `≠ k`, `GroupNoKeyMatch entries k pos` holds. -/
theorem groupNoKeyMatch_of_mask_zero {entries : List BucketEntry} {k : BitVec 64} {pos : Nat}
    (hchecked : ∀ lane : Nat, lane < 8 →
      (0#8 : BitVec 8).getLsbD lane = false →
      groupLaneByte entries pos lane = h2Tag k →
      ∀ v : BitVec 64, entries[(pos + lane) % entries.length]? ≠ some (.full k v)) :
    GroupNoKeyMatch entries k pos := by
  intro lane hlane hh2 v
  exact hchecked lane hlane (by simp) hh2 v

/-- Inner bitmask-loop step: checking `k' ≠ k` at `lowestSetBit8 m8` preserves the cleared-lane
    invariant on `(m8 - 1#8) &&& m8`. -/
theorem groupNoKeyMatch_mask_step {entries : List BucketEntry} {k k' v' : BitVec 64}
    {pos : Nat} {m8 : BitVec 8}
    (hm_ne : m8 ≠ 0#8)
    (hinv_m : ∀ lane : Nat, lane < 8 →
      m8.getLsbD lane = false →
      groupLaneByte entries pos lane = h2Tag k →
      ∀ v : BitVec 64, entries[(pos + lane) % entries.length]? ≠ some (.full k v))
    (hent : entries[(pos + lowestSetBit8 m8) % entries.length]? = some (.full k' v'))
    (hkne : k ≠ k') :
    ∀ lane : Nat, lane < 8 →
      (((m8 - 1#8) &&& m8).getLsbD lane) = false →
      groupLaneByte entries pos lane = h2Tag k →
      ∀ v : BitVec 64, entries[(pos + lane) % entries.length]? ≠ some (.full k v) := by
  intro lane hlane hclear hh2 v hcontra
  rw [(clearLowest8_spec hm_ne).2 lane hlane] at hclear
  by_cases heq : lane = lowestSetBit8 m8
  · subst heq
    rw [hent] at hcontra
    injection hcontra with hfull
    injection hfull with hk_eq _
    exact hkne hk_eq.symm
  · have hdec : decide (lane ≠ lowestSetBit8 m8) = true := decide_eq_true heq
    rw [hdec, Bool.true_and] at hclear
    exact hinv_m lane hlane hclear hh2 v hcontra

/-- **Probe Miss Soundness**: After verifying `GroupNoKeyMatch` across probe steps `0 .. step` and
    observing `TAG_EMPTY` in group `step`, `assocLookup k m = none`. -/
theorem lookup_miss_sound {entries : List BucketEntry} {growthLeft items step : Nat}
    {m : AssocMap} {k : BitVec 64}
    (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m)
    (hne : entries ≠ [])
    (hnomatch : ∀ s : Nat, s ≤ step →
      GroupNoKeyMatch entries k (probeGroupPos (fxHash k) entries.length s))
    (hempty : ∃ lane : Nat, lane < 8 ∧
      groupLaneByte entries (probeGroupPos (fxHash k) entries.length step) lane = TAG_EMPTY) :
    assocLookup k m = none := by
  cases hlook : assocLookup k m with
  | none => rfl
  | some v =>
    obtain ⟨idx, hidx_get⟩ := (href.2.2 k v).mp hlook
    rcases hinv with ⟨rfl, _⟩ | ⟨kp, _, _, hlen, _, _, _, hprobe⟩
    · exact False.elim (hne rfl)
    · obtain ⟨step', lane', _, hlane', hnot_pad, hmod_idx, hno_emp⟩ := hprobe idx k v hidx_get
      by_cases hlt : step < step'
      · obtain ⟨lemp, hlemp, heq_emp⟩ := hempty
        exact False.elim (hno_emp step lemp hlt hlemp heq_emp)
      · have hle : step' ≤ step := by omega
        have hlane_h2 :
            groupLaneByte entries (probeGroupPos (fxHash k) entries.length step') lane' = h2Tag k := by
          unfold groupLaneByte
          dsimp only
          rw [ite_neg hnot_pad, hmod_idx, hidx_get]
          rfl
        have hne_full := hnomatch step' hle lane' hlane' hlane_h2 v
        rw [hmod_idx] at hne_full
        exact False.elim (hne_full hidx_get)

/-! ### 4.3 List-Update Helpers & `remove` (`hashbrown_remove`) -/

private theorem getElem?_lt_length {α : Type} :
    ∀ {xs : List α} {idx : Nat} {v : α}, xs[idx]? = some v → idx < xs.length
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => by simp
  | _ :: tl, idx + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := getElem?_lt_length h
    simp only [List.length_cons]
    omega

private theorem getElem?_set_eq {α : Type} :
    ∀ (xs : List α) (idx j : Nat) (v : α),
      idx < xs.length →
      (xs.set idx v)[j]? = if idx = j then some v else xs[j]?
  | [], _, _, _, h => by simp at h
  | _ :: tl, 0, 0, v, _ => by simp
  | _ :: tl, 0, j + 1, v, _ => by simp
  | hd :: tl, idx + 1, 0, v, _ => by simp
  | hd :: tl, idx + 1, j + 1, v, h => by
    simp only [List.length_cons] at h
    simp only [List.set_cons_succ, List.getElem?_cons_succ,
      getElem?_set_eq tl idx j v (by omega)]
    by_cases heq : idx = j
    · subst heq; simp
    · have hne : ¬ (idx + 1 = j + 1) := by omega
      rw [ite_neg hne, ite_neg heq]

theorem countP_set {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {idx : Nat} {old new : α},
      xs[idx]? = some old →
      (xs.set idx new).countP p + (if p old then 1 else 0) =
        xs.countP p + (if p new then 1 else 0)
  | [], _, _, _, h => by simp at h
  | _ :: tl, 0, old, new, h => by
    simp only [List.getElem?_cons_zero] at h
    injection h with hhd
    subst hhd
    simp only [List.set_cons_zero, List.countP_cons]
    omega
  | hd :: tl, idx + 1, old, new, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := countP_set p tl (new := new) h
    simp only [List.set_cons_succ, List.countP_cons]
    omega

private theorem groupLaneByte_set {entries : List BucketEntry} {idx : Nat} (e' : BucketEntry)
    (hidx : idx < entries.length) (pos lane : Nat) :
    groupLaneByte (entries.set idx e') pos lane =
      if entries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8 then
        TAG_EMPTY
      else if (pos + lane) % entries.length = idx then
        e'.ctrlByte
      else
        groupLaneByte entries pos lane := by
  by_cases hpad : entries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8
  · unfold groupLaneByte
    dsimp only
    rw [List.length_set, ite_pos hpad, ite_pos hpad]
  · rw [ite_neg hpad]
    unfold groupLaneByte
    dsimp only
    rw [List.length_set, ite_neg hpad,
        getElem?_set_eq entries idx ((pos + lane) % entries.length) e' hidx]
    by_cases heq : (pos + lane) % entries.length = idx
    · rw [ite_pos heq.symm, ite_pos heq]; rfl
    · have hne : ¬ (idx = (pos + lane) % entries.length) := fun h => heq h.symm
      rw [ite_neg hne, ite_neg heq, ite_neg hpad]

theorem items_pos_of_entry_full {entries : List BucketEntry} {growthLeft items idx : Nat}
    {k v : BitVec 64}
    (hinv : SwissTableInv entries growthLeft items)
    (hfull : entries[idx]? = some (.full k v)) :
    0 < items := by
  rw [SwissTableInv_items_eq_countP_full hinv]
  have hc := countP_set BucketEntry.isFull entries (new := .empty) hfull
  simp only [BucketEntry.isFull, ↓reduceIte, Bool.false_eq_true] at hc
  omega

theorem growthLeft_lt_buckets {entries : List BucketEntry} {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items) (hne : entries ≠ []) :
    growthLeft ≤ fullCapacity entries.length ∧ fullCapacity entries.length < entries.length := by
  rcases hinv with ⟨rfl, _⟩ | ⟨k, hk2, _, hlen, _, hcap, _⟩
  · exact False.elim (hne rfl)
  · rw [hlen]
    exact ⟨by omega, fullCapacity_lt_pow2 hk2⟩

/-- Erasing `(k, v)` at `idx` (`e' = .empty` or `.deleted`) refines `assocErase k m`. -/
theorem RefinesAssocMap_remove {entries : List BucketEntry} {growthLeft items idx : Nat}
    {m : AssocMap} {k v : BitVec 64} {e' : BucketEntry}
    (_hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m)
    (hfull : entries[idx]? = some (.full k v))
    (he' : e' = .empty ∨ e' = .deleted) :
    RefinesAssocMap (entries.set idx e') (assocErase k m) := by
  have hidx_lt : idx < entries.length := getElem?_lt_length hfull
  have hnd_ent : (entries.filterMap BucketEntry.key?).Nodup :=
    nodup_filterMap_key?_of_RefinesAssocMap href
  have hlook_kv : assocLookup k m = some v := (href.2.2 k v).mpr ⟨idx, hfull⟩
  have he'_not_full : e'.isFull = false := by rcases he' with rfl | rfl <;> rfl
  refine ⟨nodup_keys_assocErase href.1, ?_, ?_⟩
  · have hc := countP_set BucketEntry.isFull entries (new := e') hfull
    rw [he'_not_full] at hc
    simp only [BucketEntry.isFull, ↓reduceIte, Bool.false_eq_true] at hc
    have hl := length_assocErase_of_isSome href.1 (by rw [hlook_kv]; rfl)
    have hm_eq := href.2.1
    omega
  · intro k' v'
    by_cases hkk' : k' = k
    · subst hkk'
      rw [assocLookup_assocErase_self]
      constructor
      · intro h; simp at h
      · rintro ⟨j, hj⟩
        rw [getElem?_set_eq entries idx j e' hidx_lt] at hj
        by_cases hij : idx = j
        · rw [ite_pos hij] at hj
          rcases he' with rfl | rfl <;> simp at hj
        · rw [ite_neg hij] at hj
          have ⟨heq_ij, _⟩ := nodup_filterMap_key?_unique hnd_ent hfull hj
          exact False.elim (hij heq_ij)
    · rw [assocLookup_assocErase_ne hkk', href.2.2 k' v']
      constructor
      · rintro ⟨j, hj⟩
        have hij : idx ≠ j := by
          intro heq
          subst heq
          rw [hfull] at hj
          injection hj with hfeq
          injection hfeq with hkeq _
          exact hkk' hkeq.symm
        refine ⟨j, ?_⟩
        rw [getElem?_set_eq entries idx j e' hidx_lt, ite_neg hij]
        exact hj
      · rintro ⟨j, hj⟩
        rw [getElem?_set_eq entries idx j e' hidx_lt] at hj
        by_cases hij : idx = j
        · rw [ite_pos hij] at hj
          rcases he' with rfl | rfl <;> simp at hj
        · rw [ite_neg hij] at hj
          exact ⟨j, hj⟩

/-- Tombstone branch of `hashbrown_remove` (`tz + lz ≥ 8`, setting `entries[idx] := .deleted`):
    preserves `SwissTableInv` with `growthLeft` unchanged, `items - 1`, and `+1` tombstone. -/
theorem SwissTableInv_remove_deleted {entries : List BucketEntry} {growthLeft items idx : Nat}
    {m : AssocMap} {k v : BitVec 64}
    (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m)
    (hfull : entries[idx]? = some (.full k v)) :
    let entries' := entries.set idx BucketEntry.deleted
    SwissTableInv entries' growthLeft (items - 1) ∧
    RefinesAssocMap entries' (assocErase k m) ∧
    entries'.length = entries.length ∧
    entries'.countP BucketEntry.isDeleted = entries.countP BucketEntry.isDeleted + 1 := by
  have hidx_lt : idx < entries.length := getElem?_lt_length hfull
  have href' : RefinesAssocMap (entries.set idx .deleted) (assocErase k m) :=
    RefinesAssocMap_remove hinv href hfull (Or.inr rfl)
  have hpos_items : 0 < items := items_pos_of_entry_full hinv hfull
  have hc_full := countP_set BucketEntry.isFull entries (new := .deleted) hfull
  simp only [BucketEntry.isFull, ↓reduceIte, Bool.false_eq_true] at hc_full
  have hc_del := countP_set BucketEntry.isDeleted entries (new := .deleted) hfull
  simp only [BucketEntry.isDeleted, ↓reduceIte, Bool.false_eq_true] at hc_del
  rcases hinv with ⟨rfl, _⟩ | ⟨kp, hk2, hk30, hlen, hitems, hcap, _, hprobe⟩
  · simp at hfull
  · refine ⟨Or.inr ⟨kp, hk2, hk30, by rw [List.length_set, hlen], by omega, by omega,
        nodup_filterMap_key?_of_RefinesAssocMap href', ?_⟩,
      href', List.length_set, by omega⟩
    intro j key val hj
    rw [List.length_set]
    rw [getElem?_set_eq entries idx j .deleted hidx_lt] at hj
    by_cases hij : idx = j
    · rw [ite_pos hij] at hj; simp at hj
    · rw [ite_neg hij] at hj
      obtain ⟨step, lane, hstep, hlane, hnot_pad, hmod, hno_emp⟩ := hprobe j key val hj
      refine ⟨step, lane, hstep, hlane, hnot_pad, hmod, ?_⟩
      intro s l hs hl
      have hold := hno_emp s l hs hl
      rw [groupLaneByte_set .deleted hidx_lt]
      by_cases hpad : entries.length = 4 ∧ 4 ≤ probeGroupPos (fxHash key) entries.length s + l ∧
          probeGroupPos (fxHash key) entries.length s + l < 8
      · exact False.elim (hold (groupLaneByte_of_four_pad hpad.1 hpad.2.1 hpad.2.2))
      · rw [ite_neg hpad]
        split
        · exact tagEmpty_ne_tagDeleted.symm
        · exact hold

/-- 8-bit mask of `TAG_EMPTY` lanes in the group starting at `idx` (`hashbrown_remove` `0x225f38`). -/
def removeEmptyMaskAfter (entries : List BucketEntry) (idx : Nat) : BitVec 8 :=
  packMask8 (fun l => groupLaneByte entries idx l == TAG_EMPTY)

/-- 8-bit mask of `TAG_EMPTY` lanes in the group ending right before `idx` (`hashbrown_remove` `0x225f48`). -/
def removeEmptyMaskBefore (entries : List BucketEntry) (idx : Nat) : BitVec 8 :=
  packMask8 (fun l => groupLaneByte entries (groupBeforeOffset entries.length idx) l == TAG_EMPTY)

private theorem add_sub_mod_cancel {x d B : Nat} (hd : d ≤ B) :
    ((x + d) % B + B - d) % B = x % B := by
  have hdiv : B * ((x + d) / B) + (x + d) % B = x + d := Nat.div_add_mod (x + d) B
  have heq : x + B = ((x + d) % B + B - d) + B * ((x + d) / B) := by omega
  have hmod : (x + B) % B = (((x + d) % B + B - d) + B * ((x + d) / B)) % B :=
    congrArg (· % B) heq
  rw [Nat.add_mod_right, Nat.add_mul_mod_self_left] at hmod
  exact hmod.symm

/-- Direct `.empty` branch of `hashbrown_remove` (`tz + lz ≤ 7`, setting `entries[idx] := .empty`):
    every 8-byte window containing `idx` already contains another `TAG_EMPTY` byte at offset
    `+tz` or `-(lz + 1)`, so erasing `idx` to `.empty` preserves all probe chains while restoring
    `growthLeft + 1`! -/
theorem SwissTableInv_remove_empty {entries : List BucketEntry} {growthLeft items idx : Nat}
    {m : AssocMap} {k v : BitVec 64}
    (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m)
    (hfull : entries[idx]? = some (.full k v))
    (htzlz :
      lowestSetBit8 (removeEmptyMaskAfter entries idx) +
        clz8 (removeEmptyMaskBefore entries idx) ≤ 7) :
    let entries' := entries.set idx BucketEntry.empty
    SwissTableInv entries' (growthLeft + 1) (items - 1) ∧
    RefinesAssocMap entries' (assocErase k m) ∧
    entries'.length = entries.length ∧
    entries'.countP BucketEntry.isDeleted = entries.countP BucketEntry.isDeleted := by
  have hidx_lt : idx < entries.length := getElem?_lt_length hfull
  have href' : RefinesAssocMap (entries.set idx .empty) (assocErase k m) :=
    RefinesAssocMap_remove hinv href hfull (Or.inl rfl)
  have hpos_items : 0 < items := items_pos_of_entry_full hinv hfull
  have hc_full := countP_set BucketEntry.isFull entries (new := .empty) hfull
  simp only [BucketEntry.isFull, ↓reduceIte, Bool.false_eq_true] at hc_full
  have hc_del := countP_set BucketEntry.isDeleted entries (new := .empty) hfull
  simp only [BucketEntry.isDeleted, ↓reduceIte, Bool.false_eq_true] at hc_del
  rcases hinv with ⟨rfl, _⟩ | ⟨kp, hk2, hk30, hlen, hitems, hcap, _, hprobe⟩
  · simp at hfull
  · refine ⟨Or.inr ⟨kp, hk2, hk30, by rw [List.length_set, hlen], by omega, by omega,
        nodup_filterMap_key?_of_RefinesAssocMap href', ?_⟩,
      href', List.length_set, by omega⟩
    intro j key val hj
    rw [List.length_set]
    have hj_lt : j < entries.length := by
      have := getElem?_lt_length hj
      rwa [List.length_set] at this
    rw [getElem?_set_eq entries idx j .empty hidx_lt] at hj
    by_cases hij : idx = j
    · rw [ite_pos hij] at hj; simp at hj
    · rw [ite_neg hij] at hj
      by_cases hkp2 : kp = 2
      · subst hkp2
        have hb4 : entries.length = 4 := hlen
        have hpos₀ : probeGroupPos (fxHash key) 4 0 < 4 := by
          rw [probeGroupPos_zero]; exact Nat.mod_lt _ (by omega)
        have hj4 : j < 4 := by omega
        have ⟨hl_lt, hnot_pad, hmod4, _⟩ :=
          four_window_covers_bucket (entries := entries) hb4 hpos₀ hj4
        let lane₀ := if probeGroupPos (fxHash key) 4 0 ≤ j then
            j - probeGroupPos (fxHash key) 4 0
          else j + 8 - probeGroupPos (fxHash key) 4 0
        rw [hb4]
        refine ⟨0, lane₀, by omega, hl_lt, ?_, hmod4, fun _ _ hs _ => False.elim (by omega)⟩
        rintro ⟨_, hlo, hhi⟩
        exact hnot_pad ⟨hlo, hhi⟩
      · have hk3 : 3 ≤ kp := by omega
        have hb8 : 8 ≤ entries.length := by
          have : 2 ^ 3 ≤ 2 ^ kp := Nat.pow_le_pow_right (by omega) hk3
          omega
        obtain ⟨step, lane, hstep, hlane, hnot_pad, hmod, hno_emp⟩ := hprobe j key val hj
        refine ⟨step, lane, hstep, hlane, hnot_pad, hmod, ?_⟩
        intro s l hs hl
        let pos := probeGroupPos (fxHash key) entries.length s
        have hold := hno_emp s l hs hl
        rw [groupLaneByte_set .empty hidx_lt]
        have hnot_four : ¬ (entries.length = 4 ∧ 4 ≤ pos + l ∧ pos + l < 8) := by omega
        rw [ite_neg hnot_four]
        by_cases hhit : (pos + l) % entries.length = idx
        · exfalso
          let tz := lowestSetBit8 (removeEmptyMaskAfter entries idx)
          let lz := clz8 (removeEmptyMaskBefore entries idx)
          have htz_lt8 : tz < 8 := by omega
          have hlz_lt8 : lz < 8 := by omega
          have hma_ne : removeEmptyMaskAfter entries idx ≠ 0#8 := by
            intro hz
            dsimp only [tz] at htz_lt8
            rw [hz] at htz_lt8
            simp [lowestSetBit8] at htz_lt8
          have hmb_ne : removeEmptyMaskBefore entries idx ≠ 0#8 := by
            intro hz
            dsimp only [lz] at hlz_lt8
            rw [hz] at hlz_lt8
            simp [clz8] at hlz_lt8
          have htz_emp : groupLaneByte entries idx tz = TAG_EMPTY := by
            have hbit := (lowestSetBit8_spec hma_ne).2.1
            have htz_lt8' : lowestSetBit8 (packMask8 fun l => groupLaneByte entries idx l == TAG_EMPTY) < 8 :=
              htz_lt8
            unfold removeEmptyMaskAfter at hbit
            rw [packMask8_getLsbD _ htz_lt8'] at hbit
            exact eq_of_beq hbit
          have hlz_emp :
              groupLaneByte entries (groupBeforeOffset entries.length idx) (7 - lz) = TAG_EMPTY := by
            have hbit := (clz8_spec hmb_ne).2.1
            unfold removeEmptyMaskBefore at hbit
            rw [packMask8_getLsbD _ (by omega)] at hbit
            exact eq_of_beq hbit
          rw [groupLaneByte_of_ge_eight hb8] at htz_emp hlz_emp
          have hgbo : groupBeforeOffset entries.length idx = (idx + entries.length - 8) % entries.length := by
            rw [hlen]
            exact groupBeforeOffset_of_ge_eight hk3 hk30 (by omega)
          by_cases hltz : l + tz < 8
          · have hno' := hno_emp s (l + tz) hs hltz
            rw [groupLaneByte_of_ge_eight hb8] at hno'
            have hidx_tz : (pos + (l + tz)) % entries.length = (idx + tz) % entries.length := by
              rw [← Nat.add_assoc, ← Nat.mod_add_mod, hhit]
            have hget_eq :
                entries[(pos + (l + tz)) % entries.length]'(Nat.mod_lt _ (by omega)) =
                  entries[(idx + tz) % entries.length]'(Nat.mod_lt _ (by omega)) := by
              congr 1
            rw [hget_eq] at hno'
            exact hno' htz_emp
          · have hl_ge : lz + 1 ≤ l := by omega
            let l' := l - (lz + 1)
            have hl'_lt : l' < 8 := by omega
            have hno' := hno_emp s l' hs hl'_lt
            rw [groupLaneByte_of_ge_eight hb8] at hno'
            have hidx_lz :
                ((groupBeforeOffset entries.length idx) + (7 - lz)) % entries.length =
                  (pos + l') % entries.length := by
              rw [hgbo, Nat.mod_add_mod]
              have h1 : idx + entries.length - 8 + (7 - lz) =
                  idx + entries.length - (lz + 1) := by omega
              rw [h1, ← hhit]
              have h2 : pos + l = (pos + l') + (lz + 1) := by omega
              rw [h2]
              exact add_sub_mod_cancel (by omega)
            have hget_eq :
                entries[(pos + l') % entries.length]'(Nat.mod_lt _ (by omega)) =
                  entries[(groupBeforeOffset entries.length idx + (7 - lz)) % entries.length]'(
                    Nat.mod_lt _ (by omega)) := by
              congr 1
              exact hidx_lz.symm
            rw [hget_eq] at hno'
            exact hno' hlz_emp
        · rw [ite_neg hhit]
          exact hold

/-! ### 4.4 `insert` (`insert_overwrite`, `four_fallback_slot_spec`, & `insert_vacant`) -/

/-- Overwriting an existing key `(k, oldV)` at `idx` with `(k, v)` preserves `SwissTableInv`
    with identical `growthLeft`, `items`, control bytes, and tombstone count, refining
    `assocInsert k v m`. -/
theorem SwissTableInv_insert_overwrite {entries : List BucketEntry} {growthLeft items idx : Nat}
    {m : AssocMap} {k oldV v : BitVec 64}
    (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m)
    (hfull : entries[idx]? = some (.full k oldV)) :
    let entries' := entries.set idx (.full k v)
    assocLookup k m = some oldV ∧
    SwissTableInv entries' growthLeft items ∧
    RefinesAssocMap entries' (assocInsert k v m) ∧
    entries'.length = entries.length ∧
    entries'.countP BucketEntry.isDeleted = entries.countP BucketEntry.isDeleted ∧
    entries'.map BucketEntry.ctrlByte = entries.map BucketEntry.ctrlByte := by
  have hidx_lt : idx < entries.length := getElem?_lt_length hfull
  have hnd_ent : (entries.filterMap BucketEntry.key?).Nodup :=
    nodup_filterMap_key?_of_RefinesAssocMap href
  have hlook : assocLookup k m = some oldV := (href.2.2 k oldV).mpr ⟨idx, hfull⟩
  have hc_full := countP_set BucketEntry.isFull entries (new := .full k v) hfull
  simp only [BucketEntry.isFull, ↓reduceIte] at hc_full
  have hc_del := countP_set BucketEntry.isDeleted entries (new := .full k v) hfull
  simp only [BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte] at hc_del
  have hmap_ctrl : (entries.set idx (.full k v)).map BucketEntry.ctrlByte =
      entries.map BucketEntry.ctrlByte := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      rw [List.getElem_map, List.getElem_map]
      have hj_set : j < (entries.set idx (.full k v)).length := by rwa [List.length_map] at hj1
      have hj_ent : j < entries.length := by rwa [List.length_map] at hj2
      have hget := getElem?_set_eq entries idx j (.full k v) hidx_lt
      rw [List.getElem?_eq_getElem hj_set, List.getElem?_eq_getElem hj_ent] at hget
      by_cases hij : idx = j
      · subst hij
        rw [ite_pos rfl] at hget
        injection hget with hset_eq
        rw [hset_eq]
        rw [List.getElem?_eq_getElem hidx_lt] at hfull
        injection hfull with hold_eq
        rw [hold_eq]
        rfl
      · rw [ite_neg hij] at hget
        injection hget with hset_eq
        rw [hset_eq]
  have href' : RefinesAssocMap (entries.set idx (.full k v)) (assocInsert k v m) := by
    refine ⟨nodup_keys_assocInsert href.1, ?_, ?_⟩
    · have hl := length_assocInsert_of_isSome (v := v) href.1 (by rw [hlook]; rfl)
      have hm_eq := href.2.1
      omega
    · intro k' v'
      by_cases hkk' : k' = k
      · subst hkk'
        rw [assocLookup_assocInsert_self]
        constructor
        · intro hv_eq
          injection hv_eq with hveq
          subst hveq
          refine ⟨idx, ?_⟩
          rw [getElem?_set_eq entries idx idx (.full k' v) hidx_lt, ite_pos rfl]
        · rintro ⟨j, hj⟩
          rw [getElem?_set_eq entries idx j (.full k' v) hidx_lt] at hj
          by_cases hij : idx = j
          · rw [ite_pos hij] at hj
            injection hj with hfeq
            injection hfeq with _ hveq
            rw [hveq]
          · rw [ite_neg hij] at hj
            have ⟨heq_ij, _⟩ := nodup_filterMap_key?_unique hnd_ent hfull hj
            exact False.elim (hij heq_ij)
      · rw [assocLookup_assocInsert_ne hkk', href.2.2 k' v']
        constructor
        · rintro ⟨j, hj⟩
          have hij : idx ≠ j := by
            intro heq; subst heq; rw [hfull] at hj
            injection hj with hfeq; injection hfeq with hkeq _
            exact hkk' hkeq.symm
          refine ⟨j, ?_⟩
          rw [getElem?_set_eq entries idx j (.full k v) hidx_lt, ite_neg hij]
          exact hj
        · rintro ⟨j, hj⟩
          rw [getElem?_set_eq entries idx j (.full k v) hidx_lt] at hj
          by_cases hij : idx = j
          · rw [ite_pos hij] at hj
            injection hj with hfeq; injection hfeq with hkeq _
            exact False.elim (hkk' hkeq.symm)
          · rw [ite_neg hij] at hj
            exact ⟨j, hj⟩
  rcases hinv with ⟨rfl, _⟩ | ⟨kp, hk2, hk30, hlen, hitems, hcap, _, hprobe⟩
  · simp at hfull
  · refine ⟨hlook,
      Or.inr ⟨kp, hk2, hk30, by rw [List.length_set, hlen], by omega, by omega,
        nodup_filterMap_key?_of_RefinesAssocMap href', ?_⟩,
      href', List.length_set, by omega, hmap_ctrl⟩
    intro j key val hj
    rw [List.length_set]
    have hglb_eq : ∀ p l : Nat,
        groupLaneByte (entries.set idx (.full k v)) p l = groupLaneByte entries p l := by
      intro p l
      rw [groupLaneByte_set (.full k v) hidx_lt]
      by_cases hpad : entries.length = 4 ∧ 4 ≤ p + l ∧ p + l < 8
      · rw [ite_pos hpad, groupLaneByte_of_four_pad hpad.1 hpad.2.1 hpad.2.2]
      · rw [ite_neg hpad]
        by_cases hmod_eq : (p + l) % entries.length = idx
        · rw [ite_pos hmod_eq]
          unfold groupLaneByte
          dsimp only
          rw [ite_neg hpad, hmod_eq, hfull]
          rfl
        · rw [ite_neg hmod_eq]
    rw [getElem?_set_eq entries idx j (.full k v) hidx_lt] at hj
    by_cases hij : idx = j
    · subst hij
      rw [ite_pos rfl] at hj
      injection hj with hfeq
      injection hfeq with hkeq _
      subst hkeq
      obtain ⟨step, lane, hstep, hlane, hnot_pad, hmod, hno_emp⟩ := hprobe idx k oldV hfull
      refine ⟨step, lane, hstep, hlane, hnot_pad, hmod, ?_⟩
      intro s l hs hl
      rw [hglb_eq]
      exact hno_emp s l hs hl
    · rw [ite_neg hij] at hj
      obtain ⟨step, lane, hstep, hlane, hnot_pad, hmod, hno_emp⟩ := hprobe j key val hj
      refine ⟨step, lane, hstep, hlane, hnot_pad, hmod, ?_⟩
      intro s l hs hl
      rw [hglb_eq]
      exact hno_emp s l hs hl

/-- `buckets = 4` fallback (`hashbrown_insert+0x164` / `reserve_rehash+0x1a0` / `reserve_rehash+0x3d4`):
    loading `d0` at `ctrl + 0` (`pos = 0`) and taking `lowestSetBit8` of the `cmlt` mask selects an
    in-bounds bucket `idx < 4` with `(entries[idx]).isSpecial = true`. -/
theorem four_fallback_slot_spec {entries : List BucketEntry} {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items) (hb4 : entries.length = 4) :
    let m8 := packMask8 (fun l => (groupLaneByte entries 0 l).getLsbD 7)
    ∃ hlt : lowestSetBit8 m8 < 4,
      (entries[lowestSetBit8 m8]'(by omega)).isSpecial = true := by
  dsimp only
  have hne : entries ≠ [] := by intro h; rw [h] at hb4; simp at hb4
  obtain ⟨j, hj4, hj_emp⟩ := SwissTableInv_exists_empty hinv hne
  let m8 := packMask8 (fun l => (groupLaneByte entries 0 l).getLsbD 7)
  have hj_true : (groupLaneByte entries 0 j).getLsbD 7 = true := by
    rw [groupLaneByte_of_four_bucket hb4 (by omega)]
    have hj_lt4 : j < 4 := by omega
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hj_lt4]
    rw [List.getElem?_eq_getElem hj4] at hj_emp
    injection hj_emp with heq
    rw [heq]; rfl
  have hm_ne : m8 ≠ 0#8 := (packMask8_ne_zero_iff _).mpr ⟨j, by omega, hj_true⟩
  obtain ⟨hlsb_lt8, hlsb_true, hlsb_min⟩ := lowestSetBit8_spec hm_ne
  have hlsb_lt4 : lowestSetBit8 m8 < 4 := by
    apply Classical.byContradiction
    intro hge4
    have hfalse := hlsb_min j (by omega)
    rw [packMask8_getLsbD _ (by omega)] at hfalse
    rw [hj_true] at hfalse
    simp at hfalse
  refine ⟨hlsb_lt4, ?_⟩
  rw [packMask8_getLsbD _ hlsb_lt8, groupLaneByte_of_four_bucket hb4 (by omega)] at hlsb_true
  simp only [Nat.zero_add, Nat.mod_eq_of_lt hlsb_lt4, ctrlByte_getLsbD_7] at hlsb_true
  exact hlsb_true

/-- Inserting a fresh key `(k, v)` (`assocLookup k m = none`, `0 < growthLeft`) into a special
    (`.empty` or `.deleted`) slot `idx < entries.length` preserves `SwissTableInv` and establishes
    `RefinesAssocMap (entries.set idx (.full k v)) (assocInsert k v m)`. -/
theorem SwissTableInv_insert_vacant {entries : List BucketEntry} {growthLeft items idx : Nat}
    {m : AssocMap} {k v : BitVec 64}
    (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m)
    (hgrow : 0 < growthLeft)
    (hmiss : assocLookup k m = none)
    (hidx : idx < entries.length)
    (hspec : (entries[idx]'hidx).isSpecial = true)
    (hreach :
      entries.length = 4 ∨
      ∃ step lane : Nat,
        step < entries.length ∧
        lane < 8 ∧
        (probeGroupPos (fxHash k) entries.length step + lane) % entries.length = idx ∧
        (∀ s l : Nat, s < step → l < 8 →
          groupLaneByte entries (probeGroupPos (fxHash k) entries.length s) l ≠ TAG_EMPTY)) :
    let oldE := entries[idx]'hidx
    let entries' := entries.set idx (.full k v)
    let growthLeft' := growthLeft - (if oldE = .empty then 1 else 0)
    SwissTableInv entries' growthLeft' (items + 1) ∧
    RefinesAssocMap entries' (assocInsert k v m) ∧
    entries'.length = entries.length ∧
    entries'.countP BucketEntry.isDeleted =
      entries.countP BucketEntry.isDeleted - (if oldE = .deleted then 1 else 0) ∧
    mirrorCtrlBytes entries.length (entries'.map BucketEntry.ctrlByte) =
      ((mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)).set idx (h2Tag k)).set
        (mirrorWriteOffset entries.length idx) (h2Tag k) := by
  dsimp only
  have hget_old : entries[idx]? = some (entries[idx]'hidx) := List.getElem?_eq_getElem hidx
  have hold_cases : (entries[idx]'hidx) = .empty ∨ (entries[idx]'hidx) = .deleted := by
    cases he : entries[idx]'hidx with
    | empty => exact Or.inl rfl
    | deleted => exact Or.inr rfl
    | full _ _ => rw [he] at hspec; simp [BucketEntry.isSpecial] at hspec
  have hc_full := countP_set BucketEntry.isFull entries (new := .full k v) hget_old
  have hc_del := countP_set BucketEntry.isDeleted entries (new := .full k v) hget_old
  have hold_not_full : (entries[idx]'hidx).isFull = false := by
    rcases hold_cases with h | h <;> rw [h] <;> rfl
  rw [hold_not_full] at hc_full
  simp only [BucketEntry.isFull, Bool.false_eq_true, ↓reduceIte] at hc_full
  have href' : RefinesAssocMap (entries.set idx (.full k v)) (assocInsert k v m) := by
    refine ⟨nodup_keys_assocInsert href.1, ?_, ?_⟩
    · have hl := length_assocInsert_of_isNone (k := k) (v := v) (m := m) (by rw [hmiss]; rfl)
      have hm_eq := href.2.1
      omega
    · intro k' v'
      by_cases hkk' : k' = k
      · subst hkk'
        rw [assocLookup_assocInsert_self]
        constructor
        · intro hv_eq
          injection hv_eq with hveq
          subst hveq
          refine ⟨idx, ?_⟩
          rw [getElem?_set_eq entries idx idx (.full k' v) hidx, ite_pos rfl]
        · rintro ⟨j, hj⟩
          rw [getElem?_set_eq entries idx j (.full k' v) hidx] at hj
          by_cases hij : idx = j
          · rw [ite_pos hij] at hj
            injection hj with hfeq
            injection hfeq with _ hveq
            rw [hveq]
          · rw [ite_neg hij] at hj
            have hlook_v' : assocLookup k' m = some v' := (href.2.2 k' v').mpr ⟨j, hj⟩
            rw [hmiss] at hlook_v'
            simp at hlook_v'
      · rw [assocLookup_assocInsert_ne hkk', href.2.2 k' v']
        constructor
        · rintro ⟨j, hj⟩
          have hij : idx ≠ j := by
            intro heq; subst heq; rw [hget_old] at hj
            injection hj with hfeq
            rcases hold_cases with h | h <;> rw [h] at hfeq <;> simp at hfeq
          refine ⟨j, ?_⟩
          rw [getElem?_set_eq entries idx j (.full k v) hidx, ite_neg hij]
          exact hj
        · rintro ⟨j, hj⟩
          rw [getElem?_set_eq entries idx j (.full k v) hidx] at hj
          by_cases hij : idx = j
          · rw [ite_pos hij] at hj
            injection hj with hfeq; injection hfeq with hkeq _
            exact False.elim (hkk' hkeq.symm)
          · rw [ite_neg hij] at hj
            exact ⟨j, hj⟩
  rcases hinv with ⟨rfl, hg0, _⟩ | ⟨kp, hk2, hk30, hlen, hitems, hcap, _, hprobe⟩
  · omega
  · have hdel_pos_if : (entries[idx]'hidx) = .deleted → 1 ≤ entries.countP BucketEntry.isDeleted := by
      intro hdel
      have hcd := countP_set BucketEntry.isDeleted entries (new := .empty) hget_old
      rw [hdel] at hcd
      simp only [BucketEntry.isDeleted, ↓reduceIte, Bool.false_eq_true] at hcd
      omega
    have hcap_new :
        (items + 1) + (entries.set idx (.full k v)).countP BucketEntry.isDeleted +
          (growthLeft - (if entries[idx]'hidx = .empty then 1 else 0)) =
          fullCapacity (2 ^ kp) := by
      rcases hold_cases with hemp | hdel
      · rw [hemp] at hc_del ⊢
        simp only [BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte] at hc_del ⊢
        omega
      · have h1 := hdel_pos_if hdel
        rw [hdel] at hc_del ⊢
        simp only [BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hc_del ⊢
        omega
    have hdel_eq :
        (entries.set idx (.full k v)).countP BucketEntry.isDeleted =
          entries.countP BucketEntry.isDeleted -
            (if entries[idx]'hidx = .deleted then 1 else 0) := by
      rcases hold_cases with hemp | hdel
      · rw [hemp] at hc_del ⊢
        simp only [BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hc_del ⊢
        omega
      · have h1 := hdel_pos_if hdel
        rw [hdel] at hc_del ⊢
        simp only [BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte] at hc_del ⊢
        omega
    have hmirror :
        mirrorCtrlBytes entries.length ((entries.set idx (.full k v)).map BucketEntry.ctrlByte) =
          ((mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)).set idx (h2Tag k)).set
            (mirrorWriteOffset entries.length idx) (h2Tag k) := by
      rw [List.map_set]
      dsimp only [BucketEntry.ctrlByte]
      rw [hlen]
      exact (setCtrl_mirrorCtrlBytes (h2Tag k) hk2 hk30
        (by rw [List.length_map, hlen]) (by omega)).symm
    have hno_new_empty : ∀ pos l : Nat,
        groupLaneByte entries pos l ≠ TAG_EMPTY →
        groupLaneByte (entries.set idx (.full k v)) pos l ≠ TAG_EMPTY := by
      intro pos l hold_ne
      rw [groupLaneByte_set (.full k v) hidx]
      by_cases hpad : entries.length = 4 ∧ 4 ≤ pos + l ∧ pos + l < 8
      · exact False.elim (hold_ne (groupLaneByte_of_four_pad hpad.1 hpad.2.1 hpad.2.2))
      · rw [ite_neg hpad]
        split
        · exact h2Tag_ne_tagEmpty k
        · exact hold_ne
    refine ⟨Or.inr ⟨kp, hk2, hk30, by rw [List.length_set, hlen], by omega, hcap_new,
        nodup_filterMap_key?_of_RefinesAssocMap href', ?_⟩,
      href', List.length_set, hdel_eq, hmirror⟩
    intro j key val hj
    rw [List.length_set]
    rw [getElem?_set_eq entries idx j (.full k v) hidx] at hj
    by_cases hij : idx = j
    · subst hij
      rw [ite_pos rfl] at hj
      injection hj with hfeq
      injection hfeq with hkeq _
      subst hkeq
      by_cases hb4 : entries.length = 4
      · have hpos₀ : probeGroupPos (fxHash k) 4 0 < 4 := by
          rw [probeGroupPos_zero]; exact Nat.mod_lt _ (by omega)
        have hidx4 : idx < 4 := by omega
        have ⟨hl_lt, hnot_pad, hmod4, _⟩ :=
          four_window_covers_bucket (entries := entries) hb4 hpos₀ hidx4
        let lane₀ := if probeGroupPos (fxHash k) 4 0 ≤ idx then
            idx - probeGroupPos (fxHash k) 4 0
          else idx + 8 - probeGroupPos (fxHash k) 4 0
        rw [hb4]
        refine ⟨0, lane₀, by omega, hl_lt, ?_, hmod4, fun _ _ hs _ => False.elim (by omega)⟩
        rintro ⟨_, hlo, hhi⟩
        exact hnot_pad ⟨hlo, hhi⟩
      · rcases hreach with hb4' | ⟨step, lane, hstep, hlane, hmod, hno_emp⟩
        · exact False.elim (hb4 hb4')
        · refine ⟨step, lane, hstep, hlane, fun ⟨h, _⟩ => hb4 h, hmod, ?_⟩
          intro s l hs hl
          exact hno_new_empty _ _ (hno_emp s l hs hl)
    · rw [ite_neg hij] at hj
      obtain ⟨step, lane, hstep, hlane, hnot_pad, hmod, hno_emp⟩ := hprobe j key val hj
      refine ⟨step, lane, hstep, hlane, hnot_pad, hmod, ?_⟩
      intro s l hs hl
      exact hno_new_empty _ _ (hno_emp s l hs hl)

/-! ### 4.5 Lookup Congruence & `resize` Scan Helpers (`reserve_rehash` Resize Path) -/

private theorem assocLookup_eq_none_of_not_mem_keys :
    ∀ {m : AssocMap} {k : BitVec 64}, k ∉ m.map Prod.fst → assocLookup k m = none
  | [], _, _ => rfl
  | (k₀, _) :: tl, k, hnot => by
    have hne : k₀ ≠ k := fun heq => hnot (by simp [heq])
    have hbeq : (k₀ == k) = false := beq_false_of_ne hne
    simp only [assocLookup, hbeq]
    exact assocLookup_eq_none_of_not_mem_keys (fun hm => hnot (List.mem_cons_of_mem _ hm))

private theorem nodup_lookup_eq_length :
    ∀ {m₁ m₂ : AssocMap},
      (m₁.map Prod.fst).Nodup →
      (m₂.map Prod.fst).Nodup →
      (∀ k : BitVec 64, assocLookup k m₁ = assocLookup k m₂) →
      m₁.length = m₂.length
  | [], [], _, _, _ => rfl
  | [], (k, _) :: _, _, _, heq => by
    have h := heq k
    simp [assocLookup] at h
  | (k, v) :: tl, m₂, hnd₁, hnd₂, heq => by
    simp only [List.map_cons] at hnd₁
    cases hnd₁ with
    | cons hknot htl₁ =>
      have hlook₂ : assocLookup k m₂ = some v := by
        have h := (heq k).symm
        simpa [assocLookup] using h
      have hlen_er := length_assocErase_of_isSome hnd₂ (by rw [hlook₂]; rfl)
      have heq_tl : ∀ k' : BitVec 64, assocLookup k' tl = assocLookup k' (assocErase k m₂) := by
        intro k'
        by_cases hkk' : k' = k
        · subst hkk'
          rw [assocLookup_assocErase_self,
              assocLookup_eq_none_of_not_mem_keys (fun hm => hknot k' hm rfl)]
        · rw [assocLookup_assocErase_ne hkk', ← heq k']
          have hbeq : (k == k') = false := beq_false_of_ne (fun h => hkk' h.symm)
          simp [assocLookup, hbeq]
      have ih := nodup_lookup_eq_length htl₁ (nodup_keys_assocErase hnd₂) heq_tl
      simp only [List.length_cons]
      omega

/-- `RefinesAssocMap` is invariant under changing the association list `m₁` to any `Nodup`-keyed
    `m₂` with identical `assocLookup` behavior (so `resize` scanning buckets in physical order
    `0 .. buckets - 1` into `m_acc` directly yields `RefinesAssocMap entries' m` at completion). -/
theorem RefinesAssocMap_congr_lookup {entries : List BucketEntry} {m₁ m₂ : AssocMap}
    (href₁ : RefinesAssocMap entries m₁)
    (hnd₂ : (m₂.map Prod.fst).Nodup)
    (hlook : ∀ k : BitVec 64, assocLookup k m₁ = assocLookup k m₂) :
    m₁.length = m₂.length ∧ RefinesAssocMap entries m₂ := by
  have hlen := nodup_lookup_eq_length href₁.1 hnd₂ hlook
  refine ⟨hlen, hnd₂, ?_, ?_⟩
  · rw [href₁.2.1, hlen]
  · intro k v
    rw [← hlook k]
    exact href₁.2.2 k v

/-- In `reserve_rehash`'s `resize` scan (`cmge v0.8b, v0.8b, #0`), lane `l < 8` at aligned group
    offset `base` has `!(groupLaneByte entries base l).getLsbD 7 = true` iff `base + l < entries.length`
    and `entries[base + l]` is `.full`. -/
theorem cmge_group_full_lane_iff {entries : List BucketEntry} {base l : Nat}
    (hb : entries.length = 4 ∨ 8 ≤ entries.length)
    (h4_base : entries.length = 4 → base = 0)
    (h8_base : 8 ≤ entries.length → base + 8 ≤ entries.length)
    (hl : l < 8) :
    (!(groupLaneByte entries base l).getLsbD 7 = true) ↔
      (∃ hlt : base + l < entries.length, (entries[base + l]'hlt).isFull = true) := by
  rcases hb with hb4 | hb8
  · have hb0 : base = 0 := h4_base hb4
    subst hb0
    by_cases hl4 : l < 4
    · rw [groupLaneByte_of_four_bucket hb4 (by omega)]
      simp only [Nat.zero_add, Nat.mod_eq_of_lt hl4, ctrlByte_getLsbD_7]
      have hlt_e : l < entries.length := by omega
      constructor
      · intro hns
        refine ⟨hlt_e, ?_⟩
        cases he : entries[l]'hlt_e <;> simp [he, BucketEntry.isSpecial, BucketEntry.isFull] at hns ⊢
      · rintro ⟨_, hfull⟩
        cases he : entries[l]'hlt_e <;> simp [he, BucketEntry.isSpecial, BucketEntry.isFull] at hfull ⊢
    · rw [groupLaneByte_of_four_pad hb4 (by omega) (by omega), tagEmpty_getLsbD_7]
      constructor
      · intro h; simp at h
      · rintro ⟨hlt, _⟩; omega
  · have hlt_e : base + l < entries.length := by
      have := h8_base hb8
      omega
    rw [groupLaneByte_of_ge_eight hb8]
    have hmod : (base + l) % entries.length = base + l := Nat.mod_eq_of_lt hlt_e
    have hget_eq : entries[(base + l) % entries.length]'(Nat.mod_lt _ (by omega)) =
        entries[base + l]'hlt_e := by
      congr 1
    rw [hget_eq, ctrlByte_getLsbD_7]
    constructor
    · intro hns
      refine ⟨hlt_e, ?_⟩
      cases he : entries[base + l]'hlt_e <;> simp [he, BucketEntry.isSpecial, BucketEntry.isFull] at hns ⊢
    · rintro ⟨_, hfull⟩
      cases he : entries[base + l]'hlt_e <;> simp [he, BucketEntry.isSpecial, BucketEntry.isFull] at hfull ⊢

/-- Single-element insertion step into a tombstone-free (`countP isDeleted = 0`) fresh table during
    `reserve_rehash`'s `resize` copy loop: every special slot is `.empty` and `growthLeft`
    decrements by `1`. -/
theorem SwissTableInv_resize_insert_step {accEntries : List BucketEntry} {mAcc : AssocMap}
    {k' idx : Nat} {k v : BitVec 64}
    (hinv : SwissTableInv accEntries (fullCapacity (2 ^ k') - mAcc.length) mAcc.length)
    (href : RefinesAssocMap accEntries mAcc)
    (hlen : accEntries.length = 2 ^ k')
    (hdel0 : accEntries.countP BucketEntry.isDeleted = 0)
    (hroom : mAcc.length < fullCapacity (2 ^ k'))
    (hmiss : assocLookup k mAcc = none)
    (hidx : idx < accEntries.length)
    (hspec : (accEntries[idx]'hidx).isSpecial = true)
    (hreach :
      accEntries.length = 4 ∨
      ∃ step lane : Nat,
        step < accEntries.length ∧
        lane < 8 ∧
        (probeGroupPos (fxHash k) accEntries.length step + lane) % accEntries.length = idx ∧
        (∀ s l : Nat, s < step → l < 8 →
          groupLaneByte accEntries (probeGroupPos (fxHash k) accEntries.length s) l ≠ TAG_EMPTY)) :
    let accEntries' := accEntries.set idx (.full k v)
    let mAcc' := assocInsert k v mAcc
    accEntries[idx]'hidx = BucketEntry.empty ∧
    mAcc'.length = mAcc.length + 1 ∧
    SwissTableInv accEntries' (fullCapacity (2 ^ k') - mAcc'.length) mAcc'.length ∧
    RefinesAssocMap accEntries' mAcc' ∧
    accEntries'.length = 2 ^ k' ∧
    accEntries'.countP BucketEntry.isDeleted = 0 ∧
    mirrorCtrlBytes accEntries.length (accEntries'.map BucketEntry.ctrlByte) =
      ((mirrorCtrlBytes accEntries.length (accEntries.map BucketEntry.ctrlByte)).set idx (h2Tag k)).set
        (mirrorWriteOffset accEntries.length idx) (h2Tag k) := by
  dsimp only
  have hold_emp : accEntries[idx]'hidx = .empty := by
    cases he : accEntries[idx]'hidx with
    | empty => rfl
    | deleted =>
      have hcd := countP_set BucketEntry.isDeleted accEntries (new := .empty)
        (List.getElem?_eq_getElem hidx)
      rw [he] at hcd
      simp only [BucketEntry.isDeleted, ↓reduceIte, Bool.false_eq_true] at hcd
      omega
    | full _ _ =>
      rw [he] at hspec
      simp [BucketEntry.isSpecial] at hspec
  have hmlen : (assocInsert k v mAcc).length = mAcc.length + 1 :=
    length_assocInsert_of_isNone (by rw [hmiss]; rfl)
  obtain ⟨hinv', href', hlen', hdel', hmir'⟩ :=
    SwissTableInv_insert_vacant hinv href (by omega) hmiss hidx hspec hreach
  rw [hold_emp] at hinv' hdel'
  simp only [↓reduceIte, reduceCtorEq] at hinv' hdel'
  have hgl_eq : fullCapacity (2 ^ k') - mAcc.length - 1 =
      fullCapacity (2 ^ k') - (assocInsert k v mAcc).length := by omega
  rw [hgl_eq, ← hmlen] at hinv'
  exact ⟨hold_emp, hmlen, hinv', href', by rw [hlen', hlen], by omega, hmir'⟩

/-! ### 4.6 `RehashInPlaceInv` & Step/Finish Theorems (`reserve_rehash` In-Place Path) -/

/-- Initial control-entry projection produced by `convert_special_to_empty_and_full_to_deleted`:
    `.full` entries become temporary `.deleted` markers (`0x80`), while `.empty` and `.deleted`
    entries become `.empty` (`0xff`). -/
def rehashInitCtrlEntry : BucketEntry → BucketEntry
  | .full _ _ => .deleted
  | _ => .empty

@[simp] theorem ctrlByte_rehashInitCtrlEntry (e : BucketEntry) :
    (rehashInitCtrlEntry e).ctrlByte = rehashCtrlByte e.ctrlByte := by
  cases e <;> simp [rehashInitCtrlEntry, BucketEntry.ctrlByte]

theorem map_ctrlByte_rehashInitCtrlEntry (entries : List BucketEntry) :
    (entries.map rehashInitCtrlEntry).map BucketEntry.ctrlByte =
      (entries.map BucketEntry.ctrlByte).map rehashCtrlByte := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    simp [List.map_cons, ctrlByte_rehashInitCtrlEntry, ih]

/-- Intermediate loop invariant for `rehash_in_place` (`reserve_rehash` `0x225768..0x2258d8`):
    - `ctrlEntries` (`length = 2^k`) represents the active control bytes (`mirrorCtrlBytes (2^k)
      (ctrlEntries.map BucketEntry.ctrlByte)`),
    - `slots` (`length = 2^k`) represents the physical 16-byte bucket slots (`some (k, v)` vs
      uninitialized `none`),
    - indices `< scanIdx` have already been finalized (zero `.deleted` markers before `scanIdx`),
    - every finalized `.full key val` in `ctrlEntries` agrees with `slots[j] = some (key, val)` and
      has a probe chain whose strictly earlier groups `s < step` consist **entirely** of finalized
      `.full` bytes (`getLsbD 7 = false`), which remain immutable for the rest of `rehash_in_place`! -/
def RehashInPlaceInv (k : Nat) (ctrlEntries : List BucketEntry)
    (slots : List (Option (BitVec 64 × BitVec 64))) (scanIdx : Nat) (m : AssocMap) : Prop :=
  2 ≤ k ∧ k ≤ 30 ∧
  ctrlEntries.length = 2 ^ k ∧
  slots.length = 2 ^ k ∧
  scanIdx ≤ 2 ^ k ∧
  (m.map Prod.fst).Nodup ∧
  slots.countP Option.isSome = m.length ∧
  m.length ≤ fullCapacity (2 ^ k) ∧
  (∀ key val : BitVec 64,
    assocLookup key m = some val ↔ ∃ j : Nat, slots[j]? = some (some (key, val))) ∧
  (∀ j : Nat, (hc : j < ctrlEntries.length) → (hs : j < slots.length) →
    match ctrlEntries[j]'hc with
    | .empty => slots[j]'hs = none
    | .deleted => scanIdx ≤ j ∧ (slots[j]'hs).isSome = true
    | .full key val =>
      slots[j]'hs = some (key, val) ∧
      ∃ step lane : Nat,
        step < 2 ^ k ∧
        lane < 8 ∧
        ¬ (2 ^ k = 4 ∧
            4 ≤ probeGroupPos (fxHash key) (2 ^ k) step + lane ∧
            probeGroupPos (fxHash key) (2 ^ k) step + lane < 8) ∧
        (probeGroupPos (fxHash key) (2 ^ k) step + lane) % 2 ^ k = j ∧
        (∀ s l : Nat, s < step → l < 8 →
          (groupLaneByte ctrlEntries (probeGroupPos (fxHash key) (2 ^ k) s) l).getLsbD 7 = false))

/-- Non-vacuity witness for `RehashInPlaceInv` (`lean-sig inv-audit`). -/
theorem RehashInPlaceInv_init :
    RehashInPlaceInv 2 (List.replicate 4 BucketEntry.empty) (List.replicate 4 none) 0 [] := by
  refine ⟨by omega, by omega, List.length_replicate, List.length_replicate, by omega,
    List.Pairwise.nil, by rfl, by simp [fullCapacity], ?_, ?_⟩
  · intro key val
    constructor
    · intro h; simp [assocLookup] at h
    · rintro ⟨j, hj⟩
      rw [List.getElem?_replicate] at hj
      split at hj <;> simp at hj
  · intro j _ _
    simp only [List.getElem_replicate]

/-- Entry into `RehashInPlaceInv` right after `convert_special_to_empty_and_full_to_deleted`. -/
theorem RehashInPlaceInv_of_swissTableInv {entries : List BucketEntry} {growthLeft items : Nat}
    {m : AssocMap}
    (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m)
    (hne : entries ≠ []) :
    ∃ k : Nat,
      2 ≤ k ∧ k ≤ 30 ∧
      entries.length = 2 ^ k ∧
      RehashInPlaceInv k (entries.map rehashInitCtrlEntry) (entries.map BucketEntry.kv?) 0 m := by
  rcases hinv with ⟨rfl, _⟩ | ⟨k, hk2, hk30, hlen, hitems, hcap, _⟩
  · exact False.elim (hne rfl)
  · have hcount_some : ∀ (es : List BucketEntry),
        (es.map BucketEntry.kv?).countP Option.isSome = es.countP BucketEntry.isFull := by
      intro es
      induction es with
      | nil => rfl
      | cons hd tl ih =>
        cases hd <;> simp [List.map_cons, List.countP_cons, BucketEntry.kv?, BucketEntry.isFull, ih]
    refine ⟨k, hk2, hk30, hlen, hk2, hk30,
      by rw [List.length_map, hlen],
      by rw [List.length_map, hlen],
      by omega,
      href.1,
      by rw [hcount_some entries, href.2.1],
      by have := href.2.1; omega,
      ?_, ?_⟩
    · intro key val
      rw [href.2.2 key val]
      constructor
      · rintro ⟨j, hj⟩
        have hj_lt : j < entries.length := getElem?_lt_length hj
        refine ⟨j, ?_⟩
        rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hj_lt), List.getElem_map]
        rw [List.getElem?_eq_getElem hj_lt] at hj
        injection hj with heq
        rw [heq]; rfl
      · rintro ⟨j, hj⟩
        have hj_lt : j < entries.length := by
          have := getElem?_lt_length hj
          rwa [List.length_map] at this
        rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hj_lt), List.getElem_map] at hj
        injection hj with hkv
        refine ⟨j, ?_⟩
        rw [List.getElem?_eq_getElem hj_lt]
        cases he : entries[j]'hj_lt with
        | empty => rw [he] at hkv; simp [BucketEntry.kv?] at hkv
        | deleted => rw [he] at hkv; simp [BucketEntry.kv?] at hkv
        | full k' v' =>
          rw [he] at hkv
          simp only [BucketEntry.kv?, Option.some.injEq, Prod.mk.injEq] at hkv
          rw [hkv.1, hkv.2]
    · intro j hc hs
      rw [List.getElem_map, List.getElem_map]
      have hj_e : j < entries.length := by rwa [List.length_map] at hc
      cases entries[j]'hj_e <;> simp [rehashInitCtrlEntry, BucketEntry.kv?]

private theorem RehashInPlaceInv_exists_empty {k : Nat} {ctrlEntries : List BucketEntry}
    {slots : List (Option (BitVec 64 × BitVec 64))} {scanIdx : Nat} {m : AssocMap}
    (hinv : RehashInPlaceInv k ctrlEntries slots scanIdx m) :
    ∃ idx : Nat, idx < 2 ^ k ∧ ctrlEntries[idx]? = some BucketEntry.empty := by
  obtain ⟨hk2, _, hlen_c, hlen_s, _, _, hcnt_s, hm_le, _, hclass⟩ := hinv
  have hpart_none : ∀ (ss : List (Option (BitVec 64 × BitVec 64))),
      ss.countP Option.isNone + ss.countP Option.isSome = ss.length := by
    intro ss
    induction ss with
    | nil => rfl
    | cons hd tl ih =>
      cases hd <;> simp [Option.isNone, Option.isSome] <;> omega
  have hpart_s := hpart_none slots
  have hfc_lt := fullCapacity_lt_pow2 hk2
  have hnone_pos : 0 < slots.countP Option.isNone := by omega
  obtain ⟨idx, hidx_lt, x, hx, hx_none⟩ := exists_of_countP_pos hnone_pos
  rw [hlen_s] at hidx_lt
  have hsl_none : slots[idx]'(by omega) = none := by
    rw [List.getElem?_eq_getElem (by omega)] at hx
    injection hx with heq
    cases x with
    | none => exact heq
    | some _ => simp at hx_none
  have hcj := hclass idx (by omega) (by omega)
  refine ⟨idx, hidx_lt, ?_⟩
  rw [List.getElem?_eq_getElem (by omega)]
  cases hce : ctrlEntries[idx]'(by omega) with
  | empty => rfl
  | deleted =>
    rw [hce, hsl_none] at hcj
    simp at hcj
  | full _ _ =>
    rw [hce, hsl_none] at hcj
    have h1 := hcj.1
    simp at h1

/-- Guaranteed probe termination during `rehash_in_place` (`cmlt` stops at the first group
    `step ≤ 2^k / 8` containing `.empty` or `.deleted`). -/
theorem RehashInPlaceInv_first_special_group {k : Nat} {ctrlEntries : List BucketEntry}
    {slots : List (Option (BitVec 64 × BitVec 64))} {scanIdx : Nat} {m : AssocMap}
    (hinv : RehashInPlaceInv k ctrlEntries slots scanIdx m) (hash : BitVec 64) :
    ∃ step : Nat,
      step ≤ 2 ^ k / 8 ∧
      step < 2 ^ k ∧
      (∃ lane : Nat, lane < 8 ∧
        (groupLaneByte ctrlEntries (probeGroupPos hash (2 ^ k) step) lane).getLsbD 7 = true) ∧
      (∀ s l : Nat, s < step → l < 8 →
        (groupLaneByte ctrlEntries (probeGroupPos hash (2 ^ k) s) l).getLsbD 7 = false) := by
  obtain ⟨idx, hidx_lt, hidx_emp⟩ := RehashInPlaceInv_exists_empty hinv
  obtain ⟨hk2, _, hlen_c, _⟩ := hinv
  have hex : ∃ step ≤ 2 ^ k / 8,
      ∃ lane < 8,
        (groupLaneByte ctrlEntries (probeGroupPos hash (2 ^ k) step) lane).getLsbD 7 = true := by
    by_cases hk_eq2 : k = 2
    · subst hk_eq2
      have hb4 : ctrlEntries.length = 4 := hlen_c
      have hpos : probeGroupPos hash 4 0 < 4 := by
        rw [probeGroupPos_zero]; exact Nat.mod_lt _ (by omega)
      have ⟨hl, hemp⟩ := four_window_has_empty hb4 hpos
      refine ⟨0, by omega, 4 - probeGroupPos hash 4 0, hl, ?_⟩
      rw [hemp]; rfl
    · have hk3 : 3 ≤ k := by omega
      have hb8 : 8 ≤ ctrlEntries.length := by
        have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk3
        omega
      obtain ⟨step, hstep_lt, lane, hlane_lt, hcov⟩ := ge_eight_covers_bucket hash hk3 hidx_lt
      have hdiv : 2 ^ k / 8 = 2 ^ (k - 3) := by
        have hk_eq : k = (k - 3) + 3 := by omega
        have hpow8 : 2 ^ k = 2 ^ (k - 3) * 8 := by
          conv => lhs; rw [hk_eq, Nat.pow_add]
        rw [hpow8, Nat.mul_div_cancel _ (by omega)]
      refine ⟨step, by omega, lane, hlane_lt, ?_⟩
      rw [groupLaneByte_of_ge_eight hb8]
      have hidx_c : idx < ctrlEntries.length := by omega
      have hget : ctrlEntries[idx]'hidx_c = .empty := by
        rw [List.getElem?_eq_getElem hidx_c] at hidx_emp
        injection hidx_emp
      have hget_eq :
          ctrlEntries[(probeGroupPos hash (2 ^ k) step + lane) % ctrlEntries.length]'(
            Nat.mod_lt _ (by omega)) = ctrlEntries[idx]'hidx_c := by
        congr 1
        rw [hlen_c]
        exact hcov
      rw [hget_eq, hget]; rfl
  obtain ⟨step, hstep_le, hp, hmin⟩ := first_witness_le hex
  have hpow_ge4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
  refine ⟨step, hstep_le, by omega, hp, ?_⟩
  intro s l hs hl
  cases hb : (groupLaneByte ctrlEntries (probeGroupPos hash (2 ^ k) s) l).getLsbD 7
  · rfl
  · exact False.elim (hmin s hs ⟨l, hl, hb⟩)

/-- `buckets = 4` `tbz` fallback in `rehash_in_place` (`reserve_rehash+0x1a0`): selects an
    in-bounds special slot `< 4`. -/
theorem RehashInPlaceInv_four_fallback {ctrlEntries : List BucketEntry}
    {slots : List (Option (BitVec 64 × BitVec 64))} {scanIdx : Nat} {m : AssocMap}
    (hinv : RehashInPlaceInv 2 ctrlEntries slots scanIdx m) :
    let m8 := packMask8 (fun l => (groupLaneByte ctrlEntries 0 l).getLsbD 7)
    ∃ hlt : lowestSetBit8 m8 < 4,
      (ctrlEntries[lowestSetBit8 m8]'(by have := hinv.2.2.1; omega)).isSpecial = true := by
  dsimp only
  have hb4 : ctrlEntries.length = 4 := hinv.2.2.1
  obtain ⟨j, hj4, hj_emp⟩ := RehashInPlaceInv_exists_empty hinv
  let m8 := packMask8 (fun l => (groupLaneByte ctrlEntries 0 l).getLsbD 7)
  have hj_true : (groupLaneByte ctrlEntries 0 j).getLsbD 7 = true := by
    rw [groupLaneByte_of_four_bucket hb4 (by omega)]
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hj4]
    rw [List.getElem?_eq_getElem (by omega)] at hj_emp
    injection hj_emp with heq
    rw [heq]; rfl
  have hm_ne : m8 ≠ 0#8 := (packMask8_ne_zero_iff _).mpr ⟨j, by omega, hj_true⟩
  obtain ⟨hlsb_lt8, hlsb_true, hlsb_min⟩ := lowestSetBit8_spec hm_ne
  have hlsb_lt4 : lowestSetBit8 m8 < 4 := by
    apply Classical.byContradiction
    intro hge4
    have hfalse := hlsb_min j (by omega)
    rw [packMask8_getLsbD _ (by omega), hj_true] at hfalse
    simp at hfalse
  refine ⟨hlsb_lt4, ?_⟩
  rw [packMask8_getLsbD _ hlsb_lt8, groupLaneByte_of_four_bucket hb4 (by omega)] at hlsb_true
  simp only [Nat.zero_add, Nat.mod_eq_of_lt hlsb_lt4, ctrlByte_getLsbD_7] at hlsb_true
  exact hlsb_true

/-- Exact AArch64 same-group test `(((newIdx - h1Pos) ^ (scanIdx - h1Pos)) & (buckets - 1)) < 8`
    in `rehash_in_place` (`reserve_rehash` `0x2257c0..0x2257d4`). -/
def rehashSameGroupTest (buckets scanIdx h1Pos newIdx : Nat) : Bool :=
  decide ((((BitVec.ofNat 64 newIdx - BitVec.ofNat 64 h1Pos) ^^^
            (BitVec.ofNat 64 scanIdx - BitVec.ofNat 64 h1Pos)) &&&
           BitVec.ofNat 64 (buckets - 1)).toNat < 8)

theorem rehashSameGroupTest_of_four (scanIdx h1Pos newIdx : Nat) :
    rehashSameGroupTest 4 scanIdx h1Pos newIdx = true := by
  unfold rehashSameGroupTest
  let x := (BitVec.ofNat 64 newIdx - BitVec.ofNat 64 h1Pos) ^^^
           (BitVec.ofNat 64 scanIdx - BitVec.ofNat 64 h1Pos)
  have h4 : (4 : Nat) = 2 ^ 2 := rfl
  rw [h4, and_bucketMask_toNat x (by omega)]
  have hlt : x.toNat % 2 ^ 2 < 4 := Nat.mod_lt _ (by omega)
  exact decide_eq_true (by omega)

theorem rehashSameGroupTest_false_ne {k scanIdx h1Pos newIdx : Nat}
    (hk2 : 2 ≤ k) (hfalse : rehashSameGroupTest (2 ^ k) scanIdx h1Pos newIdx = false) :
    3 ≤ k ∧ newIdx ≠ scanIdx := by
  have hk3 : 3 ≤ k := by
    apply Classical.byContradiction
    intro hlt
    have hk_eq2 : k = 2 := by omega
    subst hk_eq2
    rw [rehashSameGroupTest_of_four] at hfalse
    simp at hfalse
  refine ⟨hk3, ?_⟩
  intro heq
  subst heq
  unfold rehashSameGroupTest at hfalse
  simp at hfalse

private theorem sub_and_bucketMask_toNat {k a b : Nat}
    (hk30 : k ≤ 30) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    ((BitVec.ofNat 64 a - BitVec.ofNat 64 b) &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat =
      (a + 2 ^ k - b) % 2 ^ k := by
  rw [and_bucketMask_toNat _ (by omega), BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have ha64 : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  have hb64 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
  change ((2 ^ 64 - b % 2 ^ 64 + a % 2 ^ 64) % 2 ^ 64) % 2 ^ k = (a + 2 ^ k - b) % 2 ^ k
  rw [ha64, hb64]
  by_cases hba : b ≤ a
  · have hwrap : (2 ^ 64 - b + a) % 2 ^ 64 = a - b := by omega
    have hrhs : (a + 2 ^ k - b) % 2 ^ k = a - b := by
      have heq : a + 2 ^ k - b = (a - b) + 2 ^ k := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hwrap, hrhs, Nat.mod_eq_of_lt (by omega)]
  · have hnowrap : (2 ^ 64 - b + a) % 2 ^ 64 = 2 ^ 64 - b + a := Nat.mod_eq_of_lt (by omega)
    rw [hnowrap]
    have hm : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by
      rw [← Nat.pow_add]; congr 1; omega
    cases hq : 2 ^ (64 - k) with
    | zero => rw [hq, Nat.mul_zero] at hm; omega
    | succ q =>
      rw [hq] at hm
      have hdecomp : 2 ^ 64 - b + a = (a + 2 ^ k - b) + 2 ^ k * q := by
        have hmul : 2 ^ k * (q + 1) = 2 ^ k * q + 2 ^ k := Nat.mul_succ (2 ^ k) q
        omega
      rw [hdecomp, Nat.add_mul_mod_self_left]

private theorem bv_xor_and_distrib (x y m : BitVec 64) :
    (x ^^^ y) &&& m = (x &&& m) ^^^ (y &&& m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      BitVec.getLsbD_and, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem div8_eq_of_xor_lt8 {u v : BitVec 64} (hlt : (u ^^^ v).toNat < 8) :
    u.toNat / 8 = v.toNat / 8 := by
  have hshr : u >>> 3 = v >>> 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
    by_cases h64 : 3 + i < 64
    · have hxor_f : (u ^^^ v).getLsbD (3 + i) = false := by
        have hrepr : u ^^^ v = BitVec.ofNat 64 (u ^^^ v).toNat := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [hrepr, BitVec.getLsbD_ofNat]
        have hlt_pow : (u ^^^ v).toNat < 2 ^ (3 + i) := by
          have hp : 2 ^ 3 ≤ 2 ^ (3 + i) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [Nat.testBit_lt_two_pow hlt_pow, Bool.and_false]
      rw [BitVec.getLsbD_xor] at hxor_f
      cases hu : u.getLsbD (3 + i) <;> cases hv : v.getLsbD (3 + i) <;> simp [hu, hv] at hxor_f ⊢
    · rw [BitVec.getLsbD_of_ge u (3 + i) (by omega),
          BitVec.getLsbD_of_ge v (3 + i) (by omega)]
  have htn := congrArg BitVec.toNat hshr
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at htn
  exact htn

/-- When `rehashSameGroupTest` returns `true`, `scanIdx` lies in the **same** probe group `step'`
    as `newIdx` (or `step' = 0` when `buckets = 4`), so leaving `(key, val)` in place at `scanIdx`
    with `ctrl[scanIdx] := h2Tag key` satisfies the strong probe-chain invariant! -/
theorem rehashSameGroup_witness {k scanIdx newIdx : Nat} {ctrlEntries : List BucketEntry}
    {key : BitVec 64}
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hlen : ctrlEntries.length = 2 ^ k)
    (hscan : scanIdx < 2 ^ k) (hnew : newIdx < 2 ^ k)
    (hsame : rehashSameGroupTest (2 ^ k) scanIdx ((fxHash key).toNat % 2 ^ k) newIdx = true)
    (hreach :
      k = 2 ∨
      ∃ step lane : Nat,
        step < 2 ^ k ∧
        lane < 8 ∧
        (probeGroupPos (fxHash key) (2 ^ k) step + lane) % 2 ^ k = newIdx ∧
        (∀ s l : Nat, s < step → l < 8 →
          (groupLaneByte ctrlEntries (probeGroupPos (fxHash key) (2 ^ k) s) l).getLsbD 7 = false)) :
    ∃ step' lane' : Nat,
      step' < 2 ^ k ∧
      lane' < 8 ∧
      ¬ (2 ^ k = 4 ∧
          4 ≤ probeGroupPos (fxHash key) (2 ^ k) step' + lane' ∧
          probeGroupPos (fxHash key) (2 ^ k) step' + lane' < 8) ∧
      (probeGroupPos (fxHash key) (2 ^ k) step' + lane') % 2 ^ k = scanIdx ∧
      (∀ s l : Nat, s < step' → l < 8 →
        (groupLaneByte ctrlEntries (probeGroupPos (fxHash key) (2 ^ k) s) l).getLsbD 7 = false) := by
  by_cases hk_eq2 : k = 2
  · subst hk_eq2
    have hb4 : ctrlEntries.length = 4 := hlen
    have hpos₀ : probeGroupPos (fxHash key) 4 0 < 4 := by
      rw [probeGroupPos_zero]; exact Nat.mod_lt _ (by omega)
    have hscan4 : scanIdx < 4 := hscan
    have ⟨hl_lt, hnot_pad, hmod4, _⟩ :=
      four_window_covers_bucket (entries := ctrlEntries) hb4 hpos₀ hscan4
    let lane₀ := if probeGroupPos (fxHash key) 4 0 ≤ scanIdx then
        scanIdx - probeGroupPos (fxHash key) 4 0
      else scanIdx + 8 - probeGroupPos (fxHash key) 4 0
    refine ⟨0, lane₀, by omega, hl_lt, ?_, hmod4, fun _ _ hs _ => False.elim (by omega)⟩
    rintro ⟨_, hlo, hhi⟩
    exact hnot_pad ⟨hlo, hhi⟩
  · rcases hreach with rfl | ⟨step, lane, hstep, hlane, hmod_new, hprev⟩
    · exact False.elim (hk_eq2 rfl)
    · have hk3 : 3 ≤ k := by omega
      let B := 2 ^ k
      let P := 2 ^ (k - 3)
      have hP_pos : 0 < P := Nat.two_pow_pos (k - 3)
      have hB_eq : B = 8 * P := by
        have hk_eq : k = 3 + (k - 3) := by omega
        dsimp only [B, P]
        conv => lhs; rw [hk_eq, Nat.pow_add]
      let h1Pos := (fxHash key).toNat % B
      have hh1_lt : h1Pos < B := Nat.mod_lt _ (Nat.two_pow_pos k)
      unfold rehashSameGroupTest at hsame
      have hlt8 := of_decide_eq_true hsame
      rw [bv_xor_and_distrib] at hlt8
      let u := (BitVec.ofNat 64 newIdx - BitVec.ofNat 64 h1Pos) &&& BitVec.ofNat 64 (B - 1)
      let v := (BitVec.ofNat 64 scanIdx - BitVec.ofNat 64 h1Pos) &&& BitVec.ofNat 64 (B - 1)
      have hu_nat : u.toNat = (newIdx + B - h1Pos) % B :=
        sub_and_bucketMask_toNat hk30 hnew hh1_lt
      have hv_nat : v.toNat = (scanIdx + B - h1Pos) % B :=
        sub_and_bucketMask_toNat hk30 hscan hh1_lt
      have hdiv_eq : ((newIdx + B - h1Pos) % B) / 8 = ((scanIdx + B - h1Pos) % B) / 8 := by
        rw [← hu_nat, ← hv_nat]
        exact div8_eq_of_xor_lt8 hlt8
      have hmod_B : (probeGroupPos (fxHash key) B step + lane) % B = newIdx := hmod_new
      have hu_decomp : (newIdx + B - h1Pos) % B = 8 * (triNum step % P) + lane := by
        rw [← hmod_B, probeGroupPos_eq_triNum]
        have hpos_mod : ((fxHash key).toNat + 8 * triNum step) % B =
            (h1Pos + 8 * (triNum step % P)) % B := by
          dsimp only [h1Pos]
          rw [hB_eq, Nat.add_mod, eight_mul_mod_eight_mul (triNum step) P hP_pos]
        have hlhs_mod : (((fxHash key).toNat + 8 * triNum step) % B + lane) % B =
            ((8 * (triNum step % P) + lane) + h1Pos) % B := by
          rw [hpos_mod, Nat.mod_add_mod]
          congr 1
          omega
        rw [hlhs_mod, add_sub_mod_cancel (by omega : h1Pos ≤ B)]
        have hlt_B : 8 * (triNum step % P) + lane < B := by
          have := Nat.mod_lt (triNum step) hP_pos
          omega
        exact Nat.mod_eq_of_lt hlt_B
      have hu_div8 : ((newIdx + B - h1Pos) % B) / 8 = triNum step % P := by
        rw [hu_decomp]; omega
      let lane' := ((scanIdx + B - h1Pos) % B) % 8
      have hlane'_lt : lane' < 8 := Nat.mod_lt _ (by omega)
      have hv_decomp : (scanIdx + B - h1Pos) % B = 8 * (triNum step % P) + lane' := by
        have hdm := (Nat.div_add_mod ((scanIdx + B - h1Pos) % B) 8).symm
        rw [hdiv_eq.symm, hu_div8] at hdm
        exact hdm
      have hnot_four : ¬ (B = 4 ∧ 4 ≤ probeGroupPos (fxHash key) B step + lane' ∧
          probeGroupPos (fxHash key) B step + lane' < 8) := by
        rintro ⟨hb4_eq, _⟩
        have : 2 ^ 3 ≤ B := Nat.pow_le_pow_right (by omega) hk3
        omega
      refine ⟨step, lane', hstep, hlane'_lt, hnot_four, ?_, hprev⟩
      change (probeGroupPos (fxHash key) B step + lane') % B = scanIdx
      rw [probeGroupPos_eq_triNum]
      have hpos_mod : ((fxHash key).toNat + 8 * triNum step) % B =
          (h1Pos + 8 * (triNum step % P)) % B := by
        dsimp only [h1Pos]
        rw [hB_eq, Nat.add_mod, eight_mul_mod_eight_mul (triNum step) P hP_pos]
      rw [hpos_mod, Nat.mod_add_mod, Nat.add_assoc, ← hv_decomp, Nat.add_mod_mod]
      have hcancel : h1Pos + (scanIdx + B - h1Pos) = scanIdx + B := by omega
      rw [hcancel, Nat.add_mod_right, Nat.mod_eq_of_lt hscan]

/-- Monotonicity of non-special (`getLsbD 7 = false`) lanes across ANY control write at an index
    `idx` whose old control entry was special (`.empty` or `.deleted`). -/
private theorem groupLaneByte_nonSpecial_set_special {ctrlEntries : List BucketEntry}
    {idx : Nat} (newE : BucketEntry)
    (hidx : idx < ctrlEntries.length)
    (hspec : (ctrlEntries[idx]'hidx).isSpecial = true)
    {pos lane : Nat}
    (hns : (groupLaneByte ctrlEntries pos lane).getLsbD 7 = false) :
    (groupLaneByte (ctrlEntries.set idx newE) pos lane).getLsbD 7 = false := by
  rw [groupLaneByte_set newE hidx]
  by_cases hpad : ctrlEntries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8
  · exfalso
    rw [groupLaneByte_of_four_pad hpad.1 hpad.2.1 hpad.2.2] at hns
    simp [TAG_EMPTY] at hns
  · rw [ite_neg hpad]
    by_cases hhit : (pos + lane) % ctrlEntries.length = idx
    · exfalso
      unfold groupLaneByte at hns
      dsimp only at hns
      rw [ite_neg hpad, hhit, List.getElem?_eq_getElem hidx] at hns
      dsimp only [Option.map, Option.getD] at hns
      rw [ctrlByte_getLsbD_7, hspec] at hns
      simp at hns
    · rw [ite_neg hhit]
      exact hns

/-- **Step 1 (`skip`)**: When `ctrlEntries[scanIdx] ≠ .deleted` (`ctrl[scanIdx] ≠ 0x80`),
    advancing `scanIdx` to `scanIdx + 1` preserves `RehashInPlaceInv`. -/
theorem RehashInPlaceInv_step_skip {k : Nat} {ctrlEntries : List BucketEntry}
    {slots : List (Option (BitVec 64 × BitVec 64))} {scanIdx : Nat} {m : AssocMap}
    (hinv : RehashInPlaceInv k ctrlEntries slots scanIdx m)
    (hscan : scanIdx < 2 ^ k)
    (hnot_del : ctrlEntries[scanIdx]'(by have := hinv.2.2.1; omega) ≠ BucketEntry.deleted) :
    RehashInPlaceInv k ctrlEntries slots (scanIdx + 1) m := by
  obtain ⟨hk2, hk30, hlc, hls, _, hnd, hcnt, hmle, hlook, hclass⟩ := hinv
  refine ⟨hk2, hk30, hlc, hls, by omega, hnd, hcnt, hmle, hlook, ?_⟩
  intro j hc hs
  have hcj := hclass j hc hs
  cases hce : ctrlEntries[j]'hc with
  | empty => rw [hce] at hcj; exact hcj
  | full key val => rw [hce] at hcj; exact hcj
  | deleted =>
    rw [hce] at hcj
    have hj_ne : j ≠ scanIdx := by
      intro heq; subst heq; exact hnot_del hce
    exact ⟨by omega, hcj.2⟩

/-- **Step 2 (`sameGroup`)**: When `ctrlEntries[scanIdx] = .deleted` (`slots[scanIdx] = some (key, val)`)
    and `rehashSameGroupTest` returns `true` for `newIdx`, setting `ctrl[scanIdx] := h2Tag key`
    in place and advancing `scanIdx` to `scanIdx + 1` preserves `RehashInPlaceInv`. -/
theorem RehashInPlaceInv_step_sameGroup {k : Nat} {ctrlEntries : List BucketEntry}
    {slots : List (Option (BitVec 64 × BitVec 64))} {scanIdx newIdx : Nat} {m : AssocMap}
    {key val : BitVec 64}
    (hinv : RehashInPlaceInv k ctrlEntries slots scanIdx m)
    (hscan : scanIdx < 2 ^ k)
    (hnew : newIdx < 2 ^ k)
    (hdel : ctrlEntries[scanIdx]'(by have := hinv.2.2.1; omega) = BucketEntry.deleted)
    (hslot : slots[scanIdx]'(by have := hinv.2.2.2.1; omega) = some (key, val))
    (hsame : rehashSameGroupTest (2 ^ k) scanIdx ((fxHash key).toNat % 2 ^ k) newIdx = true)
    (hreach :
      k = 2 ∨
      ∃ step lane : Nat,
        step < 2 ^ k ∧
        lane < 8 ∧
        (probeGroupPos (fxHash key) (2 ^ k) step + lane) % 2 ^ k = newIdx ∧
        (∀ s l : Nat, s < step → l < 8 →
          (groupLaneByte ctrlEntries (probeGroupPos (fxHash key) (2 ^ k) s) l).getLsbD 7 = false)) :
    let ctrlEntries' := ctrlEntries.set scanIdx (.full key val)
    RehashInPlaceInv k ctrlEntries' slots (scanIdx + 1) m ∧
    mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map BucketEntry.ctrlByte) =
      ((mirrorCtrlBytes (2 ^ k) (ctrlEntries.map BucketEntry.ctrlByte)).set scanIdx (h2Tag key)).set
        (mirrorWriteOffset (2 ^ k) scanIdx) (h2Tag key) := by
  obtain ⟨hk2, hk30, hlc, hls, _, hnd, hcnt, hmle, hlook, hclass⟩ := hinv
  have hscan_c : scanIdx < ctrlEntries.length := by omega
  have hspec_scan : (ctrlEntries[scanIdx]'hscan_c).isSpecial = true := by rw [hdel]; rfl
  have hmir :
      mirrorCtrlBytes (2 ^ k) ((ctrlEntries.set scanIdx (.full key val)).map BucketEntry.ctrlByte) =
        ((mirrorCtrlBytes (2 ^ k) (ctrlEntries.map BucketEntry.ctrlByte)).set scanIdx (h2Tag key)).set
          (mirrorWriteOffset (2 ^ k) scanIdx) (h2Tag key) := by
    rw [List.map_set]
    dsimp only [BucketEntry.ctrlByte]
    exact (setCtrl_mirrorCtrlBytes (h2Tag key) hk2 hk30
      (by rw [List.length_map, hlc]) hscan).symm
  refine ⟨⟨hk2, hk30, by rw [List.length_set, hlc], hls, by omega, hnd, hcnt, hmle, hlook, ?_⟩, hmir⟩
  intro j hc hs
  have hget_c := getElem?_set_eq ctrlEntries scanIdx j (.full key val) hscan_c
  rw [List.getElem?_eq_getElem hc,
      List.getElem?_eq_getElem (by rw [List.length_set] at hc; exact hc)] at hget_c
  by_cases hsj : scanIdx = j
  · subst hsj
    rw [ite_pos rfl] at hget_c
    injection hget_c with hce_eq
    rw [hce_eq]
    obtain ⟨step', lane', hst', hln', hnp', hmod', hprev'⟩ :=
      rehashSameGroup_witness hk2 hk30 hlc hscan hnew hsame hreach
    refine ⟨hslot, step', lane', hst', hln', hnp', hmod', ?_⟩
    intro s l hs_step hl
    exact groupLaneByte_nonSpecial_set_special (.full key val) hscan_c hspec_scan (hprev' s l hs_step hl)
  · rw [ite_neg hsj] at hget_c
    injection hget_c with hce_eq
    rw [hce_eq]
    have hc0 : j < ctrlEntries.length := by rwa [List.length_set] at hc
    have hcj := hclass j hc0 hs
    cases hce : ctrlEntries[j]'hc0 with
    | empty => rw [hce] at hcj; exact hcj
    | deleted =>
      rw [hce] at hcj
      exact ⟨by omega, hcj.2⟩
    | full k' v' =>
      rw [hce] at hcj
      obtain ⟨hsl_j, step', lane', hst', hln', hnp', hmod', hprev'⟩ := hcj
      refine ⟨hsl_j, step', lane', hst', hln', hnp', hmod', ?_⟩
      intro s l hs_step hl
      exact groupLaneByte_nonSpecial_set_special (.full key val) hscan_c hspec_scan (hprev' s l hs_step hl)

/-- **Step 3 (`moveEmpty`)**: When `ctrlEntries[scanIdx] = .deleted` (`slots[scanIdx] = some (key, val)`),
    `rehashSameGroupTest` returns `false`, and `ctrlEntries[newIdx] = .empty` (`0xff`), moving
    `(key, val)` to `newIdx`, setting `ctrl[scanIdx] := TAG_EMPTY`, and advancing `scanIdx + 1`
    preserves `RehashInPlaceInv`. -/
theorem RehashInPlaceInv_step_moveEmpty {k : Nat} {ctrlEntries : List BucketEntry}
    {slots : List (Option (BitVec 64 × BitVec 64))} {scanIdx newIdx step lane : Nat}
    {m : AssocMap} {key val : BitVec 64}
    (hinv : RehashInPlaceInv k ctrlEntries slots scanIdx m)
    (hscan : scanIdx < 2 ^ k)
    (hnew : newIdx < 2 ^ k)
    (hdel : ctrlEntries[scanIdx]'(by have := hinv.2.2.1; omega) = BucketEntry.deleted)
    (hslot : slots[scanIdx]'(by have := hinv.2.2.2.1; omega) = some (key, val))
    (hdiff : rehashSameGroupTest (2 ^ k) scanIdx ((fxHash key).toNat % 2 ^ k) newIdx = false)
    (hemp_new : ctrlEntries[newIdx]'(by have := hinv.2.2.1; omega) = BucketEntry.empty)
    (hstep : step < 2 ^ k) (hlane : lane < 8)
    (hmod : (probeGroupPos (fxHash key) (2 ^ k) step + lane) % 2 ^ k = newIdx)
    (hprev : ∀ s l : Nat, s < step → l < 8 →
      (groupLaneByte ctrlEntries (probeGroupPos (fxHash key) (2 ^ k) s) l).getLsbD 7 = false) :
    let ctrlEntries' := (ctrlEntries.set newIdx (.full key val)).set scanIdx BucketEntry.empty
    let slots' := (slots.set newIdx (some (key, val))).set scanIdx none
    RehashInPlaceInv k ctrlEntries' slots' (scanIdx + 1) m := by
  obtain ⟨hk2, hk30, hlc, hls, _, hnd, hcnt, hmle, hlook, hclass⟩ := hinv
  obtain ⟨hk3, hne_ns⟩ := rehashSameGroupTest_false_ne hk2 hdiff
  have hsl_new_none : slots[newIdx]'(by omega) = none := by
    have hcn := hclass newIdx (by omega) (by omega)
    rw [hemp_new] at hcn
    exact hcn
  have hc1 := countP_set Option.isSome slots (idx := newIdx) (new := some (key, val))
    (by rw [List.getElem?_eq_getElem (by omega), hsl_new_none])
  have hc2 := countP_set Option.isSome (slots.set newIdx (some (key, val))) (idx := scanIdx) (new := none)
    (by rw [getElem?_set_eq slots newIdx scanIdx _ (by omega), ite_neg hne_ns,
            List.getElem?_eq_getElem (by omega), hslot])
  simp only [Option.isSome, ↓reduceIte, Bool.false_eq_true] at hc1 hc2
  have hns_pres : ∀ pos l : Nat,
      (groupLaneByte ctrlEntries pos l).getLsbD 7 = false →
      (groupLaneByte ((ctrlEntries.set newIdx (.full key val)).set scanIdx .empty) pos l).getLsbD 7 = false := by
    intro pos l hns
    have h1 := groupLaneByte_nonSpecial_set_special (.full key val) (by omega : newIdx < ctrlEntries.length)
      (by rw [hemp_new]; rfl) hns
    have hscan_spec : ((ctrlEntries.set newIdx (.full key val))[scanIdx]'(by rw [List.length_set]; omega)).isSpecial = true := by
      have hg := getElem?_set_eq ctrlEntries newIdx scanIdx (.full key val) (by omega)
      rw [ite_neg hne_ns, List.getElem?_eq_getElem (by rw [List.length_set]; omega),
          List.getElem?_eq_getElem (by omega)] at hg
      injection hg with heq
      rw [heq, hdel]; rfl
    exact groupLaneByte_nonSpecial_set_special .empty (by rw [List.length_set]; omega) hscan_spec h1
  refine ⟨hk2, hk30, by simp [hlc], by simp [hls], by omega, hnd, by omega, hmle, ?_, ?_⟩
  · intro k' v'
    rw [hlook k' v']
    constructor
    · rintro ⟨j, hj⟩
      by_cases hjs : scanIdx = j
      · subst hjs
        rw [List.getElem?_eq_getElem (by omega : scanIdx < slots.length), hslot] at hj
        injection hj with hs_eq
        refine ⟨newIdx, ?_⟩
        rw [getElem?_set_eq _ scanIdx newIdx none (by simp; omega), ite_neg hne_ns.symm,
            getElem?_set_eq slots newIdx newIdx _ (by omega), ite_pos rfl, hs_eq]
      · have hjn : newIdx ≠ j := by
          intro heq; subst heq
          rw [List.getElem?_eq_getElem (by omega : newIdx < slots.length), hsl_new_none] at hj
          simp at hj
        refine ⟨j, ?_⟩
        rw [getElem?_set_eq _ scanIdx j none (by simp; omega), ite_neg hjs,
            getElem?_set_eq slots newIdx j _ (by omega), ite_neg hjn]
        exact hj
    · rintro ⟨j, hj⟩
      rw [getElem?_set_eq _ scanIdx j none (by simp; omega)] at hj
      by_cases hsj : scanIdx = j
      · rw [ite_pos hsj] at hj; simp at hj
      · rw [ite_neg hsj, getElem?_set_eq slots newIdx j _ (by omega)] at hj
        by_cases hnj : newIdx = j
        · rw [ite_pos hnj] at hj
          refine ⟨scanIdx, ?_⟩
          rw [List.getElem?_eq_getElem (by omega : scanIdx < slots.length), hslot]
          exact hj
        · rw [ite_neg hnj] at hj
          exact ⟨j, hj⟩
  · intro j hc hs
    have hgc1 := getElem?_set_eq (ctrlEntries.set newIdx (.full key val)) scanIdx j .empty (by simp; omega)
    have hgs1 := getElem?_set_eq (slots.set newIdx (some (key, val))) scanIdx j none (by simp; omega)
    rw [List.getElem?_eq_getElem hc] at hgc1
    rw [List.getElem?_eq_getElem hs] at hgs1
    by_cases hsj : scanIdx = j
    · subst hsj
      rw [ite_pos rfl] at hgc1 hgs1
      injection hgc1 with hce_eq
      injection hgs1 with hsl_eq
      rw [hce_eq, hsl_eq]
    · rw [ite_neg hsj, getElem?_set_eq ctrlEntries newIdx j _ (by omega)] at hgc1
      rw [ite_neg hsj, getElem?_set_eq slots newIdx j _ (by omega)] at hgs1
      by_cases hnj : newIdx = j
      · subst hnj
        rw [ite_pos rfl] at hgc1 hgs1
        injection hgc1 with hce_eq
        injection hgs1 with hsl_eq
        rw [hce_eq, hsl_eq]
        have hnot_four : ¬ (2 ^ k = 4 ∧
            4 ≤ probeGroupPos (fxHash key) (2 ^ k) step + lane ∧
            probeGroupPos (fxHash key) (2 ^ k) step + lane < 8) := by
          rintro ⟨hb4, _⟩
          have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk3
          omega
        refine ⟨rfl, step, lane, hstep, hlane, hnot_four, hmod, ?_⟩
        intro s l hs_step hl
        exact hns_pres _ _ (hprev s l hs_step hl)
      · have hc0 : j < ctrlEntries.length := by simp at hc; exact hc
        have hs0 : j < slots.length := by simp at hs; exact hs
        rw [ite_neg hnj, List.getElem?_eq_getElem hc0] at hgc1
        rw [ite_neg hnj, List.getElem?_eq_getElem hs0] at hgs1
        injection hgc1 with hce_eq
        injection hgs1 with hsl_eq
        rw [hce_eq, hsl_eq]
        have hcj := hclass j hc0 hs0
        cases hce : ctrlEntries[j]'hc0 with
        | empty => rw [hce] at hcj; exact hcj
        | deleted =>
          rw [hce] at hcj
          exact ⟨by omega, hcj.2⟩
        | full k' v' =>
          rw [hce] at hcj
          obtain ⟨hsl_j, step', lane', hst', hln', hnp', hmod', hprev'⟩ := hcj
          refine ⟨hsl_j, step', lane', hst', hln', hnp', hmod', ?_⟩
          intro s l hs_step hl
          exact hns_pres _ _ (hprev' s l hs_step hl)

/-- **Step 4 (`swapDeleted`)**: When `ctrlEntries[scanIdx] = .deleted` (`slots[scanIdx] = some (key, val)`),
    `rehashSameGroupTest` returns `false`, and `ctrlEntries[newIdx] = .deleted`
    (`slots[newIdx] = some (key₂, val₂)`), writing `h2Tag key` at `newIdx` and swapping buckets
    `scanIdx` and `newIdx` preserves `RehashInPlaceInv` at `scanIdx` while **strictly decreasing**
    `ctrlEntries.countP BucketEntry.isDeleted` by `1`! -/
theorem RehashInPlaceInv_step_swapDeleted {k : Nat} {ctrlEntries : List BucketEntry}
    {slots : List (Option (BitVec 64 × BitVec 64))} {scanIdx newIdx step lane : Nat}
    {m : AssocMap} {key val key₂ val₂ : BitVec 64}
    (hinv : RehashInPlaceInv k ctrlEntries slots scanIdx m)
    (hscan : scanIdx < 2 ^ k)
    (hnew : newIdx < 2 ^ k)
    (hdel_scan : ctrlEntries[scanIdx]'(by have := hinv.2.2.1; omega) = BucketEntry.deleted)
    (hslot_scan : slots[scanIdx]'(by have := hinv.2.2.2.1; omega) = some (key, val))
    (hdiff : rehashSameGroupTest (2 ^ k) scanIdx ((fxHash key).toNat % 2 ^ k) newIdx = false)
    (hdel_new : ctrlEntries[newIdx]'(by have := hinv.2.2.1; omega) = BucketEntry.deleted)
    (hslot_new : slots[newIdx]'(by have := hinv.2.2.2.1; omega) = some (key₂, val₂))
    (hstep : step < 2 ^ k) (hlane : lane < 8)
    (hmod : (probeGroupPos (fxHash key) (2 ^ k) step + lane) % 2 ^ k = newIdx)
    (hprev : ∀ s l : Nat, s < step → l < 8 →
      (groupLaneByte ctrlEntries (probeGroupPos (fxHash key) (2 ^ k) s) l).getLsbD 7 = false) :
    let ctrlEntries' := ctrlEntries.set newIdx (.full key val)
    let slots' := (slots.set scanIdx (some (key₂, val₂))).set newIdx (some (key, val))
    RehashInPlaceInv k ctrlEntries' slots' scanIdx m ∧
    ctrlEntries'.countP BucketEntry.isDeleted + 1 = ctrlEntries.countP BucketEntry.isDeleted := by
  obtain ⟨hk2, hk30, hlc, hls, hle_scan, hnd, hcnt, hmle, hlook, hclass⟩ := hinv
  obtain ⟨hk3, hne_ns⟩ := rehashSameGroupTest_false_ne hk2 hdiff
  have hc_del := countP_set BucketEntry.isDeleted ctrlEntries (idx := newIdx) (new := .full key val)
    (by rw [List.getElem?_eq_getElem (by omega), hdel_new])
  simp only [BucketEntry.isDeleted, ↓reduceIte, Bool.false_eq_true] at hc_del
  have hs1 := countP_set Option.isSome slots (idx := scanIdx) (new := some (key₂, val₂))
    (by rw [List.getElem?_eq_getElem (by omega), hslot_scan])
  have hs2 := countP_set Option.isSome (slots.set scanIdx (some (key₂, val₂))) (idx := newIdx) (new := some (key, val))
    (by rw [getElem?_set_eq slots scanIdx newIdx _ (by omega), ite_neg hne_ns.symm,
            List.getElem?_eq_getElem (by omega), hslot_new])
  simp only [Option.isSome, ↓reduceIte] at hs1 hs2
  refine ⟨⟨hk2, hk30, by simp [hlc], by simp [hls], hle_scan, hnd, by omega, hmle, ?_, ?_⟩,
    by omega⟩
  · intro k' v'
    rw [hlook k' v']
    constructor
    · rintro ⟨j, hj⟩
      by_cases hjs : scanIdx = j
      · subst hjs
        rw [List.getElem?_eq_getElem (by omega : scanIdx < slots.length), hslot_scan] at hj
        refine ⟨newIdx, ?_⟩
        rw [getElem?_set_eq _ newIdx newIdx _ (by simp; omega), ite_pos rfl]
        exact hj
      · by_cases hjn : newIdx = j
        · subst hjn
          rw [List.getElem?_eq_getElem (by omega : newIdx < slots.length), hslot_new] at hj
          refine ⟨scanIdx, ?_⟩
          rw [getElem?_set_eq _ newIdx scanIdx _ (by simp; omega), ite_neg hne_ns,
              getElem?_set_eq slots scanIdx scanIdx _ (by omega), ite_pos rfl]
          exact hj
        · refine ⟨j, ?_⟩
          rw [getElem?_set_eq _ newIdx j _ (by simp; omega), ite_neg hjn,
              getElem?_set_eq slots scanIdx j _ (by omega), ite_neg hjs]
          exact hj
    · rintro ⟨j, hj⟩
      rw [getElem?_set_eq _ newIdx j _ (by simp; omega)] at hj
      by_cases hnj : newIdx = j
      · rw [ite_pos hnj] at hj
        refine ⟨scanIdx, ?_⟩
        rw [List.getElem?_eq_getElem (by omega : scanIdx < slots.length), hslot_scan]
        exact hj
      · rw [ite_neg hnj, getElem?_set_eq slots scanIdx j _ (by omega)] at hj
        by_cases hsj : scanIdx = j
        · rw [ite_pos hsj] at hj
          refine ⟨newIdx, ?_⟩
          rw [List.getElem?_eq_getElem (by omega : newIdx < slots.length), hslot_new]
          exact hj
        · rw [ite_neg hsj] at hj
          exact ⟨j, hj⟩
  · intro j hc hs
    have hgc := getElem?_set_eq ctrlEntries newIdx j (.full key val) (by omega)
    have hgs := getElem?_set_eq (slots.set scanIdx (some (key₂, val₂))) newIdx j (some (key, val))
      (by simp; omega)
    rw [List.getElem?_eq_getElem hc] at hgc
    rw [List.getElem?_eq_getElem hs] at hgs
    by_cases hnj : newIdx = j
    · subst hnj
      rw [ite_pos rfl] at hgc hgs
      injection hgc with hce_eq
      injection hgs with hsl_eq
      rw [hce_eq, hsl_eq]
      have hnot_four : ¬ (2 ^ k = 4 ∧
          4 ≤ probeGroupPos (fxHash key) (2 ^ k) step + lane ∧
          probeGroupPos (fxHash key) (2 ^ k) step + lane < 8) := by
        rintro ⟨hb4, _⟩
        have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk3
        omega
      refine ⟨rfl, step, lane, hstep, hlane, hnot_four, hmod, ?_⟩
      intro s l hs_step hl
      exact groupLaneByte_nonSpecial_set_special (.full key val) (by omega)
        (by rw [hdel_new]; rfl) (hprev s l hs_step hl)
    · have hc0 : j < ctrlEntries.length := by simp at hc; exact hc
      have hs0 : j < slots.length := by simp at hs; exact hs
      rw [ite_neg hnj, List.getElem?_eq_getElem hc0] at hgc
      rw [ite_neg hnj, getElem?_set_eq slots scanIdx j _ (by omega)] at hgs
      injection hgc with hce_eq
      rw [hce_eq]
      by_cases hsj : scanIdx = j
      · subst hsj
        rw [ite_pos rfl] at hgs
        injection hgs with hsl_eq
        rw [hdel_scan, hsl_eq]
        exact ⟨Nat.le_refl _, rfl⟩
      · rw [ite_neg hsj, List.getElem?_eq_getElem hs0] at hgs
        injection hgs with hsl_eq
        rw [hsl_eq]
        have hcj := hclass j hc0 hs0
        cases hce : ctrlEntries[j]'hc0 with
        | empty => rw [hce] at hcj; exact hcj
        | deleted => rw [hce] at hcj; exact hcj
        | full k' v' =>
          rw [hce] at hcj
          obtain ⟨hsl_j, step', lane', hst', hln', hnp', hmod', hprev'⟩ := hcj
          refine ⟨hsl_j, step', lane', hst', hln', hnp', hmod', ?_⟩
          intro s l hs_step hl
          exact groupLaneByte_nonSpecial_set_special (.full key val) (by omega)
            (by rw [hdel_new]; rfl) (hprev' s l hs_step hl)

/-- **Completion (`scanIdx = 2^k`)**: At the end of `rehash_in_place`, `ctrlEntries` itself is a
    valid, tombstone-free `SwissTable` (`countP isDeleted = 0`, `growthLeft = fullCapacity (2^k) - m.length`,
    `items = m.length`) refining `m` and matching `slots` (`slots = ctrlEntries.map BucketEntry.kv?`). -/
theorem RehashInPlaceInv_finish {k : Nat} {ctrlEntries : List BucketEntry}
    {slots : List (Option (BitVec 64 × BitVec 64))} {m : AssocMap}
    (hinv : RehashInPlaceInv k ctrlEntries slots (2 ^ k) m) :
    slots = ctrlEntries.map BucketEntry.kv? ∧
    ctrlEntries.countP BucketEntry.isDeleted = 0 ∧
    SwissTableInv ctrlEntries (fullCapacity (2 ^ k) - m.length) m.length ∧
    RefinesAssocMap ctrlEntries m := by
  obtain ⟨hk2, hk30, hlc, hls, _, hnd, hcnt, hmle, hlook, hclass⟩ := hinv
  have hslots_eq : slots = ctrlEntries.map BucketEntry.kv? := by
    apply List.ext_getElem
    · rw [List.length_map, hls, hlc]
    · intro j hj1 hj2
      rw [List.getElem_map]
      have hj_c : j < ctrlEntries.length := by rwa [List.length_map] at hj2
      have hcj := hclass j hj_c hj1
      cases hce : ctrlEntries[j]'hj_c with
      | empty =>
        rw [hce] at hcj
        simp [BucketEntry.kv?, hcj]
      | deleted =>
        rw [hce] at hcj
        exact False.elim (by omega)
      | full key val =>
        rw [hce] at hcj
        simp [BucketEntry.kv?, hcj.1]
  have hdel0 : ctrlEntries.countP BucketEntry.isDeleted = 0 := by
    apply Classical.byContradiction
    intro hne0
    obtain ⟨j, hj_lt, x, hx, hpx⟩ := exists_of_countP_pos (by omega : 0 < ctrlEntries.countP BucketEntry.isDeleted)
    have hcj := hclass j hj_lt (by omega)
    rw [List.getElem?_eq_getElem hj_lt] at hx
    injection hx with heq
    cases x with
    | empty => simp [BucketEntry.isDeleted] at hpx
    | full _ _ => simp [BucketEntry.isDeleted] at hpx
    | deleted =>
      rw [heq] at hcj
      omega
  have hfull_cnt : ctrlEntries.countP BucketEntry.isFull = m.length := by
    have hmap_some : ∀ (es : List BucketEntry),
        (es.map BucketEntry.kv?).countP Option.isSome = es.countP BucketEntry.isFull := by
      intro es
      induction es with
      | nil => rfl
      | cons hd tl ih =>
        cases hd <;> simp [List.map_cons, List.countP_cons, BucketEntry.kv?, BucketEntry.isFull, ih]
    rw [← hmap_some, ← hslots_eq, hcnt]
  have href : RefinesAssocMap ctrlEntries m := by
    refine ⟨hnd, hfull_cnt, ?_⟩
    intro key val
    rw [hlook key val, hslots_eq]
    constructor
    · rintro ⟨j, hj⟩
      have hj_lt : j < ctrlEntries.length := by
        have := getElem?_lt_length hj
        rwa [List.length_map] at this
      rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hj_lt), List.getElem_map] at hj
      injection hj with hkv
      refine ⟨j, ?_⟩
      rw [List.getElem?_eq_getElem hj_lt]
      cases he : ctrlEntries[j]'hj_lt with
      | empty => rw [he] at hkv; simp [BucketEntry.kv?] at hkv
      | deleted => rw [he] at hkv; simp [BucketEntry.kv?] at hkv
      | full k' v' =>
        rw [he] at hkv
        simp only [BucketEntry.kv?, Option.some.injEq, Prod.mk.injEq] at hkv
        rw [hkv.1, hkv.2]
    · rintro ⟨j, hj⟩
      have hj_lt : j < ctrlEntries.length := getElem?_lt_length hj
      refine ⟨j, ?_⟩
      rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hj_lt), List.getElem_map]
      rw [List.getElem?_eq_getElem hj_lt] at hj
      injection hj with heq
      rw [heq]; rfl
  refine ⟨hslots_eq, hdel0,
    Or.inr ⟨k, hk2, hk30, hlc, hfull_cnt.symm, by omega,
      nodup_filterMap_key?_of_RefinesAssocMap href, ?_⟩,
    href⟩
  intro idx key val hget
  have hidx_lt : idx < ctrlEntries.length := getElem?_lt_length hget
  have hcj := hclass idx hidx_lt (by omega)
  rw [List.getElem?_eq_getElem hidx_lt] at hget
  injection hget with heq
  rw [heq] at hcj
  obtain ⟨_, step, lane, hst, hln, hnp, hmod, hprev⟩ := hcj
  rw [hlc]
  refine ⟨step, lane, hst, hln, hnp, hmod, ?_⟩
  intro s l hs hl hemp
  have hns := hprev s l hs hl
  rw [hemp] at hns
  simp [TAG_EMPTY] at hns

end CaseStudies.Hashbrown.Pure

end
