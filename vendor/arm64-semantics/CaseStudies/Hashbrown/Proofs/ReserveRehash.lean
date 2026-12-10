/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.RehashInPlace

/-!
# Machine-Code Proof of `RawTable::reserve_rehash` (`CaseStudies.Hashbrown.Proofs.ReserveRehash`)

Completes the full machine-code verification of `reserveRehashAtom` (`0x2256b0..0x225b1c`,
`reserve_rehash_one_atom_ok` and `reserve_rehash_one_sym_ok`):
- Prologue capacity and load-factor dispatch (`+0x000..+0x074`, `+0x22c..+0x274`),
- Tombstone-stripping `rehash_in_place` branch (`+0x078..+0x228`, `+0x454..+0x46c`, delegating to
  `rehash_convert_and_mirror_ok`, `rehash_outer_scan_ok`, and `rehash_epilogue_ok`),
- Backing-table doubling `resize` branch (`+0x278..+0x424`, allocating a fresh `2^newK` table,
  migrating full buckets across SIMD `cmge`/`cmlt` scan and probe loops, updating the 32-byte
  `RawMapHdr`, and reclaiming the previous backing allocation).
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.RustStd

/-! ## 1. Pure `ResizeScanInv` Partition & Step/Finish Lemmas -/

/-- Whether bucket `i` of old `entries` is a `.full` bucket not yet copied at scan position
    `(base, m8)`. -/
def resizePending (entries : List Pure.BucketEntry) (base : Nat) (m8 : BitVec 8) (i : Nat) : Bool :=
  if i < base then false
  else if i < base + 8 then m8.getLsbD (i - base)
  else (entries[i]?.map Pure.BucketEntry.isFull).getD false

/-- Count of remaining `.full` buckets in `entries` yet to be migrated at `(base, m8)`. -/
def resizePendingCount (entries : List Pure.BucketEntry) (base : Nat) (m8 : BitVec 8) : Nat :=
  (List.range entries.length).countP (resizePending entries base m8)

private theorem countP_range_isFull_aux (entries : List Pure.BucketEntry) :
    ∀ n : Nat, n ≤ entries.length →
      (List.range n).countP (fun i => (entries[i]?.map Pure.BucketEntry.isFull).getD false) =
        (entries.take n).countP Pure.BucketEntry.isFull
  | 0, _ => rfl
  | n + 1, hn => by
    have hlt : n < entries.length := by omega
    rw [List.range_succ, List.countP_append, countP_range_isFull_aux entries n (by omega),
        List.take_succ_eq_append_getElem hlt, List.countP_append]
    simp [List.getElem?_eq_getElem hlt]

private theorem countP_range_isFull_eq (entries : List Pure.BucketEntry) :
    (List.range entries.length).countP
      (fun i => (entries[i]?.map Pure.BucketEntry.isFull).getD false) =
      entries.countP Pure.BucketEntry.isFull := by
  rw [countP_range_isFull_aux entries entries.length (Nat.le_refl _), List.take_length]

private theorem countP_congr_mem {α : Type _} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.countP p = xs.countP q := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.countP_cons, h hd (by simp),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem countP_range_clear_one :
    ∀ (n idx : Nat) (p q : Nat → Bool),
      idx < n →
      p idx = true →
      q idx = false →
      (∀ i < n, i ≠ idx → q i = p i) →
      (List.range n).countP q + 1 = (List.range n).countP p
  | 0, _, _, _, hlt, _, _, _ => by omega
  | n + 1, idx, p, q, hlt, hp, hq, hother => by
    rw [List.range_succ, List.countP_append, List.countP_append]
    by_cases heq : idx = n
    · subst heq
      have hsame : (List.range idx).countP q = (List.range idx).countP p :=
        countP_congr_mem fun i hi => by
          rw [List.mem_range] at hi
          exact hother i (by omega) (by omega)
      simp [hsame, hp, hq]
    · have hlt' : idx < n := by omega
      have hih := countP_range_clear_one n idx p q hlt' hp hq
        (fun i hi hne => hother i (by omega) hne)
      have hn_eq : q n = p n := hother n (by omega) (fun h => heq h.symm)
      simp only [List.countP_cons, List.countP_nil, hn_eq]
      omega

/-- Loop invariant for `reserve_rehash`'s `resize` copy loop (`+0x314..+0x3ac`). -/
def ResizeScanInv (k0 newK : Nat) (entries : List Pure.BucketEntry) (mapM : Pure.AssocMap)
    (base : Nat) (m8 : BitVec 8) (remItems : Nat)
    (accEntries : List Pure.BucketEntry) (mAcc : Pure.AssocMap) : Prop :=
  2 ≤ k0 ∧ k0 ≤ 29 ∧
  newK = k0 + 1 ∧
  entries.length = 2 ^ k0 ∧
  (entries.filterMap Pure.BucketEntry.key?).Nodup ∧
  Pure.RefinesAssocMap entries mapM ∧
  mapM.length ≤ Pure.fullCapacity (2 ^ k0) ∧
  base % 8 = 0 ∧
  base < 2 ^ k0 ∧
  (k0 = 2 → base = 0) ∧
  (3 ≤ k0 → base + 8 ≤ 2 ^ k0) ∧
  (∀ l : Nat, l < 8 → m8.getLsbD l = true →
    ∃ hlt : base + l < entries.length, (entries[base + l]'hlt).isFull = true) ∧
  1 ≤ remItems ∧
  remItems = resizePendingCount entries base m8 ∧
  mAcc.length + remItems = mapM.length ∧
  accEntries.length = 2 ^ newK ∧
  accEntries.countP Pure.BucketEntry.isDeleted = 0 ∧
  Pure.SwissTableInv accEntries (Pure.fullCapacity (2 ^ newK) - mAcc.length) mAcc.length ∧
  Pure.RefinesAssocMap accEntries mAcc ∧
  (∀ k v : BitVec 64,
    Pure.assocLookup k mAcc = some v ↔
      ∃ idx : Nat, ∃ hlt : idx < entries.length,
        entries[idx]'hlt = .full k v ∧ resizePending entries base m8 idx = false)

/-- Initializer establishing `ResizeScanInv` at `+0x314` (`base = 0`, `mAcc = []`,
    `accEntries = List.replicate (2 ^ (k0 + 1)) .empty`). -/
theorem ResizeScanInv_of_init {k0 : Nat} {entries : List Pure.BucketEntry} {mapM : Pure.AssocMap}
    {gl items : Nat}
    (hk2 : 2 ≤ k0) (hk29 : k0 ≤ 29)
    (hlen : entries.length = 2 ^ k0)
    (hinv : Pure.SwissTableInv entries gl items)
    (href : Pure.RefinesAssocMap entries mapM)
    (hpos : 1 ≤ mapM.length) :
    ResizeScanInv k0 (k0 + 1) entries mapM 0 (groupFullMask entries 0) mapM.length
      (List.replicate (2 ^ (k0 + 1)) Pure.BucketEntry.empty) [] := by
  have ⟨hb4, _⟩ := pow2_bounds_of_inv hk2 (by omega)
  have hb_or : entries.length = 4 ∨ 8 ≤ entries.length := hlen ▸ pow2_ge4_cases hk2
  have h8_0 : 8 ≤ entries.length → 0 + 8 ≤ entries.length := fun h => by omega
  have hnd : (entries.filterMap Pure.BucketEntry.key?).Nodup :=
    Pure.nodup_filterMap_key?_of_RefinesAssocMap href
  have hmap_len : mapM.length = entries.countP Pure.BucketEntry.isFull := href.2.1.symm
  have hfc_le : mapM.length ≤ Pure.fullCapacity (2 ^ k0) := by
    rcases hinv with ⟨hnil, _⟩ | ⟨k', _, _, hlen', hitems', hcap', _⟩
    · rw [hnil] at hlen; simp at hlen; omega
    · rw [← hlen, hmap_len]
      have : entries.length = 2 ^ k' := hlen'
      rw [← this] at hcap'
      omega
  have hsubmask :
      ∀ l : Nat, l < 8 → (groupFullMask entries 0).getLsbD l = true →
        ∃ hlt : 0 + l < entries.length, (entries[0 + l]'hlt).isFull = true := by
    intro l hl hbit
    unfold groupFullMask at hbit
    rw [Pure.packMask8_getLsbD _ hl] at hbit
    have hbit' : (!decide ((Pure.groupLaneByte entries 0 l).getLsbD 7 = true)) = true := by
      revert hbit; cases (Pure.groupLaneByte entries 0 l).getLsbD 7 <;> decide
    exact (Pure.cmge_group_full_lane_iff hb_or (fun _ => rfl) h8_0 hl).mp hbit'
  have hpend_eq :
      ∀ i : Nat, i < entries.length →
        resizePending entries 0 (groupFullMask entries 0) i =
          (entries[i]?.map Pure.BucketEntry.isFull).getD false := by
    intro i hi
    unfold resizePending
    have hnlt0 : ¬ i < 0 := by omega
    simp only [hnlt0, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
    by_cases hi8 : i < 8
    · simp only [hi8, ↓reduceIte, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      unfold groupFullMask
      rw [Pure.packMask8_getLsbD _ hi8]
      have hiff := Pure.cmge_group_full_lane_iff hb_or (fun _ => rfl) h8_0 hi8
      simp only [Nat.zero_add] at hiff
      cases hb : (Pure.groupLaneByte entries 0 i).getLsbD 7
      · simp only [hb, Bool.not_false] at hiff ⊢
        obtain ⟨_, hf⟩ := hiff.mp rfl
        exact hf.symm
      · simp only [hb, Bool.not_true] at hiff ⊢
        cases hf : (entries[i]'hi).isFull
        · rfl
        · exfalso
          exact Bool.noConfusion (hiff.mpr ⟨hi, hf⟩)
    · simp [hi8]
  have hcnt : mapM.length = resizePendingCount entries 0 (groupFullMask entries 0) := by
    unfold resizePendingCount
    rw [countP_congr_mem (fun i hi => hpend_eq i (List.mem_range.mp hi)),
        countP_range_isFull_eq, hmap_len]
  refine ⟨hk2, hk29, rfl, hlen, hnd, href, hfc_le, by omega, by omega, fun _ => rfl, ?_,
    hsubmask, hpos, hcnt, Nat.zero_add _, List.length_replicate, ?_, ?_,
    refinesAssocMap_replicate_empty _, ?_⟩
  · intro hk3
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hk3
  · simp [List.countP_replicate, Pure.BucketEntry.isDeleted]
  · simpa using swissTableInv_replicate_empty (k := k0 + 1) (by omega) (by omega)
  · intro k v
    simp only [Pure.assocLookup, reduceCtorEq, false_iff]
    rintro ⟨idx, hlt, hfull, hpend_f⟩
    rw [hpend_eq idx hlt, List.getElem?_eq_getElem hlt, hfull] at hpend_f
    simp [Pure.BucketEntry.isFull] at hpend_f

/-- Witness theorem for `lean-sig inv-audit` confirming `ResizeScanInv` is non-vacuous. -/
theorem ResizeScanInv_init :
    ResizeScanInv 2 3 [.full 0#64 0#64, .empty, .empty, .empty] [(0#64, 0#64)] 0
      (groupFullMask [.full 0#64 0#64, .empty, .empty, .empty] 0) 1
      (List.replicate 8 Pure.BucketEntry.empty) [] := by
  let e0 : List Pure.BucketEntry := [.full 0#64 0#64, .empty, .empty, .empty]
  have hinv0 : Pure.SwissTableInv e0 2 1 := by
    right
    refine ⟨2, by decide, by decide, rfl, rfl, by decide, by decide, ?_⟩
    intro idx key val hget
    match idx with
    | 0 =>
      injection hget with heq; injection heq with hk hv; subst hk hv
      exact ⟨0, 0, by decide, by decide, by decide, by decide, fun s _ hs => by omega⟩
    | 1 | 2 | 3 | _ + 4 => simp [e0] at hget
  have href0 : Pure.RefinesAssocMap e0 [(0#64, 0#64)] := by
    refine ⟨by decide, rfl, fun k v => ?_⟩
    simp only [Pure.assocLookup]
    constructor
    · intro h
      by_cases hk : (0#64 == k) = true
      · have hk0 : 0#64 = k := beq_iff_eq.mp hk
        subst hk0
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨0, rfl⟩
      · simp [hk] at h
    · rintro ⟨idx, hget⟩
      match idx with
      | 0 =>
        injection hget with heq; injection heq with hk hv; subst hk hv
        simp
      | 1 | 2 | 3 | _ + 4 => simp [e0] at hget
  exact ResizeScanInv_of_init (by decide) (by decide) rfl hinv0 href0 (by decide)

theorem fullCapacity_double_gt {k0 : Nat} (hk2 : 2 ≤ k0) (_hk29 : k0 ≤ 29) :
    Pure.fullCapacity (2 ^ k0) < Pure.fullCapacity (2 ^ (k0 + 1)) := by
  by_cases hk4 : k0 ≤ 4
  · have hc : k0 = 2 ∨ k0 = 3 ∨ k0 = 4 := by omega
    rcases hc with rfl | rfl | rfl <;> decide
  · have hk5 : 5 ≤ k0 := by omega
    have hb32 : 32 ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide : 0 < 2) hk5
    have hpow : 2 ^ (k0 + 1) = 2 * 2 ^ k0 := by rw [Nat.pow_succ]; omega
    unfold Pure.fullCapacity
    rw [hpow]
    have h1 : 2 ^ k0 ≠ 0 := by omega
    have h2 : ¬ 2 ^ k0 ≤ 8 := by omega
    have h3 : 2 * 2 ^ k0 ≠ 0 := by omega
    have h4 : ¬ 2 * 2 ^ k0 ≤ 8 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
    omega

/-- When `m8 = 0#8` at `+0x314`, `remItems ≥ 1` guarantees `3 ≤ k0`, `(base + 8) + 8 ≤ 2 ^ k0`,
    and preserves `ResizeScanInv` across advancing `base ↦ base + 8`. -/
theorem ResizeScanInv_advance_group {k0 newK : Nat} {entries : List Pure.BucketEntry}
    {mapM : Pure.AssocMap} {base remItems : Nat}
    {accEntries : List Pure.BucketEntry} {mAcc : Pure.AssocMap}
    (hinv : ResizeScanInv k0 newK entries mapM base 0#8 remItems accEntries mAcc) :
    3 ≤ k0 ∧
    base + 16 ≤ 2 ^ k0 ∧
    ResizeScanInv k0 newK entries mapM (base + 8) (groupFullMask entries (base + 8))
      remItems accEntries mAcc := by
  rcases hinv with ⟨hk2, hk29, hnewK, hlen, hnd, href, hfc_le, hmod8, hbase_lt,
    _, _, _, hrem1, hrem_eq, hsum, hacc_len, hdel0, hacc_inv, hacc_ref, hlook⟩
  have hgt_base8 : entries.length > base + 8 := by
    apply Classical.byContradiction
    intro hle
    have hall_false : ∀ i ∈ List.range entries.length, resizePending entries base 0#8 i = false := by
      intro i hi
      rw [List.mem_range] at hi
      unfold resizePending
      by_cases hib : i < base
      · simp [hib]
      · have hib8 : i < base + 8 := by omega
        simp [hib, hib8]
    have hzero : resizePendingCount entries base 0#8 = 0 := by
      unfold resizePendingCount
      rw [countP_congr_mem hall_false]
      simp
    omega
  have hk3 : 3 ≤ k0 := by
    apply Classical.byContradiction
    intro hlt3
    have hk_eq2 : k0 = 2 := by omega
    have hb4 : entries.length = 4 := by rw [hlen, hk_eq2]
    omega
  have hdiv : 2 ^ k0 % 8 = 0 := by
    have hsub : k0 = 3 + (k0 - 3) := by omega
    rw [hsub, Nat.pow_add]
    change (8 * 2 ^ (k0 - 3)) % 8 = 0
    omega
  have hb16 : base + 16 ≤ 2 ^ k0 := by omega
  have hb8_entries : 8 ≤ entries.length := by rw [hlen]; omega
  have hbase8_end : 8 ≤ entries.length → (base + 8) + 8 ≤ entries.length := fun _ => by omega
  have hsubmask' :
      ∀ l : Nat, l < 8 → (groupFullMask entries (base + 8)).getLsbD l = true →
        ∃ hlt : (base + 8) + l < entries.length, (entries[(base + 8) + l]'hlt).isFull = true := by
    intro l hl hbit
    unfold groupFullMask at hbit
    rw [Pure.packMask8_getLsbD _ hl] at hbit
    have hbit' : (!decide ((Pure.groupLaneByte entries (base + 8) l).getLsbD 7 = true)) = true := by
      revert hbit; cases (Pure.groupLaneByte entries (base + 8) l).getLsbD 7 <;> decide
    exact (Pure.cmge_group_full_lane_iff (Or.inr hb8_entries) (by omega) hbase8_end hl).mp hbit'
  have hpend_eq :
      ∀ i : Nat, i < entries.length →
        resizePending entries (base + 8) (groupFullMask entries (base + 8)) i =
          resizePending entries base 0#8 i := by
    intro i hi
    unfold resizePending
    by_cases hib : i < base
    · have hib8 : i < base + 8 := by omega
      simp [hib, hib8]
    · by_cases hib8 : i < base + 8
      · simp [hib, hib8]
      · by_cases hib16 : i < (base + 8) + 8
        · simp only [hib, hib8, hib16, ↓reduceIte, List.getElem?_eq_getElem hi,
            Option.map_some, Option.getD_some]
          have hl : i - (base + 8) < 8 := by omega
          unfold groupFullMask
          rw [Pure.packMask8_getLsbD _ hl]
          have hiff := Pure.cmge_group_full_lane_iff (Or.inr hb8_entries) (by omega) hbase8_end hl
          cases hb : (Pure.groupLaneByte entries (base + 8) (i - (base + 8))).getLsbD 7
          · simp only [hb, Bool.not_false] at hiff ⊢
            obtain ⟨hlt', hf'⟩ := hiff.mp rfl
            have heq_e : entries[(base + 8) + (i - (base + 8))]'hlt' = entries[i]'hi := by
              congr 1; omega
            rw [heq_e] at hf'; exact hf'.symm
          · simp only [hb, Bool.not_true] at hiff ⊢
            cases hf : (entries[i]'hi).isFull
            · rfl
            · exfalso
              have hlt' : (base + 8) + (i - (base + 8)) < entries.length := by omega
              have hf' : (entries[(base + 8) + (i - (base + 8))]'hlt').isFull = true := by
                have heq_e : entries[(base + 8) + (i - (base + 8))]'hlt' = entries[i]'hi := by
                  congr 1; omega
                rw [heq_e]; exact hf
              exact Bool.noConfusion (hiff.mpr ⟨hlt', hf'⟩)
        · simp [hib, hib8, hib16]
  have hcnt_eq :
      resizePendingCount entries (base + 8) (groupFullMask entries (base + 8)) =
        resizePendingCount entries base 0#8 :=
    countP_congr_mem fun i hi => hpend_eq i (List.mem_range.mp hi)
  refine ⟨hk3, hb16, hk2, hk29, hnewK, hlen, hnd, href, hfc_le, by omega, by omega,
    by omega, fun _ => hb16, hsubmask', hrem1, hrem_eq.trans hcnt_eq.symm, hsum,
    hacc_len, hdel0, hacc_inv, hacc_ref, ?_⟩
  intro k v
  rw [hlook k v]
  constructor
  · rintro ⟨idx, hlt, hfull, hpf⟩
    exact ⟨idx, hlt, hfull, by rw [hpend_eq idx hlt]; exact hpf⟩
  · rintro ⟨idx, hlt, hfull, hpf⟩
    exact ⟨idx, hlt, hfull, by rw [← hpend_eq idx hlt]; exact hpf⟩

theorem ResizeScanInv_acc_len {k0 newK : Nat} {entries : List Pure.BucketEntry}
    {mapM : Pure.AssocMap} {base remItems : Nat} {m8 : BitVec 8}
    {accEntries : List Pure.BucketEntry} {mAcc : Pure.AssocMap}
    (hinv : ResizeScanInv k0 newK entries mapM base m8 remItems accEntries mAcc) :
    accEntries.length = 2 ^ newK := by
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hacc_len, _⟩
  exact hacc_len

/-- When `m8 ≠ 0#8` at `+0x330`, `srcIdx = base + lowestSetBit8 m8` holds a `.full key val` bucket
    whose `key` is fresh in `mAcc`, with strictly positive room remaining in `accEntries`. -/
theorem ResizeScanInv_current_item {k0 newK : Nat} {entries : List Pure.BucketEntry}
    {mapM : Pure.AssocMap} {base remItems : Nat} {m8 : BitVec 8}
    {accEntries : List Pure.BucketEntry} {mAcc : Pure.AssocMap}
    (hinv : ResizeScanInv k0 newK entries mapM base m8 remItems accEntries mAcc)
    (hm8 : m8 ≠ 0#8) :
    let lane := Pure.lowestSetBit8 m8
    let srcIdx := base + lane
    lane < 8 ∧
    srcIdx < 2 ^ k0 ∧
    ∃ (key val : BitVec 64) (hlt : srcIdx < entries.length),
      entries[srcIdx]'hlt = .full key val ∧
      Pure.assocLookup key mAcc = none ∧
      mAcc.length < Pure.fullCapacity (2 ^ newK) := by
  dsimp only
  rcases hinv with ⟨hk2, hk29, hnewK, hlen, hnd, _, hfc_le, _, _, _, _,
    hsubmask, hrem1, _, hsum, _, _, _, _, hlook⟩
  obtain ⟨hlane_lt, hlane_bit, _⟩ := Pure.lowestSetBit8_spec hm8
  let lane := Pure.lowestSetBit8 m8
  obtain ⟨hlt_src, hfull_src⟩ := hsubmask lane hlane_lt hlane_bit
  have hsrc_pow : base + lane < 2 ^ k0 := by omega
  cases hent : entries[base + lane]'hlt_src with
  | empty => rw [hent] at hfull_src; exact Bool.noConfusion hfull_src
  | deleted => rw [hent] at hfull_src; exact Bool.noConfusion hfull_src
  | full key val =>
    have hpend_src : resizePending entries base m8 (base + lane) = true := by
      unfold resizePending
      have hnlt : ¬ base + lane < base := by omega
      have hlt8 : base + lane < base + 8 := by omega
      have hsub : base + lane - base = lane := by omega
      simp only [hnlt, hlt8, ↓reduceIte, hsub]
      exact hlane_bit
    have hmiss : Pure.assocLookup key mAcc = none := by
      cases hlk : Pure.assocLookup key mAcc with
      | none => rfl
      | some v' =>
        exfalso
        obtain ⟨idx, hlt_idx, hent_idx, hpend_idx⟩ := (hlook key v').mp hlk
        have ⟨heq_idx, _⟩ := Pure.nodup_filterMap_key?_unique hnd
          ((List.getElem?_eq_getElem hlt_idx).trans (congrArg some hent_idx))
          ((List.getElem?_eq_getElem hlt_src).trans (congrArg some hent))
        subst heq_idx
        rw [hpend_src] at hpend_idx
        exact Bool.noConfusion hpend_idx
    have hfc_gt := fullCapacity_double_gt hk2 hk29
    have hroom : mAcc.length < Pure.fullCapacity (2 ^ newK) := by
      subst hnewK; omega
    exact ⟨hlane_lt, hsrc_pow, key, val, hlt_src, hent, hmiss, hroom⟩

/-- Single-item migration step in `resize`: inserts `(key, val)` at `dstIdx`, clears the lowest set
    bit of `m8`, and either finishes (`remItems = 1`) with `RefinesAssocMap accEntries' mapM` or
    re-establishes `ResizeScanInv` for `remItems - 1`. -/
theorem ResizeScanInv_copy_step {k0 newK : Nat} {entries : List Pure.BucketEntry}
    {mapM : Pure.AssocMap} {base remItems dstIdx : Nat} {m8 : BitVec 8}
    {accEntries : List Pure.BucketEntry} {mAcc : Pure.AssocMap}
    {key val : BitVec 64}
    (hinv : ResizeScanInv k0 newK entries mapM base m8 remItems accEntries mAcc)
    (hm8 : m8 ≠ 0#8)
    (hent_src : ∃ hlt : base + Pure.lowestSetBit8 m8 < entries.length,
      entries[base + Pure.lowestSetBit8 m8]'hlt = .full key val)
    (hdst : dstIdx < 2 ^ newK)
    (hspec : (accEntries[dstIdx]'(by have := ResizeScanInv_acc_len hinv; omega)).isSpecial = true)
    (hreach :
      ∃ step lane : Nat,
        step < 2 ^ newK ∧
        lane < 8 ∧
        (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) step + lane) % 2 ^ newK = dstIdx ∧
        (∀ s l : Nat, s < step → l < 8 →
          Pure.groupLaneByte accEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) s) l ≠
            Pure.TAG_EMPTY)) :
    let accEntries' := accEntries.set dstIdx (.full key val)
    let mAcc' := Pure.assocInsert key val mAcc
    let m8' := (m8 - 1#8) &&& m8
    accEntries[dstIdx]'(by have := ResizeScanInv_acc_len hinv; omega) = .empty ∧
    accEntries'.length = 2 ^ newK ∧
    accEntries'.countP Pure.BucketEntry.isDeleted = 0 ∧
    Pure.mirrorCtrlBytes (2 ^ newK) (accEntries'.map Pure.BucketEntry.ctrlByte) =
      ((Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)).set dstIdx
        (Pure.h2Tag key)).set (Pure.mirrorWriteOffset (2 ^ newK) dstIdx) (Pure.h2Tag key) ∧
    ((remItems = 1 →
        Pure.SwissTableInv accEntries' (Pure.fullCapacity (2 ^ newK) - mapM.length) mapM.length ∧
        Pure.RefinesAssocMap accEntries' mapM) ∧
     (2 ≤ remItems →
        ResizeScanInv k0 newK entries mapM base m8' (remItems - 1) accEntries' mAcc')) := by
  dsimp only
  obtain ⟨hlane_lt, _, key0, val0, hlt_src, hent0, hmiss0, hroom⟩ :=
    ResizeScanInv_current_item hinv hm8
  obtain ⟨hlt_src', hent_src'⟩ := hent_src
  have heq_kv : Pure.BucketEntry.full key0 val0 = Pure.BucketEntry.full key val :=
    hent0.symm.trans hent_src'
  injection heq_kv with hk_eq hv_eq
  subst hk_eq hv_eq
  rcases hinv with ⟨hk2, hk29, hnewK, hlen, hnd, href, hfc_le, hmod8, hbase_lt,
    hk2_base, hk3_base, hsubmask, hrem1, hrem_eq, hsum, hacc_len, hdel0, hacc_inv, hacc_ref, hlook⟩
  have hdst_acc : dstIdx < accEntries.length := by omega
  have hreach_acc :
      accEntries.length = 4 ∨
      ∃ step lane : Nat,
        step < accEntries.length ∧
        lane < 8 ∧
        (Pure.probeGroupPos (Pure.fxHash key0) accEntries.length step + lane) % accEntries.length =
          dstIdx ∧
        (∀ s l : Nat, s < step → l < 8 →
          Pure.groupLaneByte accEntries (Pure.probeGroupPos (Pure.fxHash key0) accEntries.length s) l ≠
            Pure.TAG_EMPTY) := by
    right; rw [hacc_len]; exact hreach
  obtain ⟨hold_emp, hmlen, hinv', href', hlen', hdel', hmir'⟩ :=
    Pure.SwissTableInv_resize_insert_step hacc_inv hacc_ref hacc_len hdel0 hroom hmiss0
      hdst_acc hspec hreach_acc
  rw [hacc_len] at hmir'
  let lane := Pure.lowestSetBit8 m8
  let srcIdx := base + lane
  let m8' := (m8 - 1#8) &&& m8
  obtain ⟨_, hclr_spec⟩ := Pure.clearLowest8_spec hm8
  have hclr_self : m8'.getLsbD lane = false := by
    dsimp only [m8', lane]
    rw [hclr_spec _ hlane_lt]
    simp
  have hclr_other : ∀ j : Nat, j < 8 → j ≠ lane → m8'.getLsbD j = m8.getLsbD j := by
    intro j hj hne
    dsimp only [m8', lane] at hne ⊢
    rw [hclr_spec j hj]
    simp [hne]
  have hpend_src_t : resizePending entries base m8 srcIdx = true := by
    unfold resizePending srcIdx
    obtain ⟨_, hbit, _⟩ := Pure.lowestSetBit8_spec hm8
    have hnlt : ¬ base + lane < base := by omega
    have hlt8 : base + lane < base + 8 := by omega
    have hsub : base + lane - base = lane := by omega
    simp only [hnlt, hlt8, ↓reduceIte, hsub]
    exact hbit
  have hpend_src_f : resizePending entries base m8' srcIdx = false := by
    unfold resizePending srcIdx
    have hnlt : ¬ base + lane < base := by omega
    have hlt8 : base + lane < base + 8 := by omega
    have hsub : base + lane - base = lane := by omega
    simp only [hnlt, hlt8, ↓reduceIte, hsub]
    exact hclr_self
  have hpend_other :
      ∀ i : Nat, i < entries.length → i ≠ srcIdx →
        resizePending entries base m8' i = resizePending entries base m8 i := by
    intro i _ hne
    unfold resizePending
    by_cases hib : i < base
    · simp [hib]
    · by_cases hib8 : i < base + 8
      · simp only [hib, hib8, ↓reduceIte]
        exact hclr_other (i - base) (by omega) (by dsimp only [srcIdx] at hne; omega)
      · simp [hib, hib8]
  have hcnt_step :
      resizePendingCount entries base m8' + 1 = resizePendingCount entries base m8 :=
    countP_range_clear_one entries.length srcIdx
      (resizePending entries base m8) (resizePending entries base m8')
      hlt_src hpend_src_t hpend_src_f hpend_other
  have hlook' :
      ∀ k v : BitVec 64,
        Pure.assocLookup k (Pure.assocInsert key0 val0 mAcc) = some v ↔
          ∃ idx : Nat, ∃ hlt : idx < entries.length,
            entries[idx]'hlt = .full k v ∧ resizePending entries base m8' idx = false := by
    intro k v
    by_cases hkk : k = key0
    · subst hkk
      rw [Pure.assocLookup_assocInsert_self]
      constructor
      · intro hv; injection hv with hv_eq; subst hv_eq
        exact ⟨srcIdx, hlt_src, hent0, hpend_src_f⟩
      · rintro ⟨idx, hlt_i, hent_i, _⟩
        have ⟨_, hv_eq⟩ := Pure.nodup_filterMap_key?_unique hnd
          ((List.getElem?_eq_getElem hlt_src).trans (congrArg some hent0))
          ((List.getElem?_eq_getElem hlt_i).trans (congrArg some hent_i))
        rw [hv_eq]
    · rw [Pure.assocLookup_assocInsert_ne hkk, hlook k v]
      constructor <;> (
        rintro ⟨idx, hlt_i, hent_i, hpf⟩
        have hne_i : idx ≠ srcIdx := fun heq => by
          subst heq; injection (hent_i.symm.trans hent0) with hk'; exact hkk hk'
        refine ⟨idx, hlt_i, hent_i, ?_⟩)
      · rw [hpend_other idx hlt_i hne_i]; exact hpf
      · rw [← hpend_other idx hlt_i hne_i]; exact hpf
  refine ⟨hold_emp, hlen', hdel', hmir', ?_, ?_⟩
  · intro hrem_one
    have hcnt0 : resizePendingCount entries base m8' = 0 := by omega
    have hall_f : ∀ idx : Nat, idx < entries.length → resizePending entries base m8' idx = false := by
      intro idx hlt_i
      unfold resizePendingCount at hcnt0
      rw [List.countP_eq_zero] at hcnt0
      cases hp : resizePending entries base m8' idx
      · rfl
      · exfalso; exact hcnt0 idx (List.mem_range.mpr hlt_i) hp
    have hlook_eq :
        ∀ k : BitVec 64,
          Pure.assocLookup k (Pure.assocInsert key0 val0 mAcc) = Pure.assocLookup k mapM := by
      intro k
      have hiff :
          ∀ v : BitVec 64,
            Pure.assocLookup k (Pure.assocInsert key0 val0 mAcc) = some v ↔
              Pure.assocLookup k mapM = some v := by
        intro v
        rw [hlook' k v, href.2.2 k v]
        constructor
        · rintro ⟨idx, hlt_i, hent_i, _⟩
          exact ⟨idx, (List.getElem?_eq_getElem hlt_i).trans (congrArg some hent_i)⟩
        · rintro ⟨idx, hget_i⟩
          obtain ⟨hlt_i, hent_i⟩ := List.getElem?_eq_some_iff.mp hget_i
          exact ⟨idx, hlt_i, hent_i, hall_f idx hlt_i⟩
      cases h1 : Pure.assocLookup k (Pure.assocInsert key0 val0 mAcc) with
      | some v1 => exact ((hiff v1).mp h1).symm
      | none =>
        cases h2 : Pure.assocLookup k mapM with
        | none => rfl
        | some v2 =>
          have hs := (hiff v2).mpr h2
          rw [h1] at hs
          cases hs
    obtain ⟨hlen_eq, href_final⟩ := Pure.RefinesAssocMap_congr_lookup href' href.1 hlook_eq
    rw [hlen_eq] at hinv'
    exact ⟨hinv', href_final⟩
  · intro hrem_ge2
    have hsubmask' :
        ∀ l : Nat, l < 8 → m8'.getLsbD l = true →
          ∃ hlt : base + l < entries.length, (entries[base + l]'hlt).isFull = true := by
      intro l hl hbit'
      by_cases hll : l = lane
      · subst hll; rw [hclr_self] at hbit'; exact Bool.noConfusion hbit'
      · rw [hclr_other l hl hll] at hbit'; exact hsubmask l hl hbit'
    exact ⟨hk2, hk29, hnewK, hlen, hnd, href, hfc_le, hmod8, hbase_lt,
      hk2_base, hk3_base, hsubmask', by omega, by dsimp only [m8'] at hcnt_step ⊢; omega,
      by omega, hlen', hdel', hinv', href', hlook'⟩

/-! ## 2. `resize` Group-Advance & Destination-Probe Machine Helpers (`+0x314..+0x3d0`) -/

/-- Invariant registers preserved throughout `reserve_rehash`'s `resize` copy loop (`+0x314..+0x3ac`). -/
structure ResizeCopyRegs (rb0 rb : MachineRegs)
    (mapPtr oldCtrl newCtrl itemsBv : BitVec 64) (k0 newK : Nat) : Prop where
  unsaved : RehashUnsavedPreserved rb0 rb
  sp_eq : rb.sp = rb0.sp - 96#64
  x8_eq : rb.x8 = oldCtrl
  x9_eq : rb.x9 = mapPtr
  x11_eq : rb.x11 = Pure.FX_SEED
  x19_eq : rb.x19 = newCtrl
  x21_eq : rb.x21 = BitVec.ofNat 64 (2 ^ newK - 1)
  x22_eq : rb.x22 = itemsBv
  x23_eq : rb.x23 = BitVec.ofNat 64 (2 ^ k0 - 1)
  x24_eq : rb.x24 = BitVec.ofNat 64 (2 ^ k0)
  x25_eq : rb.x25 = BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK))

/-- Group-advance loop (`+0x318..+0x32c`, `0x2259c8..0x2259dc`): starting from `m8 = 0#8` at
    `base`, steps `x13 += 8` and `x10 += 8` until reaching a group `base' < 2 ^ k0` with a non-zero
    full-bucket mask `m8' ≠ 0#8` at `+0x330` (`0x2259e0`). -/
private theorem resize_group_advance_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame postRes : SepProp} [SepPersistent ctx]
    (rb0 : MachineRegs) (mapPtr oldCtrl newCtrl itemsBv : BitVec 64)
    (entries accEntries : List Pure.BucketEntry) (mapM mAcc : Pure.AssocMap)
    (k0 newK remItems stackExtra : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (_hold_ctrl_va : oldCtrl.toNat + (2 ^ k0 + 8) ≤ 2 ^ 64)
    (hcont : ∀ (base' : Nat) (m8' : BitVec 8) (rb_330 : MachineRegs),
      m8' ≠ 0#8 →
      ResizeScanInv k0 newK entries mapM base' m8' remItems accEntries mAcc →
      ResizeCopyRegs rb0 rb_330 mapPtr oldCtrl newCtrl itemsBv k0 newK →
      rb_330.x10 = BitVec.ofNat 64 base' →
      rb_330.x12 = BitVec.ofNat 64 remItems →
      rb_330.x13 = oldCtrl + BitVec.ofNat 64 base' →
      rb_330.x14 = Pure.expandHighBitMask m8' →
      Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x330)
        (ctx ∗ regsOwn rb_330 ∗
          ptsTo oldCtrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
        (rehashExitPost rb0 stackExtra postRes)) :
    ∀ (fuel base : Nat) (rb : MachineRegs),
      2 ^ k0 - base ≤ 8 * fuel →
      ResizeScanInv k0 newK entries mapM base 0#8 remItems accEntries mAcc →
      ResizeCopyRegs rb0 rb mapPtr oldCtrl newCtrl itemsBv k0 newK →
      rb.x10 = BitVec.ofNat 64 base →
      rb.x12 = BitVec.ofNat 64 remItems →
      rb.x13 = oldCtrl + BitVec.ofNat 64 base →
      Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x318)
        (ctx ∗ regsOwn rb ∗
          ptsTo oldCtrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
        (rehashExitPost rb0 stackExtra postRes) := by
  intro fuel
  induction fuel with
  | zero =>
    intro base _ hfuel hinv _ _ _ _
    obtain ⟨_, hb16, _⟩ := ResizeScanInv_advance_group hinv
    omega
  | succ fuel ih =>
    intro base rb hfuel hinv hregs hx10 hx12 hx13
    obtain ⟨hk3, hb16, hinv'⟩ := ResizeScanInv_advance_group hinv
    have hk2 : 2 ≤ k0 := by omega
    have hk29 : k0 ≤ 29 := hinv.2.1
    have hlen : entries.length = 2 ^ k0 := hinv.2.2.2.1
    have ⟨_, hk_max⟩ := pow2_bounds_of_inv hk2 (by omega)
    let oldBs := Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)
    have holdBs_len : oldBs.length = 2 ^ k0 + 8 :=
      mirrorCtrlBytes_length (by simp [hlen]) (pow2_ge4_cases hk2)
    let base' := base + 8
    have hx10_step : BitVec.ofNat 64 base + 8#64 = BitVec.ofNat 64 base' := by
      dsimp only [base']
      apply BitVec.eq_of_toNat_eq
      have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
      rw [BitVec.toNat_add, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hfocus := ptsTo_focus_u64 oldCtrl .full oldBs (off := base')
      (by rw [holdBs_len]; omega) (by rw [holdBs_len]; omega)
    have hrb_norm :
        rb = { rb with
          x10 := BitVec.ofNat 64 base,
          x13 := oldCtrl + BitVec.ofNat 64 base } := by
      cases rb; simp only at hx10 hx13; subst hx10 hx13; rfl
    conv => arg 3; rw [hrb_norm, hfocus]
    -- `+0x318: ldr d0, [x13, #0x8]!`, `+0x31c: add x10, x10, #0x8`
    sym_steps 2
    conv =>
      arg 3
      rw [← sepConj_assoc
            (ptsTo (oldCtrl + BitVec.ofNat 64 base') .full (leBytes64 (Pure.leWord64 oldBs base')))
            (ptsToSliceHole oldCtrl .full oldBs base' 8),
          (ptsTo_focus_u64 oldCtrl .full oldBs (off := base')
            (by rw [holdBs_len]; omega) (by rw [holdBs_len]; omega)).symm]
    -- `+0x320: cmge v0.8b, v0.8b, #0`
    refine step_rehash_cmge_0x320 hcode ?_
    -- `+0x324..+0x328: fmov x14, d0; ands x14, x14, #0x8080808080808080`
    sym_steps 2
    have hmask_eq := cmge_leWord64_mirrorCtrlBytes_eq hk2 hlen (pos := base') (by omega)
    conv =>
      arg 3
      rw [hx10_step,
          show (9259542123273814144#64 : BitVec 64) = Pure.BITMASK_MASK from rfl,
          hmask_eq]
    -- `+0x32c: b.eq +0x318`
    sym_branch hbeq
    · -- `b.eq` TAKEN: `m8' = 0#8` -> recurse on `fuel`
      have hm8_zero : groupFullMask entries base' = 0#8 :=
        (Pure.expandHighBitMask_eq_zero_iff _).mp (beq_iff_eq.mp hbeq)
      rw [hm8_zero] at hinv'
      exact ih base' _ (by omega) hinv'
        { unsaved :=
            { x28_eq := hregs.unsaved.x28_eq
              d8_eq := hregs.unsaved.d8_eq, d9_eq := hregs.unsaved.d9_eq
              d10_eq := hregs.unsaved.d10_eq, d11_eq := hregs.unsaved.d11_eq
              d12_eq := hregs.unsaved.d12_eq, d13_eq := hregs.unsaved.d13_eq
              d14_eq := hregs.unsaved.d14_eq, d15_eq := hregs.unsaved.d15_eq }
          sp_eq := hregs.sp_eq, x8_eq := hregs.x8_eq, x9_eq := hregs.x9_eq
          x11_eq := hregs.x11_eq, x19_eq := hregs.x19_eq, x21_eq := hregs.x21_eq
          x22_eq := hregs.x22_eq, x23_eq := hregs.x23_eq, x24_eq := hregs.x24_eq
          x25_eq := hregs.x25_eq }
        rfl hx12 rfl
    · -- `b.eq` NOT TAKEN: `m8' ≠ 0#8` -> exit to `+0x330`
      have hm8_nz : groupFullMask entries base' ≠ 0#8 := by
        intro hz
        rw [hz] at hbeq
        exact Bool.noConfusion hbeq
      exact hcont base' (groupFullMask entries base') _ hm8_nz hinv'
        { unsaved :=
            { x28_eq := hregs.unsaved.x28_eq
              d8_eq := hregs.unsaved.d8_eq, d9_eq := hregs.unsaved.d9_eq
              d10_eq := hregs.unsaved.d10_eq, d11_eq := hregs.unsaved.d11_eq
              d12_eq := hregs.unsaved.d12_eq, d13_eq := hregs.unsaved.d13_eq
              d14_eq := hregs.unsaved.d14_eq, d15_eq := hregs.unsaved.d15_eq }
          sp_eq := hregs.sp_eq, x8_eq := hregs.x8_eq, x9_eq := hregs.x9_eq
          x11_eq := hregs.x11_eq, x19_eq := hregs.x19_eq, x21_eq := hregs.x21_eq
          x22_eq := hregs.x22_eq, x23_eq := hregs.x23_eq, x24_eq := hregs.x24_eq
          x25_eq := hregs.x25_eq }
        rfl hx12 rfl rfl

/-- Inner triangular destination-probe loop in `resize` (`+0x3b4..+0x3d0`, `0x225a64..0x225a80`). -/
private theorem resize_dst_probe_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame postRes : SepProp} [SepPersistent ctx]
    (rb0 : MachineRegs) (mapPtr oldCtrl newCtrl itemsBv key : BitVec 64)
    (accEntries : List Pure.BucketEntry) (m8 : BitVec 8)
    (k0 newK base srcIdx remItems targetStep stackExtra : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hnewK2 : 2 ≤ newK) (hnewK30 : newK ≤ 30)
    (hlen : accEntries.length = 2 ^ newK)
    (hctrl_va : newCtrl.toNat + (2 ^ newK + 8) ≤ 2 ^ 64)
    (htarget_lt : targetStep < 2 ^ newK)
    (hfound : ∃ lane : Nat, lane < 8 ∧
      (Pure.groupLaneByte accEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) targetStep) lane).getLsbD 7 = true)
    (hprev : ∀ s l : Nat, s < targetStep → l < 8 →
      (Pure.groupLaneByte accEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) s) l).getLsbD 7 = false)
    (hcont : ∀ rb_360 : MachineRegs,
      ResizeCopyRegs rb0 rb_360 mapPtr oldCtrl newCtrl itemsBv k0 newK →
      rb_360.x0 = Pure.expandByteMask
        (groupSpecialMask accEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) targetStep)) →
      rb_360.x10 = BitVec.ofNat 64 base →
      rb_360.x12 = BitVec.ofNat 64 remItems →
      rb_360.x13 = oldCtrl + BitVec.ofNat 64 base →
      rb_360.x14 = Pure.expandHighBitMask m8 →
      rb_360.x15 = oldCtrl - ((BitVec.ofNat 64 srcIdx) <<< 4) →
      rb_360.x16 = Pure.fxState key →
      rb_360.x17 = BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) targetStep) →
      Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x360)
        (ctx ∗ regsOwn rb_360 ∗
          ptsTo newCtrl .full (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)) ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
        (rehashExitPost rb0 stackExtra postRes)) :
    ∀ (remSteps curStep : Nat) (rb : MachineRegs),
      1 ≤ curStep →
      curStep + remSteps = targetStep →
      ResizeCopyRegs rb0 rb mapPtr oldCtrl newCtrl itemsBv k0 newK →
      rb.x10 = BitVec.ofNat 64 base →
      rb.x12 = BitVec.ofNat 64 remItems →
      rb.x13 = oldCtrl + BitVec.ofNat 64 base →
      rb.x14 = Pure.expandHighBitMask m8 →
      rb.x15 = oldCtrl - ((BitVec.ofNat 64 srcIdx) <<< 4) →
      rb.x16 = Pure.fxState key →
      rb.x17 = BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) (curStep - 1)) →
      rb.x18 = BitVec.ofNat 64 (8 * curStep) →
      Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x3b4)
        (ctx ∗ regsOwn rb ∗
          ptsTo newCtrl .full (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)) ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
        (rehashExitPost rb0 stackExtra postRes) := by
  intro remSteps
  induction remSteps with
  | zero =>
    intro curStep rb hcur1 hsum hregs hx10 hx12 hx13 hx14 hx15 hx16 hx17 hx18
    have hcur_eq : curStep = targetStep := by omega
    subst hcur_eq
    have hk_max : 2 ^ newK ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hnewK30
    let bs := Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)
    have hbs_len : bs.length = 2 ^ newK + 8 :=
      mirrorCtrlBytes_length (by simp [hlen]) (pow2_ge4_cases hnewK2)
    let pos := Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) curStep
    have hpos_lt : pos < 2 ^ newK := by
      unfold pos Pure.probeGroupPos
      exact Nat.mod_lt _ (by have := pow2_bounds_of_inv hnewK2 hnewK30; omega)
    have hx17_step :
        ((BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) (curStep - 1)) +
          BitVec.ofNat 64 (8 * curStep)) &&& BitVec.ofNat 64 (2 ^ newK - 1)) =
          BitVec.ofNat 64 pos := by
      have hbv := Pure.probeGroupPos_succ_bv (Pure.fxHash key) hnewK30 (step := curStep - 1) (by omega)
      rw [show curStep - 1 + 1 = curStep by omega] at hbv
      apply BitVec.eq_of_toNat_eq
      rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hrb_norm :
        rb = { rb with
          x17 := BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) (curStep - 1)),
          x18 := BitVec.ofNat 64 (8 * curStep),
          x19 := newCtrl,
          x21 := BitVec.ofNat 64 (2 ^ newK - 1) } := by
      have hx19 := hregs.x19_eq; have hx21 := hregs.x21_eq
      cases rb; simp only at hx17 hx18 hx19 hx21; subst hx17 hx18 hx19 hx21; rfl
    have hfocus := ptsTo_focus_u64 newCtrl .full bs (off := pos)
      (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
    conv => arg 3; rw [hrb_norm]
    -- `+0x3b4..+0x3bc: add x17, x17, x18; add x18, x18, #8; and x17, x17, x21`
    sym_steps 3
    conv => arg 3; rw [hx17_step, hfocus]
    -- `+0x3c0: ldr d0, [x19, x17]`
    sym_step
    conv =>
      arg 3
      rw [← sepConj_assoc
            (ptsTo (newCtrl + BitVec.ofNat 64 pos) .full (leBytes64 (Pure.leWord64 bs pos)))
            (ptsToSliceHole newCtrl .full bs pos 8),
          (ptsTo_focus_u64 newCtrl .full bs (off := pos)
            (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)).symm]
    -- `+0x3c4: cmlt v0.8b, v0.8b, #0`
    refine step_rehash_cmlt_0x3c4 hcode ?_
    -- `+0x3c8: fmov x0, d0`
    sym_step
    have hcmlt := cmlt_leWord64_mirrorCtrlBytes_eq hnewK2 hlen hpos_lt
    conv => arg 3; rw [hcmlt]
    -- `+0x3cc: cbnz x0, +0x360`
    sym_branch hcbnz
    · exact hcont _
        { unsaved :=
            { x28_eq := hregs.unsaved.x28_eq
              d8_eq := hregs.unsaved.d8_eq, d9_eq := hregs.unsaved.d9_eq
              d10_eq := hregs.unsaved.d10_eq, d11_eq := hregs.unsaved.d11_eq
              d12_eq := hregs.unsaved.d12_eq, d13_eq := hregs.unsaved.d13_eq
              d14_eq := hregs.unsaved.d14_eq, d15_eq := hregs.unsaved.d15_eq }
          sp_eq := hregs.sp_eq, x8_eq := hregs.x8_eq, x9_eq := hregs.x9_eq
          x11_eq := hregs.x11_eq, x19_eq := rfl, x21_eq := rfl
          x22_eq := hregs.x22_eq, x23_eq := hregs.x23_eq, x24_eq := hregs.x24_eq
          x25_eq := hregs.x25_eq }
        rfl hx10 hx12 hx13 hx14 hx15 hx16 rfl
    · exfalso
      obtain ⟨lane, hlane_lt, hlane_spec⟩ := hfound
      have hm_ne : groupSpecialMask accEntries pos ≠ 0#8 :=
        (Pure.packMask8_ne_zero_iff _).mpr ⟨lane, hlane_lt, hlane_spec⟩
      have hexp_ne : Pure.expandByteMask (groupSpecialMask accEntries pos) ≠ 0#64 :=
        fun hz => hm_ne ((Pure.expandByteMask_eq_zero_iff _).mp hz)
      simp only [bne_eq_false_iff_eq] at hcbnz
      exact hexp_ne hcbnz
  | succ rem' ih =>
    intro curStep rb hcur1 hsum hregs hx10 hx12 hx13 hx14 hx15 hx16 hx17 hx18
    have hk_max : 2 ^ newK ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hnewK30
    let bs := Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)
    have hbs_len : bs.length = 2 ^ newK + 8 :=
      mirrorCtrlBytes_length (by simp [hlen]) (pow2_ge4_cases hnewK2)
    let pos := Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) curStep
    have hpos_lt : pos < 2 ^ newK := by
      unfold pos Pure.probeGroupPos
      exact Nat.mod_lt _ (by have := pow2_bounds_of_inv hnewK2 hnewK30; omega)
    have hx17_step :
        ((BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) (curStep - 1)) +
          BitVec.ofNat 64 (8 * curStep)) &&& BitVec.ofNat 64 (2 ^ newK - 1)) =
          BitVec.ofNat 64 pos := by
      have hbv := Pure.probeGroupPos_succ_bv (Pure.fxHash key) hnewK30 (step := curStep - 1) (by omega)
      rw [show curStep - 1 + 1 = curStep by omega] at hbv
      apply BitVec.eq_of_toNat_eq
      rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hx18_step :
        BitVec.ofNat 64 (8 * curStep) + 8#64 = BitVec.ofNat 64 (8 * (curStep + 1)) := by
      apply BitVec.eq_of_toNat_eq
      have hc8 : (8#64 : BitVec 64).toNat = 8 := rfl
      rw [BitVec.toNat_add, hc8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hrb_norm :
        rb = { rb with
          x17 := BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) (curStep - 1)),
          x18 := BitVec.ofNat 64 (8 * curStep),
          x19 := newCtrl,
          x21 := BitVec.ofNat 64 (2 ^ newK - 1) } := by
      have hx19 := hregs.x19_eq; have hx21 := hregs.x21_eq
      cases rb; simp only at hx17 hx18 hx19 hx21; subst hx17 hx18 hx19 hx21; rfl
    have hfocus := ptsTo_focus_u64 newCtrl .full bs (off := pos)
      (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
    conv => arg 3; rw [hrb_norm]
    sym_steps 3
    conv => arg 3; rw [hx17_step, hx18_step, hfocus]
    sym_step
    conv =>
      arg 3
      rw [← sepConj_assoc
            (ptsTo (newCtrl + BitVec.ofNat 64 pos) .full (leBytes64 (Pure.leWord64 bs pos)))
            (ptsToSliceHole newCtrl .full bs pos 8),
          (ptsTo_focus_u64 newCtrl .full bs (off := pos)
            (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)).symm]
    refine step_rehash_cmlt_0x3c4 hcode ?_
    sym_step
    have hcmlt := cmlt_leWord64_mirrorCtrlBytes_eq hnewK2 hlen hpos_lt
    conv => arg 3; rw [hcmlt]
    sym_branch hcbnz
    · exfalso
      have hm_zero : groupSpecialMask accEntries pos = 0#8 :=
        (Pure.packMask8_eq_zero_iff _).mpr fun l hl => hprev curStep l (by omega) hl
      have hexp_zero : Pure.expandByteMask (groupSpecialMask accEntries pos) = 0#64 :=
        (Pure.expandByteMask_eq_zero_iff _).mpr hm_zero
      rw [hexp_zero] at hcbnz
      exact Bool.noConfusion hcbnz
    · -- `+0x3d0: b +0x3b4`
      sym_step
      exact ih (curStep + 1) _ (by omega) (by omega)
        { unsaved :=
            { x28_eq := hregs.unsaved.x28_eq
              d8_eq := hregs.unsaved.d8_eq, d9_eq := hregs.unsaved.d9_eq
              d10_eq := hregs.unsaved.d10_eq, d11_eq := hregs.unsaved.d11_eq
              d12_eq := hregs.unsaved.d12_eq, d13_eq := hregs.unsaved.d13_eq
              d14_eq := hregs.unsaved.d14_eq, d15_eq := hregs.unsaved.d15_eq }
          sp_eq := hregs.sp_eq, x8_eq := hregs.x8_eq, x9_eq := hregs.x9_eq
          x11_eq := hregs.x11_eq, x19_eq := rfl, x21_eq := rfl
          x22_eq := hregs.x22_eq, x23_eq := hregs.x23_eq, x24_eq := hregs.x24_eq
          x25_eq := hregs.x25_eq }
        hx10 hx12 hx13 hx14 hx15 hx16 rfl rfl

/-- Destination slot selection in `resize` (`+0x330..+0x378`, `+0x3b0..+0x3d0`):
    extracts `srcIdx = base + lowestSetBit8 m8`, loads `key` from `entries[srcIdx]`, hashes it,
    and probes `accEntries` to an empty slot `dstIdx < 2 ^ newK` at `+0x378` (`0x225a28`). -/
private theorem resize_select_dst_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame postRes : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (mapPtr oldCtrl newCtrl itemsBv : BitVec 64)
    (entries accEntries : List Pure.BucketEntry) (mapM mAcc : Pure.AssocMap)
    (m8 : BitVec 8) (k0 newK base remItems stackExtra : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hm8_nz : m8 ≠ 0#8)
    (hinv : ResizeScanInv k0 newK entries mapM base m8 remItems accEntries mAcc)
    (hold_ctrl_lo : 16 * 2 ^ k0 ≤ oldCtrl.toNat)
    (hnew_ctrl_va : newCtrl.toNat + (2 ^ newK + 8) ≤ 2 ^ 64)
    (hregs : ResizeCopyRegs rb0 rb mapPtr oldCtrl newCtrl itemsBv k0 newK)
    (hx10 : rb.x10 = BitVec.ofNat 64 base)
    (hx12 : rb.x12 = BitVec.ofNat 64 remItems)
    (hx13 : rb.x13 = oldCtrl + BitVec.ofNat 64 base)
    (hx14 : rb.x14 = Pure.expandHighBitMask m8)
    (hcont : ∀ (key val : BitVec 64) (dstIdx : Nat) (hdst : dstIdx < 2 ^ newK) (rb_378 : MachineRegs),
      (∃ hlt : base + Pure.lowestSetBit8 m8 < entries.length,
        entries[base + Pure.lowestSetBit8 m8]'hlt = .full key val) →
      (accEntries[dstIdx]'(by have := ResizeScanInv_acc_len hinv; omega)).isSpecial = true →
      (∃ step lane : Nat,
        step < 2 ^ newK ∧
        lane < 8 ∧
        (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) step + lane) % 2 ^ newK = dstIdx ∧
        (∀ s l : Nat, s < step → l < 8 →
          Pure.groupLaneByte accEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) s) l ≠
            Pure.TAG_EMPTY)) →
      ResizeCopyRegs rb0 rb_378 mapPtr oldCtrl newCtrl itemsBv k0 newK →
      rb_378.x10 = BitVec.ofNat 64 base →
      rb_378.x12 = BitVec.ofNat 64 remItems →
      rb_378.x13 = oldCtrl + BitVec.ofNat 64 base →
      rb_378.x14 = Pure.expandHighBitMask m8 →
      rb_378.x15 = oldCtrl - ((BitVec.ofNat 64 (base + Pure.lowestSetBit8 m8)) <<< 4) →
      rb_378.x16 = Pure.fxState key →
      rb_378.x17 = BitVec.ofNat 64 dstIdx →
      Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x378)
        (ctx ∗ regsOwn rb_378 ∗
          TableBucketsOwn oldCtrl entries ∗
          ptsTo newCtrl .full (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)) ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
        (rehashExitPost rb0 stackExtra postRes)) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x330)
      (ctx ∗ regsOwn rb ∗
        TableBucketsOwn oldCtrl entries ∗
        ptsTo newCtrl .full (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)) ∗
        StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
      (rehashExitPost rb0 stackExtra postRes) := by
  have hacc_len_inv := ResizeScanInv_acc_len hinv
  obtain ⟨hlane_m8_lt, hsrc_pow, key, val, hlt_src, hent_src, _, _⟩ :=
    ResizeScanInv_current_item hinv hm8_nz
  obtain ⟨hk2, hk29, hnewK_eq, hlen_old, _, _, _, _, _, _, _, _, _, _, _, hlen_acc, _, hacc_inv, _, _⟩ := hinv
  have hnewK3 : 3 ≤ newK := by omega
  have hnewK2 : 2 ≤ newK := by omega
  have hnewK30 : newK ≤ 30 := by omega
  have ⟨_, hk0_max⟩ := pow2_bounds_of_inv hk2 (by omega)
  have ⟨_, hnewK_max⟩ := pow2_bounds_of_inv hnewK2 hnewK30
  let newBs := Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)
  have hnewBs_len : newBs.length = 2 ^ newK + 8 :=
    mirrorCtrlBytes_length (by simp [hlen_acc]) (pow2_ge4_cases hnewK2)
  let srcIdx := base + Pure.lowestSetBit8 m8
  have hslot_focus := tableBucketsOwn_focus oldCtrl entries hlt_src
  rw [hent_src] at hslot_focus
  dsimp only [BucketSlotOwn] at hslot_focus
  have hslot_va : (bucketSlotAddr oldCtrl srcIdx).toNat + 16 ≤ 2 ^ 64 :=
    bucketSlotAddr_va_bound hsrc_pow hold_ctrl_lo (by omega)
  have hpair_split := ptsTo16_split_u64_pair (bucketSlotAddr oldCtrl srcIdx) key val hslot_va
  have hldur_sub : (oldCtrl - ((BitVec.ofNat 64 srcIdx) <<< 4)) - 16#64 =
      bucketSlotAddr oldCtrl srcIdx :=
    (slot_addr_sub_16_eq oldCtrl (idx := srcIdx) (by omega)).1
  have hx8 := hregs.x8_eq; have hx11 := hregs.x11_eq
  have hx19 := hregs.x19_eq; have hx21 := hregs.x21_eq
  have hrb_norm :
      rb = { rb with
        x8 := oldCtrl,
        x10 := BitVec.ofNat 64 base,
        x11 := Pure.FX_SEED,
        x14 := Pure.expandHighBitMask m8,
        x19 := newCtrl,
        x21 := BitVec.ofNat 64 (2 ^ newK - 1) } := by
    cases rb; simp only at hx8 hx10 hx11 hx14 hx19 hx21
    subst hx8 hx10 hx11 hx14 hx19 hx21; rfl
  have hx15_idx :
      BitVec.ofNat 64 base +
        (BitVec.ofNat 64 (countLeadingZeros (reverseBits (Pure.expandHighBitMask m8))) >>> 3) =
      BitVec.ofNat 64 srcIdx := by
    rw [reverseBits64_eq_rbit64, countLeadingZeros64_eq_clz64,
        Pure.clz64_rbit64_expandHighBitMask_shr3]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hkey_addr :
      ptsTo (bucketSlotAddr oldCtrl srcIdx) .full (leBytes64 key) =
        ptsTo ((oldCtrl - ((BitVec.ofNat 64 srcIdx) <<< 4)) - 16#64) .full (leBytes64 key) := by
    rw [hldur_sub]
  conv => arg 3; rw [hrb_norm]
  -- `+0x330..+0x33c: rbit x15, x14; clz x15, x15; add x15, x10, x15, lsr #3; sub x15, x8, x15, lsl #4`
  sym_steps 4
  conv => arg 3; rw [hx15_idx, hslot_focus, hpair_split, hkey_addr]
  -- `+0x340: ldur x16, [x15, #-0x10]`
  sym_step
  have hunfocus_slot :
      (ptsTo (bucketSlotAddr oldCtrl srcIdx) .full (leBytes64 key) ∗
        (ptsTo (bucketSlotAddr oldCtrl srcIdx + 8#64) .full (leBytes64 val) ∗
          TableBucketsHole oldCtrl entries srcIdx entries.length)) =
        TableBucketsOwn oldCtrl entries := by
    rw [← sepConj_assoc, ← hpair_split, ← hslot_focus]
  conv =>
    arg 3
    rw [← hkey_addr,
        ← sepConj_assoc (ptsTo (bucketSlotAddr oldCtrl srcIdx + 8#64) .full (leBytes64 val))
          (TableBucketsHole oldCtrl entries srcIdx entries.length),
        ← sepConj_assoc (ptsTo (bucketSlotAddr oldCtrl srcIdx) .full (leBytes64 key))
          (ptsTo (bucketSlotAddr oldCtrl srcIdx + 8#64) .full (leBytes64 val) ∗
            TableBucketsHole oldCtrl entries srcIdx entries.length),
        hunfocus_slot]
  -- `+0x344..+0x34c: mul x16, x16, x11; eor x17, x16, x16, lsr #32; and x17, x17, x21`
  sym_steps 3
  have hx17_eq :
      ((Pure.fxHash key) &&& BitVec.ofNat 64 (2 ^ newK - 1)) =
        BitVec.ofNat 64 ((Pure.fxHash key).toNat % 2 ^ newK) := by
    apply BitVec.eq_of_toNat_eq
    rw [Pure.and_bucketMask_toNat _ (by omega), BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by
      have := Nat.mod_lt (Pure.fxHash key).toNat (by omega : 0 < 2 ^ newK); omega)).symm
  have hmul_eq : key * Pure.FX_SEED = Pure.fxState key := rfl
  have heor_eq : Pure.fxState key ^^^ (Pure.fxState key >>> 32) = Pure.fxHash key := rfl
  have hacc_ne : accEntries ≠ [] := by
    intro hnil; rw [hnil] at hlen_acc; simp at hlen_acc; omega
  obtain ⟨targetStep, _hstep_le, hstep_lt, hfound, hprev⟩ :=
    Pure.SwissTableInv_first_special_group hacc_inv hacc_ne (Pure.fxHash key)
  rw [hlen_acc] at hstep_lt hfound hprev
  -- Shared continuation from `+0x360` (`0x225a10`) once group `targetStep` is reached
  have hat_360 :
      ∀ rb_360 : MachineRegs,
        ResizeCopyRegs rb0 rb_360 mapPtr oldCtrl newCtrl itemsBv k0 newK →
        rb_360.x0 = Pure.expandByteMask
          (groupSpecialMask accEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) targetStep)) →
        rb_360.x10 = BitVec.ofNat 64 base →
        rb_360.x12 = BitVec.ofNat 64 remItems →
        rb_360.x13 = oldCtrl + BitVec.ofNat 64 base →
        rb_360.x14 = Pure.expandHighBitMask m8 →
        rb_360.x15 = oldCtrl - ((BitVec.ofNat 64 srcIdx) <<< 4) →
        rb_360.x16 = Pure.fxState key →
        rb_360.x17 = BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) targetStep) →
        Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x360)
          (ctx ∗ regsOwn rb_360 ∗
            TableBucketsOwn oldCtrl entries ∗
            ptsTo newCtrl .full newBs ∗
            StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
          (rehashExitPost rb0 stackExtra postRes) := by
    intro rb_f hregs_f hx0_f hx10_f hx12_f hx13_f hx14_f hx15_f hx16_f hx17_f
    let pos := Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) targetStep
    have hpos_lt : pos < 2 ^ newK := by
      unfold pos Pure.probeGroupPos; exact Nat.mod_lt _ (by omega)
    let sm8 := groupSpecialMask accEntries pos
    obtain ⟨wLane, hwLane_lt, hwLane_spec⟩ := hfound
    have hsm8_ne : sm8 ≠ 0#8 :=
      (Pure.packMask8_ne_zero_iff _).mpr ⟨wLane, hwLane_lt, hwLane_spec⟩
    obtain ⟨hlane_lt, hlane_bit, _⟩ := Pure.lowestSetBit8_spec hsm8_ne
    let lane := Pure.lowestSetBit8 sm8
    have hlane_spec : (Pure.groupLaneByte accEntries pos lane).getLsbD 7 = true := by
      have hb : (groupSpecialMask accEntries pos).getLsbD lane = true := hlane_bit
      unfold groupSpecialMask at hb
      rw [Pure.packMask8_getLsbD _ hlane_lt] at hb
      exact hb
    let dstIdx := (pos + lane) % 2 ^ newK
    have hdst_lt : dstIdx < 2 ^ newK := Nat.mod_lt _ (by omega)
    have hrb_f :
        rb_f = { rb_f with
          x0 := Pure.expandByteMask sm8,
          x17 := BitVec.ofNat 64 pos,
          x19 := newCtrl,
          x21 := BitVec.ofNat 64 (2 ^ newK - 1) } := by
      have hx19_f := hregs_f.x19_eq; have hx21_f := hregs_f.x21_eq
      cases rb_f; simp only at hx0_f hx17_f hx19_f hx21_f
      subst hx0_f hx17_f hx19_f hx21_f; rfl
    conv => arg 3; rw [hrb_f]
    -- `+0x360..+0x36c: rbit x18, x0; clz x18, x18; add x17, x17, x18, lsr #3; and x17, x17, x21`
    sym_steps 4
    have hx17_dst :
        ((BitVec.ofNat 64 pos +
            (BitVec.ofNat 64 (countLeadingZeros (reverseBits (Pure.expandByteMask sm8))) >>> 3)) &&&
          BitVec.ofNat 64 (2 ^ newK - 1)) =
          BitVec.ofNat 64 dstIdx := by
      rw [reverseBits64_eq_rbit64, countLeadingZeros64_eq_clz64,
          Pure.clz64_rbit64_expandByteMask_shr3]
      have hp_nat : (BitVec.ofNat 64 pos).toNat = pos := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hl_nat : (BitVec.ofNat 64 lane).toNat = lane := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hadd_nat : (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane).toNat = pos + lane := by
        rw [BitVec.toNat_add, hp_nat, hl_nat]; exact Nat.mod_eq_of_lt (by omega)
      apply BitVec.eq_of_toNat_eq
      rw [Pure.and_bucketMask_toNat _ (by omega), hadd_nat, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    have hfocus_dst := ptsTo_focus_u8 newCtrl .full newBs (off := dstIdx)
      (by rw [hnewBs_len]; omega) (by rw [hnewBs_len]; omega)
    have hbyte_dst : newBs[dstIdx]'(by rw [hnewBs_len]; omega) =
        (accEntries[dstIdx]'(by omega)).ctrlByte :=
      mirrorCtrlBytes_getElem_primary hnewK2 hlen_acc hdst_lt
    rw [hbyte_dst] at hfocus_dst
    conv =>
      arg 3
      rw [hx17_dst,
          ← sepConj_assoc (TableBucketsOwn oldCtrl entries) (ptsTo newCtrl .full newBs),
          sepConj_comm (TableBucketsOwn oldCtrl entries) (ptsTo newCtrl .full newBs),
          sepConj_assoc (ptsTo newCtrl .full newBs) (TableBucketsOwn oldCtrl entries),
          hfocus_dst]
    -- `+0x370: ldrsb w18, [x19, x17]`
    sym_step
    have hunfocus_dst := (ptsTo_focus_u8 newCtrl .full newBs (off := dstIdx)
      (by rw [hnewBs_len]; omega) (by rw [hnewBs_len]; omega)).symm
    rw [hbyte_dst] at hunfocus_dst
    conv =>
      arg 3
      rw [← sepConj_assoc
            (ptsTo (newCtrl + BitVec.ofNat 64 dstIdx) .full [(accEntries[dstIdx]'(by omega)).ctrlByte])
            (ptsToSliceHole newCtrl .full newBs dstIdx 1),
          hunfocus_dst,
          ← sepConj_assoc (ptsTo newCtrl .full newBs) (TableBucketsOwn oldCtrl entries),
          sepConj_comm (ptsTo newCtrl .full newBs) (TableBucketsOwn oldCtrl entries),
          sepConj_assoc (TableBucketsOwn oldCtrl entries) (ptsTo newCtrl .full newBs)]
    -- `+0x374: tbz w18, #0x1f, +0x3d4`
    sym_branch htbz
    · -- Unreachable since `3 ≤ newK` (`8 ≤ accEntries.length`)
      exfalso
      simp only [Pure.ctrlByte_getLsbD_7] at htbz
      have hb8 : 8 ≤ accEntries.length := by
        rw [hlen_acc]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hnewK3
      have hgl := Pure.groupLaneByte_of_ge_eight (pos := pos) (lane := lane) hb8
      simp only [hlen_acc] at hgl
      rw [hgl, Pure.ctrlByte_getLsbD_7] at hlane_spec
      rw [hlane_spec] at htbz
      simp at htbz
    · simp only [Pure.ctrlByte_getLsbD_7] at htbz
      have hspec0 : (accEntries[dstIdx]'(by omega)).isSpecial = true := by
        cases h : (accEntries[dstIdx]'(by omega)).isSpecial
        · rw [h] at htbz; simp at htbz
        · rfl
      have hprev_ne :
          ∀ s l : Nat, s < targetStep → l < 8 →
            Pure.groupLaneByte accEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) s) l ≠
              Pure.TAG_EMPTY := by
        intro s l hs hl hemp
        have hf := hprev s l hs hl
        rw [hemp] at hf
        exact Bool.noConfusion hf
      exact hcont key val dstIdx hdst_lt _ ⟨hlt_src, hent_src⟩ hspec0
        ⟨targetStep, lane, hstep_lt, hlane_lt, rfl, hprev_ne⟩
        { unsaved :=
            { x28_eq := hregs_f.unsaved.x28_eq
              d8_eq := hregs_f.unsaved.d8_eq, d9_eq := hregs_f.unsaved.d9_eq
              d10_eq := hregs_f.unsaved.d10_eq, d11_eq := hregs_f.unsaved.d11_eq
              d12_eq := hregs_f.unsaved.d12_eq, d13_eq := hregs_f.unsaved.d13_eq
              d14_eq := hregs_f.unsaved.d14_eq, d15_eq := hregs_f.unsaved.d15_eq }
          sp_eq := hregs_f.sp_eq, x8_eq := hregs_f.x8_eq, x9_eq := hregs_f.x9_eq
          x11_eq := hregs_f.x11_eq, x19_eq := rfl, x21_eq := rfl
          x22_eq := hregs_f.x22_eq, x23_eq := hregs_f.x23_eq, x24_eq := hregs_f.x24_eq
          x25_eq := hregs_f.x25_eq }
        hx10_f hx12_f hx13_f hx14_f hx15_f hx16_f rfl
  -- Execute initial group `0` (`+0x350..+0x35c` / `+0x3b0`)
  let pos0 := Pure.probeGroupPos (Pure.fxHash key) (2 ^ newK) 0
  have hpos0_eq : pos0 = (Pure.fxHash key).toNat % 2 ^ newK := Pure.probeGroupPos_zero _ _
  have hpos0_lt : pos0 < 2 ^ newK := by rw [hpos0_eq]; exact Nat.mod_lt _ (by omega)
  have hfocus_p0 := ptsTo_focus_u64 newCtrl .full newBs (off := pos0)
    (by rw [hnewBs_len]; omega) (by rw [hnewBs_len]; omega)
  conv =>
    arg 3
    rw [hmul_eq, heor_eq, hx17_eq, ← hpos0_eq,
        ← sepConj_assoc (TableBucketsOwn oldCtrl entries) (ptsTo newCtrl .full newBs),
        sepConj_comm (TableBucketsOwn oldCtrl entries) (ptsTo newCtrl .full newBs),
        sepConj_assoc (ptsTo newCtrl .full newBs) (TableBucketsOwn oldCtrl entries),
        hfocus_p0]
  -- `+0x350: ldr d0, [x19, x17]`
  sym_step
  have hunfocus_p0 := (ptsTo_focus_u64 newCtrl .full newBs (off := pos0)
    (by rw [hnewBs_len]; omega) (by rw [hnewBs_len]; omega)).symm
  conv =>
    arg 3
    rw [← sepConj_assoc (ptsTo (newCtrl + BitVec.ofNat 64 pos0) .full (leBytes64 (Pure.leWord64 newBs pos0)))
          (ptsToSliceHole newCtrl .full newBs pos0 8),
        hunfocus_p0,
        ← sepConj_assoc (ptsTo newCtrl .full newBs) (TableBucketsOwn oldCtrl entries),
        sepConj_comm (ptsTo newCtrl .full newBs) (TableBucketsOwn oldCtrl entries),
        sepConj_assoc (TableBucketsOwn oldCtrl entries) (ptsTo newCtrl .full newBs)]
  -- `+0x354: cmlt v0.8b, v0.8b, #0`
  refine step_rehash_cmlt_0x354 hcode ?_
  -- `+0x358: fmov x0, d0`
  sym_step
  have hcmlt_p0 := cmlt_leWord64_mirrorCtrlBytes_eq hnewK2 hlen_acc hpos0_lt
  conv => arg 3; rw [hcmlt_p0]
  -- `+0x35c: cbz x0, +0x3b0`
  sym_branch hcbz0
  · -- `cbz` TAKEN (`1 ≤ targetStep`): `+0x3b0: mov w18, #8`
    have hstep_pos : 1 ≤ targetStep := by
      apply Classical.byContradiction
      intro h0
      have hts0 : targetStep = 0 := by omega
      subst hts0
      obtain ⟨wLane, hwLane_lt, hwLane_spec⟩ := hfound
      have hm_ne : groupSpecialMask accEntries pos0 ≠ 0#8 :=
        (Pure.packMask8_ne_zero_iff _).mpr ⟨wLane, hwLane_lt, hwLane_spec⟩
      have hexp_ne : Pure.expandByteMask (groupSpecialMask accEntries pos0) ≠ 0#64 :=
        fun hz => hm_ne ((Pure.expandByteMask_eq_zero_iff _).mp hz)
      exact hexp_ne (beq_iff_eq.mp hcbz0)
    sym_step
    conv =>
      arg 3
      rw [← sepConj_assoc (TableBucketsOwn oldCtrl entries) (ptsTo newCtrl .full newBs),
          sepConj_comm (TableBucketsOwn oldCtrl entries) (ptsTo newCtrl .full newBs),
          sepConj_assoc (ptsTo newCtrl .full newBs) (TableBucketsOwn oldCtrl entries),
          ← sepConj_assoc (TableBucketsOwn oldCtrl entries) (StackBelow (rb0.sp - 96#64) stackExtra) frame,
          sepConj_comm (TableBucketsOwn oldCtrl entries) (StackBelow (rb0.sp - 96#64) stackExtra),
          sepConj_assoc (StackBelow (rb0.sp - 96#64) stackExtra) (TableBucketsOwn oldCtrl entries) frame]
    refine resize_dst_probe_loop_ok rb0 mapPtr oldCtrl newCtrl itemsBv key accEntries m8
      k0 newK base srcIdx remItems targetStep stackExtra
      hcode hnewK2 hnewK30 hlen_acc hnew_ctrl_va hstep_lt hfound hprev
      (fun rb_360 hr_f hx0_f hx10_f hx12_f hx13_f hx14_f hx15_f hx16_f hx17_f => ?_)
      (targetStep - 1) 1 _ (Nat.le_refl 1) (by omega)
      { unsaved :=
          { x28_eq := hregs.unsaved.x28_eq
            d8_eq := hregs.unsaved.d8_eq, d9_eq := hregs.unsaved.d9_eq
            d10_eq := hregs.unsaved.d10_eq, d11_eq := hregs.unsaved.d11_eq
            d12_eq := hregs.unsaved.d12_eq, d13_eq := hregs.unsaved.d13_eq
            d14_eq := hregs.unsaved.d14_eq, d15_eq := hregs.unsaved.d15_eq }
        sp_eq := hregs.sp_eq, x8_eq := rfl, x9_eq := hregs.x9_eq
        x11_eq := rfl, x19_eq := rfl, x21_eq := rfl
        x22_eq := hregs.x22_eq, x23_eq := hregs.x23_eq, x24_eq := hregs.x24_eq
        x25_eq := hregs.x25_eq }
      rfl hx12 hx13 rfl rfl rfl rfl rfl
    conv =>
      arg 3
      rw [← sepConj_assoc (StackBelow (rb0.sp - 96#64) stackExtra) (TableBucketsOwn oldCtrl entries) frame,
          sepConj_comm (StackBelow (rb0.sp - 96#64) stackExtra) (TableBucketsOwn oldCtrl entries),
          sepConj_assoc (TableBucketsOwn oldCtrl entries) (StackBelow (rb0.sp - 96#64) stackExtra) frame,
          ← sepConj_assoc (ptsTo newCtrl .full newBs) (TableBucketsOwn oldCtrl entries),
          sepConj_comm (ptsTo newCtrl .full newBs) (TableBucketsOwn oldCtrl entries),
          sepConj_assoc (TableBucketsOwn oldCtrl entries) (ptsTo newCtrl .full newBs)]
    exact hat_360 rb_360 hr_f hx0_f hx10_f hx12_f hx13_f hx14_f hx15_f hx16_f hx17_f
  · -- `cbz` NOT taken (`targetStep = 0`): fall through to `+0x360`
    have hts0 : targetStep = 0 := by
      apply Classical.byContradiction
      intro hne0
      have hm_zero : groupSpecialMask accEntries pos0 = 0#8 :=
        (Pure.packMask8_eq_zero_iff _).mpr fun l hl => hprev 0 l (by omega) hl
      have hexp_zero : Pure.expandByteMask (groupSpecialMask accEntries pos0) = 0#64 :=
        (Pure.expandByteMask_eq_zero_iff _).mpr hm_zero
      rw [hexp_zero] at hcbz0
      exact Bool.noConfusion hcbz0
    subst hts0
    exact hat_360 _
      { unsaved :=
          { x28_eq := hregs.unsaved.x28_eq
            d8_eq := hregs.unsaved.d8_eq, d9_eq := hregs.unsaved.d9_eq
            d10_eq := hregs.unsaved.d10_eq, d11_eq := hregs.unsaved.d11_eq
            d12_eq := hregs.unsaved.d12_eq, d13_eq := hregs.unsaved.d13_eq
            d14_eq := hregs.unsaved.d14_eq, d15_eq := hregs.unsaved.d15_eq }
        sp_eq := hregs.sp_eq, x8_eq := rfl, x9_eq := hregs.x9_eq
        x11_eq := rfl, x19_eq := rfl, x21_eq := rfl
        x22_eq := hregs.x22_eq, x23_eq := hregs.x23_eq, x24_eq := hregs.x24_eq
        x25_eq := hregs.x25_eq }
      rfl rfl hx12 hx13 rfl rfl rfl rfl

/-! ## 3. `resize` Bucket-Migration Loop (`+0x314..+0x3ac`) -/

@[simp] private theorem fxState_shr57_truncate8 (key : BitVec 64) :
    (Pure.fxState key >>> 57).truncate 8 = Pure.h2Tag key := by
  rw [Pure.fxState_ushiftRight_57_eq_zeroExtend]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

@[simp] private theorem truncate8_zeroExtend64_truncate32 (x : BitVec 64) :
    ((x.truncate 32).zeroExtend 64).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/-- Single iteration of the `resize` copy loop (`+0x314..+0x3ac`, `0x2259c4..0x225a5c`):
    advances to a non-empty source group if `m8 = 0#8`, probes the destination table, copies one
    `(key, val)` bucket + control byte + mirror byte, clears the lowest bit of `m8'`, and either
    loops back to `+0x314` (`2 ≤ remItems`) or jumps to `+0x3fc` (`remItems = 1`). -/
private theorem resize_copy_one_item_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame postRes : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (mapPtr oldCtrl newCtrl itemsBv : BitVec 64)
    (entries accEntries : List Pure.BucketEntry) (mapM mAcc : Pure.AssocMap)
    (m8 : BitVec 8) (k0 newK base remItems stackExtra : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hinv : ResizeScanInv k0 newK entries mapM base m8 remItems accEntries mAcc)
    (hold_ctrl_lo : 16 * 2 ^ k0 ≤ oldCtrl.toNat)
    (hold_ctrl_va : oldCtrl.toNat + (2 ^ k0 + 8) ≤ 2 ^ 64)
    (hnew_ctrl_lo : 16 * 2 ^ newK ≤ newCtrl.toNat)
    (hnew_ctrl_va : newCtrl.toNat + (2 ^ newK + 8) ≤ 2 ^ 64)
    (hregs : ResizeCopyRegs rb0 rb mapPtr oldCtrl newCtrl itemsBv k0 newK)
    (hx10 : rb.x10 = BitVec.ofNat 64 base)
    (hx12 : rb.x12 = BitVec.ofNat 64 remItems)
    (hx13 : rb.x13 = oldCtrl + BitVec.ofNat 64 base)
    (hx14 : rb.x14 = Pure.expandHighBitMask m8)
    (hcont_done : ∀ (accEntriesFinal : List Pure.BucketEntry) (rb_3fc : MachineRegs),
      accEntriesFinal.length = 2 ^ newK →
      accEntriesFinal.countP Pure.BucketEntry.isDeleted = 0 →
      Pure.SwissTableInv accEntriesFinal (Pure.fullCapacity (2 ^ newK) - mapM.length) mapM.length →
      Pure.RefinesAssocMap accEntriesFinal mapM →
      ResizeCopyRegs rb0 rb_3fc mapPtr oldCtrl newCtrl itemsBv k0 newK →
      Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x3fc)
        (ctx ∗ regsOwn rb_3fc ∗
          TableBucketsOwn oldCtrl entries ∗
          ptsTo oldCtrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
          TableBucketsOwn newCtrl accEntriesFinal ∗
          ptsTo newCtrl .full
            (Pure.mirrorCtrlBytes (2 ^ newK) (accEntriesFinal.map Pure.BucketEntry.ctrlByte)) ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
        (rehashExitPost rb0 stackExtra postRes))
    (hcont_next : ∀ (base' : Nat) (m8'' : BitVec 8)
      (accEntries' : List Pure.BucketEntry) (mAcc' : Pure.AssocMap) (rb_next : MachineRegs),
      2 ≤ remItems →
      ResizeScanInv k0 newK entries mapM base' m8'' (remItems - 1) accEntries' mAcc' →
      ResizeCopyRegs rb0 rb_next mapPtr oldCtrl newCtrl itemsBv k0 newK →
      rb_next.x10 = BitVec.ofNat 64 base' →
      rb_next.x12 = BitVec.ofNat 64 (remItems - 1) →
      rb_next.x13 = oldCtrl + BitVec.ofNat 64 base' →
      rb_next.x14 = Pure.expandHighBitMask m8'' →
      Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x314)
        (ctx ∗ regsOwn rb_next ∗
          TableBucketsOwn oldCtrl entries ∗
          ptsTo oldCtrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
          TableBucketsOwn newCtrl accEntries' ∗
          ptsTo newCtrl .full
            (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries'.map Pure.BucketEntry.ctrlByte)) ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
        (rehashExitPost rb0 stackExtra postRes)) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x314)
      (ctx ∗ regsOwn rb ∗
        TableBucketsOwn oldCtrl entries ∗
        ptsTo oldCtrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
        TableBucketsOwn newCtrl accEntries ∗
        ptsTo newCtrl .full (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)) ∗
        StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
      (rehashExitPost rb0 stackExtra postRes) := by
  let oldBs := Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)
  let newBs := Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)
  -- Shared continuation from `+0x330` once a group `base'` with `m8' ≠ 0#8` is in hand
  have hat_330 :
      ∀ (base' : Nat) (m8' : BitVec 8) (rb_330 : MachineRegs),
        m8' ≠ 0#8 →
        ResizeScanInv k0 newK entries mapM base' m8' remItems accEntries mAcc →
        ResizeCopyRegs rb0 rb_330 mapPtr oldCtrl newCtrl itemsBv k0 newK →
        rb_330.x10 = BitVec.ofNat 64 base' →
        rb_330.x12 = BitVec.ofNat 64 remItems →
        rb_330.x13 = oldCtrl + BitVec.ofNat 64 base' →
        rb_330.x14 = Pure.expandHighBitMask m8' →
        Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x330)
          (ctx ∗ regsOwn rb_330 ∗
            TableBucketsOwn oldCtrl entries ∗
            ptsTo oldCtrl .full oldBs ∗
            TableBucketsOwn newCtrl accEntries ∗
            ptsTo newCtrl .full newBs ∗
            StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
          (rehashExitPost rb0 stackExtra postRes) := by
    intro base' m8' rb_330 hm8_nz hinv' hregs_330 hx10_330 hx12_330 hx13_330 hx14_330
    have hperm_in :
        (TableBucketsOwn oldCtrl entries ∗ ptsTo oldCtrl .full oldBs ∗
          TableBucketsOwn newCtrl accEntries ∗ ptsTo newCtrl .full newBs ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame) =
        (TableBucketsOwn oldCtrl entries ∗ ptsTo newCtrl .full newBs ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗
          (ptsTo oldCtrl .full oldBs ∗ TableBucketsOwn newCtrl accEntries ∗ frame)) := by
      ac_rfl
    conv => arg 3; rw [hperm_in]
    refine resize_select_dst_ok rb0 rb_330 mapPtr oldCtrl newCtrl itemsBv
      entries accEntries mapM mAcc m8' k0 newK base' remItems stackExtra
      hcode hm8_nz hinv' hold_ctrl_lo hnew_ctrl_va hregs_330
      hx10_330 hx12_330 hx13_330 hx14_330
      (fun key val dstIdx hdst rb_378 hent_src hspec hreach hregs_378
          hx10_378 hx12_378 hx13_378 hx14_378 hx15_378 hx16_378 hx17_378 => ?_)
    obtain ⟨hemp_dst, hacc_len', hdel_acc', hmir_new, hstep_cases⟩ :=
      ResizeScanInv_copy_step hinv' hm8_nz hent_src hdst hspec hreach
    obtain ⟨hk2, hk29, hnewK_eq, hlen_old, _, _, hfc_le, _, _, _, _, _, hrem1, _, hsum_items,
        hlen_acc, _, _, _, _⟩ := hinv'
    have hnewK2 : 2 ≤ newK := by omega
    have hnewK30 : newK ≤ 30 := by omega
    have ⟨_, hk0_max⟩ := pow2_bounds_of_inv hk2 (by omega)
    have ⟨_, hnewK_max⟩ := pow2_bounds_of_inv hnewK2 hnewK30
    have hfc_pow : Pure.fullCapacity (2 ^ k0) ≤ 2 ^ k0 := by
      unfold Pure.fullCapacity
      split
      · omega
      · split <;> omega
    have hrem_max : remItems ≤ 2 ^ 30 := by omega
    have hnewBs_len : newBs.length = 2 ^ newK + 8 :=
      mirrorCtrlBytes_length (by simp [hlen_acc]) (pow2_ge4_cases hnewK2)
    let srcIdx := base' + Pure.lowestSetBit8 m8'
    obtain ⟨hlt_src, hent_src_eq⟩ := hent_src
    have hsrc_pow : srcIdx < 2 ^ k0 := by omega
    have hdst_acc : dstIdx < accEntries.length := by omega
    have hx19_378 := hregs_378.x19_eq
    have hx21_378 := hregs_378.x21_eq
    have hrb_378 :
        rb_378 = { rb_378 with
          x12 := BitVec.ofNat 64 remItems,
          x14 := Pure.expandHighBitMask m8',
          x15 := oldCtrl - ((BitVec.ofNat 64 srcIdx) <<< 4),
          x16 := Pure.fxState key,
          x17 := BitVec.ofNat 64 dstIdx,
          x19 := newCtrl,
          x21 := BitVec.ofNat 64 (2 ^ newK - 1) } := by
      cases rb_378
      simp only at hx12_378 hx14_378 hx15_378 hx16_378 hx17_378 hx19_378 hx21_378
      subst hx12_378 hx14_378 hx15_378 hx16_378 hx17_378 hx19_378 hx21_378
      rfl
    have hubfm_eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
    have hf_dst1 := ptsTo_focus_u8 newCtrl .full newBs (off := dstIdx)
      (by rw [hnewBs_len]; omega) (by rw [hnewBs_len]; omega)
    have hperm_dst1 :
        (TableBucketsOwn oldCtrl entries ∗ ptsTo newCtrl .full newBs ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗
          (ptsTo oldCtrl .full oldBs ∗ TableBucketsOwn newCtrl accEntries ∗ frame)) =
        (ptsTo newCtrl .full newBs ∗ TableBucketsOwn oldCtrl entries ∗
          ptsTo oldCtrl .full oldBs ∗ TableBucketsOwn newCtrl accEntries ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame) := by
      ac_rfl
    conv => arg 3; rw [hrb_378, hperm_dst1, hf_dst1]
    -- `+0x378..+0x388: sub x18, x17, #8; lsr x16, x16, #57; sub x12, x12, #1; and x18, x18, x21; strb w16, [x19, x17]`
    sym_steps 5
    let newBs1 := newBs.set dstIdx (Pure.h2Tag key)
    have hnewBs1_len : newBs1.length = 2 ^ newK + 8 := by simp [newBs1, hnewBs_len]
    have hu_dst1 := ptsTo_unfocus_u8 newCtrl .full newBs (Pure.h2Tag key) (off := dstIdx)
      (by rw [hnewBs_len]; omega) (by rw [hnewBs_len]; omega)
    conv =>
      arg 3
      simp only [hubfm_eq, ↓reduceIte, truncate8_zeroExtend64_truncate32, fxState_shr57_truncate8]
      rw [← sepConj_assoc (ptsTo (newCtrl + BitVec.ofNat 64 dstIdx) .full [Pure.h2Tag key])
            (ptsToSliceHole newCtrl .full newBs dstIdx 1),
          hu_dst1]
    -- `+0x38c: add x18, x19, x18`
    sym_step
    let mOff := Pure.mirrorWriteOffset (2 ^ newK) dstIdx
    have hmOff_lt : mOff < 2 ^ newK + 8 := Pure.mirrorWriteOffset_lt hnewK30
    have hf_dst2 := ptsTo_focus_u8 newCtrl .full newBs1 (off := mOff)
      (by rw [hnewBs1_len]; omega) (by rw [hnewBs1_len]; omega)
    have hmir_addr := mirror_write_addr_eq newCtrl (idx := dstIdx) hnewK30
    conv => arg 3; rw [hf_dst2, ← hmir_addr]
    -- `+0x390: strb w16, [x18, #8]`
    sym_step
    have hu_dst2 := ptsTo_unfocus_u8 newCtrl .full newBs1 (Pure.h2Tag key) (off := mOff)
      (by rw [hnewBs1_len]; omega) (by rw [hnewBs1_len]; omega)
    let accEntries' := accEntries.set dstIdx (.full key val)
    let newBs' := Pure.mirrorCtrlBytes (2 ^ newK) (accEntries'.map Pure.BucketEntry.ctrlByte)
    conv =>
      arg 3
      simp only [hubfm_eq, ↓reduceIte, truncate8_zeroExtend64_truncate32, fxState_shr57_truncate8]
      rw [hmir_addr,
          ← sepConj_assoc (ptsTo (newCtrl + BitVec.ofNat 64 mOff) .full [Pure.h2Tag key])
            (ptsToSliceHole newCtrl .full newBs1 mOff 1),
          hu_dst2, ← hmir_new]
    -- `+0x394: sub x16, x19, x17, lsl #4`
    sym_step
    -- Focus source slot `entries[srcIdx] = .full key val` and destination slot `accEntries[dstIdx] = .empty`
    have hf_src := tableBucketsOwn_focus oldCtrl entries hlt_src
    rw [hent_src_eq] at hf_src
    dsimp only [BucketSlotOwn] at hf_src
    have hf_dst_slot := tableBucketsOwn_focus newCtrl accEntries hdst_acc
    rw [hemp_dst] at hf_dst_slot
    dsimp only [BucketSlotOwn] at hf_dst_slot
    have hsrc_slot_va : (bucketSlotAddr oldCtrl srcIdx).toNat + 16 ≤ 2 ^ 64 :=
      bucketSlotAddr_va_bound hsrc_pow hold_ctrl_lo (by omega)
    have hdst_slot_va : (bucketSlotAddr newCtrl dstIdx).toNat + 16 ≤ 2 ^ 64 :=
      bucketSlotAddr_va_bound hdst hnew_ctrl_lo (by omega)
    have hsrc_sub : (oldCtrl - ((BitVec.ofNat 64 srcIdx) <<< 4)) - 16#64 =
        bucketSlotAddr oldCtrl srcIdx :=
      (slot_addr_sub_16_eq oldCtrl (idx := srcIdx) (by omega)).1
    have hdst_sub : (newCtrl - ((BitVec.ofNat 64 dstIdx) <<< 4)) - 16#64 =
        bucketSlotAddr newCtrl dstIdx :=
      (slot_addr_sub_16_eq newCtrl (idx := dstIdx) (by omega)).1
    conv =>
      arg 3
      rw [hf_src, hf_dst_slot, ← hsrc_sub, ← hdst_sub]
    -- `+0x398..+0x3a4: ldur q0, [x15, #-0x10]; sub x15, x14, #1; and x14, x15, x14; stur q0, [x16, #-0x10]`
    sym_steps 4
    have hx12_dec : BitVec.ofNat 64 remItems - 1#64 = BitVec.ofNat 64 (remItems - 1) := by
      apply BitVec.eq_of_toNat_eq
      have h1_nat : (1#64 : BitVec 64).toNat = 1 := rfl
      have hrem_nat : (BitVec.ofNat 64 remItems).toNat = remItems := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hle1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 remItems := by
        rw [BitVec.le_def, h1_nat, hrem_nat]; exact hrem1
      rw [BitVec.toNat_sub_of_le hle1, hrem_nat, h1_nat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hu_src := (tableBucketsOwn_focus oldCtrl entries hlt_src).symm
    rw [hent_src_eq] at hu_src
    dsimp only [BucketSlotOwn] at hu_src
    have hu_dst_slot := tableBucketsOwn_unfocus newCtrl accEntries hdst_acc (.full key val)
    dsimp only [BucketSlotOwn] at hu_dst_slot
    have hperm_slots_out :
        (ptsTo (bucketSlotAddr newCtrl dstIdx) .full (leBytes64 key ++ leBytes64 val) ∗
          ptsTo (bucketSlotAddr oldCtrl srcIdx) .full (leBytes64 key ++ leBytes64 val) ∗
          ptsTo newCtrl .full newBs' ∗
          TableBucketsHole oldCtrl entries srcIdx entries.length ∗
          ptsTo oldCtrl .full oldBs ∗
          TableBucketsHole newCtrl accEntries dstIdx accEntries.length ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame) =
        ((ptsTo (bucketSlotAddr oldCtrl srcIdx) .full (leBytes64 key ++ leBytes64 val) ∗
            TableBucketsHole oldCtrl entries srcIdx entries.length) ∗
          ptsTo oldCtrl .full oldBs ∗
          (ptsTo (bucketSlotAddr newCtrl dstIdx) .full (leBytes64 key ++ leBytes64 val) ∗
            TableBucketsHole newCtrl accEntries dstIdx accEntries.length) ∗
          ptsTo newCtrl .full newBs' ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame) := by
      ac_rfl
    conv =>
      arg 3
      rw [hx12_dec, Pure.clearLowest_expandHighBitMask,
          AtomSep.Pure.leBytes128_append, hsrc_sub, hdst_sub,
          hperm_slots_out, hu_src, hu_dst_slot]
    -- `+0x3a8: cbnz x12, +0x314`
    sym_branch hcbnz12
    · -- `cbnz` TAKEN (`2 ≤ remItems`): loop back to `+0x314`
      have hge2 : 2 ≤ remItems := by
        apply Classical.byContradiction
        intro hn2
        have heq1 : remItems = 1 := by omega
        rw [heq1] at hcbnz12
        exact Bool.noConfusion hcbnz12
      exact hcont_next base' ((m8' - 1#8) &&& m8') accEntries'
        (Pure.assocInsert key val mAcc) _ hge2 (hstep_cases.2 hge2)
        { unsaved :=
            { x28_eq := hregs_378.unsaved.x28_eq
              d8_eq := hregs_378.unsaved.d8_eq, d9_eq := hregs_378.unsaved.d9_eq
              d10_eq := hregs_378.unsaved.d10_eq, d11_eq := hregs_378.unsaved.d11_eq
              d12_eq := hregs_378.unsaved.d12_eq, d13_eq := hregs_378.unsaved.d13_eq
              d14_eq := hregs_378.unsaved.d14_eq, d15_eq := hregs_378.unsaved.d15_eq }
          sp_eq := hregs_378.sp_eq, x8_eq := hregs_378.x8_eq, x9_eq := hregs_378.x9_eq
          x11_eq := hregs_378.x11_eq, x19_eq := rfl, x21_eq := rfl
          x22_eq := hregs_378.x22_eq, x23_eq := hregs_378.x23_eq
          x24_eq := hregs_378.x24_eq, x25_eq := hregs_378.x25_eq }
        hx10_378 rfl hx13_378 rfl
    · -- `cbnz` NOT taken (`remItems = 1`): `+0x3ac: b +0x3fc`
      have heq1 : remItems = 1 := by
        have hz : BitVec.ofNat 64 (remItems - 1) = 0#64 := by
          simpa only [bne_eq_false_iff_eq] using hcbnz12
        have htn := congrArg BitVec.toNat hz
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
        change remItems - 1 = 0 at htn
        omega
      sym_step
      obtain ⟨hinv_final, href_final⟩ := hstep_cases.1 heq1
      exact hcont_done accEntries' _ hacc_len' hdel_acc' hinv_final href_final
        { unsaved :=
            { x28_eq := hregs_378.unsaved.x28_eq
              d8_eq := hregs_378.unsaved.d8_eq, d9_eq := hregs_378.unsaved.d9_eq
              d10_eq := hregs_378.unsaved.d10_eq, d11_eq := hregs_378.unsaved.d11_eq
              d12_eq := hregs_378.unsaved.d12_eq, d13_eq := hregs_378.unsaved.d13_eq
              d14_eq := hregs_378.unsaved.d14_eq, d15_eq := hregs_378.unsaved.d15_eq }
          sp_eq := hregs_378.sp_eq, x8_eq := hregs_378.x8_eq, x9_eq := hregs_378.x9_eq
          x11_eq := hregs_378.x11_eq, x19_eq := rfl, x21_eq := rfl
          x22_eq := hregs_378.x22_eq, x23_eq := hregs_378.x23_eq
          x24_eq := hregs_378.x24_eq, x25_eq := hregs_378.x25_eq }
  -- Entry at `+0x314: cbnz x14, +0x330`
  have hrb_in : rb = { rb with x14 := Pure.expandHighBitMask m8 } := by
    cases rb; simp only at hx14; subst hx14; rfl
  conv => arg 3; rw [hrb_in]
  sym_branch hcbnz14
  · -- `cbnz` TAKEN (`m8 ≠ 0#8`): jump straight to `+0x330`
    have hm8_nz : m8 ≠ 0#8 := by
      intro hz; rw [hz] at hcbnz14; exact Bool.noConfusion hcbnz14
    exact hat_330 base m8 _ hm8_nz hinv
      { unsaved :=
          { x28_eq := hregs.unsaved.x28_eq
            d8_eq := hregs.unsaved.d8_eq, d9_eq := hregs.unsaved.d9_eq
            d10_eq := hregs.unsaved.d10_eq, d11_eq := hregs.unsaved.d11_eq
            d12_eq := hregs.unsaved.d12_eq, d13_eq := hregs.unsaved.d13_eq
            d14_eq := hregs.unsaved.d14_eq, d15_eq := hregs.unsaved.d15_eq }
        sp_eq := hregs.sp_eq, x8_eq := hregs.x8_eq, x9_eq := hregs.x9_eq
        x11_eq := hregs.x11_eq, x19_eq := hregs.x19_eq, x21_eq := hregs.x21_eq
        x22_eq := hregs.x22_eq, x23_eq := hregs.x23_eq, x24_eq := hregs.x24_eq
        x25_eq := hregs.x25_eq }
      hx10 hx12 hx13 rfl
  · -- `cbnz` NOT taken (`m8 = 0#8`): advance groups via `resize_group_advance_ok`
    have hm8_zero : m8 = 0#8 := by
      have hz : Pure.expandHighBitMask m8 = 0#64 := by
        simpa only [bne_eq_false_iff_eq] using hcbnz14
      exact (Pure.expandHighBitMask_eq_zero_iff _).mp hz
    subst hm8_zero
    have hperm_adv :
        (TableBucketsOwn oldCtrl entries ∗ ptsTo oldCtrl .full oldBs ∗
          TableBucketsOwn newCtrl accEntries ∗ ptsTo newCtrl .full newBs ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame) =
        (ptsTo oldCtrl .full oldBs ∗ StackBelow (rb0.sp - 96#64) stackExtra ∗
          (TableBucketsOwn oldCtrl entries ∗ TableBucketsOwn newCtrl accEntries ∗
            ptsTo newCtrl .full newBs ∗ frame)) := by
      ac_rfl
    conv => arg 3; rw [hperm_adv]
    refine resize_group_advance_ok rb0 mapPtr oldCtrl newCtrl itemsBv
      entries accEntries mapM mAcc k0 newK remItems stackExtra hcode hold_ctrl_va
      (fun base' m8' rb_330 hm8_nz hinv' hregs_330 hx10_330 hx12_330 hx13_330 hx14_330 => ?_)
      (2 ^ k0) base _ (by omega) hinv
      { unsaved :=
          { x28_eq := hregs.unsaved.x28_eq
            d8_eq := hregs.unsaved.d8_eq, d9_eq := hregs.unsaved.d9_eq
            d10_eq := hregs.unsaved.d10_eq, d11_eq := hregs.unsaved.d11_eq
            d12_eq := hregs.unsaved.d12_eq, d13_eq := hregs.unsaved.d13_eq
            d14_eq := hregs.unsaved.d14_eq, d15_eq := hregs.unsaved.d15_eq }
        sp_eq := hregs.sp_eq, x8_eq := hregs.x8_eq, x9_eq := hregs.x9_eq
        x11_eq := hregs.x11_eq, x19_eq := hregs.x19_eq, x21_eq := hregs.x21_eq
        x22_eq := hregs.x22_eq, x23_eq := hregs.x23_eq, x24_eq := hregs.x24_eq
        x25_eq := hregs.x25_eq }
      hx10 hx12 hx13
    conv => arg 3; rw [← hperm_adv]
    exact hat_330 base' m8' rb_330 hm8_nz hinv' hregs_330 hx10_330 hx12_330 hx13_330 hx14_330

/-- Full `resize` bucket-migration loop (`+0x314..+0x3ac` -> `+0x3fc`), proved by induction on
    `remMinus1` (`remItems = remMinus1 + 1`). -/
private theorem resize_copy_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame postRes : SepProp} [SepPersistent ctx]
    (rb0 : MachineRegs) (mapPtr oldCtrl newCtrl itemsBv : BitVec 64)
    (entries : List Pure.BucketEntry) (mapM : Pure.AssocMap)
    (k0 newK stackExtra : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hold_ctrl_lo : 16 * 2 ^ k0 ≤ oldCtrl.toNat)
    (hold_ctrl_va : oldCtrl.toNat + (2 ^ k0 + 8) ≤ 2 ^ 64)
    (hnew_ctrl_lo : 16 * 2 ^ newK ≤ newCtrl.toNat)
    (hnew_ctrl_va : newCtrl.toNat + (2 ^ newK + 8) ≤ 2 ^ 64)
    (hcont : ∀ (accEntriesFinal : List Pure.BucketEntry) (rb_3fc : MachineRegs),
      accEntriesFinal.length = 2 ^ newK →
      accEntriesFinal.countP Pure.BucketEntry.isDeleted = 0 →
      Pure.SwissTableInv accEntriesFinal (Pure.fullCapacity (2 ^ newK) - mapM.length) mapM.length →
      Pure.RefinesAssocMap accEntriesFinal mapM →
      ResizeCopyRegs rb0 rb_3fc mapPtr oldCtrl newCtrl itemsBv k0 newK →
      Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x3fc)
        (ctx ∗ regsOwn rb_3fc ∗
          TableBucketsOwn oldCtrl entries ∗
          ptsTo oldCtrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
          TableBucketsOwn newCtrl accEntriesFinal ∗
          ptsTo newCtrl .full
            (Pure.mirrorCtrlBytes (2 ^ newK) (accEntriesFinal.map Pure.BucketEntry.ctrlByte)) ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
        (rehashExitPost rb0 stackExtra postRes)) :
    ∀ (remMinus1 base : Nat) (m8 : BitVec 8)
      (accEntries : List Pure.BucketEntry) (mAcc : Pure.AssocMap) (rb : MachineRegs),
      ResizeScanInv k0 newK entries mapM base m8 (remMinus1 + 1) accEntries mAcc →
      ResizeCopyRegs rb0 rb mapPtr oldCtrl newCtrl itemsBv k0 newK →
      rb.x10 = BitVec.ofNat 64 base →
      rb.x12 = BitVec.ofNat 64 (remMinus1 + 1) →
      rb.x13 = oldCtrl + BitVec.ofNat 64 base →
      rb.x14 = Pure.expandHighBitMask m8 →
      Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x314)
        (ctx ∗ regsOwn rb ∗
          TableBucketsOwn oldCtrl entries ∗
          ptsTo oldCtrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
          TableBucketsOwn newCtrl accEntries ∗
          ptsTo newCtrl .full
            (Pure.mirrorCtrlBytes (2 ^ newK) (accEntries.map Pure.BucketEntry.ctrlByte)) ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
        (rehashExitPost rb0 stackExtra postRes) := by
  intro remMinus1
  induction remMinus1 with
  | zero =>
    intro base m8 accEntries mAcc rb hinv hregs hx10 hx12 hx13 hx14
    exact resize_copy_one_item_ok rb0 rb mapPtr oldCtrl newCtrl itemsBv
      entries accEntries mapM mAcc m8 k0 newK base 1 stackExtra
      hcode hinv hold_ctrl_lo hold_ctrl_va hnew_ctrl_lo hnew_ctrl_va
      hregs hx10 hx12 hx13 hx14 hcont
      (fun _ _ _ _ _ hge2 => False.elim (by omega))
  | succ rem' ih =>
    intro base m8 accEntries mAcc rb hinv hregs hx10 hx12 hx13 hx14
    exact resize_copy_one_item_ok rb0 rb mapPtr oldCtrl newCtrl itemsBv
      entries accEntries mapM mAcc m8 k0 newK base (rem' + 2) stackExtra
      hcode hinv hold_ctrl_lo hold_ctrl_va hnew_ctrl_lo hnew_ctrl_va
      hregs hx10 hx12 hx13 hx14 hcont
      (fun base' m8'' accEntries' mAcc' rb_next _ hinv' hregs' hx10' hx12' hx13' hx14' =>
        ih base' m8'' accEntries' mAcc' rb_next hinv' hregs' hx10' hx12' hx13' hx14')

/-! ## 4. `resize` Header Commit, Old-Table Deallocation, & Entry (`+0x278..+0x424`) -/

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rustAllocTablePoolSpec_frameX16 rustAllocTablePoolSpec_frameX30
  freeTablePoolSpec_frameX16 freeTablePoolSpec_frameX30
  MuslRust.memsetUninitSpec_frameX16 MuslRust.memsetUninitSpec_frameX30

theorem fullCapacity_pow2_lt_u64 {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    Pure.fullCapacity (2 ^ k) < 2 ^ 64 := by
  have ⟨_, _⟩ := pow2_bounds_of_inv hk2 hk30
  unfold Pure.fullCapacity
  split
  · omega
  · split <;> omega

private theorem entails_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q :=
  h ▸ Entails.rfl

private theorem reaches_elim_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} (φ : Prop) (R' : SepProp) {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (heq : R = (⌜φ⌝ ∗ R'))
    (hcont : φ → Reaches onExit pc (ctx ∗ regsOwn rb ∗ R') post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  rw [heq]
  have hpull : (ctx ∗ regsOwn rb ∗ (⌜φ⌝ ∗ R')) = (⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ R')) := by ac_rfl
  rw [hpull]
  apply Reaches.assert_pure (sepConj_elim_left _ _)
  intro hφ
  exact Reaches.mono_pre (sepConj_elim_right _ _) (hcont hφ)

/-- Packages the newly initialized/migrated `2^newK` backing table and updated `RawMapHdr` into
    `reserveRehashOneSpec.post`. -/
private theorem resize_post_entails
    (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (rb0 : MachineRegs) (mapPtr newPtr k oldItems : BitVec 64)
    (entries entries₁ : List Pure.BucketEntry) (mapM : CliMap)
    (newK netBudget liveUsed : Nat) (sc : Bool)
    (mallocStackNeed freeStackNeed : Nat)
    (hmap_ne : mapPtr ≠ 0#64)
    (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hitems_len : oldItems.toNat = mapM.length)
    (hnewK2 : 2 ≤ newK) (hnewK30 : newK ≤ 30)
    (hptr_ne : newPtr ≠ 0#64)
    (hptr_al : newPtr.toNat % 16 = 0)
    (hptr_uva : newPtr.toNat + Pure.tableAllocBytes (2 ^ newK) ≤ USER_VA_LIMIT)
    (hptr_u64 : newPtr.toNat + Pure.tableAllocBytes (2 ^ newK) ≤ 2 ^ 64)
    (hlen₁ : entries₁.length = 2 ^ newK)
    (hdel₁ : entries₁.countP Pure.BucketEntry.isDeleted = 0)
    (hroom₁ : mapM.length < Pure.fullCapacity (2 ^ newK))
    (hbud_post : liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget)
    (hinv₁ : Pure.SwissTableInv entries₁ (Pure.fullCapacity (2 ^ newK) - mapM.length) mapM.length)
    (href₁ : Pure.RefinesAssocMap entries₁ mapM) :
    let h₁ : RawMapHdr :=
      { ctrl := newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)
        bucketMask := BitVec.ofNat 64 (2 ^ newK - 1)
        growthLeft := BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK) - mapM.length)
        items := oldItems }
    (rawMapHdrOwn mapPtr .full h₁ ∗
      block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
      TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) entries₁ ∗
      ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
        (Pure.mirrorCtrlBytes (2 ^ newK) (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
      pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
        (liveTableCount entries₁) sc) ⊢
      (reserveRehashOneSpec pool block mapPtr k entries mapM netBudget liveUsed sc
        mallocStackNeed freeStackNeed).post rb0 rb0 := by
  intro h₁
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hnewK2 hnewK30
  have hfc_lt : Pure.fullCapacity (2 ^ newK) < 2 ^ 64 := fullCapacity_pow2_lt_u64 hnewK2 hnewK30
  have hent₁_ne : entries₁ ≠ [] := by
    intro hnil; rw [hnil] at hlen₁; simp at hlen₁; omega
  have hent₁_nemp : entries₁.isEmpty = false := by
    cases entries₁ with
    | nil => exact False.elim (hent₁_ne rfl)
    | cons _ _ => rfl
  have hgl_nat : h₁.growthLeft.toNat = Pure.fullCapacity (2 ^ newK) - mapM.length := by
    dsimp only [h₁]
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hgl_pos : 0 < h₁.growthLeft.toNat := by omega
  have hinv₁' : Pure.SwissTableInv entries₁ h₁.growthLeft.toNat h₁.items.toNat := by
    rw [hgl_nat]; dsimp only [h₁]; rw [hitems_len]; exact hinv₁
  have h16_nat : (BitVec.ofNat 64 (16 * 2 ^ newK)).toNat = 16 * 2 ^ newK := by
    rw [BitVec.toNat_ofNat]
    unfold Pure.tableAllocBytes at hptr_u64
    exact Nat.mod_eq_of_lt (by omega)
  have hctrl_nat :
      (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)).toNat = newPtr.toNat + 16 * 2 ^ newK := by
    rw [BitVec.toNat_add, h16_nat]
    unfold Pure.tableAllocBytes at hptr_u64
    exact Nat.mod_eq_of_lt (by omega)
  have halloc_base :
      (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) - BitVec.ofNat 64 (16 * entries₁.length) =
        newPtr := by
    rw [hlen₁]
    apply BitVec.eq_of_toNat_eq
    have hle :
        BitVec.ofNat 64 (16 * 2 ^ newK) ≤ newPtr + BitVec.ofNat 64 (16 * 2 ^ newK) := by
      rw [BitVec.le_def, hctrl_nat, h16_nat]; omega
    rw [BitVec.toNat_sub_of_le hle, hctrl_nat, h16_nat]
    omega
  have hback :
      (block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
        TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) entries₁ ∗
        ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
          (Pure.mirrorCtrlBytes (2 ^ newK) (entries₁.map Pure.BucketEntry.ctrlByte))) ⊢
        TableBackingOwn block h₁ entries₁ := by
    unfold TableBackingOwn
    rw [hent₁_nemp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [h₁]
    rw [halloc_base, hlen₁]
    have hpure_back :
        BitVec.ofNat 64 (2 ^ newK - 1) = BitVec.ofNat 64 (2 ^ newK - 1) ∧
        BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK) - mapM.length) =
          BitVec.ofNat 64 (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK) - mapM.length)).toNat ∧
        oldItems = BitVec.ofNat 64 oldItems.toNat ∧
        newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)).toNat = newPtr.toNat + 16 * 2 ^ newK ∧
        newPtr.toNat + Pure.tableAllocBytes (2 ^ newK) ≤ USER_VA_LIMIT ∧
        newPtr.toNat + Pure.tableAllocBytes (2 ^ newK) ≤ 2 ^ 64 :=
      ⟨rfl,
        ((BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)).symm,
        ((BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)).symm,
        hptr_ne, hptr_al, hctrl_nat, hptr_uva, hptr_u64⟩
    exact pure_sepConj_intro_left hpure_back Entails.rfl
  dsimp only [reserveRehashOneSpec]
  refine Entails.trans ?_
    (sepExists_intro (Φ := fun e' =>
      ∃ₛ h' : RawMapHdr,
        ⌜e' ≠ [] ∧
          0 < h'.growthLeft.toNat ∧
          e'.countP Pure.BucketEntry.isDeleted = 0 ∧
          liveUsed - liveTableCost entries + liveTableCost e' ≤ netBudget ∧
          mapPtr ≠ 0#64 ∧
          mapPtr.toNat % 8 = 0 ∧
          mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          Pure.SwissTableInv e' h'.growthLeft.toNat h'.items.toNat ∧
          Pure.RefinesAssocMap e' mapM⌝ ∗
        rawMapHdrOwn mapPtr .full h' ∗
        TableBackingOwn block h' e' ∗
        pool netBudget (liveUsed - liveTableCost entries + liveTableCost e')
          (liveTableCount e') sc) entries₁)
  refine Entails.trans ?_
    (sepExists_intro (Φ := fun h' : RawMapHdr =>
      ⌜entries₁ ≠ [] ∧
        0 < h'.growthLeft.toNat ∧
        entries₁.countP Pure.BucketEntry.isDeleted = 0 ∧
        liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget ∧
        mapPtr ≠ 0#64 ∧
        mapPtr.toNat % 8 = 0 ∧
        mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
        Pure.SwissTableInv entries₁ h'.growthLeft.toNat h'.items.toNat ∧
        Pure.RefinesAssocMap entries₁ mapM⌝ ∗
      rawMapHdrOwn mapPtr .full h' ∗
      TableBackingOwn block h' entries₁ ∗
      pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
        (liveTableCount entries₁) sc) h₁)
  refine pure_sepConj_intro_left
    ⟨hent₁_ne, hgl_pos, hdel₁, hbud_post, hmap_ne, hmap_al, hmap_bnd, hinv₁', href₁⟩ ?_
  have hgroup :
      (rawMapHdrOwn mapPtr .full h₁ ∗
        block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
        TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) entries₁ ∗
        ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
          (Pure.mirrorCtrlBytes (2 ^ newK) (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
        pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
          (liveTableCount entries₁) sc) =
      (rawMapHdrOwn mapPtr .full h₁ ∗
        (block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
          TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) entries₁ ∗
          ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
            (Pure.mirrorCtrlBytes (2 ^ newK) (entries₁.map Pure.BucketEntry.ctrlByte))) ∗
        pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
          (liveTableCount entries₁) sc) := by ac_rfl
  rw [hgroup]
  exact sepConj_mono_right _ (sepConj_mono_left _ hback)

/-- Header commit and old-table reclamation (`+0x3fc..+0x424` -> `+0x224` -> `rehash_epilogue_ok`),
    shared by all `resize` paths (`entries = []`, `mapM = []`, and `mapM ≠ []`). -/
private theorem resize_finish_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rb0 rb : MachineRegs) (mapPtr newPtr k : BitVec 64) (h : RawMapHdr)
    (entries entries₁ : List Pure.BucketEntry) (mapM : CliMap)
    (newK netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 96 + (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ≤ rb0.sp.toNat)
    (hmap_ne : mapPtr ≠ 0#64)
    (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hinv_old : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href_old : Pure.RefinesAssocMap entries mapM)
    (hbud_old : liveTableCost entries ≤ liveUsed)
    (hnewK2 : 2 ≤ newK) (hnewK30 : newK ≤ 30)
    (hbud_new : liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)) ≤ netBudget)
    (hptr_ne : newPtr ≠ 0#64)
    (hptr_al : newPtr.toNat % 16 = 0)
    (hptr_uva : newPtr.toNat + Pure.tableAllocBytes (2 ^ newK) ≤ USER_VA_LIMIT)
    (hptr_u64 : newPtr.toNat + Pure.tableAllocBytes (2 ^ newK) ≤ 2 ^ 64)
    (hlen₁ : entries₁.length = 2 ^ newK)
    (hdel₁ : entries₁.countP Pure.BucketEntry.isDeleted = 0)
    (hroom₁ : mapM.length < Pure.fullCapacity (2 ^ newK))
    (hinv₁ : Pure.SwissTableInv entries₁ (Pure.fullCapacity (2 ^ newK) - mapM.length) mapM.length)
    (href₁ : Pure.RefinesAssocMap entries₁ mapM)
    (hunsaved : RehashUnsavedPreserved rb0 rb)
    (hsp : rb.sp = rb0.sp - 96#64)
    (hx8 : rb.x8 = h.ctrl)
    (hx9 : rb.x9 = mapPtr)
    (hx19 : rb.x19 = newPtr + BitVec.ofNat 64 (16 * 2 ^ newK))
    (hx21 : rb.x21 = BitVec.ofNat 64 (2 ^ newK - 1))
    (hx22 : rb.x22 = BitVec.ofNat 64 mapM.length)
    (hx23 : rb.x23 = h.bucketMask)
    (hx24 : rb.x24 = h.bucketMask + 1#64)
    (hx25 : rb.x25 = BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK))) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x3fc)
      (ctx ∗ regsOwn rb ∗
        rehashSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        rawMapHdrOwn mapPtr .full h ∗
        TableBackingOwn m.Block h entries ∗
        m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
        TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) entries₁ ∗
        ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
          (Pure.mirrorCtrlBytes (2 ^ newK) (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
        ta.Pool netBudget (liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)))
          (liveTableCount entries + 1) sc)
      (rehashExitPost rb0 (96 + Nat.max m.mallocStackNeed m.freeStackNeed)
        ((reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
            m.mallocStackNeed m.freeStackNeed).post rb0 rb0)) := by
  have _hven_dealloc := hpl_app.ven_rehash_dealloc
  have ⟨_hb4, _⟩ := pow2_bounds_of_inv hnewK2 hnewK30
  have hfc_lt : Pure.fullCapacity (2 ^ newK) < 2 ^ 64 := fullCapacity_pow2_lt_u64 hnewK2 hnewK30
  have hitems_len : h.items.toNat = mapM.length :=
    Pure.SwissTableInv_items_eq_length hinv_old href_old
  have hgl_sub :
      rb.x25 - rb.x22 = BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK) - mapM.length) := by
    rw [hx25, hx22]
    apply BitVec.eq_of_toNat_eq
    have h25_nat : (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK))).toNat =
        Pure.fullCapacity (2 ^ newK) := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hfc_lt
    have h22_nat : (BitVec.ofNat 64 mapM.length).toNat = mapM.length := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hle : BitVec.ofNat 64 mapM.length ≤ BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK)) := by
      rw [BitVec.le_def, h22_nat, h25_nat]; omega
    rw [BitVec.toNat_sub_of_le hle, h25_nat, h22_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
  have hent₁_nemp : entries₁.isEmpty = false := by
    cases hlist : entries₁ with
    | nil => rw [hlist] at hlen₁; simp at hlen₁; omega
    | cons _ _ => rfl
  have hcost₁ : liveTableCost entries₁ = Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)) := by
    simp [liveTableCost, hent₁_nemp, hlen₁]
  have hcnt₁ : liveTableCount entries₁ = 1 := by
    simp [liveTableCount, hent₁_nemp]
  let h₁ : RawMapHdr :=
    { ctrl := newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)
      bucketMask := BitVec.ofNat 64 (2 ^ newK - 1)
      growthLeft := BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK) - mapM.length)
      items := h.items }
  have hhdr_pre :
      rawMapHdrOwn mapPtr .full h =
        (ptsTo mapPtr .full (leBytes64 h.ctrl ++ leBytes64 h.bucketMask) ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
          ptsToU64 (mapPtr + 24#64) .full h.items) := by
    unfold rawMapHdrOwn ptsToU64
    rw [← sepConj_assoc, ← ptsTo16_split_u64_pair mapPtr h.ctrl h.bucketMask (by omega)]
  -- Step `+0x3fc..+0x404`: `sub x10, x25, x22; stp x19, x21, [x9]; str x10, [x9, #0x10]`
  conv => arg 3; rw [hhdr_pre]
  sym_steps 3
  rw [hx19, hx21, hgl_sub]
  by_cases hempty : entries.isEmpty
  · -- Unallocated old table (`entries = []`): `cbz x23, +0x224` taken!
    have hent_nil : entries = [] := List.isEmpty_iff.mp hempty
    subst hent_nil
    have hback_nil :
        TableBackingOwn m.Block h [] =
          (⌜([] : List Pure.BucketEntry) = [] ∧
              h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧ h.items = 0#64 ∧
              h.ctrl ≠ 0#64 ∧ h.ctrl.toNat % 8 = 0 ∧ h.ctrl.toNat + 8 ≤ 2 ^ 64⌝ ∗
            ptsTo h.ctrl .discarded (List.replicate 8 Pure.TAG_EMPTY)) := by
      unfold TableBackingOwn
      simp only [List.isEmpty_nil, ↓reduceIte]
    refine reaches_elim_pure
      (([] : List Pure.BucketEntry) = [] ∧
        h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧ h.items = 0#64 ∧
        h.ctrl ≠ 0#64 ∧ h.ctrl.toNat % 8 = 0 ∧ h.ctrl.toNat + 8 ≤ 2 ^ 64)
      (ptsTo (mapPtr + 16#64) .full
          (leBytes64 (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK) - mapM.length))) ∗
        ptsTo mapPtr .full
          (leBytes64 (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) ++
            leBytes64 (BitVec.ofNat 64 (2 ^ newK - 1))) ∗
        rehashSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        ptsToU64 (mapPtr + 24#64) .full h.items ∗
        ptsTo h.ctrl .discarded (List.replicate 8 Pure.TAG_EMPTY) ∗
        m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
        TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) entries₁ ∗
        ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
          (Pure.mirrorCtrlBytes (2 ^ newK) (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
        ta.Pool netBudget (liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)))
          (liveTableCount ([] : List Pure.BucketEntry) + 1) sc)
      (by rw [hback_nil]; ac_rfl) ?_
    rintro ⟨_, hmask0, _⟩
    sym_branch hcbz
    · -- Taken -> `+0x224` (`0x2258d4`)
      have hcost0 : liveTableCost ([] : List Pure.BucketEntry) = 0 := rfl
      have hcnt0 : liveTableCount ([] : List Pure.BucketEntry) = 0 := rfl
      have hbud_post :
          liveUsed - liveTableCost ([] : List Pure.BucketEntry) + liveTableCost entries₁ ≤
            netBudget := by
        rw [hcost0, hcost₁, Nat.sub_zero]; exact hbud_new
      have hpost_ent :=
        resize_post_entails ta.Pool m.Block rb0 mapPtr newPtr k h.items [] entries₁ mapM
          newK netBudget liveUsed sc m.mallocStackNeed m.freeStackNeed
          hmap_ne hmap_al hmap_bnd hitems_len hnewK2 hnewK30
          hptr_ne hptr_al hptr_uva hptr_u64 hlen₁ hdel₁ hroom₁ hbud_post hinv₁ href₁
      refine reaches_frame_regs
        (rehash_epilogue_ok rb0 _ (96 + Nat.max m.mallocStackNeed m.freeStackNeed)
          hcode hsp_al hsp_bnd hsp
          { x28_eq := hunsaved.x28_eq
            d8_eq := hunsaved.d8_eq, d9_eq := hunsaved.d9_eq
            d10_eq := hunsaved.d10_eq, d11_eq := hunsaved.d11_eq
            d12_eq := hunsaved.d12_eq, d13_eq := hunsaved.d13_eq
            d14_eq := hunsaved.d14_eq, d15_eq := hunsaved.d15_eq }) ?_
      have hpool_eq :
          ta.Pool netBudget (liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)))
              (liveTableCount ([] : List Pure.BucketEntry) + 1) sc =
            ta.Pool netBudget
              (liveUsed - liveTableCost ([] : List Pure.BucketEntry) + liveTableCost entries₁)
              (liveTableCount entries₁) sc := by
        rw [hcost0, hcnt0, hcost₁, hcnt₁, Nat.sub_zero, Nat.zero_add]
      rw [hpool_eq]
      have hreassoc :
          (ptsTo (mapPtr + 16#64) .full
              (leBytes64 (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK) - mapM.length))) ∗
            ptsTo mapPtr .full
              (leBytes64 (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) ++
                leBytes64 (BitVec.ofNat 64 (2 ^ newK - 1))) ∗
            rehashSavedStackOwn rb0 ∗
            StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
            ptsToU64 (mapPtr + 24#64) .full h.items ∗
            ptsTo h.ctrl .discarded (List.replicate 8 Pure.TAG_EMPTY) ∗
            m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
            TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) entries₁ ∗
            ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
              (Pure.mirrorCtrlBytes (2 ^ newK) (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
            ta.Pool netBudget
              (liveUsed - liveTableCost ([] : List Pure.BucketEntry) + liveTableCost entries₁)
              (liveTableCount entries₁) sc) =
          (rehashSavedStackOwn rb0 ∗
            StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
            ptsTo h.ctrl .discarded (List.replicate 8 Pure.TAG_EMPTY) ∗
            (rawMapHdrOwn mapPtr .full h₁ ∗
              m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
              TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) entries₁ ∗
              ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
                (Pure.mirrorCtrlBytes (2 ^ newK) (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
              ta.Pool netBudget
                (liveUsed - liveTableCost ([] : List Pure.BucketEntry) + liveTableCost entries₁)
                (liveTableCount entries₁) sc)) := by
        unfold rawMapHdrOwn ptsToU64
        dsimp only [h₁]
        rw [ptsTo16_split_u64_pair mapPtr (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK))
              (BitVec.ofNat 64 (2 ^ newK - 1)) (by omega)]
        ac_rfl
      rw [hreassoc]
      exact sepConj_mono_right _
        (sepConj_mono_right _
          (Entails.trans (sepConj_elim_right _ _) hpost_ent))
    · exfalso
      rw [hx23, hmask0] at hcbz
      exact Bool.noConfusion hcbz
  · -- Allocated old table (`entries ≠ []`): `cbz x23, +0x224` not taken, deallocate old table!
    have hent_nemp : entries.isEmpty = false := Bool.eq_false_iff.mpr hempty
    have hent_ne : entries ≠ [] := fun hnil => by simp [hnil] at hent_nemp
    rcases hinv_old with ⟨rfl, _, _⟩ | ⟨k0, hk0_2, hk0_30, hlen0, _, _, _, _⟩
    · exact False.elim (hent_ne rfl)
    have ⟨hb0_4, hb0_30⟩ := pow2_bounds_of_inv hk0_2 hk0_30
    have hback_alloc :
        TableBackingOwn m.Block h entries =
          (⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
              h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
              h.items = BitVec.ofNat 64 h.items.toNat ∧
              h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0) ≠ 0#64 ∧
              (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat % 16 = 0 ∧
              h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + 16 * 2 ^ k0 ∧
              (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤
                USER_VA_LIMIT ∧
              (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤
                2 ^ 64⌝ ∗
            m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
            TableBucketsOwn h.ctrl entries ∗
            ptsTo h.ctrl .full
              (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte))) := by
      unfold TableBackingOwn
      rw [hent_nemp]
      simp only [Bool.false_eq_true, ↓reduceIte, hlen0]
    refine reaches_elim_pure
      (h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
        h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
        h.items = BitVec.ofNat 64 h.items.toNat ∧
        h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0) ≠ 0#64 ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat % 16 = 0 ∧
        h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + 16 * 2 ^ k0 ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤
          USER_VA_LIMIT ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤
          2 ^ 64)
      (ptsTo (mapPtr + 16#64) .full
          (leBytes64 (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK) - mapM.length))) ∗
        ptsTo mapPtr .full
          (leBytes64 (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) ++
            leBytes64 (BitVec.ofNat 64 (2 ^ newK - 1))) ∗
        rehashSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        ptsToU64 (mapPtr + 24#64) .full h.items ∗
        m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
        TableBucketsOwn h.ctrl entries ∗
        ptsTo h.ctrl .full
          (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
        m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
        TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) entries₁ ∗
        ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
          (Pure.mirrorCtrlBytes (2 ^ newK) (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
        ta.Pool netBudget (liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)))
          (liveTableCount entries + 1) sc)
      (by rw [hback_alloc]; ac_rfl) ?_
    rintro ⟨hmask_old, _, _, hold_ne, _, hold_ctrl_nat, _, hold_u64⟩
    have hmask_nz : h.bucketMask ≠ 0#64 := by
      rw [hmask_old]
      intro hz
      have hnat := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
      simp at hnat; omega
    sym_branch hcbz
    · exfalso
      rw [hx23] at hcbz
      exact hmask_nz (beq_iff_eq.mp hcbz)
    · -- Step `+0x40c..+0x41c` (`lsl x9, x24, #4; mov w2, #8; add x10, x23, x9; sub x0, x8, x9; add x1, x10, #9`)
      sym_steps 5
      have hx24_eq : rb.x24 = BitVec.ofNat 64 (2 ^ k0) := by
        rw [hx24, hmask_old]
        apply BitVec.eq_of_toNat_eq
        have hm_nat : (BitVec.ofNat 64 (2 ^ k0 - 1)).toNat = 2 ^ k0 - 1 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have h1_nat : (1#64 : BitVec 64).toNat = 1 := rfl
        have hb_nat : (BitVec.ofNat 64 (2 ^ k0)).toNat = 2 ^ k0 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [BitVec.toNat_add, hm_nat, h1_nat, hb_nat]
        have hsum : 2 ^ k0 - 1 + 1 = 2 ^ k0 := by omega
        rw [hsum, Nat.mod_eq_of_lt (by omega)]
      have hlsl4_old : rb.x24 <<< 4 = BitVec.ofNat 64 (16 * 2 ^ k0) := by
        rw [hx24_eq]
        apply BitVec.eq_of_toNat_eq
        have hb_nat : (BitVec.ofNat 64 (2 ^ k0)).toNat = 2 ^ k0 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have h16_nat : (BitVec.ofNat 64 (16 * 2 ^ k0)).toNat = 16 * 2 ^ k0 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [BitVec.toNat_shiftLeft, hb_nat, Nat.shiftLeft_eq, h16_nat]
        have hmul : 2 ^ k0 * 2 ^ 4 = 16 * 2 ^ k0 := by omega
        rw [hmul, Nat.mod_eq_of_lt (by omega)]
      have hx0_old : rb.x8 - (rb.x24 <<< 4) = h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0) := by
        rw [hx8, hlsl4_old]
      have hcb_len :
          (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)).length =
            entries.length + 8 := by
        rw [hlen0]
        exact mirrorCtrlBytes_length (by simp [hlen0]) (pow2_ge4_cases hk0_2)
      have htable_uninit :
          (TableBucketsOwn h.ctrl entries ∗
            ptsTo h.ctrl .full
              (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte))) ⊢
            |==> ptsToUninit (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0))
              (Pure.tableAllocBytes (2 ^ k0)) := by
        have hu :=
          allocatedTableRaw_to_uninit h.ctrl entries
            (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte))
            (by omega)
            (by unfold Pure.tableAllocBytes at hold_u64 ⊢; omega)
            hcb_len
        simpa only [hlen0] using hu
      have hcost_old : liveTableCost entries = Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ k0)) := by
        simp [liveTableCost, hent_nemp, hlen0]
      have hcnt_old : liveTableCount entries = 1 := by
        simp [liveTableCount, hent_nemp]
      have hreq_old : IsSwissTableReq (Pure.tableAllocBytes (2 ^ k0)) := ⟨k0, hk0_2, hk0_30, rfl⟩
      have hsp1_al : rb.sp.toNat % 16 = 0 := by
        rw [hsp]
        have hle96 : (96#64 : BitVec 64) ≤ rb0.sp := by
          rw [BitVec.le_def]; change 96 ≤ rb0.sp.toNat; omega
        rw [BitVec.toNat_sub_of_le hle96]
        change (rb0.sp.toNat - 96) % 16 = 0
        omega
      refine reaches_bupd_frame_regs
        (F := StackBelow rb.sp (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
          rehashSavedStackOwn rb0 ∗
          rawMapHdrOwn mapPtr .full h₁ ∗
          m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
          m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
          TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) entries₁ ∗
          ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
            (Pure.mirrorCtrlBytes (2 ^ newK) (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
          ta.Pool netBudget (liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK))) 2 sc)
        (A := TableBucketsOwn h.ctrl entries ∗
          ptsTo h.ctrl .full
            (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)))
        (B := ptsToUninit (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)))
        (R' := StackBelow rb.sp (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
          ptsToUninit (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
          m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
          ta.Pool netBudget (liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK))) 2 sc ∗
          rehashSavedStackOwn rb0 ∗
          rawMapHdrOwn mapPtr .full h₁ ∗
          m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
          TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) entries₁ ∗
          ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
            (Pure.mirrorCtrlBytes (2 ^ newK) (entries₁.map Pure.BucketEntry.ctrlByte)))
        ?_ ?_ htable_uninit ?_
      · -- Continuation after view shift: call `__rust_dealloc` at `+0x420`!
        have hcost_old_le :
            Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ k0)) ≤
              liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)) := by
          have : Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ k0)) ≤ liveUsed :=
            hcost_old ▸ hbud_old
          omega
        have hpre_dealloc :
            rb.x8 - (rb.x24 <<< 4) = h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0) ∧
            h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0) ≠ 0#64 ∧
            IsSwissTableReq (Pure.tableAllocBytes (2 ^ k0)) ∧
            1 ≤ 2 ∧
            Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ k0)) ≤
              liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)) ∧
            liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)) ≤ netBudget :=
          ⟨hx0_old, hold_ne, hreq_old, by decide, hcost_old_le, hbud_new⟩
        have _hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
        have hdealloc :=
          rust_dealloc_table_ok m ta (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0))
            (Pure.tableAllocBytes (2 ^ k0)) netBudget
            (liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK))) 2 sc
            hpl_rs hpl_app hshim_dealloc hrdl_dealloc hm_ctx
        sym_call hdealloc
        -- Step `+0x424: b +0x224` (`0x225ad4`)
        sym_steps 1
        have hlu_eq :
            (liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK))) -
                Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ k0)) =
              liveUsed - liveTableCost entries + liveTableCost entries₁ := by
          rw [hcost_old, hcost₁]
          have : Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ k0)) ≤ liveUsed :=
            hcost_old ▸ hbud_old
          omega
        have hbud_post :
            liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget := by
          rw [← hlu_eq]; omega
        have hpost_ent :=
          resize_post_entails ta.Pool m.Block rb0 mapPtr newPtr k h.items entries entries₁ mapM
            newK netBudget liveUsed sc m.mallocStackNeed m.freeStackNeed
            hmap_ne hmap_al hmap_bnd hitems_len hnewK2 hnewK30
            hptr_ne hptr_al hptr_uva hptr_u64 hlen₁ hdel₁ hroom₁ hbud_post hinv₁ href₁
        refine reaches_frame_regs
          (rehash_epilogue_ok rb0 _ (96 + Nat.max m.mallocStackNeed m.freeStackNeed)
            hcode hsp_al hsp_bnd hsp
            { x28_eq := hunsaved.x28_eq
              d8_eq := hcs.d8_eq.trans hunsaved.d8_eq
              d9_eq := hcs.d9_eq.trans hunsaved.d9_eq
              d10_eq := hcs.d10_eq.trans hunsaved.d10_eq
              d11_eq := hcs.d11_eq.trans hunsaved.d11_eq
              d12_eq := hcs.d12_eq.trans hunsaved.d12_eq
              d13_eq := hcs.d13_eq.trans hunsaved.d13_eq
              d14_eq := hcs.d14_eq.trans hunsaved.d14_eq
              d15_eq := hcs.d15_eq.trans hunsaved.d15_eq }) ?_
        have hpool_eq :
            ta.Pool netBudget
                ((liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK))) -
                  Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ k0)))
                (2 - 1) sc =
              ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
                (liveTableCount entries₁) sc := by
          rw [hlu_eq, hcnt₁]
        have hsb_eq :
            StackBelow rb.sp (96 + Nat.max m.mallocStackNeed m.freeStackNeed) =
              StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) := by
          rw [hsp]
        rw [hpool_eq, hsb_eq]
        have hreassoc :
            (StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
              ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
                (liveTableCount entries₁) sc ∗
              rehashSavedStackOwn rb0 ∗
              rawMapHdrOwn mapPtr .full h₁ ∗
              m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
              TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) entries₁ ∗
              ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
                (Pure.mirrorCtrlBytes (2 ^ newK) (entries₁.map Pure.BucketEntry.ctrlByte))) =
            (rehashSavedStackOwn rb0 ∗
              StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
              (rawMapHdrOwn mapPtr .full h₁ ∗
                m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
                TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) entries₁ ∗
                ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
                  (Pure.mirrorCtrlBytes (2 ^ newK) (entries₁.map Pure.BucketEntry.ctrlByte)) ∗
                ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
                  (liveTableCount entries₁) sc)) := by ac_rfl
        rw [hreassoc]
        exact sepConj_mono_right _ (sepConj_mono_right _ hpost_ent)
      · -- `hpull : R ⊢ F ∗ A`
        refine entails_of_eq ?_
        rw [hcnt_old, ← hsp]
        unfold rawMapHdrOwn ptsToU64
        dsimp only [h₁]
        rw [ptsTo16_split_u64_pair mapPtr (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK))
              (BitVec.ofNat 64 (2 ^ newK - 1)) (by omega)]
        ac_rfl
      · -- `hpush : F ∗ B ⊢ R'`
        exact entails_of_eq (by ac_rfl)

private theorem rehashUnsaved_of_x28_simd {rb0 rbX rbS rb2 : MachineRegs}
    (hx : RehashUnsavedPreserved rb0 rbX)
    (hs : RehashUnsavedPreserved rb0 rbS)
    (hx28 : rb2.x28 = rbX.x28 := by rfl)
    (hsimd : rb2.simd = rbS.simd := by rfl) :
    RehashUnsavedPreserved rb0 rb2 where
  x28_eq := hx28.trans hx.x28_eq
  d8_eq := by rw [hsimd]; exact hs.d8_eq
  d9_eq := by rw [hsimd]; exact hs.d9_eq
  d10_eq := by rw [hsimd]; exact hs.d10_eq
  d11_eq := by rw [hsimd]; exact hs.d11_eq
  d12_eq := by rw [hsimd]; exact hs.d12_eq
  d13_eq := by rw [hsimd]; exact hs.d13_eq
  d14_eq := by rw [hsimd]; exact hs.d14_eq
  d15_eq := by rw [hsimd]; exact hs.d15_eq

/-- `resize` allocation, `memset`, and empty/non-empty bucket-migration entry (`+0x278..+0x310` ->
    `+0x3fc` or `resize_copy_loop_ok` -> `+0x3fc`), finishing via `resize_finish_ok`. -/
theorem resize_entry_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rb0 rb : MachineRegs) (mapPtr k : BitVec 64) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) (mapM : CliMap)
    (newK netBudget liveUsed : Nat) (sc : Bool)
    (hpl_rs : RustStdPlacement pl) (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hshim_noalloc : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hshim_alloc : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl)
    (hrdl_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hshim_dealloc : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl)
    (hrdl_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm_ctx : ctx ⊢ m.Ctx)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx MuslRust.memsetUninitSpec)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 96 + (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ≤ rb0.sp.toNat)
    (hmap_ne : mapPtr ≠ 0#64)
    (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hinv_old : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href_old : Pure.RefinesAssocMap entries mapM)
    (hbud_old : liveTableCost entries ≤ liveUsed)
    (hnewK2 : 2 ≤ newK) (hnewK30 : newK ≤ 30)
    (hshape :
      (entries = [] ∧ newK = 2) ∨
        (∃ k0 : Nat, 2 ≤ k0 ∧ k0 ≤ 29 ∧ newK = k0 + 1 ∧ entries.length = 2 ^ k0))
    (hbud_new : liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)) ≤ netBudget)
    (hunsaved : RehashUnsavedPreserved rb0 rb)
    (hsp : rb.sp = rb0.sp - 96#64)
    (hx0 : rb.x0 = mapPtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 mapM.length)
    (hx23 : rb.x23 = h.bucketMask)
    (hx24 : rb.x24 = h.bucketMask + 1#64)
    (hx25 : rb.x25 = BitVec.ofNat 64 (2 ^ newK)) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x278)
      (ctx ∗ regsOwn rb ∗
        rehashSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        rawMapHdrOwn mapPtr .full h ∗
        TableBackingOwn m.Block h entries ∗
        ta.Pool netBudget liveUsed (liveTableCount entries) sc)
      (rehashExitPost rb0 (96 + Nat.max m.mallocStackNeed m.freeStackNeed)
        ((reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
            m.mallocStackNeed m.freeStackNeed).post rb0 rb0)) := by
  have _hven_shim := hpl_app.ven_rehash_shim
  have _hven_alloc := hpl_app.ven_rehash_alloc
  have _hven_memset := hpl_app.ven_rehash_memset
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hnewK2 hnewK30
  have hitems_len : h.items.toNat = mapM.length :=
    Pure.SwissTableInv_items_eq_length hinv_old href_old
  have hroom₁ : mapM.length < Pure.fullCapacity (2 ^ newK) := by
    rcases hshape with ⟨rfl, rfl⟩ | ⟨k0, hk0_2, hk0_29, rfl, hlen0⟩
    · obtain ⟨_, hitems0⟩ := Pure.SwissTableInv_of_nil hinv_old
      have : mapM.length = 0 := by omega
      rw [this]; decide
    · have hfc_gt := fullCapacity_double_gt hk0_2 hk0_29
      rcases hinv_old with ⟨rfl, _⟩ | ⟨k0', _, _, hlen0', _, hcap0, _⟩
      · simp at hlen0; omega
      · have hpow_eq : 2 ^ k0' = 2 ^ k0 := by rw [← hlen0', hlen0]
        rw [hpow_eq] at hcap0
        omega
  have hx25_nat : rb.x25.toNat = 2 ^ newK := by
    rw [hx25, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hlsl4_nat : (rb.x25 <<< 4).toNat = 16 * 2 ^ newK := by
    rw [BitVec.toNat_shiftLeft, hx25_nat, Nat.shiftLeft_eq]
    change (2 ^ newK * 2 ^ 4) % 2 ^ 64 = 16 * 2 ^ newK
    omega
  have hlsl4_eq : rb.x25 <<< 4 = BitVec.ofNat 64 (16 * 2 ^ newK) := by
    apply BitVec.eq_of_toNat_eq
    rw [hlsl4_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd8_nat : (rb.x25 + 8#64).toNat = 2 ^ newK + 8 := by
    rw [BitVec.toNat_add, hx25_nat]
    change (2 ^ newK + 8) % 2 ^ 64 = 2 ^ newK + 8
    exact Nat.mod_eq_of_lt (by omega)
  have hreq_nat : ((rb.x25 + 8#64) + (rb.x25 <<< 4)).toNat = Pure.tableAllocBytes (2 ^ newK) := by
    rw [BitVec.toNat_add, hadd8_nat, hlsl4_nat]
    unfold Pure.tableAllocBytes
    change (2 ^ newK + 8 + 16 * 2 ^ newK) % 2 ^ 64 = 17 * 2 ^ newK + 8
    omega
  have hsp1_al : rb.sp.toNat % 16 = 0 := by
    rw [hsp]
    have hle96 : (96#64 : BitVec 64) ≤ rb0.sp := by
      rw [BitVec.le_def]; change 96 ≤ rb0.sp.toNat; omega
    rw [BitVec.toNat_sub_of_le hle96]
    change (rb0.sp.toNat - 96) % 16 = 0
    omega
  conv =>
    arg 3
    rw [show StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) =
      StackBelow rb.sp (96 + Nat.max m.mallocStackNeed m.freeStackNeed) by rw [hsp]]
  -- `+0x278..+0x280`: `lsl x26, x25, #4; add x20, x25, #8; adds x19, x20, x26`
  have hite_dec : ∀ (a b : BitVec 64), (if decide True = true then a else b) = a :=
    fun _ _ => rfl
  have hubfm_t : (BitfieldOp.UBFM == BitfieldOp.UBFM && true) = true := rfl
  have hubfm_eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  sym_steps 3
  try (conv => arg 3; rw [hite_dec])
  try (conv => arg 3; rw [hubfm_t])
  try (conv => arg 3; rw [hubfm_eq])
  try (conv => arg 3; simp only [↓reduceIte])
  -- `+0x284`: `b.hs +0x3f0` (untaken)
  sym_branch hcarry
  · exfalso
    simp [hadd8_nat, hlsl4_nat] at hcarry
    omega
  · -- `+0x288..+0x28c`: `mov x8, #0x7ffffffffffffff8; cmp x19, x8`
    sym_steps 2
    -- `+0x290`: `b.hi +0x3f0` (untaken)
    sym_branch hhi
    · exfalso
      simp [BitVec.lt_def, hreq_nat, Pure.tableAllocBytes] at hhi
      omega
    · -- `+0x294..+0x298`: `mov w21, w3; mov x27, x0`
      sym_steps 2
      -- `+0x29c`: `bl __rust_no_alloc_shim_is_unstable_v2`
      have hnoalloc := rust_no_alloc_shim_in_ctx (onExit := onExit) hpl_app hshim_noalloc
      sym_call hnoalloc
      have huns_0 : RehashUnsavedPreserved rb0 rb_ret :=
        rehashUnsaved_trans (rehashUnsaved_of_x28_simd hunsaved hunsaved)
          (rehashUnsaved_of_calleeSaved hcs)
      -- `+0x2a0..+0x2a4`: `mov x0, x19; mov w1, #8`
      sym_steps 2
      have hlt_cnt : liveTableCount entries < 2 := by
        unfold liveTableCount; split <;> omega
      have hreq_ok : IsSwissTableReq ((rb.x25 + 8#64) + (rb.x25 <<< 4)).toNat := by
        rw [hreq_nat]; exact ⟨newK, hnewK2, hnewK30, rfl⟩
      have hbud_req :
          liveUsed + Pure.tableAllocCost ((rb.x25 + 8#64) + (rb.x25 <<< 4)).toNat ≤ netBudget := by
        rw [hreq_nat]; exact hbud_new
      have hw8_align :
          (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 := by decide
      have hpre_alloc :
          IsSwissTableReq ((rb.x25 + 8#64) + (rb.x25 <<< 4)).toNat ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 ∧
          liveTableCount entries < 2 ∧
          liveUsed + Pure.tableAllocCost ((rb.x25 + 8#64) + (rb.x25 <<< 4)).toNat ≤ netBudget :=
        ⟨hreq_ok, hw8_align, hlt_cnt, hbud_req⟩
      -- `+0x2a8`: `bl __rust_alloc`
      have halloc := rust_alloc_table_ok m ta netBudget liveUsed (liveTableCount entries) sc
        hpl_rs hpl_app hshim_alloc hrdl_alloc hm_ctx
      sym_call halloc
      let newPtr := rb_ret.x0
      have huns_1 : RehashUnsavedPreserved rb0 rb_ret :=
        rehashUnsaved_trans (rehashUnsaved_of_x28_simd hunsaved huns_0)
          (rehashUnsaved_of_calleeSaved hcs)
      apply Reaches.assert_pure
        (φ := newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + ((rb.x25 + 8#64) + (rb.x25 <<< 4)).toNat ≤ USER_VA_LIMIT ∧
          newPtr.toNat + ((rb.x25 + 8#64) + (rb.x25 <<< 4)).toNat ≤ 2 ^ 64)
        (by sep_frame)
      rintro ⟨hptr_ne, hptr_al, hptr_uva, hptr_u64⟩
      rw [hreq_nat] at hptr_uva hptr_u64 ⊢
      -- `+0x2ac`: `cbz x0, +0x428` (untaken)
      sym_branch hcbz_ptr
      · exfalso
        exact hptr_ne (beq_iff_eq.mp hcbz_ptr)
      · have hctrl_nat :
            (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)).toNat = newPtr.toNat + 16 * 2 ^ newK := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          unfold Pure.tableAllocBytes at hptr_u64
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmemset_bnd :
            (newPtr + (rb.x25 <<< 4)).toNat + (rb.x25 + 8#64).toNat ≤ 2 ^ 64 := by
          rw [hlsl4_eq, hctrl_nat, hadd8_nat]
          unfold Pure.tableAllocBytes at hptr_u64
          omega
        conv =>
          arg 3
          rw [split_fresh_table_uninit newPtr (2 ^ newK) hptr_u64,
              ← hlsl4_eq, ← hadd8_nat]
        -- `+0x2b0..+0x2d4`: compute `newCtrl`, `newMask`, `memset` args, and `newFullCap`
        sym_steps 10
        -- `+0x2d8`: `bl memset`
        sym_call hmemset
        have huns_2 : RehashUnsavedPreserved rb0 rb_ret :=
          rehashUnsaved_trans (rehashUnsaved_of_x28_simd hunsaved huns_1)
            (rehashUnsaved_of_calleeSaved hcs)
        have hff8 :
            BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 255#64)) =
              Pure.TAG_EMPTY := rfl
        have hmir_empty :
            List.replicate (2 ^ newK + 8) Pure.TAG_EMPTY =
              Pure.mirrorCtrlBytes (2 ^ newK)
                ((List.replicate (2 ^ newK) Pure.BucketEntry.empty).map
                  Pure.BucketEntry.ctrlByte) := by
          simpa [List.length_replicate] using replicate_tagEmpty_eq_mirrorCtrlBytes hnewK2
        have hsub1_new : rb.x25 - 1#64 = BitVec.ofNat 64 (2 ^ newK - 1) := by
          rw [hx25]
          apply BitVec.eq_of_toNat_eq
          have hb_nat : (BitVec.ofNat 64 (2 ^ newK)).toNat = 2 ^ newK := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have h1_nat : (1#64 : BitVec 64).toNat = 1 := rfl
          have hle1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 (2 ^ newK) := by
            rw [BitVec.le_def, h1_nat, hb_nat]; omega
          rw [BitVec.toNat_sub_of_le hle1, hb_nat, h1_nat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]
        have hfc_csel_dec :
            (if decide (rb.x25 < 9#64) then rb.x25 - 1#64
             else (((rb.x25 >>> 3) <<< 3) - (rb.x25 >>> 3))) =
              BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK)) := by
          have hfull := hw_fullCapacity_pow2 hnewK2 hnewK30
          dsimp only at hfull
          have hcc : ConditionHolds .CC (subPState (BitVec.ofNat 64 (2 ^ newK)) 9#64) =
              decide (BitVec.ofNat 64 (2 ^ newK) < 9#64) := by simp
          rw [hcc] at hfull
          rw [hx25]
          exact hfull
        have hfc_csel_cc :
            (if ConditionHolds .CC (subPState rb.x25 9#64) then rb.x25 - 1#64
             else (((rb.x25 >>> 3) <<< 3) - (rb.x25 >>> 3))) =
              BitVec.ofNat 64 (Pure.fullCapacity (2 ^ newK)) := by
          rw [hx25]
          exact hw_fullCapacity_pow2 hnewK2 hnewK30
        try (conv => arg 3; rw [hite_dec])
        try (conv => arg 3; rw [hubfm_t])
        try (conv => arg 3; rw [hubfm_eq])
        try (conv => arg 3; simp only [↓reduceIte])
        try (conv => arg 3; rw [hfc_csel_dec])
        try (conv => arg 3; rw [hfc_csel_cc])
        conv =>
          arg 3
          rw [hlsl4_eq, hadd8_nat, hff8, hmir_empty, hsub1_new, hx0]
        -- `+0x2dc..+0x2e0`: `ldr x8, [x27]; mov x9, x27`
        conv => arg 3; unfold rawMapHdrOwn ptsToU64
        sym_steps 2
        -- `+0x2e4`: `cbz x22, +0x3fc`
        sym_branch hitems_cbz
        · -- `cbz` TAKEN (`mapM = []`): jump directly to `resize_finish_ok` at `+0x3fc`!
          have hlen_map0 : mapM.length = 0 := by
            have hz : BitVec.ofNat 64 mapM.length = 0#64 := hx22 ▸ beq_iff_eq.mp hitems_cbz
            have hnat := congrArg BitVec.toNat hz
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
            exact hnat
          have hmap_nil : mapM = [] := List.eq_nil_of_length_eq_zero hlen_map0
          subst hmap_nil
          let emptyNew := List.replicate (2 ^ newK) Pure.BucketEntry.empty
          have hdel0 : emptyNew.countP Pure.BucketEntry.isDeleted = 0 := by
            simp [emptyNew, List.countP_replicate, Pure.BucketEntry.isDeleted]
          have hinv_emp :
              Pure.SwissTableInv emptyNew
                (Pure.fullCapacity (2 ^ newK) - ([] : CliMap).length) ([] : CliMap).length := by
            simpa [emptyNew] using swissTableInv_replicate_empty hnewK2 hnewK30
          have href_emp : Pure.RefinesAssocMap emptyNew [] :=
            refinesAssocMap_replicate_empty (2 ^ newK)
          refine reaches_frame_regs
            (resize_finish_ok m ta rb0 _ mapPtr newPtr k h entries emptyNew []
              newK netBudget liveUsed sc hpl_rs hpl_app hcode hshim_dealloc hrdl_dealloc hm_ctx
              hsp_al hsp_bnd hmap_ne hmap_al hmap_bnd hinv_old href_old hbud_old
              hnewK2 hnewK30 hbud_new hptr_ne hptr_al hptr_uva hptr_u64
              List.length_replicate hdel0 hroom₁ hinv_emp href_emp
              (rehashUnsaved_of_x28_simd hunsaved huns_2)
              hsp rfl rfl rfl rfl hx22 hx23 hx24 rfl) ?_
          rw [hsp]
          unfold rawMapHdrOwn ptsToU64
          sep_frame
        · -- `cbz` NOT TAKEN (`1 ≤ mapM.length`): migrate buckets via `resize_copy_loop_ok`!
          have hpos_len : 1 ≤ mapM.length := by
            by_cases hz : mapM.length = 0
            · exfalso
              rw [hx22, hz] at hitems_cbz
              exact Bool.noConfusion hitems_cbz
            · omega
          rcases hshape with ⟨rfl, _⟩ | ⟨k0, hk0_2, hk0_29, hnewK_eq, hlen0⟩
          · obtain ⟨_, hitems0⟩ := Pure.SwissTableInv_of_nil hinv_old
            omega
          have ⟨hb0_4, hb0_30⟩ := pow2_bounds_of_inv hk0_2 (by omega)
          have hent_nemp : entries.isEmpty = false := by
            cases hlist : entries with
            | nil => rw [hlist] at hlen0; simp at hlen0; omega
            | cons _ _ => rfl
          have hback_alloc :
              TableBackingOwn m.Block h entries =
                (⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
                    h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
                    h.items = BitVec.ofNat 64 h.items.toNat ∧
                    h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0) ≠ 0#64 ∧
                    (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat % 16 = 0 ∧
                    h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + 16 * 2 ^ k0 ∧
                    (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤
                      USER_VA_LIMIT ∧
                    (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤
                      2 ^ 64⌝ ∗
                  m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
                  TableBucketsOwn h.ctrl entries ∗
                  ptsTo h.ctrl .full
                    (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte))) := by
            unfold TableBackingOwn
            rw [hent_nemp]
            simp only [Bool.false_eq_true, ↓reduceIte, hlen0]
          -- Drop call-return pure facts and extract `TableBackingOwn` pure facts cleanly
          refine reaches_frame_regs
            (R2 :=
              ptsTo h.ctrl .full
                (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
              TableBucketsOwn h.ctrl entries ∗
              TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK))
                (List.replicate (2 ^ newK) Pure.BucketEntry.empty) ∗
              ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
                (Pure.mirrorCtrlBytes (2 ^ newK)
                  ((List.replicate (2 ^ newK) Pure.BucketEntry.empty).map
                    Pure.BucketEntry.ctrlByte)) ∗
              StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
              rehashSavedStackOwn rb0 ∗
              rawMapHdrOwn mapPtr .full h ∗
              (⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
                  h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
                  h.items = BitVec.ofNat 64 h.items.toNat ∧
                  h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0) ≠ 0#64 ∧
                  (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat % 16 = 0 ∧
                  h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + 16 * 2 ^ k0 ∧
                  (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤
                    USER_VA_LIMIT ∧
                  (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤
                    2 ^ 64⌝ ∗
                m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0))) ∗
              m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
              ta.Pool netBudget
                (liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)))
                (liveTableCount entries + 1) sc)
            ?_
            (by rw [hback_alloc, hsp]; unfold rawMapHdrOwn ptsToU64; sep_frame)
          refine reaches_elim_pure
            (h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
              h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
              h.items = BitVec.ofNat 64 h.items.toNat ∧
              h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0) ≠ 0#64 ∧
              (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat % 16 = 0 ∧
              h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + 16 * 2 ^ k0 ∧
              (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤
                USER_VA_LIMIT ∧
              (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤
                2 ^ 64)
            (ptsTo h.ctrl .full
                (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
              TableBucketsOwn h.ctrl entries ∗
              TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK))
                (List.replicate (2 ^ newK) Pure.BucketEntry.empty) ∗
              ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
                (Pure.mirrorCtrlBytes (2 ^ newK)
                  ((List.replicate (2 ^ newK) Pure.BucketEntry.empty).map
                    Pure.BucketEntry.ctrlByte)) ∗
              StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
              (rehashSavedStackOwn rb0 ∗
                rawMapHdrOwn mapPtr .full h ∗
                m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
                m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
                ta.Pool netBudget
                  (liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)))
                  (liveTableCount entries + 1) sc))
            (by ac_rfl) ?_
          intro hpure_old
          have ⟨hmask_old, _, _, _, _, hold_ctrl_nat, _, hold_u64⟩ := hpure_old
          have holdBs_len :
              (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)).length =
                2 ^ k0 + 8 :=
            mirrorCtrlBytes_length (by simp [hlen0]) (pow2_ge4_cases hk0_2)
          have hold_ctrl_va : h.ctrl.toNat + (2 ^ k0 + 8) ≤ 2 ^ 64 := by
            unfold Pure.tableAllocBytes at hold_u64; omega
          have hfocus0 :
              ptsTo h.ctrl .full
                  (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) =
                (ptsTo h.ctrl .full
                    (leBytes64
                      (Pure.leWord64
                        (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) 0)) ∗
                  ptsToSliceHole h.ctrl .full
                    (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) 0 8) := by
            have hf :=
              ptsTo_focus_u64 h.ctrl .full
                (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) (off := 0)
                (by rw [holdBs_len]; omega) (by rw [holdBs_len]; omega)
            simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hf
          conv => arg 3; rw [hfocus0]
          -- `+0x2e8..+0x2f8`: `ldr d0, [x8]; mov x11, #0xa95; mov x10, xzr; movk x11, ...; mov x13, x8`
          sym_steps 5
          conv =>
            arg 3
            rw [← sepConj_assoc
                  (ptsTo h.ctrl .full
                    (leBytes64
                      (Pure.leWord64
                        (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) 0)))
                  (ptsToSliceHole h.ctrl .full
                    (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) 0 8),
                ← hfocus0]
          -- `+0x2fc`: `cmge v0.8b, v0.8b, #0`
          refine step_rehash_cmge_0x2fc hcode ?_
          -- `+0x300..+0x310`: finish `FX_SEED`, `fmov x12, d0`, `and x14, x12, #0x8080...`, `mov x12, x22`
          sym_steps 5
          have hmask0_eq := cmge_leWord64_mirrorCtrlBytes_eq hk0_2 hlen0 (pos := 0) (by omega)
          have hinit_inv :
              ResizeScanInv k0 newK entries mapM 0 (groupFullMask entries 0)
                ((mapM.length - 1) + 1)
                (List.replicate (2 ^ newK) Pure.BucketEntry.empty) [] := by
            have hrem_eq : (mapM.length - 1) + 1 = mapM.length := by omega
            rw [hnewK_eq, hrem_eq]
            exact ResizeScanInv_of_init hk0_2 hk0_29 hlen0 hinv_old href_old hpos_len
          have hx24_pow : rb.x24 = BitVec.ofNat 64 (2 ^ k0) := by
            rw [hx24, hmask_old]
            apply BitVec.eq_of_toNat_eq
            have hm_nat : (BitVec.ofNat 64 (2 ^ k0 - 1)).toNat = 2 ^ k0 - 1 := by
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have h1_nat : (1#64 : BitVec 64).toNat = 1 := rfl
            have hb_nat : (BitVec.ofNat 64 (2 ^ k0)).toNat = 2 ^ k0 := by
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            rw [BitVec.toNat_add, hm_nat, h1_nat, hb_nat]
            have hsum : 2 ^ k0 - 1 + 1 = 2 ^ k0 := by omega
            rw [hsum, Nat.mod_eq_of_lt (by omega)]
          have hperm_loop :
              (ptsTo h.ctrl .full
                  (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
                TableBucketsOwn h.ctrl entries ∗
                TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK))
                  (List.replicate (2 ^ newK) Pure.BucketEntry.empty) ∗
                ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
                  (Pure.mirrorCtrlBytes (2 ^ newK)
                    ((List.replicate (2 ^ newK) Pure.BucketEntry.empty).map
                      Pure.BucketEntry.ctrlByte)) ∗
                StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
                (rehashSavedStackOwn rb0 ∗
                  rawMapHdrOwn mapPtr .full h ∗
                  m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
                  m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
                  ta.Pool netBudget
                    (liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)))
                    (liveTableCount entries + 1) sc)) =
              (TableBucketsOwn h.ctrl entries ∗
                ptsTo h.ctrl .full
                  (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
                TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK))
                  (List.replicate (2 ^ newK) Pure.BucketEntry.empty) ∗
                ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
                  (Pure.mirrorCtrlBytes (2 ^ newK)
                    ((List.replicate (2 ^ newK) Pure.BucketEntry.empty).map
                      Pure.BucketEntry.ctrlByte)) ∗
                StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
                (rehashSavedStackOwn rb0 ∗
                  rawMapHdrOwn mapPtr .full h ∗
                  m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
                  m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
                  ta.Pool netBudget
                    (liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)))
                    (liveTableCount entries + 1) sc)) := by ac_rfl
          conv => arg 3; rw [hperm_loop]
          refine resize_copy_loop_ok rb0 mapPtr h.ctrl
            (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) (BitVec.ofNat 64 mapM.length)
            entries mapM k0 newK (96 + Nat.max m.mallocStackNeed m.freeStackNeed)
            hcode (by omega) hold_ctrl_va
            (by rw [hctrl_nat]; omega)
            (by rw [hctrl_nat]; unfold Pure.tableAllocBytes at hptr_u64; omega)
            ?_ (mapM.length - 1) 0 (groupFullMask entries 0)
            (List.replicate (2 ^ newK) Pure.BucketEntry.empty) [] _
            hinit_inv
            { unsaved :=
                { x28_eq := hunsaved.x28_eq
                  d8_eq := huns_2.d8_eq, d9_eq := huns_2.d9_eq
                  d10_eq := huns_2.d10_eq, d11_eq := huns_2.d11_eq
                  d12_eq := huns_2.d12_eq, d13_eq := huns_2.d13_eq
                  d14_eq := huns_2.d14_eq, d15_eq := huns_2.d15_eq }
              sp_eq := hsp
              x8_eq := rfl
              x9_eq := rfl
              x11_eq := rfl
              x19_eq := rfl
              x21_eq := rfl
              x22_eq := hx22
              x23_eq := hx23.trans hmask_old
              x24_eq := hx24_pow
              x25_eq := rfl }
            rfl
            (by dsimp only; rw [hx22]; congr 1; omega)
            (by simp)
            (by
              dsimp only
              rw [show (9259542123273814144#64 : BitVec 64) = Pure.BITMASK_MASK from rfl]
              exact hmask0_eq)
          -- Continuation at `+0x3fc`: repackage `TableBackingOwn m.Block h entries` -> `resize_finish_ok`!
          intro accEntriesFinal rb_3fc hlen₁ hdel₁ hinv₁ href₁ hregs_3fc
          refine reaches_frame_regs
            (resize_finish_ok m ta rb0 rb_3fc mapPtr newPtr k h entries accEntriesFinal mapM
              newK netBudget liveUsed sc hpl_rs hpl_app hcode hshim_dealloc hrdl_dealloc hm_ctx
              hsp_al hsp_bnd hmap_ne hmap_al hmap_bnd hinv_old href_old hbud_old
              hnewK2 hnewK30 hbud_new hptr_ne hptr_al hptr_uva hptr_u64
              hlen₁ hdel₁ hroom₁ hinv₁ href₁
              hregs_3fc.unsaved hregs_3fc.sp_eq hregs_3fc.x8_eq hregs_3fc.x9_eq
              hregs_3fc.x19_eq hregs_3fc.x21_eq hregs_3fc.x22_eq
              (hregs_3fc.x23_eq.trans hmask_old.symm)
              (by rw [hregs_3fc.x24_eq, ← hx24_pow, hx24])
              hregs_3fc.x25_eq) ?_
          have hrepack :
              (m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
                TableBucketsOwn h.ctrl entries ∗
                ptsTo h.ctrl .full
                  (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte))) ⊢
                TableBackingOwn m.Block h entries := by
            rw [hback_alloc]
            exact pure_sepConj_intro_left hpure_old Entails.rfl
          have hgroup_3fc :
              (TableBucketsOwn h.ctrl entries ∗
                ptsTo h.ctrl .full
                  (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte)) ∗
                TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) accEntriesFinal ∗
                ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
                  (Pure.mirrorCtrlBytes (2 ^ newK) (accEntriesFinal.map Pure.BucketEntry.ctrlByte)) ∗
                StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
                (rehashSavedStackOwn rb0 ∗
                  rawMapHdrOwn mapPtr .full h ∗
                  m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
                  m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
                  ta.Pool netBudget
                    (liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)))
                    (liveTableCount entries + 1) sc)) =
              (rehashSavedStackOwn rb0 ∗
                StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
                rawMapHdrOwn mapPtr .full h ∗
                ((m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
                  TableBucketsOwn h.ctrl entries ∗
                  ptsTo h.ctrl .full
                    (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte))) ∗
                  (m.Block newPtr (Pure.tableAllocBytes (2 ^ newK)) ∗
                    TableBucketsOwn (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) accEntriesFinal ∗
                    ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
                      (Pure.mirrorCtrlBytes (2 ^ newK)
                        (accEntriesFinal.map Pure.BucketEntry.ctrlByte)) ∗
                    ta.Pool netBudget
                      (liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ newK)))
                      (liveTableCount entries + 1) sc))) := by ac_rfl
          rw [hgroup_3fc]
          exact sepConj_mono_right _
            (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_left _ hrepack)))

/-! ## 5. Top-Level `reserve_rehash` Entry Proofs (`reserve_rehash_one_atom_ok`, `reserve_rehash_one_sym_ok`) -/

theorem stackBelow_dup_bound (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  conv => lhs; rw [stackBelow_split_bottom (Nat.le_refl cap)]
  sep_frame

theorem pow2_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  by_cases hlt : a < b
  · have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hlt
    have h2 : 2 ^ (a + 1) = 2 ^ a * 2 := Nat.pow_succ 2 a
    have h3 : 0 < 2 ^ a := Nat.two_pow_pos a
    omega
  · by_cases hgt : b < a
    · have h1 : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
      have h2 : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
      have h3 : 0 < 2 ^ b := Nat.two_pow_pos b
      omega
    · omega

/-- Taken `b.ls +0x78` branch of `reserve_rehash`: converts control bytes, refreshes mirror bytes,
    runs `rehash_outer_scan_ok`, and packages `reserveRehashOneSpec.post`. -/
theorem rehash_in_place_branch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rb0 rb : MachineRegs) (mapPtr k : BitVec 64) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) (mapM : CliMap)
    (k0 netBudget liveUsed : Nat) (sc : Bool)
    (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (MuslRust.memmoveSpec .full dstBs srcBs))
    (hk0_2 : 2 ≤ k0) (hk0_30 : k0 ≤ 30) (hlen0 : entries.length = 2 ^ k0)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 96 + (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ≤ rb0.sp.toNat)
    (hmap_ne : mapPtr ≠ 0#64) (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hinv_old : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat)
    (href_old : Pure.RefinesAssocMap entries mapM)
    (hbud_old : liveTableCost entries ≤ liveUsed) (hbud_le : liveUsed ≤ netBudget)
    (hroom_half : mapM.length + 1 ≤ Pure.fullCapacity (2 ^ k0) / 2)
    (hunsaved : RehashUnsavedPreserved rb0 rb)
    (hsp : rb.sp = rb0.sp - 96#64) (hx0 : rb.x0 = mapPtr)
    (hx8 : rb.x8 = (BitVec.ofNat 64 (2 ^ k0)) >>> 3)
    (hx20 : rb.x20 = BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0)))
    (hx22 : rb.x22 = h.items)
    (hx23 : rb.x23 = BitVec.ofNat 64 (2 ^ k0 - 1))
    (hx24 : rb.x24 = BitVec.ofNat 64 (2 ^ k0)) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x78)
      (ctx ∗ regsOwn rb ∗
        rehashSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 96#64) (96 + Nat.max m.mallocStackNeed m.freeStackNeed) ∗
        rawMapHdrOwn mapPtr .full h ∗
        TableBackingOwn m.Block h entries ∗
        ta.Pool netBudget liveUsed (liveTableCount entries) sc)
      (rehashExitPost rb0 (96 + Nat.max m.mallocStackNeed m.freeStackNeed)
        ((reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
            m.mallocStackNeed m.freeStackNeed).post rb0 rb0)) := by
  have ⟨hb4, hb30⟩ := pow2_bounds_of_inv hk0_2 hk0_30
  have hent_ne : entries ≠ [] := by intro heq; rw [heq] at hlen0; simp at hlen0; omega
  have hent_empty_f : entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hent_ne
  have hitems_len : h.items.toNat = mapM.length :=
    Pure.SwissTableInv_items_eq_length hinv_old href_old
  have hsp1_al : (rb0.sp - 96#64).toNat % 16 = 0 := by
    have hle : (96#64 : BitVec 64) ≤ rb0.sp := by
      rw [BitVec.le_def]; change 96 ≤ rb0.sp.toNat; omega
    rw [BitVec.toNat_sub_of_le hle]; change (rb0.sp.toNat - 96) % 16 = 0; omega
  have hback_alloc :
      TableBackingOwn m.Block h entries =
        (⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
          h.growthLeft = BitVec.ofNat 64 (h.growthLeft.toNat) ∧
          h.items = BitVec.ofNat 64 (h.items.toNat) ∧
          (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) ≠ 0#64 ∧
          (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat % 16 = 0 ∧
          h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + 16 * 2 ^ k0 ∧
          (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤ USER_VA_LIMIT ∧
          (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤ 2 ^ 64⌝ ∗
          m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
          TableBucketsOwn h.ctrl entries ∗
          ptsTo h.ctrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (entries.map Pure.BucketEntry.ctrlByte))) := by
    unfold TableBackingOwn; rw [hent_empty_f]; simp only [↓reduceIte, Bool.false_eq_true, hlen0]
  conv => arg 3; rw [hback_alloc]
  apply Reaches.assert_pure
    (φ := h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
      h.growthLeft = BitVec.ofNat 64 (h.growthLeft.toNat) ∧
      h.items = BitVec.ofNat 64 (h.items.toNat) ∧
      (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) ≠ 0#64 ∧
      (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat % 16 = 0 ∧
      h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + 16 * 2 ^ k0 ∧
      (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤ USER_VA_LIMIT ∧
      (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)).toNat + Pure.tableAllocBytes (2 ^ k0) ≤ 2 ^ 64)
    (by sep_frame)
  intro ⟨hmask_old, _, hitems_bv, hbase_ne, hbase_al, hctrl_nat, hbase_uva, hbase_u64⟩
  have hctrl_lo : 16 * 2 ^ k0 ≤ h.ctrl.toNat := by omega
  have hctrl_va : h.ctrl.toNat + (2 ^ k0 + 8) ≤ 2 ^ 64 := by
    unfold Pure.tableAllocBytes at hbase_u64; omega
  obtain ⟨k', _, _, hlen_k', hrehash_inv'⟩ :=
    Pure.RehashInPlaceInv_of_swissTableInv hinv_old href_old hent_ne
  have hk_eq : k' = k0 := pow2_inj (hlen_k'.symm.trans hlen0)
  subst k'
  unfold rawMapHdrOwn
  refine Reaches.mono_pre (by sep_cancel)
    (rehash_convert_and_mirror_ok
      (frame :=
        rehashSavedStackOwn rb0 ∗
        ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
        ptsToU64 (mapPtr + 16#64) .full h.growthLeft ∗
        ptsToU64 (mapPtr + 24#64) .full h.items ∗
        m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
        TableBucketsOwn h.ctrl entries ∗
        ta.Pool netBudget liveUsed (liveTableCount entries) sc)
      rb0 rb mapPtr h entries k0
      (96 + Nat.max m.mallocStackNeed m.freeStackNeed)
      hpl_app hcode hmemmove hk0_2 hk0_30 hlen0 hsp1_al hmap_bnd hctrl_va
      hunsaved hsp hx0 hx8 hx20 hx22 hx23 hx24 ?_)
  intro rb_b8 huns_b8 hsp_b8 hx0_b8 hx19_b8 hx20_b8 hx22_b8 hx23_b8 hx24_b8
  rw [tableBucketsOwn_eq_optSlotsOwn h.ctrl entries]
  refine Reaches.mono_pre (by sep_cancel)
    (rehash_outer_scan_ok
      (extraFrame :=
        ptsToU64 mapPtr .full h.ctrl ∗
        ptsToU64 (mapPtr + 8#64) .full h.bucketMask ∗
        ptsToU64 (mapPtr + 24#64) .full h.items ∗
        m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
        ta.Pool netBudget liveUsed (liveTableCount entries) sc)
      rb0 rb_b8 mapPtr h.ctrl h.growthLeft
      (entries.map Pure.rehashInitCtrlEntry) (entries.map Pure.BucketEntry.kv?) k0
      (96 + Nat.max m.mallocStackNeed m.freeStackNeed) mapM
      hcode hrehash_inv' hsp_al hsp_bnd hmap_bnd hctrl_va hctrl_lo
      huns_b8 hsp_b8 hx0_b8 hx19_b8 hx20_b8
      (by rw [hx22_b8, hitems_bv, hitems_len]) hx23_b8 hx24_b8 ?_)
  intro entries₁ hlen₁ hdel₁ hinv₁ href₁
  have hne₁ : entries₁ ≠ [] := by intro heq; rw [heq] at hlen₁; simp at hlen₁; omega
  have hempty_f₁ : entries₁.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne₁
  have hfc_ub : Pure.fullCapacity (2 ^ k0) ≤ 2 ^ k0 := by
    unfold Pure.fullCapacity
    split
    · omega
    · split <;> omega
  have hgl_lt64 : Pure.fullCapacity (2 ^ k0) - mapM.length < 2 ^ 64 := by omega
  have hgl_toNat :
      (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) - mapM.length)).toNat =
        Pure.fullCapacity (2 ^ k0) - mapM.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgl_lt64]
  have hcost_eq : liveTableCost entries₁ = liveTableCost entries := by
    unfold liveTableCost; rw [hempty_f₁, hent_empty_f, hlen₁, hlen0]
  have hcnt_eq : liveTableCount entries₁ = liveTableCount entries :=
    liveTableCount_of_length_eq (hlen₁.trans hlen0.symm)
  have hlu_eq : liveUsed - liveTableCost entries + liveTableCost entries₁ = liveUsed := by omega
  let h₁ : RawMapHdr :=
    { h with growthLeft := BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k0) - mapM.length) }
  dsimp only [reserveRehashOneSpec]
  refine Entails.trans ?_
    (sepExists_intro (Φ := fun e' =>
      ∃ₛ h' : RawMapHdr,
        ⌜e' ≠ [] ∧
          0 < h'.growthLeft.toNat ∧
          e'.countP Pure.BucketEntry.isDeleted = 0 ∧
          liveUsed - liveTableCost entries + liveTableCost e' ≤ netBudget ∧
          mapPtr ≠ 0#64 ∧
          mapPtr.toNat % 8 = 0 ∧
          mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          Pure.SwissTableInv e' h'.growthLeft.toNat h'.items.toNat ∧
          Pure.RefinesAssocMap e' mapM⌝ ∗
        rawMapHdrOwn mapPtr .full h' ∗
        TableBackingOwn m.Block h' e' ∗
        ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost e')
          (liveTableCount e') sc) entries₁)
  refine Entails.trans ?_
    (sepExists_intro (Φ := fun h' =>
      ⌜entries₁ ≠ [] ∧
        0 < h'.growthLeft.toNat ∧
        entries₁.countP Pure.BucketEntry.isDeleted = 0 ∧
        liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget ∧
        mapPtr ≠ 0#64 ∧
        mapPtr.toNat % 8 = 0 ∧
        mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
        Pure.SwissTableInv entries₁ h'.growthLeft.toNat h'.items.toNat ∧
        Pure.RefinesAssocMap entries₁ mapM⌝ ∗
      rawMapHdrOwn mapPtr .full h' ∗
      TableBackingOwn m.Block h' entries₁ ∗
      ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
        (liveTableCount entries₁) sc) h₁)
  have hback₁ :
      (m.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (Pure.tableAllocBytes (2 ^ k0)) ∗
        TableBucketsOwn h.ctrl entries₁ ∗
        ptsTo h.ctrl .full (Pure.mirrorCtrlBytes (2 ^ k0) (entries₁.map Pure.BucketEntry.ctrlByte))) ⊢
      TableBackingOwn m.Block h₁ entries₁ := by
    unfold TableBackingOwn; rw [hempty_f₁]
    simp only [↓reduceIte, Bool.false_eq_true, hlen₁]
    exact pure_sepConj_intro_left
      ⟨hmask_old, by dsimp [h₁]; rw [hgl_toNat], hitems_bv,
        hbase_ne, hbase_al, hctrl_nat, hbase_uva, hbase_u64⟩ Entails.rfl
  rw [hlu_eq, hcnt_eq]
  refine pure_sepConj_intro_left
    ⟨hne₁, by dsimp [h₁]; rw [hgl_toNat]; omega, hdel₁, by omega,
      hmap_ne, hmap_al, hmap_bnd,
      by dsimp [h₁]; rw [hgl_toNat, hitems_len]; exact hinv₁, href₁⟩ ?_
  unfold rawMapHdrOwn
  dsimp only [h₁]
  exact Entails.trans (Entails.of_eq (by ac_rfl))
    (sepConj_mono_right _ (sepConj_mono_left _ hback₁))

end CaseStudies.Hashbrown

end
