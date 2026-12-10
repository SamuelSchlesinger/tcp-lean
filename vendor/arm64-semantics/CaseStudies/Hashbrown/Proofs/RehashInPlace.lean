/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.WithCapacity
public import CaseStudies.Hashbrown.Proofs.SimdStep
public import CaseStudies.Hashbrown.Proofs.Pure.ControlGroup
public import CaseStudies.Hashbrown.Proofs.Pure.SwissTable

/-!
# Machine-Code Proof of `RawTable::rehash_in_place` & Shared Helpers (`CaseStudies.Hashbrown.Proofs.RehashInPlace`)

Proves the in-place tombstone-stripping & slot-relocation phase of `reserveRehashAtom`
(`+0x78..+0x228` & `+0x454..+0x46c`, `rehash_convert_and_mirror_ok` + `rehash_outer_scan_ok`),
exports shared SIMD, control-slice focus/update, and bucket-slot focus/update helpers, and defines
`reserveRehashOneSpec` consumed by `CaseStudies.Hashbrown.Proofs.ReserveRehash` and
`CaseStudies.Hashbrown.Proofs.Insert`.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.RustStd

/-! ## 1. Shared SIMD, Byte/Word Slice Focus, & Bucket-Slot Focus Helpers -/

theorem mapSimdLanes_eq_pureMapSimdLanes (q : Bool) (esize : Nat) (v : BitVec 128)
    (f : BitVec 128 → BitVec 128) :
    Arm64.mapSimdLanes q esize v f = Pure.pureMapSimdLanes q esize v f := rfl

theorem zipSimdLanes_eq_pureZipSimdLanes (q : Bool) (esize : Nat) (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) :
    Arm64.zipSimdLanes q esize vn vm f = Pure.pureZipSimdLanes q esize vn vm f := rfl

@[simp] theorem evalCmltZero8b_eq_pure (vn : BitVec 128) :
    evalCmltZero8b vn = Pure.pureCmltZero8b vn := rfl

@[simp] theorem evalCmgeZero8b_eq_pure (vn : BitVec 128) :
    evalCmgeZero8b vn = Pure.pureCmgeZero8b vn := rfl

@[simp] theorem evalUmaxv8b_eq_pure (vn : BitVec 128) :
    evalUmaxv8b vn = Pure.pureUmaxv8b vn := rfl

@[simp] theorem reverseBits64_eq_rbit64 (bv : BitVec 64) :
    Arm64.reverseBits bv = Pure.rbit64 bv := rfl

private theorem countLeadingZeros_loop_eq_clz64 (bv : BitVec 64) (k : Nat) :
    Arm64.countLeadingZeros.loop bv k = Pure.clz64.loop bv k := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    unfold Arm64.countLeadingZeros.loop Pure.clz64.loop
    split
    · rfl
    · exact ih

@[simp] theorem countLeadingZeros64_eq_clz64 (bv : BitVec 64) :
    Arm64.countLeadingZeros bv = Pure.clz64 bv :=
  countLeadingZeros_loop_eq_clz64 bv 64

/-- Context hole left in `ptsTo addr dq bs` when focusing `[off, off + len)`. -/
def ptsToSliceHole (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off len : Nat) : SepProp :=
  ptsTo addr dq (bs.take off) ∗
  ptsTo (addr + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))

private theorem list_split_at_one {α : Type} (bs : List α) {off : Nat} (hoff : off < bs.length) :
    bs = bs.take off ++ [bs[off]'hoff] ++ bs.drop (off + 1) := by
  induction bs generalizing off with
  | nil => simp at hoff
  | cons x xs ih =>
    cases off with
    | zero => simp
    | succ n =>
      have hn : n < xs.length := by simp at hoff; omega
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
      congr 1
      exact ih hn

private theorem list_set_eq_take_drop {α : Type} (bs : List α) {off : Nat} (b : α)
    (hoff : off < bs.length) :
    bs.set off b = bs.take off ++ [b] ++ bs.drop (off + 1) := by
  induction bs generalizing off with
  | nil => simp at hoff
  | cons x xs ih =>
    cases off with
    | zero => simp
    | succ n =>
      have hn : n < xs.length := by simp at hoff; omega
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      congr 1
      simp [List.append_assoc, ih hn]

theorem ptsTo_focus_u8 (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {off : Nat} (hoff : off < bs.length) (hlen_u64 : bs.length < 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo (addr + BitVec.ofNat 64 off) dq [bs[off]'hoff] ∗
        ptsToSliceHole addr dq bs off 1) := by
  have hsplit := list_split_at_one bs hoff
  rw [List.append_assoc] at hsplit
  conv => lhs; rw [hsplit]
  have htlen : (bs.take off).length = off := by simp; omega
  rw [ptsTo_append (by simp; omega),
      htlen,
      ptsTo_append (by simp; omega),
      List.length_singleton]
  have haddr : (addr + BitVec.ofNat 64 off) + BitVec.ofNat 64 1 =
      addr + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [haddr]
  unfold ptsToSliceHole
  ac_rfl

theorem ptsTo_unfocus_u8 (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {off : Nat} (b : BitVec 8) (hoff : off < bs.length) (hlen_u64 : bs.length < 2 ^ 64) :
    (ptsTo (addr + BitVec.ofNat 64 off) dq [b] ∗ ptsToSliceHole addr dq bs off 1) =
      ptsTo addr dq (bs.set off b) := by
  have hset := list_set_eq_take_drop bs b hoff
  rw [List.append_assoc] at hset
  conv => rhs; rw [hset]
  have htlen : (bs.take off).length = off := by simp; omega
  rw [ptsTo_append (by simp; omega),
      htlen,
      ptsTo_append (by simp; omega),
      List.length_singleton]
  have haddr : (addr + BitVec.ofNat 64 off) + BitVec.ofNat 64 1 =
      addr + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [haddr]
  unfold ptsToSliceHole
  ac_rfl

theorem ptsTo_focus_u64 (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {off : Nat} (hbnd : off + 8 ≤ bs.length) (hlen_u64 : bs.length < 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo (addr + BitVec.ofNat 64 off) dq (leBytes64 (Pure.leWord64 bs off)) ∗
        ptsToSliceHole addr dq bs off 8) := by
  have hsplit := AtomSep.Pure.split_slice_three hbnd
  have hword : AtomSep.Pure.readSlice bs off 8 = leBytes64 (Pure.leWord64 bs off) :=
    (AtomSep.Pure.leBytes64_word64OfBytesLE hbnd).symm
  rw [hword, List.append_assoc] at hsplit
  conv => lhs; rw [hsplit]
  have htlen : (bs.take off).length = off := by simp; omega
  have hwlen : (leBytes64 (Pure.leWord64 bs off)).length = 8 := rfl
  have hdlen : (bs.drop (off + 8)).length = bs.length - (off + 8) := List.length_drop
  rw [ptsTo_append (by rw [htlen, List.length_append, hwlen, hdlen]; omega),
      htlen,
      ptsTo_append (by rw [hwlen, hdlen]; omega),
      hwlen]
  have haddr : (addr + BitVec.ofNat 64 off) + BitVec.ofNat 64 8 =
      addr + BitVec.ofNat 64 (off + 8) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [haddr]
  unfold ptsToSliceHole
  ac_rfl

theorem ptsTo_unfocus_u64 (addr : BitVec 64) (dq : Dfrac) (bs newBytes : List (BitVec 8))
    {off : Nat} (hbnd : off + 8 ≤ bs.length) (hnew : newBytes.length = 8)
    (hlen_u64 : bs.length < 2 ^ 64) :
    (ptsTo (addr + BitVec.ofNat 64 off) dq newBytes ∗ ptsToSliceHole addr dq bs off 8) =
      ptsTo addr dq (bs.take off ++ newBytes ++ bs.drop (off + 8)) := by
  rw [List.append_assoc]
  have htlen : (bs.take off).length = off := by simp; omega
  have hdlen : (bs.drop (off + 8)).length = bs.length - (off + 8) := List.length_drop
  rw [ptsTo_append (by rw [htlen, List.length_append, hnew, hdlen]; omega),
      htlen,
      ptsTo_append (by rw [hnew, hdlen]; omega),
      hnew]
  have haddr : (addr + BitVec.ofNat 64 off) + BitVec.ofNat 64 8 =
      addr + BitVec.ofNat 64 (off + 8) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [haddr]
  unfold ptsToSliceHole
  ac_rfl

/-- Single-bucket context hole in `TableBucketsPrefixOwn ctrl entries n`. -/
def TableBucketsHole (ctrl : BitVec 64) (entries : List Pure.BucketEntry) (idx : Nat) :
    Nat → SepProp
  | 0 => emp
  | n + 1 =>
    if n = idx then
      TableBucketsPrefixOwn ctrl entries n
    else
      TableBucketsHole ctrl entries idx n ∗
      BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty)

private theorem tableBucketsPrefixOwn_congr (ctrl : BitVec 64)
    {e₁ e₂ : List Pure.BucketEntry} (n : Nat)
    (h : ∀ i : Nat, i < n → e₁[i]? = e₂[i]?) :
    TableBucketsPrefixOwn ctrl e₁ n = TableBucketsPrefixOwn ctrl e₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold TableBucketsPrefixOwn
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem getElem?_set_eq_local {α : Type}
    (xs : List α) (idx j : Nat) (v : α) (h : idx < xs.length) :
    (xs.set idx v)[j]? = if idx = j then some v else xs[j]? := by
  induction xs generalizing idx j with
  | nil => simp at h
  | cons x xs ih =>
    cases idx with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => simp
    | succ idx =>
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.length_cons] at h
        have hrec := ih idx j (by omega)
        simp only [List.set_cons_succ, List.getElem?_cons_succ, hrec]
        by_cases heq : idx = j <;> simp [heq]

private theorem tableBucketsPrefixOwn_focus_set (ctrl : BitVec 64)
    (entries : List Pure.BucketEntry) {idx : Nat} (hidx_len : idx < entries.length)
    (e' : Pure.BucketEntry) (n : Nat) (h : idx < n) :
    TableBucketsPrefixOwn ctrl entries n =
      (BucketSlotOwn (bucketSlotAddr ctrl idx) (entries[idx]'hidx_len) ∗
        TableBucketsHole ctrl entries idx n) ∧
    (BucketSlotOwn (bucketSlotAddr ctrl idx) e' ∗
      TableBucketsHole ctrl entries idx n) =
      TableBucketsPrefixOwn ctrl (entries.set idx e') n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold TableBucketsPrefixOwn TableBucketsHole
    by_cases heq : n = idx
    · subst heq
      have hget : entries[n]? = some (entries[n]'hidx_len) := List.getElem?_eq_getElem hidx_len
      have hset_n : (entries.set n e')[n]? = some e' := by
        rw [getElem?_set_eq_local entries n n e' hidx_len]; simp
      have hpref :
          TableBucketsPrefixOwn ctrl entries n =
            TableBucketsPrefixOwn ctrl (entries.set n e') n :=
        tableBucketsPrefixOwn_congr ctrl n fun i hi => by
          rw [getElem?_set_eq_local entries n i e' hidx_len]
          have hne : n ≠ i := by omega
          simp [hne]
      simp only [↓reduceIte, hget, hset_n, Option.getD]
      exact ⟨by ac_rfl, by rw [hpref]; ac_rfl⟩
    · have hrec := ih (by omega)
      have hset_n : (entries.set idx e')[n]? = entries[n]? := by
        rw [getElem?_set_eq_local entries idx n e' hidx_len]
        have hne : idx ≠ n := fun h' => heq h'.symm
        simp [hne]
      simp only [heq, ↓reduceIte, hset_n]
      exact ⟨by rw [hrec.1]; ac_rfl, by rw [← hrec.2]; ac_rfl⟩

theorem tableBucketsOwn_focus (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    {idx : Nat} (hidx : idx < entries.length) :
    TableBucketsOwn ctrl entries =
      (BucketSlotOwn (bucketSlotAddr ctrl idx) (entries[idx]'hidx) ∗
        TableBucketsHole ctrl entries idx entries.length) :=
  (tableBucketsPrefixOwn_focus_set ctrl entries hidx .empty entries.length hidx).1

theorem tableBucketsOwn_unfocus (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    {idx : Nat} (hidx : idx < entries.length) (e' : Pure.BucketEntry) :
    (BucketSlotOwn (bucketSlotAddr ctrl idx) e' ∗
      TableBucketsHole ctrl entries idx entries.length) =
      TableBucketsOwn ctrl (entries.set idx e') := by
  unfold TableBucketsOwn
  rw [List.length_set]
  exact (tableBucketsPrefixOwn_focus_set ctrl entries hidx e' entries.length hidx).2

/-- Two-bucket context hole in `TableBucketsPrefixOwn ctrl entries n` (`i ≠ j`). -/
def TableBucketsHole2 (ctrl : BitVec 64) (entries : List Pure.BucketEntry) (i j : Nat) :
    Nat → SepProp
  | 0 => emp
  | n + 1 =>
    if n = i ∨ n = j then
      TableBucketsHole2 ctrl entries i j n
    else
      TableBucketsHole2 ctrl entries i j n ∗
      BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty)

private theorem tableBucketsPrefixOwn_focus2_aux (ctrl : BitVec 64)
    (entries : List Pure.BucketEntry) {i j : Nat}
    (hi : i < entries.length) (hj : j < entries.length) (hne : i ≠ j)
    (ei' ej' : Pure.BucketEntry) (n : Nat) :
    TableBucketsPrefixOwn ctrl entries n =
      ((if i < n then BucketSlotOwn (bucketSlotAddr ctrl i) (entries[i]'hi) else emp) ∗
        (if j < n then BucketSlotOwn (bucketSlotAddr ctrl j) (entries[j]'hj) else emp) ∗
        TableBucketsHole2 ctrl entries i j n) ∧
    ((if i < n then BucketSlotOwn (bucketSlotAddr ctrl i) ei' else emp) ∗
      (if j < n then BucketSlotOwn (bucketSlotAddr ctrl j) ej' else emp) ∗
      TableBucketsHole2 ctrl entries i j n) =
      TableBucketsPrefixOwn ctrl ((entries.set i ei').set j ej') n := by
  induction n with
  | zero =>
    simp [TableBucketsPrefixOwn, TableBucketsHole2]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    unfold TableBucketsPrefixOwn TableBucketsHole2
    by_cases hni : n = i
    · subst hni
      have hnj : n ≠ j := hne
      have hlt_n : ¬ (n < n) := Nat.lt_irrefl n
      have hlt_n1 : n < n + 1 := Nat.lt_succ_self n
      have hj_iff : (j < n + 1) ↔ (j < n) := ⟨fun h => by omega, fun h => by omega⟩
      have hget_i : entries[n]? = some (entries[n]'hi) := List.getElem?_eq_getElem hi
      have hset_i : ((entries.set n ei').set j ej')[n]? = some ei' := by
        rw [getElem?_set_eq_local (entries.set n ei') j n ej' (by simp [hj]),
            getElem?_set_eq_local entries n n ei' hi]
        have hjn : j ≠ n := fun h => hnj h.symm
        simp [hjn]
      simp only [true_or, ↓reduceIte, hget_i, hset_i, Option.getD, hlt_n1, hj_iff]
      simp only [hlt_n, ↓reduceIte] at ih1 ih2
      exact ⟨by rw [ih1]; simp only [emp_sepConj]; ac_rfl,
             by rw [← ih2]; simp only [emp_sepConj]; ac_rfl⟩
    · by_cases hnj : n = j
      · subst hnj
        have hlt_n : ¬ (n < n) := Nat.lt_irrefl n
        have hlt_n1 : n < n + 1 := Nat.lt_succ_self n
        have hi_iff : (i < n + 1) ↔ (i < n) := ⟨fun h => by omega, fun h => by omega⟩
        have hget_j : entries[n]? = some (entries[n]'hj) := List.getElem?_eq_getElem hj
        have hset_j : ((entries.set i ei').set n ej')[n]? = some ej' := by
          rw [getElem?_set_eq_local (entries.set i ei') n n ej' (by simp [hj])]
          simp
        simp only [or_true, ↓reduceIte, hget_j, hset_j, Option.getD, hlt_n1, hi_iff]
        simp only [hlt_n, ↓reduceIte] at ih1 ih2
        exact ⟨by rw [ih1]; simp only [emp_sepConj]; ac_rfl,
               by rw [← ih2]; simp only [emp_sepConj]; ac_rfl⟩
      · have h_or : ¬ (n = i ∨ n = j) := by rintro (h | h); exact hni h; exact hnj h
        have hi_iff : (i < n + 1) ↔ (i < n) := ⟨fun h => by omega, fun h => by omega⟩
        have hj_iff : (j < n + 1) ↔ (j < n) := ⟨fun h => by omega, fun h => by omega⟩
        have hset_n : ((entries.set i ei').set j ej')[n]? = entries[n]? := by
          rw [getElem?_set_eq_local (entries.set i ei') j n ej' (by simp [hj]),
              getElem?_set_eq_local entries i n ei' hi]
          have hjn : j ≠ n := fun h => hnj h.symm
          have hin : i ≠ n := fun h => hni h.symm
          simp [hjn, hin]
        simp only [h_or, ↓reduceIte, hset_n, hi_iff, hj_iff]
        exact ⟨by rw [ih1]; ac_rfl, by rw [← ih2]; ac_rfl⟩

theorem tableBucketsOwn_focus2 (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    {i j : Nat} (hi : i < entries.length) (hj : j < entries.length) (hne : i ≠ j) :
    TableBucketsOwn ctrl entries =
      (BucketSlotOwn (bucketSlotAddr ctrl i) (entries[i]'hi) ∗
        BucketSlotOwn (bucketSlotAddr ctrl j) (entries[j]'hj) ∗
        TableBucketsHole2 ctrl entries i j entries.length) := by
  have h := (tableBucketsPrefixOwn_focus2_aux ctrl entries hi hj hne .empty .empty entries.length).1
  simp only [hi, hj, ↓reduceIte] at h
  exact h

theorem tableBucketsOwn_unfocus2 (ctrl : BitVec 64) (entries : List Pure.BucketEntry)
    {i j : Nat} (hi : i < entries.length) (hj : j < entries.length) (hne : i ≠ j)
    (ei' ej' : Pure.BucketEntry) :
    (BucketSlotOwn (bucketSlotAddr ctrl i) ei' ∗
      BucketSlotOwn (bucketSlotAddr ctrl j) ej' ∗
      TableBucketsHole2 ctrl entries i j entries.length) =
      TableBucketsOwn ctrl ((entries.set i ei').set j ej') := by
  unfold TableBucketsOwn
  simp only [List.length_set]
  have h := (tableBucketsPrefixOwn_focus2_aux ctrl entries hi hj hne ei' ej' entries.length).2
  simp only [hi, hj, ↓reduceIte] at h
  exact h

/-- Map physical `Option (key, val)` slot state (`RehashInPlaceInv`'s `slots`) to `BucketEntry`. -/
def optToBucketEntry : Option (BitVec 64 × BitVec 64) → Pure.BucketEntry
  | some (k, v) => .full k v
  | none => .empty

/-- Physical bucket-array ownership parameterized directly by `slots : List (Option (k, v))`. -/
def TableOptSlotsOwn (ctrl : BitVec 64) (slots : List (Option (BitVec 64 × BitVec 64))) : SepProp :=
  TableBucketsOwn ctrl (slots.map optToBucketEntry)

private theorem bucketSlotOwn_optToBucketEntry_kv (addr : BitVec 64) (e : Pure.BucketEntry) :
    BucketSlotOwn addr (optToBucketEntry e.kv?) = BucketSlotOwn addr e := by
  cases e <;> rfl

theorem tableBucketsOwn_eq_optSlotsOwn (ctrl : BitVec 64) (entries : List Pure.BucketEntry) :
    TableBucketsOwn ctrl entries = TableOptSlotsOwn ctrl (entries.map Pure.BucketEntry.kv?) := by
  unfold TableOptSlotsOwn TableBucketsOwn
  rw [List.length_map, List.length_map]
  suffices ∀ n : Nat, n ≤ entries.length →
      TableBucketsPrefixOwn ctrl entries n =
        TableBucketsPrefixOwn ctrl ((entries.map Pure.BucketEntry.kv?).map optToBucketEntry) n from
    this entries.length (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold TableBucketsPrefixOwn
    rw [ih (by omega)]
    have hm : m < entries.length := by omega
    have hget_rhs :
        ((entries.map Pure.BucketEntry.kv?).map optToBucketEntry)[m]? =
          some (optToBucketEntry (entries[m]'hm).kv?) := by
      simp only [List.getElem?_map, List.getElem?_eq_getElem hm, Option.map]
    simp only [List.getElem?_eq_getElem hm, hget_rhs, Option.getD]
    rw [bucketSlotOwn_optToBucketEntry_kv]

private theorem map_optToBucketEntry_kv_of_no_deleted
    (entries : List Pure.BucketEntry)
    (h : entries.countP Pure.BucketEntry.isDeleted = 0) :
    (entries.map Pure.BucketEntry.kv?).map optToBucketEntry = entries := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    simp only [List.countP_cons] at h
    cases e with
    | empty =>
      simp only [Pure.BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      simp [Pure.BucketEntry.kv?, optToBucketEntry, ih h]
    | deleted =>
      simp [Pure.BucketEntry.isDeleted] at h
    | full k v =>
      simp only [Pure.BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      simp [Pure.BucketEntry.kv?, optToBucketEntry, ih h]

theorem optSlotsOwn_eq_tableBucketsOwn_of_no_deleted (ctrl : BitVec 64)
    {ctrlEntries : List Pure.BucketEntry} {slots : List (Option (BitVec 64 × BitVec 64))}
    (hslots : slots = ctrlEntries.map Pure.BucketEntry.kv?)
    (hdel0 : ctrlEntries.countP Pure.BucketEntry.isDeleted = 0) :
    TableOptSlotsOwn ctrl slots = TableBucketsOwn ctrl ctrlEntries := by
  subst hslots
  unfold TableOptSlotsOwn
  rw [map_optToBucketEntry_kv_of_no_deleted ctrlEntries hdel0]

/-! ### Address & 128-Bit Slot Copy Arithmetic Lemmas -/

private theorem sub_add_of_add_eq_zero_local (a b c d : BitVec 64) (hd : d + c = 0#64) :
    (a - b) + d = a - (b + c) := by
  have hmid : (a - (b + c)) + (b + c) = ((a - (b + c)) + c) + b := by
    conv => lhs; arg 2; rw [BitVec.add_comm b c]
    rw [← BitVec.add_assoc]
  calc
    (a - b) + d
      = (((a - (b + c)) + (b + c)) - b) + d := by rw [BitVec.sub_add_cancel]
    _ = ((((a - (b + c)) + c) + b) - b) + d := by rw [hmid]
    _ = ((a - (b + c)) + c) + d := by rw [BitVec.add_sub_cancel]
    _ = (a - (b + c)) + (d + c) := by rw [BitVec.add_assoc, BitVec.add_comm c d]
    _ = a - (b + c) := by rw [hd, BitVec.add_zero]

theorem slot_addr_sub_16_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) - 16#64 = bucketSlotAddr ctrl idx ∧
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + (-16#64) = bucketSlotAddr ctrl idx ∧
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx := by
  have _ := hidx
  unfold bucketSlotAddr
  have hsh : ((BitVec.ofNat 64 idx) <<< 4) + 16#64 = BitVec.ofNat 64 (16 * (idx + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have c16 : (16#64 : BitVec 64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, c16, Nat.shiftLeft_eq]
    omega
  have hsub_eq : (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) - 16#64 =
      (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + (-16#64) := BitVec.sub_eq_add_neg _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hsub_eq, sub_add_of_add_eq_zero_local _ _ 16#64 (-16#64) rfl, hsh]
  · rw [sub_add_of_add_eq_zero_local _ _ 16#64 (-16#64) rfl, hsh]
  · rw [sub_add_of_add_eq_zero_local _ _ 16#64 0xfffffffffffffff0#64 rfl, hsh]

/-- `mvn x11, idx; add x11, ctrl, x11, lsl #4` computes `bucketSlotAddr ctrl idx`. -/
theorem slot_addr_mvn_lsl4_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    ctrl + ((~~~(BitVec.ofNat 64 idx)) <<< 4) = bucketSlotAddr ctrl idx := by
  unfold bucketSlotAddr
  rw [BitVec.sub_eq_add_neg]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hidx_nat : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hm_nat : (BitVec.ofNat 64 (16 * (idx + 1))).toNat = 16 * (idx + 1) := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_not, hidx_nat, Nat.shiftLeft_eq,
      BitVec.toNat_neg, hm_nat]
  have hmul : (2 ^ 64 - 1 - idx) * 2 ^ 4 = 2 ^ 64 - 16 * (idx + 1) + 2 ^ 64 * 15 := by omega
  rw [hmul, Nat.add_mul_mod_self_left]

theorem bucketSlotAddr_va_bound {ctrl : BitVec 64} {k idx : Nat}
    (hidx : idx < 2 ^ k) (hctrl_lo : 16 * 2 ^ k ≤ ctrl.toNat) (_hctrl_va : ctrl.toNat ≤ 2 ^ 64) :
    (bucketSlotAddr ctrl idx).toNat + 16 ≤ 2 ^ 64 := by
  unfold bucketSlotAddr
  have hc_lt : ctrl.toNat < 2 ^ 64 := ctrl.isLt
  have hmul_le : 16 * (idx + 1) ≤ 16 * 2 ^ k := by omega
  have hmul_toNat : (BitVec.ofNat 64 (16 * (idx + 1))).toNat = 16 * (idx + 1) := by
    rw [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_sub, hmul_toNat,
      show 2 ^ 64 - 16 * (idx + 1) + ctrl.toNat = (ctrl.toNat - 16 * (idx + 1)) + 2 ^ 64 * 1 by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-- 16-byte `LDR Q0` / `STR Q0` round-trip on a `(k, v)` bucket slot (`leBytes64 k ++ leBytes64 v`). -/
theorem leBytes128_word128OfBytesLE_pair (k v : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 k ++ leBytes64 v) 0) =
      leBytes64 k ++ leBytes64 v := by
  have hbnd : 0 + 16 ≤ (leBytes64 k ++ leBytes64 v).length := by simp
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE hbnd]
  simp only [List.drop_zero]
  exact List.take_of_length_le (by simp)

/-! ## 2. `rehash_in_place` Control Conversion Loop & Mirror Refresh (`+0x78..+0xb8`, `+0x454..+0x46c`) -/

/-- Prefix-converted control slice: first `n` bytes mapped by `Pure.rehashCtrlByte`, rest unchanged. -/
def convPrefix (initBs : List (BitVec 8)) (n : Nat) : List (BitVec 8) :=
  (initBs.take n).map Pure.rehashCtrlByte ++ initBs.drop n

private theorem convPrefix_zero (initBs : List (BitVec 8)) :
    convPrefix initBs 0 = initBs := by
  simp [convPrefix]

private theorem convPrefix_length (initBs : List (BitVec 8)) (n : Nat) :
    (convPrefix initBs n).length = initBs.length := by
  unfold convPrefix
  rw [List.length_append, List.length_map, List.length_take, List.length_drop]
  omega

private theorem convPrefix_drop_self (initBs : List (BitVec 8)) {n : Nat}
    (hn : n ≤ initBs.length) :
    (convPrefix initBs n).drop n = initBs.drop n := by
  unfold convPrefix
  have hlen : ((initBs.take n).map Pure.rehashCtrlByte).length = n := by
    rw [List.length_map, List.length_take]; omega
  rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by rw [hlen]; exact Nat.le_refl n), List.nil_append]

private theorem convPrefix_take_self (initBs : List (BitVec 8)) {n : Nat}
    (hn : n ≤ initBs.length) :
    (convPrefix initBs n).take n = (initBs.take n).map Pure.rehashCtrlByte := by
  unfold convPrefix
  have hlen : ((initBs.take n).map Pure.rehashCtrlByte).length = n := by
    rw [List.length_map, List.length_take]; omega
  rw [List.take_append, hlen, Nat.sub_self, List.take_zero, List.append_nil,
      List.take_of_length_le (by rw [hlen]; exact Nat.le_refl n)]

private theorem leWord64_convPrefix_self (initBs : List (BitVec 8)) {n : Nat}
    (hbnd : n + 8 ≤ initBs.length) :
    Pure.leWord64 (convPrefix initBs n) n = Pure.leWord64 initBs n := by
  have hd : (convPrefix initBs n).drop n = initBs.drop n :=
    convPrefix_drop_self initBs (by omega)
  have hbnd_c : n + 8 ≤ (convPrefix initBs n).length := by rw [convPrefix_length]; exact hbnd
  have hbytes :
      leBytes64 (Pure.leWord64 (convPrefix initBs n) n) =
        leBytes64 (Pure.leWord64 initBs n) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE hbnd_c, AtomSep.Pure.leBytes64_word64OfBytesLE hbnd, hd]
  calc
    Pure.leWord64 (convPrefix initBs n) n
      = word64OfBytesLE (leBytes64 (Pure.leWord64 (convPrefix initBs n) n)) 0 :=
        (word64OfBytesLE_leBytes64 _).symm
    _ = word64OfBytesLE (leBytes64 (Pure.leWord64 initBs n)) 0 := by rw [hbytes]
    _ = Pure.leWord64 initBs n := word64OfBytesLE_leBytes64 _

private theorem take_add_eq_take_append_drop_take {α : Type}
    (xs : List α) (n m : Nat) :
    xs.take (n + m) = xs.take n ++ (xs.drop n).take m := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [show n + 1 + m = (n + m) + 1 by omega, List.take_succ_cons, List.take_succ_cons,
          List.drop_succ_cons, List.cons_append, ih xs]

private theorem convPrefix_step_eight (initBs : List (BitVec 8)) {n : Nat}
    (hbnd : n + 8 ≤ initBs.length) :
    (convPrefix initBs n).take n ++
      (leBytes64 (Pure.leWord64 initBs n)).map Pure.rehashCtrlByte ++
      (convPrefix initBs n).drop (n + 8) =
      convPrefix initBs (n + 8) := by
  have ht : (convPrefix initBs n).take n = (initBs.take n).map Pure.rehashCtrlByte :=
    convPrefix_take_self initBs (by omega)
  have hd : (convPrefix initBs n).drop (n + 8) = initBs.drop (n + 8) := by
    calc
      (convPrefix initBs n).drop (n + 8)
        = ((convPrefix initBs n).drop n).drop 8 := by
          rw [List.drop_drop, Nat.add_comm]
      _ = (initBs.drop n).drop 8 := by rw [convPrefix_drop_self initBs (by omega)]
      _ = initBs.drop (n + 8) := by rw [List.drop_drop, Nat.add_comm]
  have hw : leBytes64 (Pure.leWord64 initBs n) = (initBs.drop n).take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE hbnd
  rw [ht, hd, hw]
  unfold convPrefix
  rw [take_add_eq_take_append_drop_take initBs n 8, List.map_append, List.append_assoc]

private theorem truncate64_or128 (vn vm : BitVec 128) :
    (vn ||| vm).truncate 64 = vn.truncate 64 ||| vm.truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

#derive_abi_frames MuslRust.memmoveSpec

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rustAllocTablePoolSpec_frameX16 rustAllocTablePoolSpec_frameX30
  freeTablePoolSpec_frameX16 freeTablePoolSpec_frameX30
  MuslRust.memsetUninitSpec_frameX16 MuslRust.memsetUninitSpec_frameX30
  MuslRust.memcpySpec_frameX16 MuslRust.memcpySpec_frameX30
  memmoveSpec_frameX16 memmoveSpec_frameX30

/-- Callee-saved registers NOT spilled to `reserve_rehash`'s 96-byte stack frame (`x28` and `d8..d15`). -/
structure RehashUnsavedPreserved (rb0 rb : MachineRegs) : Prop where
  x28_eq : rb.x28 = rb0.x28 := by rfl
  d8_eq  : rb.simd.v8.truncate 64  = rb0.simd.v8.truncate 64  := by rfl
  d9_eq  : rb.simd.v9.truncate 64  = rb0.simd.v9.truncate 64  := by rfl
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 := by rfl
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 := by rfl
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 := by rfl
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 := by rfl
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 := by rfl
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 := by rfl

theorem rehashUnsaved_of_calleeSaved {a b : MachineRegs}
    (h : CalleeSavedPreserved a b) : RehashUnsavedPreserved a b :=
  { x28_eq := h.x28_eq
    d8_eq := h.d8_eq, d9_eq := h.d9_eq, d10_eq := h.d10_eq, d11_eq := h.d11_eq
    d12_eq := h.d12_eq, d13_eq := h.d13_eq, d14_eq := h.d14_eq, d15_eq := h.d15_eq }

theorem rehashUnsaved_trans {a b c : MachineRegs}
    (h1 : RehashUnsavedPreserved a b) (h2 : RehashUnsavedPreserved b c) :
    RehashUnsavedPreserved a c :=
  { x28_eq := h2.x28_eq.trans h1.x28_eq
    d8_eq := h2.d8_eq.trans h1.d8_eq, d9_eq := h2.d9_eq.trans h1.d9_eq
    d10_eq := h2.d10_eq.trans h1.d10_eq, d11_eq := h2.d11_eq.trans h1.d11_eq
    d12_eq := h2.d12_eq.trans h1.d12_eq, d13_eq := h2.d13_eq.trans h1.d13_eq
    d14_eq := h2.d14_eq.trans h1.d14_eq, d15_eq := h2.d15_eq.trans h1.d15_eq }

/-- 96-byte saved-register stack frame established by `reserve_rehash`'s prologue (`+0x00..+0x14`). -/
def rehashSavedStackOwn (rb0 : MachineRegs) : SepProp :=
  let sp1 := rb0.sp - 96#64
  ptsTo sp1 .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp1 + 16#64) .full (leBytes64 rb0.x27) ∗
  ptsToUninit (sp1 + 24#64) 8 ∗
  ptsTo (sp1 + 32#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (sp1 + 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (sp1 + 64#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (sp1 + 80#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

abbrev rehashExitPost (rb0 : MachineRegs) (stackExtra : Nat) (Q : SepProp) :
    BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗
      StackBelow rb0.sp (96 + stackExtra) ∗
      Q

/-- Shared epilogue (`+0x224: mov x0, #-1; +0x228: b +0x438; +0x438..+0x450: ldp/ret`). -/
theorem rehash_epilogue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Q : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (stackExtra : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 96 + stackExtra ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 96#64)
    (hunsaved : RehashUnsavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x224)
      (ctx ∗ regsOwn rb ∗
        rehashSavedStackOwn rb0 ∗
        StackBelow (rb0.sp - 96#64) stackExtra ∗
        Q)
      (rehashExitPost rb0 stackExtra Q) := by
  have hsp_lt : rb0.sp.toNat < 2 ^ 64 := rb0.sp.isLt
  have h96 : (96#64 : BitVec 64).toNat = 96 := rfl
  have hsub_toNat : (rb0.sp - 96#64).toNat = rb0.sp.toNat - 96 := by
    have hle : (96#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def, h96]; omega
    rw [BitVec.toNat_sub_of_le hle, h96]
  have hsp1_al : (rb0.sp - 96#64).toNat % 16 = 0 := by omega
  have hsp1_bnd : (rb0.sp - 96#64).toNat + 96 ≤ 2 ^ 64 := by omega
  have hrb_norm : rb = { rb with sp := rb0.sp - 96#64, x28 := rb0.x28 } := by
    cases rb; simp only at hrb_sp; have hx28 := hunsaved.x28_eq; simp only at hx28
    subst hrb_sp hx28; rfl
  have hd8 := hunsaved.d8_eq
  have hd9 := hunsaved.d9_eq
  have hd10 := hunsaved.d10_eq
  have hd11 := hunsaved.d11_eq
  have hd12 := hunsaved.d12_eq
  have hd13 := hunsaved.d13_eq
  have hd14 := hunsaved.d14_eq
  have hd15 := hunsaved.d15_eq
  unfold rehashSavedStackOwn
  dsimp only
  conv => arg 3; rw [hrb_norm]
  sym_steps 8
  sym_stack_free
  rw [show stackExtra + 96 = 96 + stackExtra by omega]
  sym_ret

/-- Typed `cmlt v1.8b, v1.8b, #0` stepper updating `rb.simd.v1 := Pure.pureCmltZero8b rb.simd.v1`
    directly by definitional equality. -/
theorem step_atom_cmlt8b_v1 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} (off : Nat)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hoff_u64 : off + 4 < 2 ^ 64 := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.simdTwoRegMisc false false 0b00#2 0b01010#5 1#5 1#5) := by decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v1 := Pure.pureCmltZero8b rb.simd.v1 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_cmlt8b (off := off) (rn := 1#5) (rd := 1#5) hctx (1#5) (1#5) rfl rfl
    hoff_align hoff_bound hoff_u64 hnone halign_atom hdec hcont

/-- Typed `cmlt v0.8b, v0.8b, #0` stepper updating `rb.simd.v0 := Pure.pureCmltZero8b rb.simd.v0`. -/
theorem step_atom_cmlt8b_v0 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} (off : Nat)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hoff_u64 : off + 4 < 2 ^ 64 := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.simdTwoRegMisc false false 0b00#2 0b01010#5 0#5 0#5) := by decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v0 := Pure.pureCmltZero8b rb.simd.v0 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_cmlt8b (off := off) (rn := 0#5) (rd := 0#5) hctx (0#5) (0#5) rfl rfl
    hoff_align hoff_bound hoff_u64 hnone halign_atom hdec hcont

/-- Typed `cmlt v3.8b, v2.8b, #0` stepper updating `rb.simd.v3 := Pure.pureCmltZero8b rb.simd.v2`
    (used by `hashbrown_insert` at `+0x98`). -/
theorem step_atom_cmlt8b_v2_to_v3 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} (off : Nat)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hoff_u64 : off + 4 < 2 ^ 64 := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.simdTwoRegMisc false false 0b00#2 0b01010#5 2#5 3#5) := by decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v3 := Pure.pureCmltZero8b rb.simd.v2 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_cmlt8b (off := off) (rn := 2#5) (rd := 3#5) hctx (2#5) (3#5) rfl rfl
    hoff_align hoff_bound hoff_u64 hnone halign_atom hdec hcont

/-- Typed `cmge v0.8b, v0.8b, #0` stepper updating `rb.simd.v0 := Pure.pureCmgeZero8b rb.simd.v0`. -/
theorem step_atom_cmge8b_v0 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} (off : Nat)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hoff_u64 : off + 4 < 2 ^ 64 := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.simdTwoRegMisc false true 0b00#2 0b01000#5 0#5 0#5) := by decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v0 := Pure.pureCmgeZero8b rb.simd.v0 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_cmge8b (off := off) (rn := 0#5) (rd := 0#5) hctx (0#5) (0#5) rfl rfl
    hoff_align hoff_bound hoff_u64 hnone halign_atom hdec hcont

/-- Typed `umaxv b2, v2.8b` stepper updating `rb.simd.v2 := Pure.pureUmaxv8b rb.simd.v2`. -/
theorem step_atom_umaxv8b_v2 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} (off : Nat)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hoff_u64 : off + 4 < 2 ^ 64 := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.simdAcrossLanes false true 0b00#2 0b01010#5 2#5 2#5) := by decide)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v2 := Pure.pureUmaxv8b rb.simd.v2 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_umaxv8b (off := off) (rn := 2#5) (rd := 2#5) hctx (2#5) (2#5) rfl rfl
    hoff_align hoff_bound hoff_u64 hnone halign_atom hdec hcont

section RehashSimdSites
set_option maxRecDepth 16384

private theorem step_rehash_cmlt_0x98 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hcont : Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x9c)
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v1 := Pure.pureCmltZero8b rb.simd.v1 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x98)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_cmlt8b_v1 0x98 hctx (hcont := hcont)

private theorem step_rehash_cmlt_0xe8 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hcont : Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0xec)
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v0 := Pure.pureCmltZero8b rb.simd.v0 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0xe8)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_cmlt8b_v0 0xe8 hctx (hcont := hcont)

private theorem step_rehash_cmlt_0x190 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hcont : Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x194)
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v0 := Pure.pureCmltZero8b rb.simd.v0 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x190)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_cmlt8b_v0 0x190 hctx (hcont := hcont)

private theorem step_rehash_cmlt_0x1a4 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hcont : Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x1a8)
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v0 := Pure.pureCmltZero8b rb.simd.v0 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x1a4)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_cmlt8b_v0 0x1a4 hctx (hcont := hcont)

theorem step_rehash_cmge_0x2fc {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hcont : Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x300)
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v0 := Pure.pureCmgeZero8b rb.simd.v0 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x2fc)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_cmge8b_v0 0x2fc hctx (hcont := hcont)

theorem step_rehash_cmge_0x320 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hcont : Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x324)
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v0 := Pure.pureCmgeZero8b rb.simd.v0 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x320)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_cmge8b_v0 0x320 hctx (hcont := hcont)

theorem step_rehash_cmlt_0x354 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hcont : Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x358)
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v0 := Pure.pureCmltZero8b rb.simd.v0 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x354)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_cmlt8b_v0 0x354 hctx (hcont := hcont)

theorem step_rehash_cmlt_0x3c4 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hcont : Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x3c8)
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v0 := Pure.pureCmltZero8b rb.simd.v0 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x3c4)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_cmlt8b_v0 0x3c4 hctx (hcont := hcont)

theorem step_rehash_cmlt_0x3d8 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hcont : Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x3dc)
      (ctx ∗ regsOwn { rb with simd := { rb.simd with v0 := Pure.pureCmltZero8b rb.simd.v0 } } ∗ R) post) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x3d8)
      (ctx ∗ regsOwn rb ∗ R) post :=
  step_atom_cmlt8b_v0 0x3d8 hctx (hcont := hcont)

end RehashSimdSites

/-- Inner 8-byte control conversion loop (`+0x90..+0xa4`, `0x225740..0x225754`). -/
private theorem rehash_convert_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame postRes : SepProp} [SepPersistent ctx]
    (rb0 : MachineRegs) (ctrl x0v x20v x22v x23v x24v : BitVec 64)
    (initBs : List (BitVec 8)) (totalWords stackExtra : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hbnd_tot : 8 * totalWords ≤ initBs.length)
    (hlen_u64 : initBs.length < 2 ^ 64)
    (hctrl_va : ctrl.toNat + initBs.length ≤ 2 ^ 64)
    (hcont :
      ∀ rb_after : MachineRegs,
        RehashUnsavedPreserved rb0 rb_after →
        rb_after.sp = rb0.sp - 96#64 →
        rb_after.x0 = x0v →
        rb_after.x19 = ctrl →
        rb_after.x20 = x20v →
        rb_after.x22 = x22v →
        rb_after.x23 = x23v →
        rb_after.x24 = x24v →
        Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0xa8)
          (ctx ∗ regsOwn rb_after ∗
            ptsTo ctrl .full (convPrefix initBs (8 * totalWords)) ∗
            frame)
          (rehashExitPost rb0 stackExtra postRes)) :
    ∀ (rem wIdx : Nat) (rb : MachineRegs),
      wIdx + (rem + 1) = totalWords →
      RehashUnsavedPreserved rb0 rb →
      rb.sp = rb0.sp - 96#64 →
      rb.x0 = x0v →
      rb.x8 = BitVec.ofNat 64 (rem + 1) →
      rb.x9 = ctrl + BitVec.ofNat 64 (8 * wIdx) →
      rb.x19 = ctrl →
      rb.x20 = x20v →
      rb.x22 = x22v →
      rb.x23 = x23v →
      rb.x24 = x24v →
      rb.simd.v0.truncate 64 = Pure.BITMASK_MASK →
      Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x90)
        (ctx ∗ regsOwn rb ∗
          ptsTo ctrl .full (convPrefix initBs (8 * wIdx)) ∗
          frame)
        (rehashExitPost rb0 stackExtra postRes) := by
  intro rem
  induction rem with
  | zero =>
    intro wIdx rb htot hunsaved hsp hx0 hx8 hx9 hx19 hx20 hx22 hx23 hx24 hv0
    have hbnd_w : 8 * wIdx + 8 ≤ initBs.length := by omega
    have hbnd_c : 8 * wIdx + 8 ≤ (convPrefix initBs (8 * wIdx)).length := by
      rw [convPrefix_length]; exact hbnd_w
    have hlen_c : (convPrefix initBs (8 * wIdx)).length < 2 ^ 64 := by
      rw [convPrefix_length]; exact hlen_u64
    have hfocus := ptsTo_focus_u64 ctrl .full (convPrefix initBs (8 * wIdx)) hbnd_c hlen_c
    rw [leWord64_convPrefix_self initBs hbnd_w] at hfocus
    have hrb_norm : rb = { rb with x8 := 1#64, x9 := ctrl + BitVec.ofNat 64 (8 * wIdx) } := by
      cases rb; simp only at hx8 hx9; subst hx8 hx9; rfl
    conv => arg 3; rw [hrb_norm, hfocus]
    -- `+0x90: ldr d1, [x9]`, `+0x94: subs x8, x8, #1`
    sym_step; sym_step
    -- `+0x98: cmlt v1.8b, v1.8b, #0`
    refine step_rehash_cmlt_0x98 hcode ?_
    -- `+0x9c: orr v1.8b, v1.8b, v0.8b`, `+0xa0: str d1, [x9], #8`
    sym_step; sym_step
    have horr_bytes :
        leBytes64
          ((Pure.pureCmltZero8b ((Pure.leWord64 initBs (8 * wIdx)).zeroExtend 128) |||
              rb.simd.v0).truncate 64) =
          (leBytes64 (Pure.leWord64 initBs (8 * wIdx))).map Pure.rehashCtrlByte := by
      rw [truncate64_or128, hv0]
      exact Pure.rehashCtrlWord64_leBytes64 _
    have hunfocus := ptsTo_unfocus_u64 ctrl .full (convPrefix initBs (8 * wIdx))
      ((leBytes64 (Pure.leWord64 initBs (8 * wIdx))).map Pure.rehashCtrlByte)
      hbnd_c (by simp) hlen_c
    rw [convPrefix_step_eight initBs hbnd_w,
        show 8 * wIdx + 8 = 8 * totalWords by omega] at hunfocus
    conv =>
      arg 3
      rw [horr_bytes,
          ← sepConj_assoc
            (ptsTo (ctrl + BitVec.ofNat 64 (8 * wIdx)) .full
              ((leBytes64 (Pure.leWord64 initBs (8 * wIdx))).map Pure.rehashCtrlByte))
            (ptsToSliceHole ctrl .full (convPrefix initBs (8 * wIdx)) (8 * wIdx) 8),
          hunfocus]
    -- `+0xa4: b.ne +0x90` (1 - 1 == 0, falls through to `+0xa8`)
    sym_steps 1
    exact hcont _
      { x28_eq := hunsaved.x28_eq
        d8_eq := hunsaved.d8_eq, d9_eq := hunsaved.d9_eq
        d10_eq := hunsaved.d10_eq, d11_eq := hunsaved.d11_eq
        d12_eq := hunsaved.d12_eq, d13_eq := hunsaved.d13_eq
        d14_eq := hunsaved.d14_eq, d15_eq := hunsaved.d15_eq }
      hsp hx0 hx19 hx20 hx22 hx23 hx24
  | succ rem' ih =>
    intro wIdx rb htot hunsaved hsp hx0 hx8 hx9 hx19 hx20 hx22 hx23 hx24 hv0
    have hbnd_w : 8 * wIdx + 8 ≤ initBs.length := by omega
    have hbnd_c : 8 * wIdx + 8 ≤ (convPrefix initBs (8 * wIdx)).length := by
      rw [convPrefix_length]; exact hbnd_w
    have hlen_c : (convPrefix initBs (8 * wIdx)).length < 2 ^ 64 := by
      rw [convPrefix_length]; exact hlen_u64
    have hfocus := ptsTo_focus_u64 ctrl .full (convPrefix initBs (8 * wIdx)) hbnd_c hlen_c
    rw [leWord64_convPrefix_self initBs hbnd_w] at hfocus
    have hrb_norm :
        rb = { rb with x8 := BitVec.ofNat 64 (rem' + 2), x9 := ctrl + BitVec.ofNat 64 (8 * wIdx) } := by
      cases rb; simp only at hx8 hx9; subst hx8 hx9; rfl
    conv => arg 3; rw [hrb_norm, hfocus]
    sym_step; sym_step
    refine step_rehash_cmlt_0x98 hcode ?_
    sym_step; sym_step
    have horr_bytes :
        leBytes64
          ((Pure.pureCmltZero8b ((Pure.leWord64 initBs (8 * wIdx)).zeroExtend 128) |||
              rb.simd.v0).truncate 64) =
          (leBytes64 (Pure.leWord64 initBs (8 * wIdx))).map Pure.rehashCtrlByte := by
      rw [truncate64_or128, hv0]
      exact Pure.rehashCtrlWord64_leBytes64 _
    have hunfocus := ptsTo_unfocus_u64 ctrl .full (convPrefix initBs (8 * wIdx))
      ((leBytes64 (Pure.leWord64 initBs (8 * wIdx))).map Pure.rehashCtrlByte)
      hbnd_c (by simp) hlen_c
    rw [convPrefix_step_eight initBs hbnd_w,
        show 8 * wIdx + 8 = 8 * (wIdx + 1) by omega] at hunfocus
    conv =>
      arg 3
      rw [horr_bytes,
          ← sepConj_assoc
            (ptsTo (ctrl + BitVec.ofNat 64 (8 * wIdx)) .full
              ((leBytes64 (Pure.leWord64 initBs (8 * wIdx))).map Pure.rehashCtrlByte))
            (ptsToSliceHole ctrl .full (convPrefix initBs (8 * wIdx)) (8 * wIdx) 8),
          hunfocus]
    -- `+0xa4: b.ne +0x90`: `rem' + 2 ≠ 1`!
    have hne_cond :
        ConditionHolds .NE (subPState (BitVec.ofNat 64 (rem' + 2)) 1#64) = true := by
      have hne_bv : BitVec.ofNat 64 (rem' + 2) ≠ 1#64 := by
        intro heq
        have hnat := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
        change rem' + 2 = 1 at hnat
        omega
      simp [hne_bv]
    sym_branch hbr
    · -- Taken (`+0x90`)
      have hx8_next : BitVec.ofNat 64 (rem' + 2) - 1#64 = BitVec.ofNat 64 (rem' + 1) := by
        apply BitVec.eq_of_toNat_eq
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        have hr2 : (BitVec.ofNat 64 (rem' + 2)).toNat = rem' + 2 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hle : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 (rem' + 2) := by
          rw [BitVec.le_def, h1, hr2]; omega
        rw [BitVec.toNat_sub_of_le hle, hr2, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      have hx9_next :
          ctrl + BitVec.ofNat 64 (8 * wIdx + 8) = ctrl + BitVec.ofNat 64 (8 * (wIdx + 1)) := by
        apply congrArg (ctrl + ·)
        apply congrArg (BitVec.ofNat 64)
        omega
      exact ih (wIdx + 1) _ (by omega)
        { x28_eq := hunsaved.x28_eq
          d8_eq := hunsaved.d8_eq, d9_eq := hunsaved.d9_eq
          d10_eq := hunsaved.d10_eq, d11_eq := hunsaved.d11_eq
          d12_eq := hunsaved.d12_eq, d13_eq := hunsaved.d13_eq
          d14_eq := hunsaved.d14_eq, d15_eq := hunsaved.d15_eq }
        hsp hx0 hx8_next hx9_next hx19 hx20 hx22 hx23 hx24 hv0

private theorem initBs_take_buckets {k : Nat} (entries : List Pure.BucketEntry)
    (_hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k) :
    (Pure.mirrorCtrlBytes (2 ^ k) (entries.map Pure.BucketEntry.ctrlByte)).take (2 ^ k) =
      entries.map Pure.BucketEntry.ctrlByte := by
  have hp : (entries.map Pure.BucketEntry.ctrlByte).length = 2 ^ k := by simp [hlen]
  unfold Pure.mirrorCtrlBytes
  split
  · rw [List.append_assoc, List.take_append, hp, Nat.sub_self, List.take_zero, List.append_nil,
        List.take_of_length_le (by omega)]
  · rw [List.take_append, hp, Nat.sub_self, List.take_zero, List.append_nil,
        List.take_of_length_le (by omega)]

private theorem split_twelve_four_four_four (ctrl : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 12) (_hva : ctrl.toNat + 12 ≤ 2 ^ 64) :
    ptsTo ctrl .full bs =
      (ptsTo ctrl .full (bs.take 4) ∗
        ptsTo (ctrl + 4#64) .full ((bs.drop 4).take 4) ∗
        ptsTo (ctrl + 8#64) .full (bs.drop 8)) := by
  have hsplit1 : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
  have hsplit2 : bs.take 8 = bs.take 4 ++ (bs.drop 4).take 4 := by
    simpa using take_add_eq_take_append_drop_take bs 4 4
  have ht4 : (bs.take 4).length = 4 := by simp [hlen]
  have hd4 : ((bs.drop 4).take 4).length = 4 := by simp [hlen]
  have hd8 : (bs.drop 8).length = 4 := by simp [hlen]
  conv => lhs; rw [hsplit1, hsplit2, List.append_assoc]
  rw [ptsTo_append (by rw [ht4, List.length_append, hd4, hd8]; omega),
      ht4,
      ptsTo_append (by rw [hd4, hd8]; omega),
      hd4]
  have hc4 : ctrl + BitVec.ofNat 64 4 = ctrl + 4#64 := rfl
  have hc8 : (ctrl + BitVec.ofNat 64 4) + BitVec.ofNat 64 4 = ctrl + 8#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hc8, hc4]

private theorem join_twelve_after_memmove (ctrl : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 12) (_hva : ctrl.toNat + 12 ≤ 2 ^ 64) :
    (ptsTo ctrl .full (bs.take 4) ∗
      ptsTo (ctrl + 4#64) .full ((bs.drop 4).take 4) ∗
      ptsTo (ctrl + 8#64) .full (bs.take 4)) =
      ptsTo ctrl .full (bs.take 8 ++ bs.take 4) := by
  have hsplit2 : bs.take 8 = bs.take 4 ++ (bs.drop 4).take 4 := by
    simpa using take_add_eq_take_append_drop_take bs 4 4
  have ht4 : (bs.take 4).length = 4 := by simp [hlen]
  have hd4 : ((bs.drop 4).take 4).length = 4 := by simp [hlen]
  conv => rhs; rw [hsplit2, List.append_assoc]
  rw [ptsTo_append (by rw [ht4, List.length_append, hd4, ht4]; omega),
      ht4,
      ptsTo_append (by rw [hd4, ht4]; omega),
      hd4]
  have hc4 : ctrl + BitVec.ofNat 64 4 = ctrl + 4#64 := rfl
  have hc8 : (ctrl + BitVec.ofNat 64 4) + BitVec.ofNat 64 4 = ctrl + 8#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hc8, hc4]

theorem reaches_frame_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R1 R2 : SepProp} {rb1 : MachineRegs} {post : BitVec 64 → SepProp}
    (htail : Reaches onExit pc (ctx ∗ regsOwn rb1 ∗ R2) post)
    (hframe : R1 ⊢ R2) :
    Reaches onExit pc (ctx ∗ regsOwn rb1 ∗ R1) post :=
  Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb1) hframe)) htail

/-- Control-byte conversion and mirror refresh (`+0x78..+0xb8` and `+0x454..+0x46c`),
    transforming `mirrorCtrlBytes (2^k) (entries.map ctrlByte)` into
    `mirrorCtrlBytes (2^k) ((entries.map rehashInitCtrlEntry).map ctrlByte)`. -/
theorem rehash_convert_and_mirror_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame postRes : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (mapPtr : BitVec 64) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) (k stackExtra : Nat)
    (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hmemmove : ∀ dstBs srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (MuslRust.memmoveSpec .full dstBs srcBs))
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hlen : entries.length = 2 ^ k)
    (hsp1_al : (rb0.sp - 96#64).toNat % 16 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hctrl_va : h.ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hunsaved : RehashUnsavedPreserved rb0 rb)
    (hsp : rb.sp = rb0.sp - 96#64)
    (hx0 : rb.x0 = mapPtr)
    (hx8 : rb.x8 = (BitVec.ofNat 64 (2 ^ k)) >>> 3)
    (hx20 : rb.x20 = BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k)))
    (hx22 : rb.x22 = h.items)
    (hx23 : rb.x23 = BitVec.ofNat 64 (2 ^ k - 1))
    (hx24 : rb.x24 = BitVec.ofNat 64 (2 ^ k))
    (hcont :
      ∀ rb_b8 : MachineRegs,
        RehashUnsavedPreserved rb0 rb_b8 →
        rb_b8.sp = rb0.sp - 96#64 →
        rb_b8.x0 = mapPtr →
        rb_b8.x19 = h.ctrl →
        rb_b8.x20 = BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k)) →
        rb_b8.x22 = h.items →
        rb_b8.x23 = BitVec.ofNat 64 (2 ^ k - 1) →
        rb_b8.x24 = BitVec.ofNat 64 (2 ^ k) →
        Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0xb8)
          (ctx ∗ regsOwn rb_b8 ∗
            ptsTo h.ctrl .full
              (Pure.mirrorCtrlBytes (2 ^ k)
                ((entries.map Pure.rehashInitCtrlEntry).map Pure.BucketEntry.ctrlByte)) ∗
            ptsToU64 mapPtr .full h.ctrl ∗
            StackBelow (rb0.sp - 96#64) stackExtra ∗
            frame)
          (rehashExitPost rb0 stackExtra postRes)) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x78)
      (ctx ∗ regsOwn rb ∗
        ptsTo h.ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (entries.map Pure.BucketEntry.ctrlByte)) ∗
        ptsToU64 mapPtr .full h.ctrl ∗
        StackBelow (rb0.sp - 96#64) stackExtra ∗
        frame)
      (rehashExitPost rb0 stackExtra postRes) := by
  have ⟨hb4, hb_max⟩ := pow2_bounds_of_inv hk2 hk30
  have hb48 : 2 ^ k = 4 ∨ 8 ≤ 2 ^ k := by
    by_cases hk : k = 2
    · left; subst hk; rfl
    · right; exact Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
  let initBs := Pure.mirrorCtrlBytes (2 ^ k) (entries.map Pure.BucketEntry.ctrlByte)
  have hinit_len : initBs.length = 2 ^ k + 8 :=
    Pure.mirrorCtrlBytes_length (by simp [hlen]) hb48
  have hx24_ne : BitVec.ofNat 64 (2 ^ k) ≠ 0#64 := by
    intro hz
    have hnat := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
    change 2 ^ k = 0 at hnat; omega
  have hrb_norm :
      rb = { rb with
        sp := rb0.sp - 96#64, x0 := mapPtr,
        x8 := (BitVec.ofNat 64 (2 ^ k)) >>> 3,
        x20 := BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k)),
        x22 := h.items,
        x23 := BitVec.ofNat 64 (2 ^ k - 1),
        x24 := BitVec.ofNat 64 (2 ^ k) } := by
    cases rb; simp only at hsp hx0 hx8 hx20 hx22 hx23 hx24
    subst hsp hx0 hx8 hx20 hx22 hx23 hx24; rfl
  conv => arg 3; rw [hrb_norm]
  -- `+0x78: cbz x24, +0x21c` (not taken since `x24 ≠ 0`)
  sym_branch hcbz
  · exfalso
    simp [hx24_ne] at hcbz
  · -- `+0x7c: movi v0.8b, #0x80`, `+0x80: ldr x19, [x0]`, `+0x84: tst x24, #7`,
    -- `+0x88: cinc x8, x8, ne`, `+0x8c: mov x9, x19`
    sym_steps 5
    by_cases hk_eq2 : k = 2
    · -- `k = 2` (`buckets = 4`, `totalWords = 1`)
      subst hk_eq2
      conv =>
        arg 3
        rw [(convPrefix_zero (Pure.mirrorCtrlBytes (2 ^ 2) (entries.map Pure.BucketEntry.ctrlByte))).symm,
            ← sepConj_assoc (ptsToU64 mapPtr .full h.ctrl) (ptsTo h.ctrl .full _),
            sepConj_comm (ptsToU64 mapPtr .full h.ctrl) (ptsTo h.ctrl .full _),
            sepConj_assoc (ptsTo h.ctrl .full _) (ptsToU64 mapPtr .full h.ctrl)]
      apply (rehash_convert_loop_ok rb0 h.ctrl mapPtr
        (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ 2))) h.items
        (BitVec.ofNat 64 (2 ^ 2 - 1)) (BitVec.ofNat 64 (2 ^ 2))
        initBs 1 stackExtra hcode
        (by rw [hinit_len]; omega)
        (by rw [hinit_len]; omega)
        (by rw [hinit_len]; exact hctrl_va)
        (?_) 0 0)
      · rfl
      · exact
          { x28_eq := hunsaved.x28_eq
            d8_eq := hunsaved.d8_eq, d9_eq := hunsaved.d9_eq
            d10_eq := hunsaved.d10_eq, d11_eq := hunsaved.d11_eq
            d12_eq := hunsaved.d12_eq, d13_eq := hunsaved.d13_eq
            d14_eq := hunsaved.d14_eq, d15_eq := hunsaved.d15_eq }
      · rfl
      · rfl
      · dsimp only; decide
      · simp
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · dsimp only; decide
      intro rb_a huns_a hsp_a hx0_a hx19_a hx20_a hx22_a hx23_a hx24_a
      have hrb_a :
          rb_a = { rb_a with
            sp := rb0.sp - 96#64, x0 := mapPtr, x19 := h.ctrl,
            x20 := BitVec.ofNat 64 (Pure.fullCapacity 4),
            x22 := h.items, x23 := 3#64, x24 := 4#64 } := by
        cases rb_a; simp only at hsp_a hx0_a hx19_a hx20_a hx22_a hx23_a hx24_a
        subst hsp_a hx0_a hx19_a hx20_a hx22_a hx23_a hx24_a; rfl
      conv => arg 3; rw [hrb_a]
      -- `+0xa8: cmp x24, #8`, `+0xac: b.lo +0x454` (`4 < 8` taken!)
      -- `+0x454: mov x21, x0`, `+0x458: add x0, x19, #8`, `+0x45c: add x2, x23, #1`, `+0x460: mov x1, x19`
      sym_steps 6
      let step1 := convPrefix initBs 8
      have hstep1_len : step1.length = 12 := by
        rw [convPrefix_length, hinit_len]
      have hsplit := split_twelve_four_four_four h.ctrl step1 hstep1_len hctrl_va
      conv => arg 3; rw [show convPrefix initBs (8 * 1) = step1 from rfl, hsplit]
      have htgt_mm : pl.callTarget reserveRehashAtom.id 0x464 (.sym "memmove" false) =
          pl.symAddr "memmove" := by
        rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hpl_app.ven_rehash_memmove]; rfl
      have hsp_cur : (rb0.sp - 96#64).toNat % 16 = 0 := hsp1_al
      have hd_len : (step1.drop 8).length = 4 := by simp [hstep1_len]
      have hs_len : (step1.take 4).length = 4 := by simp [hstep1_len]
      have hdst_va : (h.ctrl + 8#64).toNat + 4 ≤ 2 ^ 64 := by
        have hc8 : (8#64 : BitVec 64).toNat = 8 := rfl
        rw [BitVec.toNat_add, hc8, Nat.mod_eq_of_lt (by omega)]; omega
      have hsrc_va : h.ctrl.toNat + 4 ≤ 2 ^ 64 := by omega
      have hmm :
          AbiCallOk onExit (pl.symAddr "memmove") ctx
            (MuslRust.memcpySpec .full (step1.drop 8) (step1.take 4)) :=
        hmemmove (step1.drop 8) (step1.take 4)
      sym_call hmm
      -- Re-join the 3 4-byte chunks into `step1.take 8 ++ step1.take 4`
      have hjoin := join_twelve_after_memmove h.ctrl step1 hstep1_len hctrl_va
      have hrefresh :
          step1.take 8 ++ step1.take 4 =
            Pure.mirrorCtrlBytes (2 ^ 2)
              ((entries.map Pure.rehashInitCtrlEntry).map Pure.BucketEntry.ctrlByte) := by
        rw [Pure.map_ctrlByte_rehashInitCtrlEntry]
        exact Pure.mirrorCtrlBytes_four_rehash (by simp [hlen])
      -- `+0x468: mov x0, x21`, `+0x46c: b +0xb8`
      sym_steps 2
      apply reaches_frame_regs
      · apply hcont
        · have hcs' := rehashUnsaved_of_calleeSaved hcs
          exact
            { x28_eq := huns_a.x28_eq
              d8_eq := hcs'.d8_eq.trans huns_a.d8_eq
              d9_eq := hcs'.d9_eq.trans huns_a.d9_eq
              d10_eq := hcs'.d10_eq.trans huns_a.d10_eq
              d11_eq := hcs'.d11_eq.trans huns_a.d11_eq
              d12_eq := hcs'.d12_eq.trans huns_a.d12_eq
              d13_eq := hcs'.d13_eq.trans huns_a.d13_eq
              d14_eq := hcs'.d14_eq.trans huns_a.d14_eq
              d15_eq := hcs'.d15_eq.trans huns_a.d15_eq }
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
      · rw [← hrefresh, ← hjoin]
        sep_cancel
    · -- `3 ≤ k ≤ 30` (`8 ≤ 2 ^ k`, `totalWords = 2 ^ (k - 3)`)
      have hk3 : 3 ≤ k := by omega
      have hpow_split : 2 ^ k = 8 * 2 ^ (k - 3) := by
        conv => lhs; rw [show k = 3 + (k - 3) by omega, Nat.pow_add]
      have hm_pos : 1 ≤ 2 ^ (k - 3) := Nat.one_le_pow _ _ (by decide)
      have hm_max : 2 ^ (k - 3) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by omega) (by omega)
      have hand0 : (BitVec.ofNat 64 (2 ^ k) &&& 7#64) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        change (2 ^ k) &&& 7 = 0
        rw [hpow_split, Nat.and_two_pow_sub_one_eq_mod (n := 3)]
        omega
      have hx8_words :
          (if (BitVec.ofNat 64 (2 ^ k) &&& 7#64 == 0#64) = true
           then (BitVec.ofNat 64 (2 ^ k)) >>> 3
           else ((BitVec.ofNat 64 (2 ^ k)) >>> 3) + 1#64) =
            BitVec.ofNat 64 ((2 ^ (k - 3) - 1) + 1) := by
        rw [hand0]; simp only [beq_self_eq_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.shiftRight_eq_div_pow, hpow_split]
        omega
      conv =>
        arg 3
        rw [(convPrefix_zero (Pure.mirrorCtrlBytes (2 ^ k) (entries.map Pure.BucketEntry.ctrlByte))).symm,
            ← sepConj_assoc (ptsToU64 mapPtr .full h.ctrl) (ptsTo h.ctrl .full _),
            sepConj_comm (ptsToU64 mapPtr .full h.ctrl) (ptsTo h.ctrl .full _),
            sepConj_assoc (ptsTo h.ctrl .full _) (ptsToU64 mapPtr .full h.ctrl)]
      apply (rehash_convert_loop_ok rb0 h.ctrl mapPtr
        (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k))) h.items
        (BitVec.ofNat 64 (2 ^ k - 1)) (BitVec.ofNat 64 (2 ^ k))
        initBs (2 ^ (k - 3)) stackExtra hcode
        (by rw [← hpow_split, hinit_len]; omega)
        (by rw [hinit_len]; omega)
        (by rw [hinit_len]; exact hctrl_va)
        (?_) (2 ^ (k - 3) - 1) 0)
      · omega
      · exact
          { x28_eq := hunsaved.x28_eq
            d8_eq := hunsaved.d8_eq, d9_eq := hunsaved.d9_eq
            d10_eq := hunsaved.d10_eq, d11_eq := hunsaved.d11_eq
            d12_eq := hunsaved.d12_eq, d13_eq := hunsaved.d13_eq
            d14_eq := hunsaved.d14_eq, d15_eq := hunsaved.d15_eq }
      · rfl
      · rfl
      · exact hx8_words
      · simp
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · dsimp only; decide
      intro rb_a huns_a hsp_a hx0_a hx19_a hx20_a hx22_a hx23_a hx24_a
      rw [← hpow_split]
      let convBs := convPrefix initBs (2 ^ k)
      have hconv_len : convBs.length = 2 ^ k + 8 := by rw [convPrefix_length, hinit_len]
      have hrb_a :
          rb_a = { rb_a with
            sp := rb0.sp - 96#64, x0 := mapPtr, x19 := h.ctrl,
            x20 := BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k)),
            x22 := h.items, x23 := BitVec.ofNat 64 (2 ^ k - 1),
            x24 := BitVec.ofNat 64 (2 ^ k) } := by
        cases rb_a; simp only at hsp_a hx0_a hx19_a hx20_a hx22_a hx23_a hx24_a
        subst hsp_a hx0_a hx19_a hx20_a hx22_a hx23_a hx24_a; rfl
      have hge8_cond :
          ConditionHolds .CC (subPState (BitVec.ofNat 64 (2 ^ k)) 8#64) = false := by
        have hcc : ConditionHolds .CC (subPState (BitVec.ofNat 64 (2 ^ k)) 8#64) =
            decide (BitVec.ofNat 64 (2 ^ k) < 8#64) := by simp
        rw [hcc, decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)]
        change ¬ 2 ^ k < 8
        omega
      conv => arg 3; rw [hrb_a]
      -- `+0xa8: cmp x24, #8; +0xac: b.lo +0x454` (auto-pruned via `hge8_cond` since `8 ≤ 2 ^ k`)
      sym_step
      sym_branch _hlo
      -- `+0xb0: ldr x8, [x19]`
      have hfocus0 := ptsTo_focus_u64 h.ctrl .full convBs
        (off := 0) (by rw [hconv_len]; omega) (by rw [hconv_len]; omega)
      have hadd0 : h.ctrl + BitVec.ofNat 64 0 = h.ctrl := by simp
      rw [hadd0] at hfocus0
      conv => arg 3; rw [hfocus0]
      sym_step
      have hunfocus0 := ptsTo_unfocus_u64 h.ctrl .full convBs
        (leBytes64 (Pure.leWord64 convBs 0))
        (off := 0) (by rw [hconv_len]; omega) rfl (by rw [hconv_len]; omega)
      have hrest0 :
          convBs.take 0 ++ leBytes64 (Pure.leWord64 convBs 0) ++ convBs.drop (0 + 8) =
            convBs := by
        rw [List.take_zero, List.nil_append,
            AtomSep.Pure.leBytes64_word64OfBytesLE (by rw [hconv_len]; omega),
            List.drop_zero]
        exact List.take_append_drop 8 convBs
      rw [hadd0, hrest0] at hunfocus0
      conv =>
        arg 3
        rw [← sepConj_assoc
              (ptsTo h.ctrl .full (leBytes64 (Pure.leWord64 convBs 0)))
              (ptsToSliceHole h.ctrl .full convBs 0 8),
            hunfocus0]
      -- `+0xb4: str x8, [x19, x24]`
      have hfocus_end := ptsTo_focus_u64 h.ctrl .full convBs
        (off := 2 ^ k) (by rw [hconv_len]; omega) (by rw [hconv_len]; omega)
      conv => arg 3; rw [hfocus_end]
      sym_step
      have hunfocus_end := ptsTo_unfocus_u64 h.ctrl .full convBs
        (leBytes64 (Pure.leWord64 convBs 0))
        (off := 2 ^ k) (by rw [hconv_len]; omega) rfl (by rw [hconv_len]; omega)
      let mapped := (entries.map Pure.BucketEntry.ctrlByte).map Pure.rehashCtrlByte
      have htake_k : convBs.take (2 ^ k) = mapped := by
        dsimp only [convBs]
        rw [convPrefix_take_self initBs (by rw [hinit_len]; omega)]
        dsimp only [initBs]
        rw [initBs_take_buckets entries hk2 hlen]
      have hw0_eq : leBytes64 (Pure.leWord64 convBs 0) = mapped.take 8 := by
        rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by rw [hconv_len]; omega), List.drop_zero]
        calc
          convBs.take 8 = (convBs.take (2 ^ k)).take 8 := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          _ = mapped.take 8 := by rw [htake_k]
      have hdrop_end : convBs.drop (2 ^ k + 8) = [] :=
        List.drop_eq_nil_of_le (Nat.le_of_eq hconv_len)
      have hrefresh :
          convBs.take (2 ^ k) ++ leBytes64 (Pure.leWord64 convBs 0) ++ convBs.drop (2 ^ k + 8) =
            Pure.mirrorCtrlBytes (2 ^ k)
              ((entries.map Pure.rehashInitCtrlEntry).map Pure.BucketEntry.ctrlByte) := by
        rw [htake_k, hw0_eq, hdrop_end, List.append_nil,
            Pure.map_ctrlByte_rehashInitCtrlEntry]
        exact Pure.mirrorCtrlBytes_ge_eight_rehash (by omega) (by simp [hlen])
      rw [hrefresh] at hunfocus_end
      conv =>
        arg 3
        rw [← sepConj_assoc
              (ptsTo (h.ctrl + BitVec.ofNat 64 (2 ^ k)) .full
                (leBytes64 (Pure.leWord64 convBs 0)))
              (ptsToSliceHole h.ctrl .full convBs (2 ^ k) 8),
            hunfocus_end]
      apply hcont
      · exact
          { x28_eq := huns_a.x28_eq
            d8_eq := huns_a.d8_eq, d9_eq := huns_a.d9_eq
            d10_eq := huns_a.d10_eq, d11_eq := huns_a.d11_eq
            d12_eq := huns_a.d12_eq, d13_eq := huns_a.d13_eq
            d14_eq := huns_a.d14_eq, d15_eq := huns_a.d15_eq }
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl

/-! ## 3. `rehash_in_place` Slot Relocation Loop (`+0xb8..+0x228`, `0x225768..0x2258d8`) -/

theorem tableOptSlotsOwn_focus (ctrl : BitVec 64)
    (slots : List (Option (BitVec 64 × BitVec 64))) {idx : Nat} (hidx : idx < slots.length) :
    TableOptSlotsOwn ctrl slots =
      (BucketSlotOwn (bucketSlotAddr ctrl idx) (optToBucketEntry (slots[idx]'hidx)) ∗
        TableBucketsHole ctrl (slots.map optToBucketEntry) idx slots.length) := by
  unfold TableOptSlotsOwn
  have hidx_m : idx < (slots.map optToBucketEntry).length := by simp [hidx]
  have h := tableBucketsOwn_focus ctrl (slots.map optToBucketEntry) hidx_m
  simp only [List.length_map, List.getElem_map] at h
  exact h

theorem tableOptSlotsOwn_unfocus (ctrl : BitVec 64)
    (slots : List (Option (BitVec 64 × BitVec 64))) {idx : Nat} (hidx : idx < slots.length)
    (s' : Option (BitVec 64 × BitVec 64)) :
    (BucketSlotOwn (bucketSlotAddr ctrl idx) (optToBucketEntry s') ∗
      TableBucketsHole ctrl (slots.map optToBucketEntry) idx slots.length) =
      TableOptSlotsOwn ctrl (slots.set idx s') := by
  unfold TableOptSlotsOwn
  have hidx_m : idx < (slots.map optToBucketEntry).length := by simp [hidx]
  have h := tableBucketsOwn_unfocus ctrl (slots.map optToBucketEntry) hidx_m (optToBucketEntry s')
  simp only [List.length_map] at h
  rw [h, List.map_set]

theorem tableOptSlotsOwn_focus2 (ctrl : BitVec 64)
    (slots : List (Option (BitVec 64 × BitVec 64))) {i j : Nat}
    (hi : i < slots.length) (hj : j < slots.length) (hne : i ≠ j) :
    TableOptSlotsOwn ctrl slots =
      (BucketSlotOwn (bucketSlotAddr ctrl i) (optToBucketEntry (slots[i]'hi)) ∗
        BucketSlotOwn (bucketSlotAddr ctrl j) (optToBucketEntry (slots[j]'hj)) ∗
        TableBucketsHole2 ctrl (slots.map optToBucketEntry) i j slots.length) := by
  unfold TableOptSlotsOwn
  have hi_m : i < (slots.map optToBucketEntry).length := by simp [hi]
  have hj_m : j < (slots.map optToBucketEntry).length := by simp [hj]
  have h := tableBucketsOwn_focus2 ctrl (slots.map optToBucketEntry) hi_m hj_m hne
  simp only [List.length_map, List.getElem_map] at h
  exact h

theorem tableOptSlotsOwn_unfocus2 (ctrl : BitVec 64)
    (slots : List (Option (BitVec 64 × BitVec 64))) {i j : Nat}
    (hi : i < slots.length) (hj : j < slots.length) (hne : i ≠ j)
    (si' sj' : Option (BitVec 64 × BitVec 64)) :
    (BucketSlotOwn (bucketSlotAddr ctrl i) (optToBucketEntry si') ∗
      BucketSlotOwn (bucketSlotAddr ctrl j) (optToBucketEntry sj') ∗
      TableBucketsHole2 ctrl (slots.map optToBucketEntry) i j slots.length) =
      TableOptSlotsOwn ctrl ((slots.set i si').set j sj') := by
  unfold TableOptSlotsOwn
  have hi_m : i < (slots.map optToBucketEntry).length := by simp [hi]
  have hj_m : j < (slots.map optToBucketEntry).length := by simp [hj]
  have h := tableBucketsOwn_unfocus2 ctrl (slots.map optToBucketEntry) hi_m hj_m hne
    (optToBucketEntry si') (optToBucketEntry sj')
  simp only [List.length_map] at h
  rw [h, List.map_set, List.map_set]

theorem ptsTo16_split_u64_pair (addr k v : BitVec 64) (_hbnd : addr.toNat + 16 ≤ 2 ^ 64) :
    ptsTo addr .full (leBytes64 k ++ leBytes64 v) =
      (ptsTo addr .full (leBytes64 k) ∗ ptsTo (addr + 8#64) .full (leBytes64 v)) := by
  have hlen1 : (leBytes64 k).length = 8 := rfl
  have hlen2 : (leBytes64 v).length = 8 := rfl
  rw [ptsTo_append (by rw [hlen1, hlen2]; omega), hlen1]

theorem mirrorCtrlBytes_getElem_primary {k idx : Nat} {ctrlEntries : List Pure.BucketEntry}
    (hk2 : 2 ≤ k) (hlen : ctrlEntries.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte))[idx]'(by
      rw [mirrorCtrlBytes_length (by simp [hlen]) (pow2_ge4_cases hk2)]; omega) =
      (ctrlEntries[idx]'(by omega)).ctrlByte := by
  have hq :
      (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte))[idx]? =
        some (ctrlEntries[idx]'(by omega)).ctrlByte := by
    unfold Pure.mirrorCtrlBytes
    rcases pow2_ge4_cases hk2 with h4 | h8
    · simp only [h4, ↓reduceIte]
      rw [List.append_assoc, List.getElem?_append_left (by simp [hlen]; omega),
          List.getElem?_eq_getElem (by simp [hlen]; omega), List.getElem_map]
    · have hne4 : 2 ^ k ≠ 4 := by omega
      simp only [hne4, ↓reduceIte]
      rw [List.getElem?_append_left (by simp [hlen]; omega),
          List.getElem?_eq_getElem (by simp [hlen]; omega), List.getElem_map]
  exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hq)

theorem mirror_write_addr_eq (ctrl : BitVec 64) {k idx : Nat} (_hk30 : k ≤ 30) :
    (ctrl + ((BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (2 ^ k - 1))) + 8#64 =
      ctrl + BitVec.ofNat 64 (Pure.mirrorWriteOffset (2 ^ k) idx) := by
  rw [BitVec.add_assoc]
  congr 1

/-- 8-bit special-lane mask (`getLsbD 7`) at group `pos`. -/
def groupSpecialMask (ctrlEntries : List Pure.BucketEntry) (pos : Nat) : BitVec 8 :=
  Pure.packMask8 (fun l => (Pure.groupLaneByte ctrlEntries pos l).getLsbD 7)

/-- 8-bit full-lane mask (`!getLsbD 7`) at group `pos`. -/
def groupFullMask (ctrlEntries : List Pure.BucketEntry) (pos : Nat) : BitVec 8 :=
  Pure.packMask8 (fun l => !(Pure.groupLaneByte ctrlEntries pos l).getLsbD 7)

theorem cmlt_leWord64_mirrorCtrlBytes_eq {k pos : Nat} {ctrlEntries : List Pure.BucketEntry}
    (hk2 : 2 ≤ k) (hlen : ctrlEntries.length = 2 ^ k) (hpos : pos < 2 ^ k) :
    (Pure.pureCmltZero8b
      ((Pure.leWord64 (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)) pos).zeroExtend 128)).truncate 64 =
      Pure.expandByteMask (groupSpecialMask ctrlEntries pos) := by
  rw [Pure.pureCmltZero8b_eq_expandByteMask, Pure.truncate64_zeroExtend128,
      Pure.truncate64_zeroExtend128]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold groupSpecialMask
  rw [Pure.packMask8_getLsbD _ hi, Pure.packMask8_getLsbD _ hi]
  have hb : ctrlEntries.length = 4 ∨ 8 ≤ ctrlEntries.length := hlen ▸ pow2_ge4_cases hk2
  have hpos' : pos < ctrlEntries.length := by omega
  have hbs : Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte) =
      Pure.mirrorCtrlBytes ctrlEntries.length (ctrlEntries.map Pure.BucketEntry.ctrlByte) := by
    rw [hlen]
  rw [hbs, Pure.byteLane64_leWord64_mirrorCtrlBytes hb hpos' hi]

theorem cmge_leWord64_mirrorCtrlBytes_eq {k pos : Nat} {ctrlEntries : List Pure.BucketEntry}
    (hk2 : 2 ≤ k) (hlen : ctrlEntries.length = 2 ^ k) (hpos : pos < 2 ^ k) :
    ((Pure.pureCmgeZero8b
      ((Pure.leWord64 (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)) pos).zeroExtend 128)).truncate 64) &&&
      Pure.BITMASK_MASK =
      Pure.expandHighBitMask (groupFullMask ctrlEntries pos) := by
  rw [Pure.pureCmgeZero8b_eq_expandByteMask, Pure.truncate64_zeroExtend128,
      Pure.truncate64_zeroExtend128, Pure.expandByteMask_and_bitmask]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold groupFullMask
  rw [Pure.packMask8_getLsbD _ hi, Pure.packMask8_getLsbD _ hi]
  have hb : ctrlEntries.length = 4 ∨ 8 ≤ ctrlEntries.length := hlen ▸ pow2_ge4_cases hk2
  have hpos' : pos < ctrlEntries.length := by omega
  have hbs : Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte) =
      Pure.mirrorCtrlBytes ctrlEntries.length (ctrlEntries.map Pure.BucketEntry.ctrlByte) := by
    rw [hlen]
  rw [hbs, Pure.byteLane64_leWord64_mirrorCtrlBytes hb hpos' hi]

@[simp] private theorem signExtend64_truncate32_eq (b : BitVec 8) :
    (b.signExtend 64).truncate 32 = b.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/-- Invariant registers preserved throughout `rehash_in_place` Loop 2 (`+0xd4..+0x218`). -/
structure RehashLoop2Regs (rb0 rb : MachineRegs) (mapPtr ctrl itemsBv : BitVec 64) (k : Nat) :
    Prop where
  unsaved : RehashUnsavedPreserved rb0 rb
  sp_eq : rb.sp = rb0.sp - 96#64
  x0_eq : rb.x0 = mapPtr
  x9_eq : rb.x9 = Pure.FX_SEED
  x10_eq : rb.x10 = 0xff#64
  x19_eq : rb.x19 = ctrl
  x20_eq : rb.x20 = BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k))
  x22_eq : rb.x22 = itemsBv
  x23_eq : rb.x23 = BitVec.ofNat 64 (2 ^ k - 1)
  x24_eq : rb.x24 = BitVec.ofNat 64 (2 ^ k)

/-- Inner triangular probe loop in `rehash_in_place` (`+0x180..+0x19c`, `0x225830..0x22584c`). -/
private theorem rehash_probe_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame postRes : SepProp} [SepPersistent ctx]
    (rb0 : MachineRegs) (mapPtr ctrl itemsBv : BitVec 64)
    (ctrlEntries : List Pure.BucketEntry) (key : BitVec 64)
    (k scanIdx targetStep stackExtra : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hlen : ctrlEntries.length = 2 ^ k)
    (hctrl_va : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (htarget_lt : targetStep < 2 ^ k)
    (hfound : ∃ lane : Nat, lane < 8 ∧
      (Pure.groupLaneByte ctrlEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) targetStep) lane).getLsbD 7 = true)
    (hprev : ∀ s l : Nat, s < targetStep → l < 8 →
      (Pure.groupLaneByte ctrlEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) s) l).getLsbD 7 = false)
    (hcont : ∀ rb_f8 : MachineRegs,
      RehashLoop2Regs rb0 rb_f8 mapPtr ctrl itemsBv k →
      rb_f8.x8 = BitVec.ofNat 64 scanIdx →
      rb_f8.x11 = bucketSlotAddr ctrl scanIdx →
      rb_f8.x12 = ctrl - ((BitVec.ofNat 64 scanIdx) <<< 4) →
      rb_f8.x13 = Pure.fxState key →
      rb_f8.x14 = BitVec.ofNat 64 ((Pure.fxHash key).toNat % 2 ^ k) →
      rb_f8.x15 = BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) targetStep) →
      rb_f8.x17 = Pure.expandByteMask
        (groupSpecialMask ctrlEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) targetStep)) →
      Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0xf8)
        (ctx ∗ regsOwn rb_f8 ∗
          ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)) ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
        (rehashExitPost rb0 stackExtra postRes)) :
    ∀ (remSteps curStep : Nat) (rb : MachineRegs),
      1 ≤ curStep →
      curStep + remSteps = targetStep →
      RehashLoop2Regs rb0 rb mapPtr ctrl itemsBv k →
      rb.x8 = BitVec.ofNat 64 scanIdx →
      rb.x11 = bucketSlotAddr ctrl scanIdx →
      rb.x12 = ctrl - ((BitVec.ofNat 64 scanIdx) <<< 4) →
      rb.x13 = Pure.fxState key →
      rb.x14 = BitVec.ofNat 64 ((Pure.fxHash key).toNat % 2 ^ k) →
      rb.x15 = BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) (curStep - 1)) →
      rb.x16 = BitVec.ofNat 64 (8 * curStep) →
      Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x180)
        (ctx ∗ regsOwn rb ∗
          ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)) ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
        (rehashExitPost rb0 stackExtra postRes) := by
  intro remSteps
  induction remSteps with
  | zero =>
    intro curStep rb hcur1 hsum hregs hx8 hx11 hx12 hx13 hx14 hx15 hx16
    have hcur_eq : curStep = targetStep := by omega
    subst hcur_eq
    have hk_max : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
    let bs := Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)
    have hbs_len : bs.length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by simp [hlen]) (pow2_ge4_cases hk2)
    let pos := Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) curStep
    have hpos_lt : pos < 2 ^ k := by
      unfold pos Pure.probeGroupPos
      exact Nat.mod_lt _ (by have := pow2_bounds_of_inv hk2 hk30; omega)
    have hx15_step :
        ((BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) (curStep - 1)) +
          BitVec.ofNat 64 (8 * curStep)) &&& BitVec.ofNat 64 (2 ^ k - 1)) =
          BitVec.ofNat 64 pos := by
      have hbv := Pure.probeGroupPos_succ_bv (Pure.fxHash key) hk30 (step := curStep - 1) (by omega)
      rw [show curStep - 1 + 1 = curStep by omega] at hbv
      apply BitVec.eq_of_toNat_eq
      rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hrb_norm :
        rb = { rb with
          x15 := BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) (curStep - 1)),
          x16 := BitVec.ofNat 64 (8 * curStep),
          x19 := ctrl,
          x23 := BitVec.ofNat 64 (2 ^ k - 1) } := by
      have hx19 := hregs.x19_eq; have hx23 := hregs.x23_eq
      cases rb; simp only at hx15 hx16 hx19 hx23; subst hx15 hx16 hx19 hx23; rfl
    have hfocus := ptsTo_focus_u64 ctrl .full bs (off := pos)
      (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
    conv => arg 3; rw [hrb_norm]
    -- `+0x180..+0x188: add x15, x15, x16; add x16, x16, #8; and x15, x15, x23`
    sym_steps 3
    conv => arg 3; rw [hx15_step, hfocus]
    -- `+0x18c: ldr d0, [x19, x15]`
    sym_step
    conv =>
      arg 3
      rw [← sepConj_assoc
            (ptsTo (ctrl + BitVec.ofNat 64 pos) .full (leBytes64 (Pure.leWord64 bs pos)))
            (ptsToSliceHole ctrl .full bs pos 8),
          (ptsTo_focus_u64 ctrl .full bs (off := pos)
            (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)).symm]
    -- `+0x190: cmlt v0.8b, v0.8b, #0`
    refine step_rehash_cmlt_0x190 hcode ?_
    -- `+0x194: fmov x17, d0`
    sym_step
    have hcmlt := cmlt_leWord64_mirrorCtrlBytes_eq hk2 hlen hpos_lt
    conv => arg 3; rw [hcmlt]
    -- `+0x198: cbnz x17, +0xf8`
    sym_branch hcbnz
    · exact hcont _
        { unsaved :=
            { x28_eq := hregs.unsaved.x28_eq
              d8_eq := hregs.unsaved.d8_eq, d9_eq := hregs.unsaved.d9_eq
              d10_eq := hregs.unsaved.d10_eq, d11_eq := hregs.unsaved.d11_eq
              d12_eq := hregs.unsaved.d12_eq, d13_eq := hregs.unsaved.d13_eq
              d14_eq := hregs.unsaved.d14_eq, d15_eq := hregs.unsaved.d15_eq }
          sp_eq := hregs.sp_eq, x0_eq := hregs.x0_eq
          x9_eq := hregs.x9_eq, x10_eq := hregs.x10_eq
          x19_eq := rfl, x20_eq := hregs.x20_eq
          x22_eq := hregs.x22_eq, x23_eq := rfl, x24_eq := hregs.x24_eq }
        hx8 hx11 hx12 hx13 hx14 rfl rfl
    · exfalso
      obtain ⟨lane, hlane_lt, hlane_spec⟩ := hfound
      have hm_ne : groupSpecialMask ctrlEntries pos ≠ 0#8 :=
        (Pure.packMask8_ne_zero_iff _).mpr ⟨lane, hlane_lt, hlane_spec⟩
      have hexp_ne : Pure.expandByteMask (groupSpecialMask ctrlEntries pos) ≠ 0#64 :=
        fun hz => hm_ne ((Pure.expandByteMask_eq_zero_iff _).mp hz)
      simp only [bne_eq_false_iff_eq] at hcbnz
      exact hexp_ne hcbnz
  | succ rem' ih =>
    intro curStep rb hcur1 hsum hregs hx8 hx11 hx12 hx13 hx14 hx15 hx16
    have hk_max : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
    let bs := Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)
    have hbs_len : bs.length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by simp [hlen]) (pow2_ge4_cases hk2)
    let pos := Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) curStep
    have hpos_lt : pos < 2 ^ k := by
      unfold pos Pure.probeGroupPos
      exact Nat.mod_lt _ (by have := pow2_bounds_of_inv hk2 hk30; omega)
    have hx15_step :
        ((BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) (curStep - 1)) +
          BitVec.ofNat 64 (8 * curStep)) &&& BitVec.ofNat 64 (2 ^ k - 1)) =
          BitVec.ofNat 64 pos := by
      have hbv := Pure.probeGroupPos_succ_bv (Pure.fxHash key) hk30 (step := curStep - 1) (by omega)
      rw [show curStep - 1 + 1 = curStep by omega] at hbv
      apply BitVec.eq_of_toNat_eq
      rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hx16_step :
        BitVec.ofNat 64 (8 * curStep) + 8#64 = BitVec.ofNat 64 (8 * (curStep + 1)) := by
      apply BitVec.eq_of_toNat_eq
      have hc8 : (8#64 : BitVec 64).toNat = 8 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hc8,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      omega
    have hrb_norm :
        rb = { rb with
          x15 := BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) (curStep - 1)),
          x16 := BitVec.ofNat 64 (8 * curStep),
          x19 := ctrl,
          x23 := BitVec.ofNat 64 (2 ^ k - 1) } := by
      have hx19 := hregs.x19_eq; have hx23 := hregs.x23_eq
      cases rb; simp only at hx15 hx16 hx19 hx23; subst hx15 hx16 hx19 hx23; rfl
    have hfocus := ptsTo_focus_u64 ctrl .full bs (off := pos)
      (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
    conv => arg 3; rw [hrb_norm]
    sym_steps 3
    conv => arg 3; rw [hx15_step, hx16_step, hfocus]
    sym_step
    conv =>
      arg 3
      rw [← sepConj_assoc
            (ptsTo (ctrl + BitVec.ofNat 64 pos) .full (leBytes64 (Pure.leWord64 bs pos)))
            (ptsToSliceHole ctrl .full bs pos 8),
          (ptsTo_focus_u64 ctrl .full bs (off := pos)
            (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)).symm]
    refine step_rehash_cmlt_0x190 hcode ?_
    sym_step
    have hcmlt := cmlt_leWord64_mirrorCtrlBytes_eq hk2 hlen hpos_lt
    conv => arg 3; rw [hcmlt]
    sym_branch hcbnz
    · exfalso
      have hm_zero : groupSpecialMask ctrlEntries pos = 0#8 :=
        (Pure.packMask8_eq_zero_iff _).mpr fun l hl => hprev curStep l (by omega) hl
      have hexp_zero : Pure.expandByteMask (groupSpecialMask ctrlEntries pos) = 0#64 :=
        (Pure.expandByteMask_eq_zero_iff _).mpr hm_zero
      rw [hexp_zero] at hcbnz
      exact Bool.noConfusion hcbnz
    · -- `+0x19c: b +0x180`
      sym_step
      exact ih (curStep + 1) _ (by omega) (by omega)
        { unsaved :=
            { x28_eq := hregs.unsaved.x28_eq
              d8_eq := hregs.unsaved.d8_eq, d9_eq := hregs.unsaved.d9_eq
              d10_eq := hregs.unsaved.d10_eq, d11_eq := hregs.unsaved.d11_eq
              d12_eq := hregs.unsaved.d12_eq, d13_eq := hregs.unsaved.d13_eq
              d14_eq := hregs.unsaved.d14_eq, d15_eq := hregs.unsaved.d15_eq }
          sp_eq := hregs.sp_eq, x0_eq := hregs.x0_eq
          x9_eq := hregs.x9_eq, x10_eq := hregs.x10_eq
          x19_eq := rfl, x20_eq := hregs.x20_eq
          x22_eq := hregs.x22_eq, x23_eq := rfl, x24_eq := hregs.x24_eq }
        hx8 hx11 hx12 hx13 hx14 rfl rfl

/-- Slot selection (`+0xd4..+0x110`, `+0x178..+0x1b8`): hashes `slots[scanIdx] = some (key, val)`
    and probes to a special slot `newIdx < 2^k` at `+0x110` (`0x2257c0`). -/
private theorem rehash_select_slot_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame postRes : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (mapPtr ctrl itemsBv : BitVec 64)
    (ctrlEntries : List Pure.BucketEntry)
    (slots : List (Option (BitVec 64 × BitVec 64)))
    (mapM : CliMap) (key val : BitVec 64)
    (k scanIdx stackExtra : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hinv : Pure.RehashInPlaceInv k ctrlEntries slots scanIdx mapM)
    (hscan : scanIdx < 2 ^ k)
    (hslot : slots[scanIdx]'(by have := hinv.2.2.2.1; omega) = some (key, val))
    (hctrl_lo : 16 * 2 ^ k ≤ ctrl.toNat)
    (hctrl_va : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hregs : RehashLoop2Regs rb0 rb mapPtr ctrl itemsBv k)
    (hx8 : rb.x8 = BitVec.ofNat 64 scanIdx)
    (hx11 : rb.x11 = bucketSlotAddr ctrl scanIdx)
    (hx12 : rb.x12 = ctrl - ((BitVec.ofNat 64 scanIdx) <<< 4))
    (hcont : ∀ (newIdx : Nat) (hnew : newIdx < 2 ^ k) (rb_110 : MachineRegs),
      (ctrlEntries[newIdx]'(by have := hinv.2.2.1; omega)).isSpecial = true →
      (k = 2 ∨
        ∃ step lane : Nat,
          step < 2 ^ k ∧
          lane < 8 ∧
          (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) step + lane) % 2 ^ k = newIdx ∧
          (∀ s l : Nat, s < step → l < 8 →
            (Pure.groupLaneByte ctrlEntries
              (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) s) l).getLsbD 7 = false)) →
      RehashLoop2Regs rb0 rb_110 mapPtr ctrl itemsBv k →
      rb_110.x8 = BitVec.ofNat 64 scanIdx →
      rb_110.x11 = bucketSlotAddr ctrl scanIdx →
      rb_110.x12 = ctrl - ((BitVec.ofNat 64 scanIdx) <<< 4) →
      rb_110.x13 = Pure.fxState key →
      rb_110.x14 = BitVec.ofNat 64 ((Pure.fxHash key).toNat % 2 ^ k) →
      rb_110.x15 = BitVec.ofNat 64 newIdx →
      Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x110)
        (ctx ∗ regsOwn rb_110 ∗
          TableOptSlotsOwn ctrl slots ∗
          ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)) ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
        (rehashExitPost rb0 stackExtra postRes)) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0xd4)
      (ctx ∗ regsOwn rb ∗
        TableOptSlotsOwn ctrl slots ∗
        ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)) ∗
        StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
      (rehashExitPost rb0 stackExtra postRes) := by
  have hk2 : 2 ≤ k := hinv.1
  have hk30 : k ≤ 30 := hinv.2.1
  have hlen_c : ctrlEntries.length = 2 ^ k := hinv.2.2.1
  have hlen_s : slots.length = 2 ^ k := hinv.2.2.2.1
  have ⟨hb4, hk_max⟩ := pow2_bounds_of_inv hk2 hk30
  have hk_u64 : 2 ^ k + 8 < 2 ^ 64 := by
    have : 2 ^ 30 + 8 < 2 ^ 64 := by decide
    omega
  let bs := Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)
  have hbs_len : bs.length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by simp [hlen_c]) (pow2_ge4_cases hk2)
  -- Focus `slots[scanIdx] = some (key, val)` to read `key` at `[x12, #-0x10]`
  have hslot_idx : scanIdx < slots.length := by omega
  have hslot_focus := tableOptSlotsOwn_focus ctrl slots hslot_idx
  rw [hslot] at hslot_focus
  dsimp only [optToBucketEntry, BucketSlotOwn] at hslot_focus
  have hslot_va : (bucketSlotAddr ctrl scanIdx).toNat + 16 ≤ 2 ^ 64 :=
    bucketSlotAddr_va_bound hscan hctrl_lo (by omega)
  have hpair_split := ptsTo16_split_u64_pair (bucketSlotAddr ctrl scanIdx) key val hslot_va
  have hldur_sub : (ctrl - ((BitVec.ofNat 64 scanIdx) <<< 4)) - 16#64 =
      bucketSlotAddr ctrl scanIdx :=
    (slot_addr_sub_16_eq ctrl (idx := scanIdx) (by omega)).1
  have hx9 := hregs.x9_eq; have hx19 := hregs.x19_eq; have hx23 := hregs.x23_eq
  have hrb_norm :
      rb = { rb with
        x8 := BitVec.ofNat 64 scanIdx,
        x9 := Pure.FX_SEED,
        x11 := bucketSlotAddr ctrl scanIdx,
        x12 := ctrl - ((BitVec.ofNat 64 scanIdx) <<< 4),
        x19 := ctrl,
        x23 := BitVec.ofNat 64 (2 ^ k - 1) } := by
    cases rb; simp only at hx8 hx9 hx11 hx12 hx19 hx23
    subst hx8 hx9 hx11 hx12 hx19 hx23; rfl
  have hkey_addr :
      ptsTo (bucketSlotAddr ctrl scanIdx) .full (leBytes64 key) =
        ptsTo ((ctrl - ((BitVec.ofNat 64 scanIdx) <<< 4)) - 16#64) .full (leBytes64 key) := by
    rw [hldur_sub]
  conv => arg 3; rw [hrb_norm, hslot_focus, hpair_split, hkey_addr]
  -- `+0xd4: ldur x13, [x12, #-0x10]`
  sym_step
  have hunfocus_slot :
      (ptsTo (bucketSlotAddr ctrl scanIdx) .full (leBytes64 key) ∗
        (ptsTo (bucketSlotAddr ctrl scanIdx + 8#64) .full (leBytes64 val) ∗
          TableBucketsHole ctrl (slots.map optToBucketEntry) scanIdx slots.length)) =
        TableOptSlotsOwn ctrl slots := by
    rw [← sepConj_assoc, ← hpair_split, ← hslot_focus]
  conv =>
    arg 3
    rw [← hkey_addr,
        ← sepConj_assoc (ptsTo (bucketSlotAddr ctrl scanIdx + 8#64) .full (leBytes64 val))
          (TableBucketsHole ctrl (slots.map optToBucketEntry) scanIdx slots.length),
        ← sepConj_assoc (ptsTo (bucketSlotAddr ctrl scanIdx) .full (leBytes64 key))
          (ptsTo (bucketSlotAddr ctrl scanIdx + 8#64) .full (leBytes64 val) ∗
            TableBucketsHole ctrl (slots.map optToBucketEntry) scanIdx slots.length),
        hunfocus_slot]
  -- `+0xd8..+0xe0: mul x13, x13, x9; eor x14, x13, x13, lsr #32; and x14, x14, x23`
  sym_steps 3
  have hx14_eq :
      ((Pure.fxHash key) &&& BitVec.ofNat 64 (2 ^ k - 1)) =
        BitVec.ofNat 64 ((Pure.fxHash key).toNat % 2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    rw [Pure.and_bucketMask_toNat _ (by omega), BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by
      have := Nat.mod_lt (Pure.fxHash key).toNat (by omega : 0 < 2 ^ k); omega)).symm
  have hmul_eq : key * Pure.FX_SEED = Pure.fxState key := rfl
  have heor_eq : Pure.fxState key ^^^ (Pure.fxState key >>> 32) = Pure.fxHash key := rfl
  obtain ⟨targetStep, _hstep_le, hstep_lt, hfound, hprev⟩ :=
    Pure.RehashInPlaceInv_first_special_group hinv (Pure.fxHash key)
  -- Shared continuation from `+0xf8` (`0x2257a8`) once group `targetStep` is reached
  have hat_f8 :
      ∀ rb_f8 : MachineRegs,
        RehashLoop2Regs rb0 rb_f8 mapPtr ctrl itemsBv k →
        rb_f8.x8 = BitVec.ofNat 64 scanIdx →
        rb_f8.x11 = bucketSlotAddr ctrl scanIdx →
        rb_f8.x12 = ctrl - ((BitVec.ofNat 64 scanIdx) <<< 4) →
        rb_f8.x13 = Pure.fxState key →
        rb_f8.x14 = BitVec.ofNat 64 ((Pure.fxHash key).toNat % 2 ^ k) →
        rb_f8.x15 = BitVec.ofNat 64 (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) targetStep) →
        rb_f8.x17 = Pure.expandByteMask
          (groupSpecialMask ctrlEntries (Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) targetStep)) →
        Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0xf8)
          (ctx ∗ regsOwn rb_f8 ∗
            TableOptSlotsOwn ctrl slots ∗
            ptsTo ctrl .full bs ∗
            StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
          (rehashExitPost rb0 stackExtra postRes) := by
    intro rb_f8 hregs_f hx8_f hx11_f hx12_f hx13_f hx14_f hx15_f hx17_f
    let pos := Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) targetStep
    have hpos_lt : pos < 2 ^ k := by
      unfold pos Pure.probeGroupPos; exact Nat.mod_lt _ (by omega)
    let m8 := groupSpecialMask ctrlEntries pos
    obtain ⟨wLane, hwLane_lt, hwLane_spec⟩ := hfound
    have hm8_ne : m8 ≠ 0#8 :=
      (Pure.packMask8_ne_zero_iff _).mpr ⟨wLane, hwLane_lt, hwLane_spec⟩
    obtain ⟨hlane_lt, hlane_bit, _⟩ := Pure.lowestSetBit8_spec hm8_ne
    let lane := Pure.lowestSetBit8 m8
    have hlane_spec : (Pure.groupLaneByte ctrlEntries pos lane).getLsbD 7 = true := by
      have hb : (groupSpecialMask ctrlEntries pos).getLsbD lane = true := hlane_bit
      unfold groupSpecialMask at hb
      rw [Pure.packMask8_getLsbD _ hlane_lt] at hb
      exact hb
    let idx0 := (pos + lane) % 2 ^ k
    have hidx0_lt : idx0 < 2 ^ k := Nat.mod_lt _ (by omega)
    have hrb_f :
        rb_f8 = { rb_f8 with
          x15 := BitVec.ofNat 64 pos,
          x17 := Pure.expandByteMask m8,
          x19 := ctrl,
          x23 := BitVec.ofNat 64 (2 ^ k - 1) } := by
      have hx19_f := hregs_f.x19_eq; have hx23_f := hregs_f.x23_eq
      cases rb_f8; simp only at hx15_f hx17_f hx19_f hx23_f
      subst hx15_f hx17_f hx19_f hx23_f; rfl
    conv => arg 3; rw [hrb_f]
    -- `+0xf8..+0x104: rbit x16, x17; clz x16, x16; add x15, x15, x16, lsr #3; and x15, x15, x23`
    sym_steps 4
    have hx15_idx0 :
        ((BitVec.ofNat 64 pos +
            (BitVec.ofNat 64 (countLeadingZeros (reverseBits (Pure.expandByteMask m8))) >>> 3)) &&&
          BitVec.ofNat 64 (2 ^ k - 1)) =
          BitVec.ofNat 64 idx0 := by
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
    have hfocus_idx0 := ptsTo_focus_u8 ctrl .full bs (off := idx0)
      (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
    have hbyte_idx0 : bs[idx0]'(by rw [hbs_len]; omega) =
        (ctrlEntries[idx0]'(by omega)).ctrlByte :=
      mirrorCtrlBytes_getElem_primary hk2 hlen_c hidx0_lt
    rw [hbyte_idx0] at hfocus_idx0
    conv =>
      arg 3
      rw [hx15_idx0,
          ← sepConj_assoc (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs),
          sepConj_comm (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs),
          sepConj_assoc (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
          hfocus_idx0]
    -- `+0x108: ldrsb w16, [x19, x15]`
    sym_step
    have hunfocus_idx0 := (ptsTo_focus_u8 ctrl .full bs (off := idx0)
      (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)).symm
    rw [hbyte_idx0] at hunfocus_idx0
    conv =>
      arg 3
      rw [← sepConj_assoc
            (ptsTo (ctrl + BitVec.ofNat 64 idx0) .full [(ctrlEntries[idx0]'(by omega)).ctrlByte])
            (ptsToSliceHole ctrl .full bs idx0 1),
          hunfocus_idx0,
          ← sepConj_assoc (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
          sepConj_comm (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
          sepConj_assoc (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs)]
    -- `+0x10c: tbz w16, #0x1f, +0x1a0`
    sym_branch htbz
    · -- `tbz` TAKEN: `(ctrlEntries[idx0]).isSpecial = false`, which forces `k = 2`!
      simp only [Pure.ctrlByte_getLsbD_7] at htbz
      have hnot_spec : (ctrlEntries[idx0]'(by omega)).isSpecial = false := by
        cases h : (ctrlEntries[idx0]'(by omega)).isSpecial
        · rfl
        · rw [h] at htbz; simp at htbz
      have hk_eq2 : k = 2 := by
        apply Classical.byContradiction
        intro hne2
        have hk3 : 3 ≤ k := by omega
        have hb8 : 8 ≤ ctrlEntries.length := by
          rw [hlen_c]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hk3
        have hgl := Pure.groupLaneByte_of_ge_eight (pos := pos) (lane := lane) hb8
        simp only [hlen_c] at hgl
        rw [hgl, Pure.ctrlByte_getLsbD_7] at hlane_spec
        rw [hlane_spec] at hnot_spec
        exact Bool.noConfusion hnot_spec
      -- Execute `+0x1a0..+0x1b8` (`k = 2` fallback reading `[x19]` at offset `0`)
      have hfocus0 := ptsTo_focus_u64 ctrl .full bs (off := 0)
        (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
      have hadd0 : ctrl + BitVec.ofNat 64 0 = ctrl := by simp
      rw [hadd0] at hfocus0
      conv =>
        arg 3
        rw [← sepConj_assoc (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs),
            sepConj_comm (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs),
            sepConj_assoc (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
            hfocus0]
      -- `+0x1a0: ldr d0, [x19]`
      sym_step
      have hunfocus0 := (ptsTo_focus_u64 ctrl .full bs (off := 0)
        (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)).symm
      rw [hadd0] at hunfocus0
      conv =>
        arg 3
        rw [← sepConj_assoc (ptsTo ctrl .full (leBytes64 (Pure.leWord64 bs 0)))
              (ptsToSliceHole ctrl .full bs 0 8),
            hunfocus0,
            ← sepConj_assoc (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
            sepConj_comm (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
            sepConj_assoc (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs)]
      -- `+0x1a4: cmlt v0.8b, v0.8b, #0`
      refine step_rehash_cmlt_0x1a4 hcode ?_
      -- `+0x1a8..+0x1b8: fmov x15, d0; rbit x15, x15; clz x15, x15; lsr x15, x15, #3; b +0x110`
      sym_steps 5
      have hcmlt0 := cmlt_leWord64_mirrorCtrlBytes_eq hk2 hlen_c (pos := 0) (by omega)
      let m8_0 := groupSpecialMask ctrlEntries 0
      have hx15_fb :
          (BitVec.ofNat 64
            (countLeadingZeros
              (reverseBits
                ((Pure.pureCmltZero8b ((Pure.leWord64 bs 0).zeroExtend 128)).truncate 64)))) >>> 3 =
            BitVec.ofNat 64 (Pure.lowestSetBit8 m8_0) := by
        rw [hcmlt0, reverseBits64_eq_rbit64, countLeadingZeros64_eq_clz64,
            Pure.clz64_rbit64_expandByteMask_shr3]
      have hinv2 : Pure.RehashInPlaceInv 2 ctrlEntries slots scanIdx mapM := hk_eq2 ▸ hinv
      obtain ⟨hlt4, hspec4⟩ := Pure.RehashInPlaceInv_four_fallback hinv2
      have hlt_pow : Pure.lowestSetBit8 m8_0 < 2 ^ k := by rw [hk_eq2]; exact hlt4
      exact hcont (Pure.lowestSetBit8 m8_0) hlt_pow _ hspec4 (Or.inl hk_eq2)
        { unsaved :=
            { x28_eq := hregs_f.unsaved.x28_eq
              d8_eq := hregs_f.unsaved.d8_eq, d9_eq := hregs_f.unsaved.d9_eq
              d10_eq := hregs_f.unsaved.d10_eq, d11_eq := hregs_f.unsaved.d11_eq
              d12_eq := hregs_f.unsaved.d12_eq, d13_eq := hregs_f.unsaved.d13_eq
              d14_eq := hregs_f.unsaved.d14_eq, d15_eq := hregs_f.unsaved.d15_eq }
          sp_eq := hregs_f.sp_eq, x0_eq := hregs_f.x0_eq
          x9_eq := hregs_f.x9_eq, x10_eq := hregs_f.x10_eq
          x19_eq := rfl, x20_eq := hregs_f.x20_eq
          x22_eq := hregs_f.x22_eq, x23_eq := rfl, x24_eq := hregs_f.x24_eq }
        hx8_f hx11_f hx12_f hx13_f hx14_f hx15_fb
    · -- `tbz` NOT taken: `(ctrlEntries[idx0]).isSpecial = true`!
      simp only [Pure.ctrlByte_getLsbD_7] at htbz
      have hspec0 : (ctrlEntries[idx0]'(by omega)).isSpecial = true := by
        cases h : (ctrlEntries[idx0]'(by omega)).isSpecial
        · rw [h] at htbz; simp at htbz
        · rfl
      exact hcont idx0 hidx0_lt _ hspec0
        (Or.inr ⟨targetStep, lane, hstep_lt, hlane_lt, rfl, hprev⟩)
        { unsaved :=
            { x28_eq := hregs_f.unsaved.x28_eq
              d8_eq := hregs_f.unsaved.d8_eq, d9_eq := hregs_f.unsaved.d9_eq
              d10_eq := hregs_f.unsaved.d10_eq, d11_eq := hregs_f.unsaved.d11_eq
              d12_eq := hregs_f.unsaved.d12_eq, d13_eq := hregs_f.unsaved.d13_eq
              d14_eq := hregs_f.unsaved.d14_eq, d15_eq := hregs_f.unsaved.d15_eq }
          sp_eq := hregs_f.sp_eq, x0_eq := hregs_f.x0_eq
          x9_eq := hregs_f.x9_eq, x10_eq := hregs_f.x10_eq
          x19_eq := rfl, x20_eq := hregs_f.x20_eq
          x22_eq := hregs_f.x22_eq, x23_eq := rfl, x24_eq := hregs_f.x24_eq }
        hx8_f hx11_f hx12_f hx13_f hx14_f rfl
  -- Now execute initial group `0` (`+0xe4..+0xf4` / `+0x178..+0x17c`)
  let pos0 := Pure.probeGroupPos (Pure.fxHash key) (2 ^ k) 0
  have hpos0_eq : pos0 = (Pure.fxHash key).toNat % 2 ^ k := Pure.probeGroupPos_zero _ _
  have hpos0_lt : pos0 < 2 ^ k := by rw [hpos0_eq]; exact Nat.mod_lt _ (by omega)
  have hfocus_p0 := ptsTo_focus_u64 ctrl .full bs (off := pos0)
    (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
  conv =>
    arg 3
    rw [hmul_eq, heor_eq, hx14_eq, ← hpos0_eq,
        ← sepConj_assoc (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs),
        sepConj_comm (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs),
        sepConj_assoc (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
        hfocus_p0]
  -- `+0xe4: ldr d0, [x19, x14]`
  sym_step
  have hunfocus_p0 := (ptsTo_focus_u64 ctrl .full bs (off := pos0)
    (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)).symm
  conv =>
    arg 3
    rw [← sepConj_assoc (ptsTo (ctrl + BitVec.ofNat 64 pos0) .full (leBytes64 (Pure.leWord64 bs pos0)))
          (ptsToSliceHole ctrl .full bs pos0 8),
        hunfocus_p0,
        ← sepConj_assoc (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
        sepConj_comm (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
        sepConj_assoc (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs)]
  -- `+0xe8: cmlt v0.8b, v0.8b, #0`
  refine step_rehash_cmlt_0xe8 hcode ?_
  -- `+0xec: fmov x17, d0`
  sym_step
  have hcmlt_p0 := cmlt_leWord64_mirrorCtrlBytes_eq hk2 hlen_c hpos0_lt
  conv => arg 3; rw [hcmlt_p0]
  -- `+0xf0: cbz x17, +0x178`
  sym_branch hcbz0
  · -- `cbz` TAKEN (`m8_0 = 0`, so `1 ≤ targetStep`): `+0x178: mov w16, #8; +0x17c: mov x15, x14`
    have hstep_pos : 1 ≤ targetStep := by
      apply Classical.byContradiction
      intro h0
      have hts0 : targetStep = 0 := by omega
      subst hts0
      obtain ⟨wLane, hwLane_lt, hwLane_spec⟩ := hfound
      have hm_ne : groupSpecialMask ctrlEntries pos0 ≠ 0#8 :=
        (Pure.packMask8_ne_zero_iff _).mpr ⟨wLane, hwLane_lt, hwLane_spec⟩
      have hexp_ne : Pure.expandByteMask (groupSpecialMask ctrlEntries pos0) ≠ 0#64 :=
        fun hz => hm_ne ((Pure.expandByteMask_eq_zero_iff _).mp hz)
      exact hexp_ne (beq_iff_eq.mp hcbz0)
    sym_steps 2
    -- Rearrange `TableOptSlotsOwn` into `frame` for `rehash_probe_loop_ok`
    conv =>
      arg 3
      rw [← sepConj_assoc (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs),
          sepConj_comm (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs),
          sepConj_assoc (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
          ← sepConj_assoc (TableOptSlotsOwn ctrl slots) (StackBelow (rb0.sp - 96#64) stackExtra) frame,
          sepConj_comm (TableOptSlotsOwn ctrl slots) (StackBelow (rb0.sp - 96#64) stackExtra),
          sepConj_assoc (StackBelow (rb0.sp - 96#64) stackExtra) (TableOptSlotsOwn ctrl slots) frame]
    refine rehash_probe_loop_ok rb0 mapPtr ctrl itemsBv ctrlEntries key k scanIdx targetStep
      stackExtra hcode hk2 hk30 hlen_c hctrl_va hstep_lt hfound hprev
      (fun rb_f8 hr_f hx8_f hx11_f hx12_f hx13_f hx14_f hx15_f hx17_f => ?_)
      (targetStep - 1) 1 _ (Nat.le_refl 1) (by omega)
      { unsaved :=
          { x28_eq := hregs.unsaved.x28_eq
            d8_eq := hregs.unsaved.d8_eq, d9_eq := hregs.unsaved.d9_eq
            d10_eq := hregs.unsaved.d10_eq, d11_eq := hregs.unsaved.d11_eq
            d12_eq := hregs.unsaved.d12_eq, d13_eq := hregs.unsaved.d13_eq
            d14_eq := hregs.unsaved.d14_eq, d15_eq := hregs.unsaved.d15_eq }
        sp_eq := hregs.sp_eq, x0_eq := hregs.x0_eq
        x9_eq := rfl, x10_eq := hregs.x10_eq
        x19_eq := rfl, x20_eq := hregs.x20_eq
        x22_eq := hregs.x22_eq, x23_eq := rfl, x24_eq := hregs.x24_eq }
      rfl rfl rfl rfl (congrArg (BitVec.ofNat 64) hpos0_eq) rfl rfl
    -- Restore `TableOptSlotsOwn` to the front inside `hat_f8`
    conv =>
      arg 3
      rw [← sepConj_assoc (StackBelow (rb0.sp - 96#64) stackExtra) (TableOptSlotsOwn ctrl slots) frame,
          sepConj_comm (StackBelow (rb0.sp - 96#64) stackExtra) (TableOptSlotsOwn ctrl slots),
          sepConj_assoc (TableOptSlotsOwn ctrl slots) (StackBelow (rb0.sp - 96#64) stackExtra) frame,
          ← sepConj_assoc (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
          sepConj_comm (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
          sepConj_assoc (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs)]
    exact hat_f8 rb_f8 hr_f hx8_f hx11_f hx12_f hx13_f hx14_f hx15_f hx17_f
  · -- `cbz` NOT taken (`m8_0 ≠ 0`, so `targetStep = 0`!): `+0xf4: mov x15, x14`
    have hts0 : targetStep = 0 := by
      apply Classical.byContradiction
      intro hne0
      have hpos_step : 0 < targetStep := by omega
      have hm_zero : groupSpecialMask ctrlEntries pos0 = 0#8 :=
        (Pure.packMask8_eq_zero_iff _).mpr fun l hl => hprev 0 l hpos_step hl
      have hexp_zero : Pure.expandByteMask (groupSpecialMask ctrlEntries pos0) = 0#64 :=
        (Pure.expandByteMask_eq_zero_iff _).mpr hm_zero
      rw [hexp_zero] at hcbz0
      exact Bool.noConfusion hcbz0
    subst hts0
    sym_step
    exact hat_f8 _
      { unsaved :=
          { x28_eq := hregs.unsaved.x28_eq
            d8_eq := hregs.unsaved.d8_eq, d9_eq := hregs.unsaved.d9_eq
            d10_eq := hregs.unsaved.d10_eq, d11_eq := hregs.unsaved.d11_eq
            d12_eq := hregs.unsaved.d12_eq, d13_eq := hregs.unsaved.d13_eq
            d14_eq := hregs.unsaved.d14_eq, d15_eq := hregs.unsaved.d15_eq }
        sp_eq := hregs.sp_eq, x0_eq := hregs.x0_eq
        x9_eq := rfl, x10_eq := hregs.x10_eq
        x19_eq := rfl, x20_eq := hregs.x20_eq
        x22_eq := hregs.x22_eq, x23_eq := rfl, x24_eq := hregs.x24_eq }
      rfl rfl rfl rfl (congrArg (BitVec.ofNat 64) hpos0_eq) rfl rfl

private theorem countP_pos_of_getElem {α : Type} {p : α → Bool}
    (xs : List α) {i : Nat} (hi : i < xs.length) (hp : p (xs[i]'hi) = true) :
    1 ≤ xs.countP p := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hp
      simp [hp]
    | succ i' =>
      simp only [List.getElem_cons_succ] at hp
      have hi' : i' < xs.length := by simp at hi; omega
      have hrec := ih hi' hp
      simp only [List.countP_cons]
      omega

theorem rehash_fullCapacity_lt_u64 {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    Pure.fullCapacity (2 ^ k) < 2 ^ 64 := by
  have ⟨_, _⟩ := pow2_bounds_of_inv hk2 hk30
  unfold Pure.fullCapacity
  split
  · omega
  · split <;> omega

@[simp] private theorem zeroExtend64_truncate32_toNat (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 32).toNat = b.toNat := by
  have hb : b.toNat < 256 := b.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.toNat_setWidth]
  omega

private theorem RehashInPlaceInv_slot_of_empty {k j : Nat} {ctrlEntries : List Pure.BucketEntry}
    {slots : List (Option (BitVec 64 × BitVec 64))} {scanIdx : Nat} {m : Pure.AssocMap}
    (hinv : Pure.RehashInPlaceInv k ctrlEntries slots scanIdx m)
    (hj : j < 2 ^ k)
    (hemp : ctrlEntries[j]'(by have := hinv.2.2.1; omega) = .empty) :
    slots[j]'(by have := hinv.2.2.2.1; omega) = none := by
  have hc : j < ctrlEntries.length := by have := hinv.2.2.1; omega
  have hs : j < slots.length := by have := hinv.2.2.2.1; omega
  have hj_spec := hinv.2.2.2.2.2.2.2.2.2 j hc hs
  rw [hemp] at hj_spec
  exact hj_spec

private theorem RehashInPlaceInv_slot_of_deleted {k j : Nat} {ctrlEntries : List Pure.BucketEntry}
    {slots : List (Option (BitVec 64 × BitVec 64))} {scanIdx : Nat} {m : Pure.AssocMap}
    (hinv : Pure.RehashInPlaceInv k ctrlEntries slots scanIdx m)
    (hj : j < 2 ^ k)
    (hdel : ctrlEntries[j]'(by have := hinv.2.2.1; omega) = .deleted) :
    ∃ key val : BitVec 64,
      slots[j]'(by have := hinv.2.2.2.1; omega) = some (key, val) := by
  have hc : j < ctrlEntries.length := by have := hinv.2.2.1; omega
  have hs : j < slots.length := by have := hinv.2.2.2.1; omega
  have hj_spec := hinv.2.2.2.2.2.2.2.2.2 j hc hs
  rw [hdel] at hj_spec
  cases hslot : slots[j]'hs with
  | none =>
    rw [hslot] at hj_spec
    simp at hj_spec
  | some kv =>
    exact ⟨kv.1, kv.2, rfl⟩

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

theorem mirrorCtrlBytes_set_entry {k idx : Nat} {ctrlEntries : List Pure.BucketEntry}
    (e : Pure.BucketEntry) (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hlen : ctrlEntries.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    ((Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)).set idx e.ctrlByte).set
      (Pure.mirrorWriteOffset (2 ^ k) idx) e.ctrlByte =
      Pure.mirrorCtrlBytes (2 ^ k) ((ctrlEntries.set idx e).map Pure.BucketEntry.ctrlByte) := by
  rw [Pure.setCtrl_mirrorCtrlBytes e.ctrlByte hk2 hk30 (by simp [hlen]) hidx, List.map_set]

private theorem decide_lt_eight_eq_rehashSameGroupTest (k scanIdx h1Pos newIdx : Nat) :
    decide
      ((((BitVec.ofNat 64 newIdx - BitVec.ofNat 64 h1Pos) ^^^
         (BitVec.ofNat 64 scanIdx - BitVec.ofNat 64 h1Pos)) &&&
        BitVec.ofNat 64 (2 ^ k - 1)) < 8#64) =
      Pure.rehashSameGroupTest (2 ^ k) scanIdx h1Pos newIdx := by
  unfold Pure.rehashSameGroupTest
  simp [BitVec.lt_def]

theorem reaches_bupd_frame_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R R' : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (F A B : SepProp)
    (htail : Reaches onExit pc (ctx ∗ regsOwn rb ∗ R') post)
    (hpull : R ⊢ F ∗ A)
    (hupd : A ⊢ |==> B)
    (hpush : F ∗ B ⊢ R') :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  refine Reaches.bupd_left ?_ htail
  have h1 : (ctx ∗ regsOwn rb ∗ R) = ((ctx ∗ regsOwn rb) ∗ R) := by ac_rfl
  have h2 : (ctx ∗ regsOwn rb ∗ R') = ((ctx ∗ regsOwn rb) ∗ R') := by ac_rfl
  rw [h1, h2]
  have hR : R ⊢ |==> R' :=
    Entails.trans hpull
      (Entails.trans
        (Entails.trans (sepConj_mono_right F hupd) (bupd_frame_l F B))
        (bupd_mono hpush))
  exact Entails.trans (sepConj_mono_right (ctx ∗ regsOwn rb) hR)
    (bupd_frame_l (ctx ∗ regsOwn rb) R')

/-- Relocation chain at `scanIdx` (`+0xd4..+0x218` with bounded `swapDeleted` back-edges to `+0xd4`),
    reaching `+0x1d4` (`0x225884`) with `RehashInPlaceInv k ctrlEntries' slots' (scanIdx + 1) mapM`. -/
private theorem rehash_place_slot_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx frame postRes : SepProp} [SepPersistent ctx]
    (rb0 : MachineRegs) (mapPtr ctrl itemsBv : BitVec 64)
    (k scanIdx stackExtra delFuel : Nat) (mapM : Pure.AssocMap)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hscan : scanIdx < 2 ^ k)
    (hctrl_va : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hctrl_lo : 16 * 2 ^ k ≤ ctrl.toNat)
    (hcont :
      ∀ (rb_1d4 : MachineRegs) (ctrlEntries' : List Pure.BucketEntry)
        (slots' : List (Option (BitVec 64 × BitVec 64))),
        Pure.RehashInPlaceInv k ctrlEntries' slots' (scanIdx + 1) mapM →
        RehashLoop2Regs rb0 rb_1d4 mapPtr ctrl itemsBv k →
        rb_1d4.x8 = BitVec.ofNat 64 scanIdx →
        Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x1d4)
          (ctx ∗ regsOwn rb_1d4 ∗
            TableOptSlotsOwn ctrl slots' ∗
            ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map Pure.BucketEntry.ctrlByte)) ∗
            StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
          (rehashExitPost rb0 stackExtra postRes)) :
    ∀ (rb : MachineRegs) (ctrlEntries : List Pure.BucketEntry)
      (slots : List (Option (BitVec 64 × BitVec 64))) (key val : BitVec 64)
      (hinv : Pure.RehashInPlaceInv k ctrlEntries slots scanIdx mapM),
      ctrlEntries[scanIdx]'(by have := hinv.2.2.1; omega) = .deleted →
      slots[scanIdx]'(by have := hinv.2.2.2.1; omega) = some (key, val) →
      ctrlEntries.countP Pure.BucketEntry.isDeleted ≤ delFuel →
      RehashLoop2Regs rb0 rb mapPtr ctrl itemsBv k →
      rb.x8 = BitVec.ofNat 64 scanIdx →
      rb.x11 = bucketSlotAddr ctrl scanIdx →
      rb.x12 = ctrl - ((BitVec.ofNat 64 scanIdx) <<< 4) →
      Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0xd4)
        (ctx ∗ regsOwn rb ∗
          TableOptSlotsOwn ctrl slots ∗
          ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)) ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
        (rehashExitPost rb0 stackExtra postRes) := by
  induction delFuel with
  | zero =>
    intro rb ctrlEntries slots key val hinv hdel_scan _ hfuel _ _ _ _
    exfalso
    have hlen_c : ctrlEntries.length = 2 ^ k := hinv.2.2.1
    have hpos := countP_pos_of_getElem (p := Pure.BucketEntry.isDeleted) ctrlEntries
      (i := scanIdx) (by omega) (by rw [hdel_scan]; rfl)
    omega
  | succ fuel' ih =>
    intro rb ctrlEntries slots key val hinv hdel_scan hslot_scan hfuel hregs hx8 hx11 hx12
    have hk2 : 2 ≤ k := hinv.1
    have hk30 : k ≤ 30 := hinv.2.1
    have hlen_c : ctrlEntries.length = 2 ^ k := hinv.2.2.1
    have hlen_s : slots.length = 2 ^ k := hinv.2.2.2.1
    have ⟨hb4, hk_max⟩ := pow2_bounds_of_inv hk2 hk30
    have hk_u64 : 2 ^ k + 8 < 2 ^ 64 := by
      have : 2 ^ 30 + 8 < 2 ^ 64 := by decide
      omega
    refine rehash_select_slot_ok rb0 rb mapPtr ctrl itemsBv ctrlEntries slots mapM key val
      k scanIdx stackExtra hcode hinv hscan hslot_scan hctrl_lo hctrl_va
      hregs hx8 hx11 hx12
      (fun newIdx hnew rb_110 hspec_new hreach hregs_110 hx8_110 hx11_110 hx12_110
          hx13_110 hx14_110 hx15_110 => ?_)
    let bs := Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)
    have hbs_len : bs.length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by simp [hlen_c]) (pow2_ge4_cases hk2)
    let h1Pos := (Pure.fxHash key).toNat % 2 ^ k
    have hrb_110 :
        rb_110 = { rb_110 with
          x8 := BitVec.ofNat 64 scanIdx,
          x10 := 0xff#64,
          x11 := bucketSlotAddr ctrl scanIdx,
          x12 := ctrl - ((BitVec.ofNat 64 scanIdx) <<< 4),
          x13 := Pure.fxState key,
          x14 := BitVec.ofNat 64 h1Pos,
          x15 := BitVec.ofNat 64 newIdx,
          x19 := ctrl,
          x23 := BitVec.ofNat 64 (2 ^ k - 1) } := by
      have hx10 := hregs_110.x10_eq
      have hx19 := hregs_110.x19_eq
      have hx23 := hregs_110.x23_eq
      cases rb_110
      simp only at hx8_110 hx10 hx11_110 hx12_110 hx13_110 hx14_110 hx15_110 hx19 hx23
      subst hx8_110 hx10 hx11_110 hx12_110 hx13_110 hx14_110 hx15_110 hx19 hx23
      rfl
    conv => arg 3; rw [hrb_110]
    -- `+0x110..+0x120`: `sub x16, x8, x14; sub x14, x15, x14; eor x14, x14, x16; and x14, x14, x23; cmp x14, #8`
    sym_steps 5
    -- `+0x124: b.lo +0x1bc`
    sym_branch hsame
    · -- `sameGroup` (`+0x1bc..+0x1d0`): write `h2Tag key` at `scanIdx` + mirror
      have hubfm_eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
      have hsame_test : Pure.rehashSameGroupTest (2 ^ k) scanIdx h1Pos newIdx = true := by
        simpa [ConditionHolds, subPState, decide_lt_eight_eq_rehashSameGroupTest] using hsame
      -- `+0x1bc..+0x1c4`: `sub x11, x8, #8; lsr x12, x13, #57; and x11, x11, x23`
      sym_steps 3
      have hf_scan1 := ptsTo_focus_u8 ctrl .full bs (off := scanIdx)
        (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
      conv =>
        arg 3
        rw [← sepConj_assoc (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs),
            sepConj_comm (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs),
            sepConj_assoc (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
            hf_scan1]
      -- `+0x1c8: strb w12, [x19, x8]`
      sym_step
      let bs_s1 := bs.set scanIdx (Pure.h2Tag key)
      have hbs_s1_len : bs_s1.length = 2 ^ k + 8 := by simp [bs_s1, hbs_len]
      have hu_scan1 := ptsTo_unfocus_u8 ctrl .full bs (Pure.h2Tag key) (off := scanIdx)
        (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
      conv =>
        arg 3
        simp only [hubfm_eq, ↓reduceIte, truncate8_zeroExtend64_truncate32, fxState_shr57_truncate8]
        rw [← sepConj_assoc (ptsTo (ctrl + BitVec.ofNat 64 scanIdx) .full [Pure.h2Tag key])
              (ptsToSliceHole ctrl .full bs scanIdx 1),
            hu_scan1]
      -- `+0x1cc: add x11, x19, x11`
      sym_step
      let mOff_s := Pure.mirrorWriteOffset (2 ^ k) scanIdx
      have hmOff_s_lt : mOff_s < 2 ^ k + 8 := Pure.mirrorWriteOffset_lt hk30
      have hf_scan2 := ptsTo_focus_u8 ctrl .full bs_s1 (off := mOff_s)
        (by rw [hbs_s1_len]; omega) (by rw [hbs_s1_len]; omega)
      have hmir_addr_s := mirror_write_addr_eq ctrl (idx := scanIdx) hk30
      conv => arg 3; rw [hf_scan2, ← hmir_addr_s]
      -- `+0x1d0: strb w12, [x11, #0x8]`
      sym_step
      have hu_scan2 := ptsTo_unfocus_u8 ctrl .full bs_s1 (Pure.h2Tag key) (off := mOff_s)
        (by rw [hbs_s1_len]; omega) (by rw [hbs_s1_len]; omega)
      obtain ⟨hinv_sg, hmir_sg⟩ :=
        Pure.RehashInPlaceInv_step_sameGroup hinv hscan hnew hdel_scan hslot_scan hsame_test hreach
      conv =>
        arg 3
        simp only [hubfm_eq, ↓reduceIte, truncate8_zeroExtend64_truncate32, fxState_shr57_truncate8]
        rw [hmir_addr_s,
            ← sepConj_assoc (ptsTo (ctrl + BitVec.ofNat 64 mOff_s) .full [Pure.h2Tag key])
              (ptsToSliceHole ctrl .full bs_s1 mOff_s 1),
            hu_scan2,
            ← hmir_sg,
            ← sepConj_assoc
              (ptsTo ctrl .full
                (Pure.mirrorCtrlBytes (2 ^ k)
                  (((ctrlEntries.set scanIdx (.full key val)).map Pure.BucketEntry.ctrlByte))))
              (TableOptSlotsOwn ctrl slots),
            sepConj_comm
              (ptsTo ctrl .full
                (Pure.mirrorCtrlBytes (2 ^ k)
                  (((ctrlEntries.set scanIdx (.full key val)).map Pure.BucketEntry.ctrlByte))))
              (TableOptSlotsOwn ctrl slots),
            sepConj_assoc (TableOptSlotsOwn ctrl slots)]
      exact hcont _ (ctrlEntries.set scanIdx (.full key val)) slots hinv_sg
        { unsaved :=
            { x28_eq := hregs_110.unsaved.x28_eq
              d8_eq := hregs_110.unsaved.d8_eq, d9_eq := hregs_110.unsaved.d9_eq
              d10_eq := hregs_110.unsaved.d10_eq, d11_eq := hregs_110.unsaved.d11_eq
              d12_eq := hregs_110.unsaved.d12_eq, d13_eq := hregs_110.unsaved.d13_eq
              d14_eq := hregs_110.unsaved.d14_eq, d15_eq := hregs_110.unsaved.d15_eq }
          sp_eq := hregs_110.sp_eq, x0_eq := hregs_110.x0_eq
          x9_eq := hregs_110.x9_eq, x10_eq := rfl
          x19_eq := rfl, x20_eq := hregs_110.x20_eq
          x22_eq := hregs_110.x22_eq, x23_eq := rfl, x24_eq := hregs_110.x24_eq }
        rfl
    · -- `diffGroup` (`+0x128..+0x150`): `3 ≤ k` and `newIdx ≠ scanIdx`
      have hdiff_test : Pure.rehashSameGroupTest (2 ^ k) scanIdx h1Pos newIdx = false := by
        simpa [ConditionHolds, subPState, decide_lt_eight_eq_rehashSameGroupTest] using hsame
      obtain ⟨hk3, hne_idx⟩ := Pure.rehashSameGroupTest_false_ne hk2 hdiff_test
      rcases hreach with hk2_eq | ⟨step, lane, hstep, hlane, hmod, hprev⟩
      · omega
      -- Focus `bs` at `newIdx` to load `w14 = ctrl[newIdx]` (`+0x128: ldrb w14, [x19, x15]`)
      have hf_new_rd := ptsTo_focus_u8 ctrl .full bs (off := newIdx)
        (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
      have hbyte_new : bs[newIdx]'(by rw [hbs_len]; omega) =
          (ctrlEntries[newIdx]'(by omega)).ctrlByte :=
        mirrorCtrlBytes_getElem_primary hk2 hlen_c hnew
      rw [hbyte_new] at hf_new_rd
      conv =>
        arg 3
        rw [← sepConj_assoc (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs),
            sepConj_comm (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs),
            sepConj_assoc (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
            hf_new_rd]
      -- `+0x128: ldrb w14, [x19, x15]`
      sym_step
      -- `+0x12c..+0x138`: `sub x16, x15, #8; sub x17, x19, x15, lsl #4; lsr x18, x13, #57; and x13, x16, x23`
      have hubfm_eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
      sym_steps 4
      -- `+0x13c: strb w18, [x19, x15]` (already focused at `ctrl + newIdx`!)
      sym_step
      let bs_n1 := bs.set newIdx (Pure.h2Tag key)
      have hbs_n1_len : bs_n1.length = 2 ^ k + 8 := by simp [bs_n1, hbs_len]
      have hu_new1 := ptsTo_unfocus_u8 ctrl .full bs (Pure.h2Tag key) (off := newIdx)
        (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
      conv =>
        arg 3
        simp only [hubfm_eq, ↓reduceIte, truncate8_zeroExtend64_truncate32, fxState_shr57_truncate8]
        rw [← sepConj_assoc (ptsTo (ctrl + BitVec.ofNat 64 newIdx) .full [Pure.h2Tag key])
              (ptsToSliceHole ctrl .full bs newIdx 1),
            hu_new1]
      -- `+0x140..+0x148`: `add x15, x19, x13; cmp w14, #0xff; sub x13, x17, #0x10`
      sym_steps 3
      let mOff_n := Pure.mirrorWriteOffset (2 ^ k) newIdx
      have hmOff_n_lt : mOff_n < 2 ^ k + 8 := Pure.mirrorWriteOffset_lt hk30
      have hf_new2 := ptsTo_focus_u8 ctrl .full bs_n1 (off := mOff_n)
        (by rw [hbs_n1_len]; omega) (by rw [hbs_n1_len]; omega)
      have hmir_addr_n := mirror_write_addr_eq ctrl (idx := newIdx) hk30
      conv => arg 3; rw [hf_new2, ← hmir_addr_n]
      -- `+0x14c: strb w18, [x15, #0x8]`
      sym_step
      have hu_new2 := ptsTo_unfocus_u8 ctrl .full bs_n1 (Pure.h2Tag key) (off := mOff_n)
        (by rw [hbs_n1_len]; omega) (by rw [hbs_n1_len]; omega)
      have hmir_new :
          bs_n1.set mOff_n (Pure.h2Tag key) =
            Pure.mirrorCtrlBytes (2 ^ k)
              ((ctrlEntries.set newIdx (.full key val)).map Pure.BucketEntry.ctrlByte) :=
        mirrorCtrlBytes_set_entry (.full key val) hk2 hk30 hlen_c hnew
      let ctrlEntries₁ := ctrlEntries.set newIdx (.full key val)
      let bs₁ := Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries₁.map Pure.BucketEntry.ctrlByte)
      have hbs₁_len : bs₁.length = 2 ^ k + 8 :=
        mirrorCtrlBytes_length (by simp [ctrlEntries₁, hlen_c]) (pow2_ge4_cases hk2)
      conv =>
        arg 3
        simp only [hubfm_eq, ↓reduceIte, truncate8_zeroExtend64_truncate32, fxState_shr57_truncate8]
        rw [hmir_addr_n,
            ← sepConj_assoc (ptsTo (ctrl + BitVec.ofNat 64 mOff_n) .full [Pure.h2Tag key])
              (ptsToSliceHole ctrl .full bs_n1 mOff_n 1),
            hu_new2, hmir_new]
      have hx13_slot :
          (ctrl - ((BitVec.ofNat 64 newIdx) <<< 4)) - 16#64 = bucketSlotAddr ctrl newIdx :=
        (slot_addr_sub_16_eq ctrl (idx := newIdx) (by omega)).1
      -- `+0x150: b.eq +0x1fc`
      sym_branch heq_ff
      · -- `moveEmpty` (`+0x1fc..+0x218`): `ctrlEntries[newIdx] = .empty`
        have hemp_new : ctrlEntries[newIdx]'(by omega) = .empty := by
          cases hent : ctrlEntries[newIdx]'(by omega) with
          | empty => rfl
          | deleted =>
            exfalso
            rw [hent] at heq_ff
            simp [Pure.BucketEntry.ctrlByte, Pure.TAG_DELETED] at heq_ff
          | full _ _ =>
            exfalso
            rw [hent] at hspec_new
            exact Bool.noConfusion hspec_new
        have hslot_new_none : slots[newIdx]'(by omega) = none :=
          RehashInPlaceInv_slot_of_empty hinv hnew hemp_new
        -- `+0x1fc: sub x12, x8, #0x8`
        sym_step
        have hf_em1 := ptsTo_focus_u8 ctrl .full bs₁ (off := scanIdx)
          (by rw [hbs₁_len]; omega) (by rw [hbs₁_len]; omega)
        conv => arg 3; rw [hf_em1]
        -- `+0x200: strb w10, [x19, x8]`
        sym_step
        have hff_eq : (0xff#64 : BitVec 64).truncate 8 = Pure.TAG_EMPTY := rfl
        let bs_e1 := bs₁.set scanIdx Pure.TAG_EMPTY
        have hbs_e1_len : bs_e1.length = 2 ^ k + 8 := by simp [bs_e1, hbs₁_len]
        have hu_em1 := ptsTo_unfocus_u8 ctrl .full bs₁ Pure.TAG_EMPTY (off := scanIdx)
          (by rw [hbs₁_len]; omega) (by rw [hbs₁_len]; omega)
        conv =>
          arg 3
          rw [hff_eq,
              ← sepConj_assoc (ptsTo (ctrl + BitVec.ofNat 64 scanIdx) .full [Pure.TAG_EMPTY])
                (ptsToSliceHole ctrl .full bs₁ scanIdx 1),
              hu_em1]
        -- `+0x204..+0x208`: `and x12, x12, x23; add x12, x19, x12`
        sym_steps 2
        let mOff_s := Pure.mirrorWriteOffset (2 ^ k) scanIdx
        have hmOff_s_lt : mOff_s < 2 ^ k + 8 := Pure.mirrorWriteOffset_lt hk30
        have hf_em2 := ptsTo_focus_u8 ctrl .full bs_e1 (off := mOff_s)
          (by rw [hbs_e1_len]; omega) (by rw [hbs_e1_len]; omega)
        have hmir_addr_s := mirror_write_addr_eq ctrl (idx := scanIdx) hk30
        conv => arg 3; rw [hf_em2, ← hmir_addr_s]
        -- `+0x20c: strb w10, [x12, #0x8]`
        sym_step
        have hu_em2 := ptsTo_unfocus_u8 ctrl .full bs_e1 Pure.TAG_EMPTY (off := mOff_s)
          (by rw [hbs_e1_len]; omega) (by rw [hbs_e1_len]; omega)
        have hmir_em :
            bs_e1.set mOff_s Pure.TAG_EMPTY =
              Pure.mirrorCtrlBytes (2 ^ k)
                (((ctrlEntries₁.set scanIdx .empty)).map Pure.BucketEntry.ctrlByte) :=
          mirrorCtrlBytes_set_entry .empty hk2 hk30 (by simp [ctrlEntries₁, hlen_c]) hscan
        let ctrlEntries₂ := ctrlEntries₁.set scanIdx .empty
        let bs₂ := Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries₂.map Pure.BucketEntry.ctrlByte)
        -- Focus `(newIdx, scanIdx)` in `TableOptSlotsOwn ctrl slots` for `ldr q0, [x11]; str q0, [x13]`
        have hf2_em := tableOptSlotsOwn_focus2 ctrl slots (i := newIdx) (j := scanIdx)
          (by omega) (by omega) hne_idx
        rw [hslot_new_none, hslot_scan] at hf2_em
        dsimp only [optToBucketEntry, BucketSlotOwn] at hf2_em
        conv =>
          arg 3
          rw [hff_eq, hmir_addr_s, hx13_slot,
              ← sepConj_assoc (ptsTo (ctrl + BitVec.ofNat 64 mOff_s) .full [Pure.TAG_EMPTY])
                (ptsToSliceHole ctrl .full bs_e1 mOff_s 1),
              hu_em2, hmir_em,
              ← sepConj_assoc (ptsTo ctrl .full bs₂) (TableOptSlotsOwn ctrl slots),
              sepConj_comm (ptsTo ctrl .full bs₂) (TableOptSlotsOwn ctrl slots),
              sepConj_assoc (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs₂),
              hf2_em]
        -- `+0x210..+0x218`: `ldr q0, [x11]; str q0, [x13]; b +0x1d4`
        sym_steps 3
        rw [AtomSep.Pure.leBytes128_append]
        -- Reclaim old `ptsTo (bucketSlotAddr ctrl scanIdx) .full (leBytes64 key ++ leBytes64 val)` to `ptsToUninit`
        have hu2_em := tableOptSlotsOwn_unfocus2 ctrl slots (i := newIdx) (j := scanIdx)
          (by omega) (by omega) hne_idx (some (key, val)) none
        dsimp only [optToBucketEntry, BucketSlotOwn] at hu2_em
        let slots' := (slots.set newIdx (some (key, val))).set scanIdx none
        have hinv_em := Pure.RehashInPlaceInv_step_moveEmpty hinv hscan hnew hdel_scan
          hslot_scan hdiff_test hemp_new hstep hlane hmod hprev
        refine reaches_bupd_frame_regs
          (ptsTo (bucketSlotAddr ctrl newIdx) .full (leBytes64 key ++ leBytes64 val) ∗
            TableBucketsHole2 ctrl (slots.map optToBucketEntry) newIdx scanIdx slots.length ∗
            ptsTo ctrl .full bs₂ ∗
            StackBelow (rb0.sp - 96#64) stackExtra ∗ frame)
          (BucketSlotOwn (bucketSlotAddr ctrl scanIdx) (.full key val))
          (ptsToUninit (bucketSlotAddr ctrl scanIdx) 16)
          (hcont _ ctrlEntries₂ slots' hinv_em
            { unsaved :=
                { x28_eq := hregs_110.unsaved.x28_eq
                  d8_eq := hregs_110.unsaved.d8_eq, d9_eq := hregs_110.unsaved.d9_eq
                  d10_eq := hregs_110.unsaved.d10_eq, d11_eq := hregs_110.unsaved.d11_eq
                  d12_eq := hregs_110.unsaved.d12_eq, d13_eq := hregs_110.unsaved.d13_eq
                  d14_eq := hregs_110.unsaved.d14_eq, d15_eq := hregs_110.unsaved.d15_eq }
              sp_eq := hregs_110.sp_eq, x0_eq := hregs_110.x0_eq
              x9_eq := hregs_110.x9_eq, x10_eq := rfl
              x19_eq := rfl, x20_eq := hregs_110.x20_eq
              x22_eq := hregs_110.x22_eq, x23_eq := rfl, x24_eq := hregs_110.x24_eq }
            rfl)
          (by dsimp only [BucketSlotOwn]; sep_cancel)
          (bucketSlotOwn_to_uninit (bucketSlotAddr ctrl scanIdx) (.full key val))
          (by rw [← hu2_em]; sep_cancel)
      · -- `swapDeleted` (`+0x154..+0x174`): `ctrlEntries[newIdx] = .deleted`
        have hdel_new : ctrlEntries[newIdx]'(by omega) = .deleted := by
          cases hent : ctrlEntries[newIdx]'(by omega) with
          | deleted => rfl
          | empty =>
            exfalso
            rw [hent] at heq_ff
            simp [Pure.BucketEntry.ctrlByte, Pure.TAG_EMPTY] at heq_ff
          | full _ _ =>
            exfalso
            rw [hent] at hspec_new
            exact Bool.noConfusion hspec_new
        obtain ⟨key₂, val₂, hslot_new⟩ :=
          RehashInPlaceInv_slot_of_deleted hinv hnew hdel_new
        -- Focus `(scanIdx, newIdx)` in `TableOptSlotsOwn ctrl slots` and split both 16-byte pairs
        have hf2_sw := tableOptSlotsOwn_focus2 ctrl slots (i := scanIdx) (j := newIdx)
          (by omega) (by omega) hne_idx.symm
        rw [hslot_scan, hslot_new] at hf2_sw
        dsimp only [optToBucketEntry, BucketSlotOwn] at hf2_sw
        have hva_scan : (bucketSlotAddr ctrl scanIdx).toNat + 16 ≤ 2 ^ 64 :=
          bucketSlotAddr_va_bound hscan hctrl_lo (by omega)
        have hva_new : (bucketSlotAddr ctrl newIdx).toNat + 16 ≤ 2 ^ 64 :=
          bucketSlotAddr_va_bound hnew hctrl_lo (by omega)
        have hsp_scan := ptsTo16_split_u64_pair (bucketSlotAddr ctrl scanIdx) key val hva_scan
        have hsp_new := ptsTo16_split_u64_pair (bucketSlotAddr ctrl newIdx) key₂ val₂ hva_new
        conv =>
          arg 3
          rw [hx13_slot,
              ← sepConj_assoc (ptsTo ctrl .full bs₁) (TableOptSlotsOwn ctrl slots),
              sepConj_comm (ptsTo ctrl .full bs₁) (TableOptSlotsOwn ctrl slots),
              sepConj_assoc (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs₁),
              hf2_sw, hsp_scan, hsp_new]
        -- `+0x154..+0x174`: 8 `ldr`/`str` instructions swapping `(key, val)` and `(key₂, val₂)` + `b +0xd4`
        sym_steps 9
        have hsp_scan' := ptsTo16_split_u64_pair (bucketSlotAddr ctrl scanIdx) key₂ val₂ hva_scan
        have hsp_new' := ptsTo16_split_u64_pair (bucketSlotAddr ctrl newIdx) key val hva_new
        have hu2_sw := tableOptSlotsOwn_unfocus2 ctrl slots (i := scanIdx) (j := newIdx)
          (by omega) (by omega) hne_idx.symm (some (key₂, val₂)) (some (key, val))
        dsimp only [optToBucketEntry, BucketSlotOwn] at hu2_sw
        let slots' := (slots.set scanIdx (some (key₂, val₂))).set newIdx (some (key, val))
        obtain ⟨hinv_sw, hcnt_sw⟩ := Pure.RehashInPlaceInv_step_swapDeleted hinv hscan hnew
          hdel_scan hslot_scan hdiff_test hdel_new hslot_new hstep hlane hmod hprev
        have hdel_scan' : ctrlEntries₁[scanIdx]'(by simp [ctrlEntries₁, hlen_c]; omega) = .deleted := by
          have hq : ctrlEntries₁[scanIdx]? = some .deleted := by
            rw [getElem?_set_eq_local ctrlEntries newIdx scanIdx (.full key val) (by omega)]
            simp [hne_idx, List.getElem?_eq_getElem (by omega : scanIdx < ctrlEntries.length),
              hdel_scan]
          exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hq)
        have hslot_scan' : slots'[scanIdx]'(by simp [slots', hlen_s]; omega) = some (key₂, val₂) := by
          have hq : slots'[scanIdx]? = some (some (key₂, val₂)) := by
            rw [getElem?_set_eq_local (slots.set scanIdx (some (key₂, val₂))) newIdx scanIdx
                  (some (key, val)) (by simp [hlen_s]; omega),
                getElem?_set_eq_local slots scanIdx scanIdx (some (key₂, val₂)) (by omega)]
            simp [hne_idx]
          exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hq)
        refine reaches_frame_regs
          (htail := ih _ ctrlEntries₁ slots' key₂ val₂ hinv_sw hdel_scan' hslot_scan'
            (by dsimp only [ctrlEntries₁]; omega)
            { unsaved :=
                { x28_eq := hregs_110.unsaved.x28_eq
                  d8_eq := hregs_110.unsaved.d8_eq, d9_eq := hregs_110.unsaved.d9_eq
                  d10_eq := hregs_110.unsaved.d10_eq, d11_eq := hregs_110.unsaved.d11_eq
                  d12_eq := hregs_110.unsaved.d12_eq, d13_eq := hregs_110.unsaved.d13_eq
                  d14_eq := hregs_110.unsaved.d14_eq, d15_eq := hregs_110.unsaved.d15_eq }
              sp_eq := hregs_110.sp_eq, x0_eq := hregs_110.x0_eq
              x9_eq := hregs_110.x9_eq, x10_eq := rfl
              x19_eq := rfl, x20_eq := hregs_110.x20_eq
              x22_eq := hregs_110.x22_eq, x23_eq := rfl, x24_eq := hregs_110.x24_eq }
            rfl rfl rfl)
          ?_
        rw [← hu2_sw, hsp_scan', hsp_new']
        sep_cancel

/-- Outer linear scan (`+0x1e0..+0x228`, `0x225890..0x2258d8`) from `scanIdx` through `2^k - 1`,
    finishing at `+0x21c..+0x228` by updating `growthLeft := fullCapacity (2^k) - mapM.length`
    and executing `rehash_epilogue_ok`. -/
private theorem rehash_outer_scan_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx extraFrame postRes : SepProp} [SepPersistent ctx]
    (rb0 : MachineRegs) (mapPtr ctrl oldGrowthLeft : BitVec 64)
    (k stackExtra remScan : Nat) (mapM : Pure.AssocMap)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 96 + stackExtra ≤ rb0.sp.toNat)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hctrl_va : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hctrl_lo : 16 * 2 ^ k ≤ ctrl.toNat)
    (hpost :
      ∀ ctrlEntriesFinal : List Pure.BucketEntry,
        ctrlEntriesFinal.length = 2 ^ k →
        ctrlEntriesFinal.countP Pure.BucketEntry.isDeleted = 0 →
        Pure.SwissTableInv ctrlEntriesFinal (Pure.fullCapacity (2 ^ k) - mapM.length) mapM.length →
        Pure.RefinesAssocMap ctrlEntriesFinal mapM →
        (TableBucketsOwn ctrl ctrlEntriesFinal ∗
          ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntriesFinal.map Pure.BucketEntry.ctrlByte)) ∗
          ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k) - mapM.length)) ∗
          extraFrame) ⊢ postRes) :
    ∀ (scanIdx : Nat) (rb : MachineRegs) (ctrlEntries : List Pure.BucketEntry)
      (slots : List (Option (BitVec 64 × BitVec 64))),
      scanIdx + (remScan + 1) = 2 ^ k →
      Pure.RehashInPlaceInv k ctrlEntries slots scanIdx mapM →
      RehashLoop2Regs rb0 rb mapPtr ctrl (BitVec.ofNat 64 mapM.length) k →
      rb.x8 = BitVec.ofNat 64 scanIdx →
      Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x1e0)
        (ctx ∗ regsOwn rb ∗
          TableOptSlotsOwn ctrl slots ∗
          ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)) ∗
          StackBelow (rb0.sp - 96#64) stackExtra ∗
          (ptsToU64 (mapPtr + 16#64) .full oldGrowthLeft ∗
            rehashSavedStackOwn rb0 ∗ extraFrame))
        (rehashExitPost rb0 stackExtra postRes) := by
  induction remScan with
  | zero =>
    intro scanIdx rb ctrlEntries slots hsum hinv hregs hx8
    have hk2 : 2 ≤ k := hinv.1
    have hk30 : k ≤ 30 := hinv.2.1
    have hlen_c : ctrlEntries.length = 2 ^ k := hinv.2.2.1
    have ⟨hb4, hk_max⟩ := pow2_bounds_of_inv hk2 hk30
    have hk_u64 : 2 ^ k + 8 < 2 ^ 64 := by
      have : 2 ^ 30 + 8 < 2 ^ 64 := by decide
      omega
    have hscan : scanIdx < 2 ^ k := by omega
    have hscan_eq : scanIdx = 2 ^ k - 1 := by omega
    -- Shared continuation at `+0x1d4` (`remScan = 0` means `scanIdx == 2^k - 1`, so `b.eq +0x21c` IS taken!)
    have hat_1d4 :
        ∀ (rb_1d4 : MachineRegs) (ctrlEntries' : List Pure.BucketEntry)
          (slots' : List (Option (BitVec 64 × BitVec 64))),
          Pure.RehashInPlaceInv k ctrlEntries' slots' (scanIdx + 1) mapM →
          RehashLoop2Regs rb0 rb_1d4 mapPtr ctrl (BitVec.ofNat 64 mapM.length) k →
          rb_1d4.x8 = BitVec.ofNat 64 scanIdx →
          Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x1d4)
            (ctx ∗ regsOwn rb_1d4 ∗
              TableOptSlotsOwn ctrl slots' ∗
              ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map Pure.BucketEntry.ctrlByte)) ∗
              StackBelow (rb0.sp - 96#64) stackExtra ∗
              (ptsToU64 (mapPtr + 16#64) .full oldGrowthLeft ∗
                rehashSavedStackOwn rb0 ∗ extraFrame))
            (rehashExitPost rb0 stackExtra postRes) := by
      intro rb_1d4 ctrlEntries' slots' hinv' hregs' hx8'
      have hrb_1d4 :
          rb_1d4 = { rb_1d4 with
            x0 := mapPtr,
            x8 := BitVec.ofNat 64 (2 ^ k - 1),
            x20 := BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k)),
            x22 := BitVec.ofNat 64 mapM.length,
            x23 := BitVec.ofNat 64 (2 ^ k - 1) } := by
        have hx0' := hregs'.x0_eq; have hx20' := hregs'.x20_eq
        have hx22' := hregs'.x22_eq; have hx23' := hregs'.x23_eq
        rw [hscan_eq] at hx8'
        cases rb_1d4; simp only at hx0' hx8' hx20' hx22' hx23'
        subst hx0' hx8' hx20' hx22' hx23'; rfl
      conv => arg 3; rw [hrb_1d4]
      -- `+0x1d4: cmp x8, x23; +0x1d8: add x8, x8, #1`
      sym_steps 2
      -- `+0x1dc: b.eq +0x21c` (TAKEN!)
      sym_branch heq_end
      · -- `+0x21c: sub x8, x20, x22; +0x220: str x8, [x0, #0x10]`
        dsimp only [ptsToU64]
        sym_steps 2
        have hm_le_fc : mapM.length ≤ Pure.fullCapacity (2 ^ k) := hinv'.2.2.2.2.2.2.2.1
        have hfc_lt : Pure.fullCapacity (2 ^ k) < 2 ^ 64 := rehash_fullCapacity_lt_u64 hk2 hk30
        have hgl_sub :
            BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k)) - BitVec.ofNat 64 mapM.length =
              BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k) - mapM.length) := by
          apply BitVec.eq_of_toNat_eq
          have h1 : (BitVec.ofNat 64 mapM.length).toNat = mapM.length := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have h2 : (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k))).toNat = Pure.fullCapacity (2 ^ k) := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hfc_lt
          have hle_bv : BitVec.ofNat 64 mapM.length ≤ BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k)) := by
            rw [BitVec.le_def, h1, h2]; exact hm_le_fc
          rw [BitVec.toNat_sub_of_le hle_bv, h2, h1, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]
        have hinv_end : Pure.RehashInPlaceInv k ctrlEntries' slots' (2 ^ k) mapM := by
          rw [show 2 ^ k = scanIdx + 1 by omega]; exact hinv'
        have hlen_c' : ctrlEntries'.length = 2 ^ k := hinv'.2.2.1
        obtain ⟨hslots_eq, hdel0, hst_inv, href_inv⟩ := Pure.RehashInPlaceInv_finish hinv_end
        have hopt_eq : TableOptSlotsOwn ctrl slots' = TableBucketsOwn ctrl ctrlEntries' :=
          optSlotsOwn_eq_tableBucketsOwn_of_no_deleted ctrl hslots_eq hdel0
        refine reaches_frame_regs
          (htail := rehash_epilogue_ok rb0 _ stackExtra hcode hsp_al hsp_bnd hregs'.sp_eq
            { x28_eq := hregs'.unsaved.x28_eq
              d8_eq := hregs'.unsaved.d8_eq, d9_eq := hregs'.unsaved.d9_eq
              d10_eq := hregs'.unsaved.d10_eq, d11_eq := hregs'.unsaved.d11_eq
              d12_eq := hregs'.unsaved.d12_eq, d13_eq := hregs'.unsaved.d13_eq
              d14_eq := hregs'.unsaved.d14_eq, d15_eq := hregs'.unsaved.d15_eq }
            (Q := postRes))
          ?_
        rw [hopt_eq, hgl_sub]
        have hp := hpost ctrlEntries' hlen_c' hdel0 hst_inv href_inv
        dsimp only [ptsToU64] at hp
        -- Frame `rehashSavedStackOwn rb0` and `StackBelow` while applying `hp` to the remaining resources
        refine Entails.trans ?_ (sepConj_mono_right (rehashSavedStackOwn rb0)
          (sepConj_mono_right (StackBelow (rb0.sp - 96#64) stackExtra) hp))
        sep_cancel
    -- Execute `+0x1e0..+0x1f8` for `scanIdx`
    let bs := Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)
    have hbs_len : bs.length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by simp [hlen_c]) (pow2_ge4_cases hk2)
    have hf_sc := ptsTo_focus_u8 ctrl .full bs (off := scanIdx)
      (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
    have hbyte_sc : bs[scanIdx]'(by rw [hbs_len]; omega) =
        (ctrlEntries[scanIdx]'(by omega)).ctrlByte :=
      mirrorCtrlBytes_getElem_primary hk2 hlen_c hscan
    rw [hbyte_sc] at hf_sc
    have hrb :
        rb = { rb with
          x8 := BitVec.ofNat 64 scanIdx,
          x19 := ctrl } := by
      have hx19 := hregs.x19_eq
      cases rb; simp only at hx8 hx19; subst hx8 hx19; rfl
    conv =>
      arg 3
      rw [hrb,
          ← sepConj_assoc (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs),
          sepConj_comm (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs),
          sepConj_assoc (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
          hf_sc]
    -- `+0x1e0: ldrb w11, [x19, x8]; +0x1e4: cmp w11, #0x80`
    sym_steps 2
    have hu_sc := (ptsTo_focus_u8 ctrl .full bs (off := scanIdx)
      (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)).symm
    rw [hbyte_sc] at hu_sc
    conv =>
      arg 3
      rw [← sepConj_assoc
            (ptsTo (ctrl + BitVec.ofNat 64 scanIdx) .full [(ctrlEntries[scanIdx]'(by omega)).ctrlByte])
            (ptsToSliceHole ctrl .full bs scanIdx 1),
          hu_sc,
          ← sepConj_assoc (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
          sepConj_comm (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
          sepConj_assoc (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs)]
    -- `+0x1e8: b.ne +0x1d4`
    sym_branch hne_80
    · -- `b.ne` TAKEN (`ctrlEntries[scanIdx] ≠ .deleted`)
      have hnot_del : ctrlEntries[scanIdx]'(by omega) ≠ .deleted := by
        intro hdel
        rw [hdel] at hne_80
        simp [Pure.BucketEntry.ctrlByte, Pure.TAG_DELETED] at hne_80
      exact hat_1d4 _ ctrlEntries slots (Pure.RehashInPlaceInv_step_skip hinv hscan hnot_del)
        { unsaved :=
            { x28_eq := hregs.unsaved.x28_eq
              d8_eq := hregs.unsaved.d8_eq, d9_eq := hregs.unsaved.d9_eq
              d10_eq := hregs.unsaved.d10_eq, d11_eq := hregs.unsaved.d11_eq
              d12_eq := hregs.unsaved.d12_eq, d13_eq := hregs.unsaved.d13_eq
              d14_eq := hregs.unsaved.d14_eq, d15_eq := hregs.unsaved.d15_eq }
          sp_eq := hregs.sp_eq, x0_eq := hregs.x0_eq
          x9_eq := hregs.x9_eq, x10_eq := hregs.x10_eq
          x19_eq := rfl, x20_eq := hregs.x20_eq
          x22_eq := hregs.x22_eq, x23_eq := hregs.x23_eq, x24_eq := hregs.x24_eq }
        rfl
    · -- `b.ne` NOT TAKEN (`ctrlEntries[scanIdx] = .deleted`)
      have hdel_scan : ctrlEntries[scanIdx]'(by omega) = .deleted := by
        cases hent : ctrlEntries[scanIdx]'(by omega) with
        | deleted => rfl
        | empty =>
          exfalso
          rw [hent] at hne_80
          simp [Pure.BucketEntry.ctrlByte, Pure.TAG_EMPTY] at hne_80
        | full k' v' =>
          exfalso
          rw [hent] at hne_80
          have hlt := Pure.h2Tag_toNat_lt k'
          have hsub :
              (((Pure.h2Tag k').zeroExtend 64).truncate 32).toNat = (0x80#32 : BitVec 32).toNat := by
            revert hne_80
            simp [ Pure.BucketEntry.ctrlByte, BitVec.toNat_eq]
          rw [zeroExtend64_truncate32_toNat] at hsub
          change (Pure.h2Tag k').toNat = 128 at hsub
          omega
      obtain ⟨key, val, hslot_scan⟩ := RehashInPlaceInv_slot_of_deleted hinv hscan hdel_scan
      -- `+0x1ec..+0x1f8`: `mvn x11, x8; sub x12, x19, x8, lsl #4; add x11, x19, x11, lsl #4; b +0xd4`
      sym_steps 4
      exact rehash_place_slot_ok rb0 mapPtr ctrl (BitVec.ofNat 64 mapM.length)
        k scanIdx stackExtra (ctrlEntries.countP Pure.BucketEntry.isDeleted) mapM
        hcode hscan hctrl_va hctrl_lo hat_1d4
        _ ctrlEntries slots key val hinv hdel_scan hslot_scan (Nat.le_refl _)
        { unsaved :=
            { x28_eq := hregs.unsaved.x28_eq
              d8_eq := hregs.unsaved.d8_eq, d9_eq := hregs.unsaved.d9_eq
              d10_eq := hregs.unsaved.d10_eq, d11_eq := hregs.unsaved.d11_eq
              d12_eq := hregs.unsaved.d12_eq, d13_eq := hregs.unsaved.d13_eq
              d14_eq := hregs.unsaved.d14_eq, d15_eq := hregs.unsaved.d15_eq }
          sp_eq := hregs.sp_eq, x0_eq := hregs.x0_eq
          x9_eq := hregs.x9_eq, x10_eq := hregs.x10_eq
          x19_eq := rfl, x20_eq := hregs.x20_eq
          x22_eq := hregs.x22_eq, x23_eq := hregs.x23_eq, x24_eq := hregs.x24_eq }
        rfl (slot_addr_mvn_lsl4_eq ctrl (by omega)) rfl
  | succ rem' ih =>
    intro scanIdx rb ctrlEntries slots hsum hinv hregs hx8
    have hk2 : 2 ≤ k := hinv.1
    have hk30 : k ≤ 30 := hinv.2.1
    have hlen_c : ctrlEntries.length = 2 ^ k := hinv.2.2.1
    have ⟨hb4, hk_max⟩ := pow2_bounds_of_inv hk2 hk30
    have hk_u64 : 2 ^ k + 8 < 2 ^ 64 := by
      have : 2 ^ 30 + 8 < 2 ^ 64 := by decide
      omega
    have hscan : scanIdx < 2 ^ k := by omega
    have hscan_lt_m1 : scanIdx < 2 ^ k - 1 := by omega
    -- Shared continuation at `+0x1d4` (`remScan = rem' + 1` means `scanIdx < 2^k - 1`, so `b.eq +0x21c` is NOT taken!)
    have hat_1d4 :
        ∀ (rb_1d4 : MachineRegs) (ctrlEntries' : List Pure.BucketEntry)
          (slots' : List (Option (BitVec 64 × BitVec 64))),
          Pure.RehashInPlaceInv k ctrlEntries' slots' (scanIdx + 1) mapM →
          RehashLoop2Regs rb0 rb_1d4 mapPtr ctrl (BitVec.ofNat 64 mapM.length) k →
          rb_1d4.x8 = BitVec.ofNat 64 scanIdx →
          Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0x1d4)
            (ctx ∗ regsOwn rb_1d4 ∗
              TableOptSlotsOwn ctrl slots' ∗
              ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map Pure.BucketEntry.ctrlByte)) ∗
              StackBelow (rb0.sp - 96#64) stackExtra ∗
              (ptsToU64 (mapPtr + 16#64) .full oldGrowthLeft ∗
                rehashSavedStackOwn rb0 ∗ extraFrame))
            (rehashExitPost rb0 stackExtra postRes) := by
      intro rb_1d4 ctrlEntries' slots' hinv' hregs' hx8'
      have hrb_1d4 :
          rb_1d4 = { rb_1d4 with
            x8 := BitVec.ofNat 64 scanIdx,
            x23 := BitVec.ofNat 64 (2 ^ k - 1) } := by
        have hx23' := hregs'.x23_eq
        cases rb_1d4; simp only at hx8' hx23'; subst hx8' hx23'; rfl
      conv => arg 3; rw [hrb_1d4]
      -- `+0x1d4: cmp x8, x23; +0x1d8: add x8, x8, #1`
      sym_steps 2
      -- `+0x1dc: b.eq +0x21c` (NOT taken!)
      sym_branch heq_end
      · exfalso
        have hne_bv : BitVec.ofNat 64 scanIdx ≠ BitVec.ofNat 64 (2 ^ k - 1) := by
          intro heq
          have hn := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn
          omega
        simp [hne_bv] at heq_end
      · have hx8_succ : BitVec.ofNat 64 scanIdx + 1#64 = BitVec.ofNat 64 (scanIdx + 1) := by
          apply BitVec.eq_of_toNat_eq
          have c1 : (1#64 : BitVec 64).toNat = 1 := rfl
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c1,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact ih (scanIdx + 1) _ ctrlEntries' slots' (by omega) hinv'
          { unsaved :=
              { x28_eq := hregs'.unsaved.x28_eq
                d8_eq := hregs'.unsaved.d8_eq, d9_eq := hregs'.unsaved.d9_eq
                d10_eq := hregs'.unsaved.d10_eq, d11_eq := hregs'.unsaved.d11_eq
                d12_eq := hregs'.unsaved.d12_eq, d13_eq := hregs'.unsaved.d13_eq
                d14_eq := hregs'.unsaved.d14_eq, d15_eq := hregs'.unsaved.d15_eq }
            sp_eq := hregs'.sp_eq, x0_eq := hregs'.x0_eq
            x9_eq := hregs'.x9_eq, x10_eq := hregs'.x10_eq
            x19_eq := hregs'.x19_eq, x20_eq := hregs'.x20_eq
            x22_eq := hregs'.x22_eq, x23_eq := rfl, x24_eq := hregs'.x24_eq }
          hx8_succ
    -- Execute `+0x1e0..+0x1f8` for `scanIdx`
    let bs := Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)
    have hbs_len : bs.length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by simp [hlen_c]) (pow2_ge4_cases hk2)
    have hf_sc := ptsTo_focus_u8 ctrl .full bs (off := scanIdx)
      (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
    have hbyte_sc : bs[scanIdx]'(by rw [hbs_len]; omega) =
        (ctrlEntries[scanIdx]'(by omega)).ctrlByte :=
      mirrorCtrlBytes_getElem_primary hk2 hlen_c hscan
    rw [hbyte_sc] at hf_sc
    have hrb :
        rb = { rb with
          x8 := BitVec.ofNat 64 scanIdx,
          x19 := ctrl } := by
      have hx19 := hregs.x19_eq
      cases rb; simp only at hx8 hx19; subst hx8 hx19; rfl
    conv =>
      arg 3
      rw [hrb,
          ← sepConj_assoc (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs),
          sepConj_comm (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs),
          sepConj_assoc (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
          hf_sc]
    -- `+0x1e0: ldrb w11, [x19, x8]; +0x1e4: cmp w11, #0x80`
    sym_steps 2
    have hu_sc := (ptsTo_focus_u8 ctrl .full bs (off := scanIdx)
      (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)).symm
    rw [hbyte_sc] at hu_sc
    conv =>
      arg 3
      rw [← sepConj_assoc
            (ptsTo (ctrl + BitVec.ofNat 64 scanIdx) .full [(ctrlEntries[scanIdx]'(by omega)).ctrlByte])
            (ptsToSliceHole ctrl .full bs scanIdx 1),
          hu_sc,
          ← sepConj_assoc (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
          sepConj_comm (ptsTo ctrl .full bs) (TableOptSlotsOwn ctrl slots),
          sepConj_assoc (TableOptSlotsOwn ctrl slots) (ptsTo ctrl .full bs)]
    -- `+0x1e8: b.ne +0x1d4`
    sym_branch hne_80
    · have hnot_del : ctrlEntries[scanIdx]'(by omega) ≠ .deleted := by
        intro hdel
        rw [hdel] at hne_80
        simp [Pure.BucketEntry.ctrlByte, Pure.TAG_DELETED] at hne_80
      exact hat_1d4 _ ctrlEntries slots (Pure.RehashInPlaceInv_step_skip hinv hscan hnot_del)
        { unsaved :=
            { x28_eq := hregs.unsaved.x28_eq
              d8_eq := hregs.unsaved.d8_eq, d9_eq := hregs.unsaved.d9_eq
              d10_eq := hregs.unsaved.d10_eq, d11_eq := hregs.unsaved.d11_eq
              d12_eq := hregs.unsaved.d12_eq, d13_eq := hregs.unsaved.d13_eq
              d14_eq := hregs.unsaved.d14_eq, d15_eq := hregs.unsaved.d15_eq }
          sp_eq := hregs.sp_eq, x0_eq := hregs.x0_eq
          x9_eq := hregs.x9_eq, x10_eq := hregs.x10_eq
          x19_eq := rfl, x20_eq := hregs.x20_eq
          x22_eq := hregs.x22_eq, x23_eq := hregs.x23_eq, x24_eq := hregs.x24_eq }
        rfl
    · have hdel_scan : ctrlEntries[scanIdx]'(by omega) = .deleted := by
        cases hent : ctrlEntries[scanIdx]'(by omega) with
        | deleted => rfl
        | empty =>
          exfalso
          rw [hent] at hne_80
          simp [Pure.BucketEntry.ctrlByte, Pure.TAG_EMPTY] at hne_80
        | full k' v' =>
          exfalso
          rw [hent] at hne_80
          have hlt := Pure.h2Tag_toNat_lt k'
          have hsub :
              (((Pure.h2Tag k').zeroExtend 64).truncate 32).toNat = (0x80#32 : BitVec 32).toNat := by
            revert hne_80
            simp [ Pure.BucketEntry.ctrlByte, BitVec.toNat_eq]
          rw [zeroExtend64_truncate32_toNat] at hsub
          change (Pure.h2Tag k').toNat = 128 at hsub
          omega
      obtain ⟨key, val, hslot_scan⟩ := RehashInPlaceInv_slot_of_deleted hinv hscan hdel_scan
      sym_steps 4
      exact rehash_place_slot_ok rb0 mapPtr ctrl (BitVec.ofNat 64 mapM.length)
        k scanIdx stackExtra (ctrlEntries.countP Pure.BucketEntry.isDeleted) mapM
        hcode hscan hctrl_va hctrl_lo hat_1d4
        _ ctrlEntries slots key val hinv hdel_scan hslot_scan (Nat.le_refl _)
        { unsaved :=
            { x28_eq := hregs.unsaved.x28_eq
              d8_eq := hregs.unsaved.d8_eq, d9_eq := hregs.unsaved.d9_eq
              d10_eq := hregs.unsaved.d10_eq, d11_eq := hregs.unsaved.d11_eq
              d12_eq := hregs.unsaved.d12_eq, d13_eq := hregs.unsaved.d13_eq
              d14_eq := hregs.unsaved.d14_eq, d15_eq := hregs.unsaved.d15_eq }
          sp_eq := hregs.sp_eq, x0_eq := hregs.x0_eq
          x9_eq := hregs.x9_eq, x10_eq := hregs.x10_eq
          x19_eq := rfl, x20_eq := hregs.x20_eq
          x22_eq := hregs.x22_eq, x23_eq := hregs.x23_eq, x24_eq := hregs.x24_eq }
        rfl (slot_addr_mvn_lsl4_eq ctrl (by omega)) rfl

/-- Entry to Loop 2 (`+0xb8..+0xd0` -> `rehash_outer_scan_loop_ok`), completing `rehash_in_place`! -/
theorem rehash_outer_scan_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx extraFrame postRes : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (mapPtr ctrl oldGrowthLeft : BitVec 64)
    (ctrlEntries : List Pure.BucketEntry) (slots : List (Option (BitVec 64 × BitVec 64)))
    (k stackExtra : Nat) (mapM : Pure.AssocMap)
    (hcode : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    (hinv : Pure.RehashInPlaceInv k ctrlEntries slots 0 mapM)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 96 + stackExtra ≤ rb0.sp.toNat)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hctrl_va : ctrl.toNat + (2 ^ k + 8) ≤ 2 ^ 64)
    (hctrl_lo : 16 * 2 ^ k ≤ ctrl.toNat)
    (hunsaved : RehashUnsavedPreserved rb0 rb)
    (hsp : rb.sp = rb0.sp - 96#64)
    (hx0 : rb.x0 = mapPtr)
    (hx19 : rb.x19 = ctrl)
    (hx20 : rb.x20 = BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k)))
    (hx22 : rb.x22 = BitVec.ofNat 64 mapM.length)
    (hx23 : rb.x23 = BitVec.ofNat 64 (2 ^ k - 1))
    (hx24 : rb.x24 = BitVec.ofNat 64 (2 ^ k))
    (hpost :
      ∀ ctrlEntriesFinal : List Pure.BucketEntry,
        ctrlEntriesFinal.length = 2 ^ k →
        ctrlEntriesFinal.countP Pure.BucketEntry.isDeleted = 0 →
        Pure.SwissTableInv ctrlEntriesFinal (Pure.fullCapacity (2 ^ k) - mapM.length) mapM.length →
        Pure.RefinesAssocMap ctrlEntriesFinal mapM →
        (TableBucketsOwn ctrl ctrlEntriesFinal ∗
          ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntriesFinal.map Pure.BucketEntry.ctrlByte)) ∗
          ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (Pure.fullCapacity (2 ^ k) - mapM.length)) ∗
          extraFrame) ⊢ postRes) :
    Reaches onExit (pl.atomAddr reserveRehashAtom.id + BitVec.ofNat 64 0xb8)
      (ctx ∗ regsOwn rb ∗
        TableOptSlotsOwn ctrl slots ∗
        ptsTo ctrl .full (Pure.mirrorCtrlBytes (2 ^ k) (ctrlEntries.map Pure.BucketEntry.ctrlByte)) ∗
        StackBelow (rb0.sp - 96#64) stackExtra ∗
        (ptsToU64 (mapPtr + 16#64) .full oldGrowthLeft ∗
          rehashSavedStackOwn rb0 ∗ extraFrame))
      (rehashExitPost rb0 stackExtra postRes) := by
  have hk2 : 2 ≤ k := hinv.1
  have hk30 : k ≤ 30 := hinv.2.1
  have ⟨hb4, _⟩ := pow2_bounds_of_inv hk2 hk30
  -- `+0xb8..+0xd0`: load `x9 = FX_SEED`, `x8 = 0`, `x10 = 0xff`, `b +0x1e0`
  sym_steps 7
  exact rehash_outer_scan_loop_ok rb0 mapPtr ctrl oldGrowthLeft k stackExtra (2 ^ k - 1) mapM
    hcode hsp_al hsp_bnd hmap_bnd hctrl_va hctrl_lo hpost
    0 _ ctrlEntries slots (by omega) hinv
    { unsaved :=
        { x28_eq := hunsaved.x28_eq
          d8_eq := hunsaved.d8_eq, d9_eq := hunsaved.d9_eq
          d10_eq := hunsaved.d10_eq, d11_eq := hunsaved.d11_eq
          d12_eq := hunsaved.d12_eq, d13_eq := hunsaved.d13_eq
          d14_eq := hunsaved.d14_eq, d15_eq := hunsaved.d15_eq }
      sp_eq := hsp, x0_eq := hx0
      x9_eq := rfl, x10_eq := rfl
      x19_eq := hx19, x20_eq := hx20
      x22_eq := hx22, x23_eq := hx23, x24_eq := hx24 }
    rfl

/-! ## 4. Shared `reserve_rehash(mapPtr, 1, _, 1)` ABI Specification (`reserveRehashOneSpec`) -/

/-- AAPCS64 contract for `RawTable::reserve_rehash(mapPtr, additional=1, _, Fallibility::Infallible=1)`
    called by `hashbrown_insert` when `growthLeft = 0` (`0x225e48`):
    transitions `U64MapOwn` (`entries = []` or `countP isFull + countP isDeleted = fullCapacity`)
    to an allocated, tombstone-free table `(entries₁, h₁)` refining `m` with `entries₁ ≠ []` and
    `0 < h₁.growthLeft.toNat`, updating `pool`'s `liveUsed` and `liveTableCount`. -/
def reserveRehashOneSpec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (mapPtr k : BitVec 64) (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) (mallocStackNeed freeStackNeed : Nat) : AbiSpec where
  stackNeed := 192 + Nat.max mallocStackNeed freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = mapPtr ∧
      rb.x1 = 1#64 ∧
      rb.x3 = 1#64 ∧
      (entries = [] ∨
        entries.countP Pure.BucketEntry.isFull + entries.countP Pure.BucketEntry.isDeleted =
          Pure.fullCapacity entries.length) ∧
      InsertBudgetOk entries k m netBudget liveUsed⌝ ∗
    U64MapOwn block mapPtr entries m ∗
    pool netBudget liveUsed (liveTableCount entries) sc
  post := fun _ _ =>
    ∃ₛ (entries₁ : List Pure.BucketEntry) (h₁ : RawMapHdr),
      ⌜entries₁ ≠ [] ∧
        0 < h₁.growthLeft.toNat ∧
        entries₁.countP Pure.BucketEntry.isDeleted = 0 ∧
        liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget ∧
        mapPtr ≠ 0#64 ∧
        mapPtr.toNat % 8 = 0 ∧
        mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
        Pure.SwissTableInv entries₁ h₁.growthLeft.toNat h₁.items.toNat ∧
        Pure.RefinesAssocMap entries₁ m⌝ ∗
      rawMapHdrOwn mapPtr .full h₁ ∗
      TableBackingOwn block h₁ entries₁ ∗
      pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
        (liveTableCount entries₁) sc

#derive_abi_frames reserveRehashOneSpec

end CaseStudies.Hashbrown

end
