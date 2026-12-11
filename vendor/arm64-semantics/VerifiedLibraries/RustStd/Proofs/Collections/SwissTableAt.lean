/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Focus
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControl
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableModel

/-!
# Higher-Order SwissTable Spatial Container (`VerifiedLibraries.RustStd.Proofs.Collections.SwissTableAt`)

Lifts `Pure.SwissTableModel` and `Pure.SwissTableControl` into a reusable higher-order
separation-logic container `SwissTableAt` with Iris `big_sepM_lookup_acc`-style `ContainerFocus`
accessors for `HashMap::get_mut`, `OccupiedEntry`, `VacantEntry`, and table reclamation.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.SwissTable.SwissTableState

open Arm64 VerifiedLibraries.RustStd.Pure.SwissTable

private theorem list_filterMap_set_eq {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) {idx : Nat} {old new : α},
      xs[idx]? = some old → f new = f old → (xs.set idx new).filterMap f = xs.filterMap f
  | [], _, _, _, h, _ => by simp at h
  | x :: xs, 0, old, new, h, hfeq => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      simp [List.set, List.filterMap, hfeq]
  | x :: xs, idx + 1, old, new, h, hfeq => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set, List.filterMap]; rw [list_filterMap_set_eq f xs h hfeq]

private theorem list_map_set_eq_self {α β : Type} (f : α → β) :
    ∀ (xs : List α) {idx : Nat} {old new : α},
      xs[idx]? = some old → f new = f old → (xs.set idx new).map f = xs.map f
  | [], _, _, _, h, _ => by simp at h
  | x :: xs, 0, old, new, h, hfeq => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [List.set, hfeq]
  | x :: xs, idx + 1, old, new, h, hfeq => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set, List.map_cons]; rw [list_map_set_eq_self f xs h hfeq]

private theorem list_set_eq_self {α : Type} :
    ∀ (xs : List α) {idx : Nat} {x : α}, xs[idx]? = some x → xs.set idx x = xs
  | [], _, _, h => by simp at h
  | a :: xs, 0, x, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
  | a :: xs, idx + 1, x, h => by
      simp only [List.getElem?_cons_succ] at h; simp only [List.set, list_set_eq_self xs h]

/-- Replace the value stored in full bucket `idx` with `v'`, leaving key `k`, bucket count,
    `growthLeft`, `items`, and mirrored control bytes unchanged. -/
@[expose] def setValAt {K V : Type}
    (st : SwissTableState K V) (idx : Nat) (k : K) (v' : V) : SwissTableState K V :=
  { st with entries := st.entries.set idx (.full k v') }

@[simp] theorem setValAt_buckets {K V : Type} (st : SwissTableState K V) (idx : Nat) (k : K)
    (v' : V) : (st.setValAt idx k v').buckets = st.buckets := by simp [setValAt, buckets]

theorem setValAt_self {K V : Type} {st : SwissTableState K V} {idx : Nat} {k : K} {v : V}
    (hget : st.entries[idx]? = some (.full k v)) : st.setValAt idx k v = st := by
  cases st; simp only [setValAt]; congr 1; exact list_set_eq_self _ hget

theorem setValAt_ctrlBytes {K V : Type} (hash : K → BitVec 64) {st : SwissTableState K V}
    {idx : Nat} {k : K} {v v' : V} (hget : st.entries[idx]? = some (.full k v)) :
    (st.setValAt idx k v').ctrlBytes hash = st.ctrlBytes hash :=
  list_map_set_eq_self (BucketEntry.ctrlByte hash) st.entries hget rfl

theorem setValAt_mirroredCtrl {K V : Type} (hash : K → BitVec 64) {st : SwissTableState K V}
    {idx : Nat} {k : K} {v v' : V} (hget : st.entries[idx]? = some (.full k v)) :
    (st.setValAt idx k v').mirroredCtrl hash = st.mirroredCtrl hash := by
  simp only [mirroredCtrl, setValAt_buckets, setValAt_ctrlBytes hash hget]

theorem setValAt_laneByte {K V : Type} (hash : K → BitVec 64) {st : SwissTableState K V}
    {idx : Nat} {k : K} {v v' : V} (hget : st.entries[idx]? = some (.full k v))
    (pos lane : Nat) : (st.setValAt idx k v').laneByte hash pos lane = st.laneByte hash pos lane := by
  simp only [laneByte, setValAt_ctrlBytes hash hget]

/-- Updating the value in-place at a full bucket preserves `SwissTableState.Inv`,
    `mirroredCtrl`, and `buckets`. -/
theorem setValAt_inv {K V : Type} {hash : K → BitVec 64} {st : SwissTableState K V}
    {idx : Nat} {k : K} {v v' : V}
    (hinv : st.Inv hash) (hget : st.entries[idx]? = some (.full k v)) :
    (st.setValAt idx k v').Inv hash ∧
      (st.setValAt idx k v').mirroredCtrl hash = st.mirroredCtrl hash ∧
      (st.setValAt idx k v').buckets = st.buckets := by
  have hne : st.entries ≠ [] := by intro hnil; rw [hnil] at hget; simp at hget
  rcases hinv with ⟨hnil, _, _⟩ | ⟨kPow, hk2, hk30, hlen, hitems, hcap, hnodup, hprobe⟩
  · exact absurd hnil hne
  refine ⟨Or.inr ⟨kPow, hk2, hk30, ?_, ?_, ?_, ?_, ?_⟩,
    setValAt_mirroredCtrl hash hget, setValAt_buckets st idx k v'⟩
  · simp [setValAt, hlen]
  · have hcp := countP_set BucketEntry.isFull st.entries (new := BucketEntry.full k v') hget
    simp only [BucketEntry.isFull, ↓reduceIte] at hcp; simp only [setValAt]; omega
  · have hcd := countP_set BucketEntry.isDeleted st.entries (new := BucketEntry.full k v') hget
    simp only [BucketEntry.isDeleted, Bool.false_eq_true, ↓reduceIte] at hcd
    simp only [setValAt]; omega
  · simp only [setValAt]
    rw [list_filterMap_set_eq BucketEntry.key? st.entries (new := BucketEntry.full k v') hget rfl]
    exact hnodup
  · intro j key val hj
    have hlane := setValAt_laneByte hash hget (v' := v')
    have hlen' : (st.setValAt idx k v').entries.length = st.entries.length := by simp [setValAt]
    by_cases hji : j = idx
    · subst hji
      have hidx_lt : j < st.entries.length := (List.getElem?_eq_some_iff.mp hget).1
      simp only [setValAt, List.getElem?_set_self hidx_lt, Option.some.injEq,
        BucketEntry.full.injEq] at hj
      rcases hj with ⟨rfl, rfl⟩
      rcases hprobe j k v hget with ⟨step, lane, hstep, hlane_lt, hpad, hmod, hneEmpty⟩
      refine ⟨step, lane, by simpa [hlen'] using hstep, hlane_lt, by simpa [hlen'] using hpad,
        by simpa [hlen'] using hmod, fun s l hs hl => ?_⟩
      rw [hlane, hlen']; exact hneEmpty s l hs hl
    · have hj_orig : st.entries[j]? = some (.full key val) := by
        simpa [setValAt, List.getElem?_set_ne (Ne.symm hji)] using hj
      rcases hprobe j key val hj_orig with ⟨step, lane, hstep, hlane_lt, hpad, hmod, hneEmpty⟩
      refine ⟨step, lane, by simpa [hlen'] using hstep, hlane_lt, by simpa [hlen'] using hpad,
        by simpa [hlen'] using hmod, fun s l hs hl => ?_⟩
      rw [hlane, hlen']; exact hneEmpty s l hs hl

/-- Length of the mirrored control slice of any allocated table is `st.buckets + GROUP_WIDTH`. -/
theorem mirroredCtrl_length {K V : Type} {hash : K → BitVec 64} {st : SwissTableState K V}
    (hinv : st.Inv hash) (hb : 0 < st.buckets) :
    (st.mirroredCtrl hash).length = st.buckets + GROUP_WIDTH := by
  have hne : st.entries ≠ [] := by intro hnil; simp [buckets, hnil] at hb
  have hlen : (st.ctrlBytes hash).length = st.buckets := by simp [ctrlBytes, buckets]
  exact mirrorCtrlBytes_length hlen (Inv_buckets_shape hinv hne)

/-- Dual-store `setCtrl` on `st.mirroredCtrl hash` matches `st'.mirroredCtrl hash` whenever
    `st'.entries = st.entries.set idx e'`. -/
theorem setCtrl_mirroredCtrl {K V : Type} {hash : K → BitVec 64}
    {st st' : SwissTableState K V} {idx : Nat} {e' : BucketEntry K V}
    (hinv : st.Inv hash) (hidx : idx < st.entries.length)
    (hent : st'.entries = st.entries.set idx e') :
    setCtrl st.buckets (st.mirroredCtrl hash) idx (e'.ctrlByte hash) = st'.mirroredCtrl hash := by
  have hne : st.entries ≠ [] := by intro hnil; simp [hnil] at hidx
  rcases hinv with ⟨hnil, _, _⟩ | ⟨kPow, hk2, hk30, hlen, _, _, _, _⟩
  · exact absurd hnil hne
  have hbuck : st.buckets = 2 ^ kPow := hlen
  have hbuck' : st'.buckets = 2 ^ kPow := by simp [buckets, hent, hlen]
  have hp : (st.ctrlBytes hash).length = 2 ^ kPow := by simp [ctrlBytes, hlen]
  have hctrl' : st'.ctrlBytes hash = (st.ctrlBytes hash).set idx (e'.ctrlByte hash) := by
    simp [ctrlBytes, hent, List.map_set]
  simp only [mirroredCtrl, hbuck, hbuck', hctrl']
  exact setCtrl_mirrorCtrlBytes (e'.ctrlByte hash) hk2 hk30 hp (by omega)

end VerifiedLibraries.RustStd.Pure.SwissTable.SwissTableState

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Process AtomSep VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure.SwissTable

/-! ## Private BitVec & `ptsToUninit` Joining Helpers -/

private theorem bv64_sub_add_cancel (c : BitVec 64) (a b : Nat) :
    (c - BitVec.ofNat 64 (a + b)) + BitVec.ofNat 64 b = c - BitVec.ofNat 64 a := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem ptsToUninit_join_auto (a1 a2 : BitVec 64) (m n : Nat)
    (haddr : a1 + BitVec.ofNat 64 m = a2) :
    (ptsToUninit a1 m ∗ ptsToUninit a2 n) ⊢ ptsToUninit a1 (m + n) := by
  by_cases hm : m = 0
  · subst hm; have ha : a1 = a2 := by simpa using haddr
    subst ha; simp only [ptsToUninit_zero, emp_sepConj, Nat.zero_add]; exact Entails.rfl
  · by_cases hn : n = 0
    · subst hn; simp only [ptsToUninit_zero, sepConj_emp, Nat.add_zero]; exact Entails.rfl
    · have hva1 : (ptsToUninit a1 m ∗ ptsToUninit a2 n) ⊢ ⌜a1.toNat + m ≤ USER_VA_LIMIT⌝ :=
        Entails.trans (sepConj_mono_left _ (ptsToUninit_va_bound (Nat.pos_of_ne_zero hm)))
          (pure_sepConj_elim_left fun h => pure_intro h)
      have hva2 : (ptsToUninit a1 m ∗ ptsToUninit a2 n) ⊢ ⌜a2.toNat + n ≤ USER_VA_LIMIT⌝ :=
        Entails.trans (sepConj_mono_right _ (ptsToUninit_va_bound (Nat.pos_of_ne_zero hn)))
          (pure_sepConj_elim_right fun h => pure_intro h)
      refine Entails.trans (assert_pure_left hva1) (pure_sepConj_elim_left fun h1 => ?_)
      refine Entails.trans (assert_pure_left hva2) (pure_sepConj_elim_left fun h2 => ?_)
      refine Entails.trans (assert_pure_left ptsToUninit_disjoint_uninit)
        (pure_sepConj_elim_left fun hd => ?_)
      have hsum : m + n ≤ 2 ^ 64 := by
        unfold USER_VA_LIMIT at h1 h2
        rcases hd with rfl | rfl | hle | hle
        · exact absurd rfl hm
        · exact absurd rfl hn
        · omega
        · omega
      rw [← haddr, ← ptsToUninit_add hsum]; exact Entails.rfl

private theorem bupd_sepConj_join {P1 P2 Q1 Q2 R : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) (hj : (Q1 ∗ Q2) ⊢ R) : (P1 ∗ P2) ⊢ |==> R :=
  Entails.trans (Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q1 Q2)) (bupd_mono hj)

/-! ## 1. Higher-Order Bucket Entry & Downward Bucket Array -/

/-- Spatial ownership of a single SwissTable bucket at `ptr`: full buckets hold `entryRep ptr k v`,
    while empty and deleted (tombstone) buckets hold `bucketSize` uninitialized bytes. -/
@[expose] def SwissBucketAt {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ptr : BitVec 64) : BucketEntry K V → SepProp
  | .full k v => entryRep ptr k v
  | .empty => ptsToUninit ptr bucketSize
  | .deleted => ptsToUninit ptr bucketSize

@[simp] theorem SwissBucketAt_full {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ptr : BitVec 64) (k : K) (v : V) :
    SwissBucketAt bucketSize entryRep ptr (.full k v) = entryRep ptr k v := rfl

@[simp] theorem SwissBucketAt_empty {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ptr : BitVec 64) :
    SwissBucketAt bucketSize entryRep ptr .empty = ptsToUninit ptr bucketSize := rfl

@[simp] theorem SwissBucketAt_deleted {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ptr : BitVec 64) :
    SwissBucketAt bucketSize entryRep ptr .deleted = ptsToUninit ptr bucketSize := rfl

theorem SwissBucketAt_of_isFull_false {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ptr : BitVec 64)
    {e : BucketEntry K V} (hvac : e.isFull = false) :
    SwissBucketAt bucketSize entryRep ptr e = ptsToUninit ptr bucketSize := by
  cases e with
  | empty | deleted => rfl
  | full _ _ => simp [BucketEntry.isFull] at hvac

theorem SwissBucketAt_reclaim_uninit {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ptr : BitVec 64) (e : BucketEntry K V)
    (hreclaim : ∀ p k v, entryRep p k v ⊢ |==> ptsToUninit p bucketSize) :
    SwissBucketAt bucketSize entryRep ptr e ⊢ |==> ptsToUninit ptr bucketSize := by
  cases e with
  | full k v => exact hreclaim ptr k v
  | empty | deleted => exact bupd_intro _

/-- Standard key-value bucket representation placing `keyRep` at `ptr + keyOff`,
    `valRep` at `ptr + valOff`, and optional struct padding `padRep ptr`. -/
@[expose] def kvEntryRep {K V : Type} (keyOff valOff : Nat)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (padRep : BitVec 64 → SepProp := fun _ => emp) (ptr : BitVec 64) (k : K) (v : V) : SepProp :=
  keyRep (ptr + BitVec.ofNat 64 keyOff) k ∗ valRep (ptr + BitVec.ofNat 64 valOff) v ∗ padRep ptr

/-- Focus the value field inside a `kvEntryRep` bucket as a `ContainerFocus`. -/
theorem kvEntryRep_val_focus {K V : Type} (keyOff valOff : Nat)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (padRep : BitVec 64 → SepProp := fun _ => emp) (ptr : BitVec 64) (k : K) (v : V) :
    kvEntryRep keyOff valOff keyRep valRep padRep ptr k v ⊢
      ContainerFocus valRep
        (fun v' => kvEntryRep keyOff valOff keyRep valRep padRep ptr k v')
        id (ptr + BitVec.ofNat 64 valOff) v := by
  refine ContainerFocus.intro (R := keyRep (ptr + BitVec.ofNat 64 keyOff) k ∗ padRep ptr) ?_ ?_
  · simp only [kvEntryRep]; sep_perm
  · intro v'; simp only [id, kvEntryRep]; sep_perm

/-- Reclaim a contiguous `kvEntryRep` (`keyOff = 0`, `valOff = keySize`, trailing `padSize`)
    into `ptsToUninit ptr (keySize + valSize + padSize)`. -/
theorem kvEntryRep_reclaim_uninit {K V : Type} (keySize valSize padSize : Nat)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (padRep : BitVec 64 → SepProp)
    (hkey : ∀ p k, keyRep p k ⊢ |==> ptsToUninit p keySize)
    (hval : ∀ p v, valRep p v ⊢ |==> ptsToUninit p valSize)
    (hpad : ∀ p, padRep p ⊢ |==> ptsToUninit (p + BitVec.ofNat 64 (keySize + valSize)) padSize)
    (ptr : BitVec 64) (k : K) (v : V) :
    kvEntryRep 0 keySize keyRep valRep padRep ptr k v ⊢
      |==> ptsToUninit ptr (keySize + valSize + padSize) := by
  simp only [kvEntryRep, BitVec.add_zero]
  have hkv := bupd_sepConj_join (hkey ptr k) (hval (ptr + BitVec.ofNat 64 keySize) v)
    (ptsToUninit_join_auto ptr (ptr + BitVec.ofNat 64 keySize) keySize valSize rfl)
  refine Entails.trans (by sep_perm : _ ⊢
    ((keyRep ptr k ∗ valRep (ptr + BitVec.ofNat 64 keySize) v) ∗ padRep ptr)) ?_
  exact bupd_sepConj_join hkv (hpad ptr)
    (ptsToUninit_join_auto ptr (ptr + BitVec.ofNat 64 (keySize + valSize))
      (keySize + valSize) padSize rfl)

/-- Downward-indexed SwissTable buckets starting at `startIdx`: bucket `startIdx + j` sits at
    `ctrlPtr - BitVec.ofNat 64 (bucketSize * (startIdx + j + 1))`. -/
@[expose] def SwissBucketsBelowFrom {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64) (startIdx : Nat) :
    List (BucketEntry K V) → SepProp
  | [] => emp
  | e :: es =>
      SwissBucketAt bucketSize entryRep
        (ctrlPtr - BitVec.ofNat 64 (bucketSize * (startIdx + 1))) e ∗
      SwissBucketsBelowFrom bucketSize entryRep ctrlPtr (startIdx + 1) es

/-- Downward-indexed SwissTable bucket array below `ctrlPtr`, placing bucket `i` at
    `ctrlPtr - BitVec.ofNat 64 (bucketSize * (i + 1))`. -/
@[expose] def SwissBucketsBelowAt {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64)
    (entries : List (BucketEntry K V)) : SepProp :=
  SwissBucketsBelowFrom bucketSize entryRep ctrlPtr 0 entries

@[simp] theorem SwissBucketsBelowFrom_nil {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64) (startIdx : Nat) :
    SwissBucketsBelowFrom bucketSize entryRep ctrlPtr startIdx [] = emp := rfl

@[simp] theorem SwissBucketsBelowFrom_cons {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64) (startIdx : Nat)
    (e : BucketEntry K V) (es : List (BucketEntry K V)) :
    SwissBucketsBelowFrom bucketSize entryRep ctrlPtr startIdx (e :: es) =
      (SwissBucketAt bucketSize entryRep
          (ctrlPtr - BitVec.ofNat 64 (bucketSize * (startIdx + 1))) e ∗
       SwissBucketsBelowFrom bucketSize entryRep ctrlPtr (startIdx + 1) es) := rfl

@[simp] theorem SwissBucketsBelowAt_nil {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64) :
    SwissBucketsBelowAt bucketSize entryRep ctrlPtr [] = emp := rfl

theorem SwissBucketsBelowAt_cons {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64)
    (e : BucketEntry K V) (es : List (BucketEntry K V)) :
    SwissBucketsBelowAt bucketSize entryRep ctrlPtr (e :: es) =
      (SwissBucketAt bucketSize entryRep (ctrlPtr - BitVec.ofNat 64 bucketSize) e ∗
       SwissBucketsBelowFrom bucketSize entryRep ctrlPtr 1 es) := by
  simp [SwissBucketsBelowAt, SwissBucketsBelowFrom]

theorem SwissBucketsBelowFrom_append {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64) :
    ∀ (startIdx : Nat) (xs ys : List (BucketEntry K V)),
      SwissBucketsBelowFrom bucketSize entryRep ctrlPtr startIdx (xs ++ ys) =
        (SwissBucketsBelowFrom bucketSize entryRep ctrlPtr startIdx xs ∗
         SwissBucketsBelowFrom bucketSize entryRep ctrlPtr (startIdx + xs.length) ys)
  | startIdx, [], ys => by simp [emp_sepConj]
  | startIdx, x :: xs, ys => by
      simp only [List.cons_append, List.length_cons, SwissBucketsBelowFrom_cons]
      rw [SwissBucketsBelowFrom_append bucketSize entryRep ctrlPtr (startIdx + 1) xs ys]
      have hidx : startIdx + 1 + xs.length = startIdx + (xs.length + 1) := by omega
      rw [hidx, sepConj_assoc]

/-- Reclaim a downward bucket slice starting at `startIdx` into a contiguous `ptsToUninit`. -/
theorem SwissBucketsBelowFrom_reclaim_uninit {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64)
    (hreclaim : ∀ p k v, entryRep p k v ⊢ |==> ptsToUninit p bucketSize) :
    ∀ (startIdx : Nat) (entries : List (BucketEntry K V)),
      SwissBucketsBelowFrom bucketSize entryRep ctrlPtr startIdx entries ⊢
        |==> ptsToUninit
          (ctrlPtr - BitVec.ofNat 64 (bucketSize * (startIdx + entries.length)))
          (bucketSize * entries.length)
  | startIdx, [] => by
      simp only [SwissBucketsBelowFrom_nil, List.length_nil, Nat.mul_zero, ptsToUninit_zero]
      exact bupd_intro emp
  | startIdx, e :: es => by
      simp only [SwissBucketsBelowFrom_cons, List.length_cons]
      have he := SwissBucketAt_reclaim_uninit bucketSize entryRep
        (ctrlPtr - BitVec.ofNat 64 (bucketSize * (startIdx + 1))) e hreclaim
      have hes := SwissBucketsBelowFrom_reclaim_uninit bucketSize entryRep ctrlPtr hreclaim
        (startIdx + 1) es
      have haddr :
          (ctrlPtr - BitVec.ofNat 64 (bucketSize * (startIdx + 1 + es.length))) +
            BitVec.ofNat 64 (bucketSize * es.length) =
          ctrlPtr - BitVec.ofNat 64 (bucketSize * (startIdx + 1)) := by
        rw [Nat.mul_add]
        exact bv64_sub_add_cancel ctrlPtr (bucketSize * (startIdx + 1)) (bucketSize * es.length)
      have hlen_eq : bucketSize * es.length + bucketSize = bucketSize * (es.length + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      have hidx_eq : startIdx + 1 + es.length = startIdx + (es.length + 1) := by omega
      refine Entails.trans (by sep_perm : _ ⊢
        (SwissBucketsBelowFrom bucketSize entryRep ctrlPtr (startIdx + 1) es ∗
         SwissBucketAt bucketSize entryRep
           (ctrlPtr - BitVec.ofNat 64 (bucketSize * (startIdx + 1))) e)) ?_
      refine bupd_sepConj_join hes he ?_
      refine Entails.trans (ptsToUninit_join_auto _ _ (bucketSize * es.length) bucketSize haddr) ?_
      rw [hidx_eq, hlen_eq]; exact Entails.rfl

/-- Reclaim the entire downward bucket array `[ctrlPtr - bucketSize * entries.length, ctrlPtr)`
    into a single contiguous `ptsToUninit` region. -/
theorem SwissBucketsBelowAt_reclaim_uninit {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64)
    (entries : List (BucketEntry K V))
    (hreclaim : ∀ p k v, entryRep p k v ⊢ |==> ptsToUninit p bucketSize) :
    SwissBucketsBelowAt bucketSize entryRep ctrlPtr entries ⊢
      |==> ptsToUninit
        (ctrlPtr - BitVec.ofNat 64 (bucketSize * entries.length))
        (bucketSize * entries.length) := by
  simpa [SwissBucketsBelowAt] using
    SwissBucketsBelowFrom_reclaim_uninit bucketSize entryRep ctrlPtr hreclaim 0 entries

/-- Split a contiguous uninitialized downward region into `n` empty buckets. -/
theorem SwissBucketsBelowFrom_of_uninit_replicate {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64) :
    ∀ (startIdx n : Nat),
      ptsToUninit (ctrlPtr - BitVec.ofNat 64 (bucketSize * (startIdx + n))) (bucketSize * n) ⊢
        SwissBucketsBelowFrom bucketSize entryRep ctrlPtr startIdx
          (List.replicate n BucketEntry.empty)
  | startIdx, 0 => by
      simp only [Nat.mul_zero, ptsToUninit_zero, List.replicate_zero, SwissBucketsBelowFrom_nil]
      exact Entails.rfl
  | startIdx, n + 1 => by
      refine Entails.trans (assert_pure_left (ptsToUninit_length_le _ _))
        (pure_sepConj_elim_left fun hle => ?_)
      have hlen_eq : bucketSize * (n + 1) = bucketSize * n + bucketSize := by
        rw [Nat.mul_add, Nat.mul_one]
      have hidx_eq : startIdx + (n + 1) = startIdx + 1 + n := by omega
      have haddr :
          (ctrlPtr - BitVec.ofNat 64 (bucketSize * (startIdx + 1 + n))) +
            BitVec.ofNat 64 (bucketSize * n) =
          ctrlPtr - BitVec.ofNat 64 (bucketSize * (startIdx + 1)) := by
        rw [Nat.mul_add]
        exact bv64_sub_add_cancel ctrlPtr (bucketSize * (startIdx + 1)) (bucketSize * n)
      rw [hidx_eq, hlen_eq, ptsToUninit_add (by omega), haddr]
      simp only [List.replicate_succ, SwissBucketsBelowFrom_cons, SwissBucketAt_empty]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (ctrlPtr - BitVec.ofNat 64 (bucketSize * (startIdx + 1))) bucketSize ∗
         ptsToUninit (ctrlPtr - BitVec.ofNat 64 (bucketSize * (startIdx + 1 + n)))
           (bucketSize * n))) ?_
      exact sepConj_mono_right _
        (SwissBucketsBelowFrom_of_uninit_replicate bucketSize entryRep ctrlPtr (startIdx + 1) n)

theorem SwissBucketsBelowAt_of_uninit_replicate {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64) (n : Nat) :
    ptsToUninit (ctrlPtr - BitVec.ofNat 64 (bucketSize * n)) (bucketSize * n) ⊢
      SwissBucketsBelowAt bucketSize entryRep ctrlPtr (List.replicate n BucketEntry.empty) := by
  simpa [SwissBucketsBelowAt] using
    SwissBucketsBelowFrom_of_uninit_replicate bucketSize entryRep ctrlPtr 0 n

/-- Focus bucket `idx < entries.length` inside `SwissBucketsBelowFrom` as a `ContainerFocus`. -/
theorem swissBucketsBelowFrom_lookup_acc {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64) :
    ∀ (startIdx : Nat) (entries : List (BucketEntry K V)) (idx : Nat) (hidx : idx < entries.length),
      SwissBucketsBelowFrom bucketSize entryRep ctrlPtr startIdx entries ⊢
        ContainerFocus (SwissBucketAt bucketSize entryRep)
          (SwissBucketsBelowFrom bucketSize entryRep ctrlPtr startIdx) (entries.set idx)
          (ctrlPtr - BitVec.ofNat 64 (bucketSize * (startIdx + idx + 1))) (entries[idx]'hidx)
  | _, [], _, hidx => by simp at hidx
  | startIdx, e :: es, 0, _ => by
      refine ContainerFocus.intro
        (R := SwissBucketsBelowFrom bucketSize entryRep ctrlPtr (startIdx + 1) es) ?_ ?_
      · simp only [Nat.add_zero, List.getElem_cons_zero, SwissBucketsBelowFrom_cons]; exact Entails.rfl
      · intro e'; simp only [Nat.add_zero, List.set_cons_zero, SwissBucketsBelowFrom_cons]; sep_perm
  | startIdx, e :: es, idx + 1, hidx => by
      have ih := swissBucketsBelowFrom_lookup_acc bucketSize entryRep ctrlPtr
        (startIdx + 1) es idx (by simpa using hidx)
      have hpos : startIdx + 1 + idx + 1 = startIdx + (idx + 1) + 1 := by omega
      rw [hpos] at ih
      let head := SwissBucketAt bucketSize entryRep
        (ctrlPtr - BitVec.ofNat 64 (bucketSize * (startIdx + 1))) e
      let slotPtr := ctrlPtr - BitVec.ofNat 64 (bucketSize * (startIdx + (idx + 1) + 1))
      let tailWand := ∀ₛ y, SwissBucketAt bucketSize entryRep slotPtr y -∗
        SwissBucketsBelowFrom bucketSize entryRep ctrlPtr (startIdx + 1) (es.set idx y)
      refine ContainerFocus.intro (R := head ∗ tailWand) ?_ ?_
      · simp only [SwissBucketsBelowFrom_cons, List.getElem_cons_succ]
        refine Entails.trans (sepConj_mono_right head ih) ?_; simp only [ContainerFocus]; sep_perm
      · intro e'
        simp only [List.set_cons_succ, SwissBucketsBelowFrom_cons]
        refine Entails.trans (by sep_perm :
          ((head ∗ tailWand) ∗ SwissBucketAt bucketSize entryRep slotPtr e') ⊢
          (head ∗ (SwissBucketAt bucketSize entryRep slotPtr e' ∗ tailWand))) ?_
        exact sepConj_mono_right head (ContainerFocus.close (SwissBucketAt bucketSize entryRep)
          (SwissBucketsBelowFrom bucketSize entryRep ctrlPtr (startIdx + 1))
          (es.set idx) slotPtr e')

/-- Iris `big_sepL_lookup_acc`-style bucket focus for downward `SwissBucketsBelowAt`. -/
theorem swissBucketsBelowAt_lookup_acc {K V : Type} (bucketSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64)
    (entries : List (BucketEntry K V)) (idx : Nat) (hidx : idx < entries.length) :
    SwissBucketsBelowAt bucketSize entryRep ctrlPtr entries ⊢
      ContainerFocus (SwissBucketAt bucketSize entryRep)
        (SwissBucketsBelowAt bucketSize entryRep ctrlPtr) (entries.set idx)
        (ctrlPtr - BitVec.ofNat 64 (bucketSize * (idx + 1))) (entries[idx]'hidx) := by
  have h := swissBucketsBelowFrom_lookup_acc bucketSize entryRep ctrlPtr 0 entries idx hidx
  simp only [Nat.zero_add] at h; exact h

/-! ## 2. Higher-Order `SwissTableAt` Spatial Ownership -/

/-- Higher-order spatial ownership of an allocated SwissTable rooted at control pointer `ctrlPtr`,
    bundling layout/model invariants, leading alignment padding, downward bucket array, mirrored
    control bytes, and allocator token `block`. -/
@[expose] def SwissTableAt {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (bucketSize bucketAlign : Nat) (hash : K → BitVec 64)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64)
    (st : SwissTableState K V) : SepProp :=
  let ctrlOff := tableCtrlOffset bucketSize bucketAlign st.buckets
  let totalBytes := tableAllocBytes bucketSize bucketAlign st.buckets
  ⌜st.Inv hash ∧ 0 < bucketSize ∧ 0 < bucketAlign ∧ 0 < st.buckets ∧
    ctrlOff ≤ ctrlPtr.toNat ∧ ctrlPtr.toNat + st.buckets + GROUP_WIDTH < 2 ^ 63 ∧
    (ctrlPtr - BitVec.ofNat 64 ctrlOff).toNat % tableCtrlAlign bucketAlign = 0⌝ ∗
  ptsToUninit (ctrlPtr - BitVec.ofNat 64 ctrlOff) (ctrlOff - bucketSize * st.buckets) ∗
  SwissBucketsBelowAt bucketSize entryRep ctrlPtr st.entries ∗
  ptsTo ctrlPtr .full (st.mirroredCtrl hash) ∗
  block (ctrlPtr - BitVec.ofNat 64 ctrlOff) totalBytes

/-- Extract all pure layout and model invariants from `SwissTableAt`. -/
theorem swissTableAt_pure {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (bucketSize bucketAlign : Nat) (hash : K → BitVec 64)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64) (st : SwissTableState K V) :
    let ctrlOff := tableCtrlOffset bucketSize bucketAlign st.buckets
    SwissTableAt block bucketSize bucketAlign hash entryRep ctrlPtr st ⊢
      ⌜st.Inv hash ∧ 0 < bucketSize ∧ 0 < bucketAlign ∧ 0 < st.buckets ∧
        ctrlOff ≤ ctrlPtr.toNat ∧ ctrlPtr.toNat + st.buckets + GROUP_WIDTH < 2 ^ 63 ∧
        (ctrlPtr - BitVec.ofNat 64 ctrlOff).toNat % tableCtrlAlign bucketAlign = 0⌝ := by
  simp only [SwissTableAt]; exact pure_sepConj_elim_left fun h => pure_intro h

/-! ## 3. Iris `big_sepM_lookup_acc` Accessors, Entry Mutation, & Table Reclamation -/

/-- General slot-plus-control focus for any in-bounds bucket `idx < st.entries.length`. -/
theorem swissTableAt_focus_slot {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (bucketSize bucketAlign : Nat) (hash : K → BitVec 64)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64) (st : SwissTableState K V)
    {idx : Nat} (hidx : idx < st.entries.length) :
    let bucketPtr := ctrlPtr - BitVec.ofNat 64 (bucketSize * (idx + 1))
    SwissTableAt block bucketSize bucketAlign hash entryRep ctrlPtr st ⊢
      SwissBucketAt bucketSize entryRep bucketPtr (st.entries[idx]'hidx) ∗
      ptsTo ctrlPtr .full (st.mirroredCtrl hash) ∗
      (∀ₛ (e' : BucketEntry K V) (st' : SwissTableState K V),
        ⌜st'.Inv hash ∧ st'.entries = st.entries.set idx e'⌝ -∗
        SwissBucketAt bucketSize entryRep bucketPtr e' -∗
        ptsTo ctrlPtr .full (st'.mirroredCtrl hash) -∗
        SwissTableAt block bucketSize bucketAlign hash entryRep ctrlPtr st') := by
  simp only [SwissTableAt]
  refine pure_sepConj_elim_left fun ⟨_, hbs, hba, hbk, hctrl_le, hhi, halign⟩ => ?_
  let ctrlOff := tableCtrlOffset bucketSize bucketAlign st.buckets
  let totalBytes := tableAllocBytes bucketSize bucketAlign st.buckets
  let bucketPtr := ctrlPtr - BitVec.ofNat 64 (bucketSize * (idx + 1))
  let bucketWand := ∀ₛ e', SwissBucketAt bucketSize entryRep bucketPtr e' -∗
    SwissBucketsBelowAt bucketSize entryRep ctrlPtr (st.entries.set idx e')
  have hacc := swissBucketsBelowAt_lookup_acc bucketSize entryRep ctrlPtr st.entries idx hidx
  simp only [ContainerFocus] at hacc
  refine Entails.trans (by sep_perm : _ ⊢
    (SwissBucketsBelowAt bucketSize entryRep ctrlPtr st.entries ∗
     ptsTo ctrlPtr .full (st.mirroredCtrl hash) ∗
     ptsToUninit (ctrlPtr - BitVec.ofNat 64 ctrlOff) (ctrlOff - bucketSize * st.buckets) ∗
     block (ctrlPtr - BitVec.ofNat 64 ctrlOff) totalBytes)) ?_
  refine Entails.trans (sepConj_mono_left _ hacc) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (SwissBucketAt bucketSize entryRep bucketPtr (st.entries[idx]'hidx) ∗
     ptsTo ctrlPtr .full (st.mirroredCtrl hash) ∗
     (bucketWand ∗
      ptsToUninit (ctrlPtr - BitVec.ofNat 64 ctrlOff) (ctrlOff - bucketSize * st.buckets) ∗
      block (ctrlPtr - BitVec.ofNat 64 ctrlOff) totalBytes))) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine sepForall_intro fun e' => sepForall_intro fun st' => ?_
  refine sepImp_intro (pure_sepConj_elim_right fun ⟨hinv', hent'⟩ => ?_)
  refine sepImp_intro (sepImp_intro ?_)
  have hbuck' : st'.buckets = st.buckets := by simp [SwissTableState.buckets, hent']
  have hpure' :
      st'.Inv hash ∧ 0 < bucketSize ∧ 0 < bucketAlign ∧ 0 < st'.buckets ∧
      tableCtrlOffset bucketSize bucketAlign st'.buckets ≤ ctrlPtr.toNat ∧
      ctrlPtr.toNat + st'.buckets + GROUP_WIDTH < 2 ^ 63 ∧
      (ctrlPtr - BitVec.ofNat 64 (tableCtrlOffset bucketSize bucketAlign st'.buckets)).toNat %
        tableCtrlAlign bucketAlign = 0 := by
    simpa [hbuck'] using ⟨hinv', hbs, hba, hbk, hctrl_le, hhi, halign⟩
  refine pure_sepConj_intro_left hpure' ?_
  have hclose := ContainerFocus.close (SwissBucketAt bucketSize entryRep)
    (SwissBucketsBelowAt bucketSize entryRep ctrlPtr) (st.entries.set idx) bucketPtr e'
  rw [hbuck', hent']
  refine Entails.trans (by sep_perm : _ ⊢
    ((SwissBucketAt bucketSize entryRep bucketPtr e' ∗ bucketWand) ∗
     ptsToUninit (ctrlPtr - BitVec.ofNat 64 ctrlOff) (ctrlOff - bucketSize * st.buckets) ∗
     ptsTo ctrlPtr .full (st'.mirroredCtrl hash) ∗
     block (ctrlPtr - BitVec.ofNat 64 ctrlOff) totalBytes)) ?_
  refine Entails.trans (sepConj_mono_left _ hclose) ?_; sep_perm

/-- General bucket-level mutable-borrow accessor for arbitrary `entryRep` at a full slot. -/
theorem swissTableAt_bucket_lookup_acc {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (bucketSize bucketAlign : Nat) (hash : K → BitVec 64)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64) (st : SwissTableState K V)
    {idx : Nat} {k : K} {v : V} (hget : st.entries[idx]? = some (.full k v)) :
    SwissTableAt block bucketSize bucketAlign hash entryRep ctrlPtr st ⊢
      ContainerFocus (fun p v' => entryRep p k v')
        (SwissTableAt block bucketSize bucketAlign hash entryRep ctrlPtr)
        (fun v' => st.setValAt idx k v')
        (ctrlPtr - BitVec.ofNat 64 (bucketSize * (idx + 1))) v := by
  rcases List.getElem?_eq_some_iff.mp hget with ⟨hidx, hval_eq⟩
  refine Entails.trans (assert_pure_left (swissTableAt_pure block bucketSize bucketAlign hash
    entryRep ctrlPtr st)) (pure_sepConj_elim_left fun hpure => ?_)
  let bucketPtr := ctrlPtr - BitVec.ofNat 64 (bucketSize * (idx + 1))
  let slotWand := ∀ₛ (e' : BucketEntry K V) (st' : SwissTableState K V),
    ⌜st'.Inv hash ∧ st'.entries = st.entries.set idx e'⌝ -∗
    SwissBucketAt bucketSize entryRep bucketPtr e' -∗
    ptsTo ctrlPtr .full (st'.mirroredCtrl hash) -∗
    SwissTableAt block bucketSize bucketAlign hash entryRep ctrlPtr st'
  refine ContainerFocus.intro (R := ptsTo ctrlPtr .full (st.mirroredCtrl hash) ∗ slotWand) ?_ ?_
  · have h := swissTableAt_focus_slot block bucketSize bucketAlign hash entryRep ctrlPtr st hidx
    simp only [hval_eq, SwissBucketAt_full] at h; exact h
  · intro v'
    rcases SwissTableState.setValAt_inv hpure.1 hget (v' := v') with ⟨hinv', hctrl', _⟩
    have hent' : (st.setValAt idx k v').entries = st.entries.set idx (.full k v') := rfl
    have hstep : slotWand ⊢
        entryRep bucketPtr k v' -∗ ptsTo ctrlPtr .full (st.mirroredCtrl hash) -∗
        SwissTableAt block bucketSize bucketAlign hash entryRep ctrlPtr (st.setValAt idx k v') := by
      refine Entails.trans (sepForall_elim _ (BucketEntry.full k v')) ?_
      refine Entails.trans (sepForall_elim _ (st.setValAt idx k v')) ?_
      refine Entails.trans (pure_sepConj_intro_right (And.intro hinv' hent') Entails.rfl) ?_
      refine Entails.trans (sepImp_mp _ _) ?_
      simp only [SwissBucketAt_full, hctrl']; exact Entails.rfl
    refine Entails.trans (by sep_perm :
      ((ptsTo ctrlPtr .full (st.mirroredCtrl hash) ∗ slotWand) ∗ entryRep bucketPtr k v') ⊢
      ((slotWand ∗ entryRep bucketPtr k v') ∗ ptsTo ctrlPtr .full (st.mirroredCtrl hash))) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ hstep)
      (sepImp_mp _ _))) ?_
    exact sepImp_mp _ _

/-- Iris `big_sepM_lookup_acc` for `HashMap::get_mut` & `OccupiedEntry`, keeping key, padding,
    mirrored control bytes, allocator token, and `SwissTableState.Inv` inside the closing wand. -/
theorem swissTableAt_val_lookup_acc {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (bucketSize bucketAlign keyOff valOff : Nat) (hash : K → BitVec 64)
    (keyRep : BitVec 64 → K → SepProp) (valRep : BitVec 64 → V → SepProp)
    (padRep : BitVec 64 → SepProp := fun _ => emp)
    (ctrlPtr : BitVec 64) (st : SwissTableState K V)
    {idx : Nat} {k : K} {v : V} (hget : st.entries[idx]? = some (.full k v)) :
    SwissTableAt block bucketSize bucketAlign hash
      (kvEntryRep keyOff valOff keyRep valRep padRep) ctrlPtr st ⊢
      ContainerFocus valRep
        (SwissTableAt block bucketSize bucketAlign hash
          (kvEntryRep keyOff valOff keyRep valRep padRep) ctrlPtr)
        (fun v' => st.setValAt idx k v')
        ((ctrlPtr - BitVec.ofNat 64 (bucketSize * (idx + 1))) + BitVec.ofNat 64 valOff) v :=
  Entails.trans
    (swissTableAt_bucket_lookup_acc block bucketSize bucketAlign hash
      (kvEntryRep keyOff valOff keyRep valRep padRep) ctrlPtr st hget)
    (ContainerFocus.compose (kvEntryRep_val_focus keyOff valOff keyRep valRep padRep
      (ctrlPtr - BitVec.ofNat 64 (bucketSize * (idx + 1))) k v))

/-- Focus a vacant (`.empty` or `.deleted`) slot `idx` with the mirrored control slice for
    `VacantEntry::insert`. -/
theorem swissTableAt_focus_vacant_slot {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (bucketSize bucketAlign : Nat) (hash : K → BitVec 64)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64) (st : SwissTableState K V)
    {idx : Nat} (hidx : idx < st.entries.length) (hvac : (st.entries[idx]'hidx).isFull = false) :
    let bucketPtr := ctrlPtr - BitVec.ofNat 64 (bucketSize * (idx + 1))
    SwissTableAt block bucketSize bucketAlign hash entryRep ctrlPtr st ⊢
      ptsToUninit bucketPtr bucketSize ∗
      ptsTo ctrlPtr .full (st.mirroredCtrl hash) ∗
      (∀ₛ (k : K) (v : V) (st' : SwissTableState K V),
        ⌜st'.Inv hash ∧ st'.entries = st.entries.set idx (.full k v)⌝ -∗
        entryRep bucketPtr k v -∗
        ptsTo ctrlPtr .full (st'.mirroredCtrl hash) -∗
        SwissTableAt block bucketSize bucketAlign hash entryRep ctrlPtr st') := by
  have h := swissTableAt_focus_slot block bucketSize bucketAlign hash entryRep ctrlPtr st hidx
  simp only [SwissBucketAt_of_isFull_false bucketSize entryRep _ hvac] at h
  refine Entails.trans h (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine sepForall_intro fun k => sepForall_intro fun v => sepForall_intro fun st' => ?_
  refine Entails.trans (sepForall_elim _ (BucketEntry.full k v)) ?_
  refine Entails.trans (sepForall_elim _ st') ?_
  simp only [SwissBucketAt_full]; exact Entails.rfl

/-- Specialized `VacantEntry` insertion accessor closing via dual-store `setCtrl`. -/
theorem swissTableAt_insert_vacant {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (bucketSize bucketAlign : Nat) (hash : K → BitVec 64)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64) (st st' : SwissTableState K V)
    {idx : Nat} {k : K} {v : V} (hidx : idx < st.entries.length)
    (hvac : (st.entries[idx]'hidx).isFull = false)
    (hent : st'.entries = st.entries.set idx (.full k v)) (hnewInv : st'.Inv hash) :
    let bucketPtr := ctrlPtr - BitVec.ofNat 64 (bucketSize * (idx + 1))
    SwissTableAt block bucketSize bucketAlign hash entryRep ctrlPtr st ⊢
      ptsToUninit bucketPtr bucketSize ∗
      ptsTo ctrlPtr .full (st.mirroredCtrl hash) ∗
      (entryRep bucketPtr k v -∗
       ptsTo ctrlPtr .full (setCtrl st.buckets (st.mirroredCtrl hash) idx (h2Tag (hash k))) -∗
       SwissTableAt block bucketSize bucketAlign hash entryRep ctrlPtr st') := by
  refine Entails.trans (assert_pure_left (swissTableAt_pure block bucketSize bucketAlign hash
    entryRep ctrlPtr st)) (pure_sepConj_elim_left fun hpure => ?_)
  have hctrl : setCtrl st.buckets (st.mirroredCtrl hash) idx (h2Tag (hash k)) =
      st'.mirroredCtrl hash := SwissTableState.setCtrl_mirroredCtrl hpure.1 hidx hent
  rw [hctrl]
  refine Entails.trans (swissTableAt_focus_vacant_slot block bucketSize bucketAlign hash
    entryRep ctrlPtr st hidx hvac) (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine Entails.trans (sepForall_elim _ k) (Entails.trans (sepForall_elim _ v)
    (Entails.trans (sepForall_elim _ st') ?_))
  exact Entails.trans (pure_sepConj_intro_right (And.intro hnewInv hent) Entails.rfl) (sepImp_mp _ _)

/-- Focus an occupied slot `idx` with the mirrored control slice for `OccupiedEntry::remove`. -/
theorem swissTableAt_focus_occupied_slot {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (bucketSize bucketAlign : Nat) (hash : K → BitVec 64)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64) (st : SwissTableState K V)
    {idx : Nat} {k : K} {v : V} (hget : st.entries[idx]? = some (.full k v)) :
    let bucketPtr := ctrlPtr - BitVec.ofNat 64 (bucketSize * (idx + 1))
    SwissTableAt block bucketSize bucketAlign hash entryRep ctrlPtr st ⊢
      entryRep bucketPtr k v ∗
      ptsTo ctrlPtr .full (st.mirroredCtrl hash) ∗
      (∀ₛ (e' : BucketEntry K V) (st' : SwissTableState K V),
        ⌜e'.isFull = false ∧ st'.Inv hash ∧ st'.entries = st.entries.set idx e'⌝ -∗
        ptsToUninit bucketPtr bucketSize -∗
        ptsTo ctrlPtr .full (st'.mirroredCtrl hash) -∗
        SwissTableAt block bucketSize bucketAlign hash entryRep ctrlPtr st') := by
  rcases List.getElem?_eq_some_iff.mp hget with ⟨hidx, hval_eq⟩
  have h := swissTableAt_focus_slot block bucketSize bucketAlign hash entryRep ctrlPtr st hidx
  simp only [hval_eq, SwissBucketAt_full] at h
  refine Entails.trans h (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine sepForall_intro fun e' => sepForall_intro fun st' => ?_
  refine sepImp_intro (pure_sepConj_elim_right fun ⟨hvac', hinv', hent'⟩ => ?_)
  refine Entails.trans (sepForall_elim _ e') (Entails.trans (sepForall_elim _ st') ?_)
  refine Entails.trans (pure_sepConj_intro_right (And.intro hinv' hent') Entails.rfl) ?_
  refine Entails.trans (sepImp_mp _ _) ?_
  rw [SwissBucketAt_of_isFull_false bucketSize entryRep _ hvac']; exact Entails.rfl

/-- Specialized `OccupiedEntry::remove` accessor extracting `entryRep bucketPtr k v` and the
    mirrored control slice, closing back into `SwissTableAt ... st'`. -/
theorem swissTableAt_remove_occupied {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (bucketSize bucketAlign : Nat) (hash : K → BitVec 64)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64) (st st' : SwissTableState K V)
    {idx : Nat} {k : K} {v : V} {e' : BucketEntry K V}
    (hget : st.entries[idx]? = some (.full k v)) (hvac : e'.isFull = false)
    (hent : st'.entries = st.entries.set idx e') (hnewInv : st'.Inv hash) :
    let bucketPtr := ctrlPtr - BitVec.ofNat 64 (bucketSize * (idx + 1))
    SwissTableAt block bucketSize bucketAlign hash entryRep ctrlPtr st ⊢
      entryRep bucketPtr k v ∗
      ptsTo ctrlPtr .full (st.mirroredCtrl hash) ∗
      (ptsToUninit bucketPtr bucketSize -∗
       ptsTo ctrlPtr .full (st'.mirroredCtrl hash) -∗
       SwissTableAt block bucketSize bucketAlign hash entryRep ctrlPtr st') := by
  refine Entails.trans (swissTableAt_focus_occupied_slot block bucketSize bucketAlign hash
    entryRep ctrlPtr st hget) (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine Entails.trans (sepForall_elim _ e') (Entails.trans (sepForall_elim _ st') ?_)
  exact Entails.trans
    (pure_sepConj_intro_right (And.intro hvac (And.intro hnewInv hent)) Entails.rfl) (sepImp_mp _ _)

/-- Reclaim an entire allocated `SwissTableAt` via `|==>` into contiguous uninitialized memory
    `ptsToUninit basePtr totalBytes ∗ block basePtr totalBytes`, ready for `__rust_dealloc`. -/
theorem swissTableAt_reclaim_uninit {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (bucketSize bucketAlign : Nat) (hash : K → BitVec 64)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrlPtr : BitVec 64) (st : SwissTableState K V)
    (hreclaim : ∀ p k v, entryRep p k v ⊢ |==> ptsToUninit p bucketSize) :
    let ctrlOff := tableCtrlOffset bucketSize bucketAlign st.buckets
    let basePtr := ctrlPtr - BitVec.ofNat 64 ctrlOff
    let totalBytes := tableAllocBytes bucketSize bucketAlign st.buckets
    SwissTableAt block bucketSize bucketAlign hash entryRep ctrlPtr st ⊢
      |==> (ptsToUninit basePtr totalBytes ∗ block basePtr totalBytes) := by
  simp only [SwissTableAt]
  refine pure_sepConj_elim_left fun ⟨hinv, _, _, hbk, _, _, _⟩ => ?_
  let ctrlOff := tableCtrlOffset bucketSize bucketAlign st.buckets
  let basePtr := ctrlPtr - BitVec.ofNat 64 ctrlOff
  let totalBytes := tableAllocBytes bucketSize bucketAlign st.buckets
  have hge : bucketSize * st.buckets ≤ ctrlOff :=
    le_alignUp (bucketSize * st.buckets) (tableCtrlAlign bucketAlign)
  have hctrlLen := SwissTableState.mirroredCtrl_length hinv hbk
  have hpad_sum : bucketSize * st.buckets + (ctrlOff - bucketSize * st.buckets) = ctrlOff := by
    omega
  have haddr1 : basePtr + BitVec.ofNat 64 (ctrlOff - bucketSize * st.buckets) =
      ctrlPtr - BitVec.ofNat 64 (bucketSize * st.buckets) := by
    have hsub := bv64_sub_add_cancel ctrlPtr (bucketSize * st.buckets)
      (ctrlOff - bucketSize * st.buckets)
    rwa [hpad_sum] at hsub
  have haddr2 : basePtr + BitVec.ofNat 64 ctrlOff = ctrlPtr := by
    change (ctrlPtr - BitVec.ofNat 64 ctrlOff) + BitVec.ofNat 64 ctrlOff = ctrlPtr; bv_omega
  have hlen12 : (ctrlOff - bucketSize * st.buckets) + bucketSize * st.buckets = ctrlOff := by omega
  have hlen123 : ctrlOff + (st.buckets + GROUP_WIDTH) = totalBytes := by
    simp only [totalBytes, tableAllocBytes, ctrlOff]; omega
  have hbuck_rec : SwissBucketsBelowAt bucketSize entryRep ctrlPtr st.entries ⊢
      |==> ptsToUninit (ctrlPtr - BitVec.ofNat 64 (bucketSize * st.buckets))
        (bucketSize * st.buckets) := by
    simpa [SwissTableState.buckets] using
      SwissBucketsBelowAt_reclaim_uninit bucketSize entryRep ctrlPtr st.entries hreclaim
  have hctrl_rec : ptsTo ctrlPtr .full (st.mirroredCtrl hash) ⊢
      |==> ptsToUninit ctrlPtr (st.buckets + GROUP_WIDTH) := by
    simpa [hctrlLen] using ptsTo_uninit_of_full ctrlPtr (st.mirroredCtrl hash)
  have hpad_buck :
      (ptsToUninit basePtr (ctrlOff - bucketSize * st.buckets) ∗
       SwissBucketsBelowAt bucketSize entryRep ctrlPtr st.entries) ⊢
        |==> ptsToUninit basePtr ctrlOff := by
    refine bupd_sepConj_join (bupd_intro _) hbuck_rec ?_
    have hj := ptsToUninit_join_auto basePtr
      (ctrlPtr - BitVec.ofNat 64 (bucketSize * st.buckets))
      (ctrlOff - bucketSize * st.buckets) (bucketSize * st.buckets) haddr1
    rwa [hlen12] at hj
  have hall_mem :
      ((ptsToUninit basePtr (ctrlOff - bucketSize * st.buckets) ∗
        SwissBucketsBelowAt bucketSize entryRep ctrlPtr st.entries) ∗
       ptsTo ctrlPtr .full (st.mirroredCtrl hash)) ⊢
        |==> ptsToUninit basePtr totalBytes := by
    refine bupd_sepConj_join hpad_buck hctrl_rec ?_
    have hj := ptsToUninit_join_auto basePtr ctrlPtr ctrlOff (st.buckets + GROUP_WIDTH) haddr2
    rwa [hlen123] at hj
  refine Entails.trans (by sep_perm : _ ⊢
    (((ptsToUninit basePtr (ctrlOff - bucketSize * st.buckets) ∗
       SwissBucketsBelowAt bucketSize entryRep ctrlPtr st.entries) ∗
      ptsTo ctrlPtr .full (st.mirroredCtrl hash)) ∗
     block basePtr totalBytes)) ?_
  exact Entails.trans (sepConj_mono_left _ hall_mem) (bupd_frame_r _ _)

end VerifiedLibraries.RustStd.Collections

end
