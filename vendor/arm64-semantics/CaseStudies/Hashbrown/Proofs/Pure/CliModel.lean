/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import CaseStudies.Hashbrown.Proofs.Pure.Defs

/-!
# Pure CLI Model, `RefinesAssocMap` Algebra, & Input-Weight Budget (`CaseStudies.Hashbrown.Proofs.Pure.CliModel`)

Pure (`Init` + `ProofLib.Pure` + `Pure.Defs` only) model and budget invariants for the stock-linked
`hashbrown_cli.elf`:

1. Pure CLI command syntax, line splitting (`splitOnByte`, `splitCliLines`), association-list
   operations (`assocErase`, `assocInsert`), and `RefinesAssocMap` lemmas.
2. Exact line-consumption accounting (`cliLineConsumed (splitCliLines stdin) ≤ stdin.length + 1`)
   and per-command preservation of the input-weight invariant
   `assocMapWeight m + 20 * deleted ≤ consumed` (including the `RawTable::clear` `items = 0`
   early-return fast path where `deleted' ≤ deleted`).
3. 10,000-cutoff pigeonhole inequality (`15 * m.length ≤ assocMapWeight m + 40000`) and closed-form
   physical-memory budget corollaries for `with_capacity` (`cap ≤ 4096`) and `reserve_rehash`
   doubling (`entries.length ≤ 2 ^ 29` and old + new table cost `≤ hashbrownNetBudget stdinLen`).
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown.Pure

open Arm64 Arm64.Process

/-! ## 1. Pure CLI Constants, Command Syntax, Line Splitting, & Association-Map Operations -/

/-- `10 GiB` maximum `stdin` length (`10 * 2 ^ 30 = 10,737,418,240` bytes). -/
def PureMaxStdin : Nat := 10 * 2 ^ 30

/-- Maximum byte length of a single `\n`-stripped line (`4096` bytes). -/
def PureMaxLineLen : Nat := 4096

/-- Maximum requested element capacity accepted by `with_capacity <n>` (`4096`). -/
def PureMaxWithCapacity : Nat := 4096

/-- Pure parsed CLI command (mirroring `CaseStudies.Hashbrown.CliCmd`). -/
inductive PureCliCmd where
  | insert       (k v : BitVec 64)
  | get          (k : BitVec 64)
  | remove       (k : BitVec 64)
  | contains     (k : BitVec 64)
  | withCapacity (cap : BitVec 64)
  | len
  | isEmpty
  | clear
  deriving DecidableEq, Repr

/-- Strip an exact byte prefix `pfx` from `bs`, returning the remaining suffix when it matches. -/
def stripBytePrefix : List (BitVec 8) → List (BitVec 8) → Option (List (BitVec 8))
  | [], bs => some bs
  | p :: ps, b :: bs => if p == b then stripBytePrefix ps bs else none
  | _ :: _, [] => none

/-- Split `bs` at the first occurrence of byte `sep`, returning `(before, after)`. -/
def splitFirstByte (sep : BitVec 8) : List (BitVec 8) → Option (List (BitVec 8) × List (BitVec 8))
  | [] => none
  | b :: bs =>
    if b == sep then some ([], bs)
    else (splitFirstByte sep bs).map fun (lhs, rhs) => (b :: lhs, rhs)

/-- Parse one `\n`-stripped line into a `PureCliCmd` (mirroring `CaseStudies.Hashbrown.parseCommand`). -/
def parseCliCommand (line : List (BitVec 8)) : Option PureCliCmd := do
  if let some rest := stripBytePrefix (bytesOfString "insert ") line then
    let (ks, vs) ← splitFirstByte 0x20#8 rest
    return .insert (← parseDecimalU64 ks) (← parseDecimalU64 vs)
  if let some rest := stripBytePrefix (bytesOfString "remove ") line then
    return .remove (← parseDecimalU64 rest)
  if let some rest := stripBytePrefix (bytesOfString "get ") line then
    return .get (← parseDecimalU64 rest)
  if let some rest := stripBytePrefix (bytesOfString "contains ") line then
    return .contains (← parseDecimalU64 rest)
  if let some rest := stripBytePrefix (bytesOfString "with_capacity ") line then
    let cap ← parseDecimalU64 rest
    guard (cap.toNat ≤ PureMaxWithCapacity)
    return .withCapacity cap
  if line == bytesOfString "len" then return .len
  if line == bytesOfString "is_empty" then return .isEmpty
  if line == bytesOfString "clear" then return .clear
  none

/-- Split a byte list on every occurrence of `sep` (`splitOnByte sep [] = [[]]`). -/
def splitOnByte (sep : BitVec 8) : List (BitVec 8) → List (List (BitVec 8))
  | [] => [[]]
  | b :: bs =>
    if b == sep then
      [] :: splitOnByte sep bs
    else
      match splitOnByte sep bs with
      | [] => [[b]]
      | l :: ls => (b :: l) :: ls

/-- Split `stdin` on `\n` (`0x0a`), ignoring one optional trailing `\n`; returns `[]` on `[]`. -/
def splitCliLines (bs : List (BitVec 8)) : List (List (BitVec 8)) :=
  if bs.isEmpty then []
  else
    let core := if bs.getLast? == some 0x0a#8 then bs.dropLast else bs
    splitOnByte 0x0a#8 core

/-- Association-list finite map type. -/
abbrev AssocMap := List (BitVec 64 × BitVec 64)

/-- Erase all entries with key `k` from `AssocMap` (identical body to `cliMapErase`). -/
def assocErase (k : BitVec 64) : AssocMap → AssocMap
  | [] => []
  | (k', v') :: rest => if k' == k then assocErase k rest else (k', v') :: assocErase k rest

/-- Insert or overwrite `(k, v)` in `AssocMap` (identical body to `cliMapInsert`). -/
def assocInsert (k v : BitVec 64) (m : AssocMap) : AssocMap :=
  (k, v) :: assocErase k m

/-- Format the output of `get <k>` as `"<v>\n"` or `"none\n"`. -/
def formatGetOut : Option (BitVec 64) → List (BitVec 8)
  | some v => formatDecimalNat v.toNat ++ bytesOfString "\n"
  | none   => bytesOfString "none\n"

/-- Format the output of a boolean query as `"true\n"` or `"false\n"`. -/
def formatBoolOut (b : Bool) : List (BitVec 8) :=
  bytesOfString (if b then "true\n" else "false\n")

/-- Pure single-line CLI transition over `(m, stdout, stderr)`. -/
def evalCliStep (st : AssocMap × List (BitVec 8) × List (BitVec 8))
    (line : List (BitVec 8)) : AssocMap × List (BitVec 8) × List (BitVec 8) :=
  let (m, o, e) := st
  match parseCliCommand line with
  | none                   => (m, o, e ++ bytesOfString "error: invalid command\n")
  | some (.insert k v)     => (assocInsert k v m, o, e)
  | some (.remove k)       => (assocErase k m, o, e)
  | some (.get k)          => (m, o ++ formatGetOut (assocLookup k m), e)
  | some (.contains k)     => (m, o ++ formatBoolOut (assocLookup k m).isSome, e)
  | some (.withCapacity _) => ([], o, e)
  | some .len              => (m, o ++ formatDecimalNat m.length ++ bytesOfString "\n", e)
  | some .isEmpty          => (m, o ++ formatBoolOut m.isEmpty, e)
  | some .clear            => ([], o, e)

/-- Pure left fold over `lines` starting from `([], [], [])`. -/
def evalCliLines (lines : List (List (BitVec 8))) : List (BitVec 8) × List (BitVec 8) :=
  let (_, o, e) := lines.foldl evalCliStep ([], [], [])
  (o, e)

/-- Pure live-table physical cost (identical body to `CaseStudies.Hashbrown.liveTableCost`). -/
def pureLiveTableCost (entries : List BucketEntry) : Nat :=
  if entries.isEmpty then 0 else tableAllocCost (tableAllocBytes entries.length)

/-! ## 2. `AssocMap` & `RefinesAssocMap` Algebra -/

@[simp] theorem assocLookup_nil (k : BitVec 64) : assocLookup k [] = none := rfl

@[simp] theorem assocLookup_cons (k k' v' : BitVec 64) (rest : AssocMap) :
    assocLookup k ((k', v') :: rest) = if k' == k then some v' else assocLookup k rest := rfl

@[simp] theorem assocErase_nil (k : BitVec 64) : assocErase k [] = [] := rfl

@[simp] theorem assocErase_cons (k k' v' : BitVec 64) (rest : AssocMap) :
    assocErase k ((k', v') :: rest) =
      if k' == k then assocErase k rest else (k', v') :: assocErase k rest := rfl

theorem assocLookup_eq_some_mem {k v : BitVec 64} {m : AssocMap}
    (h : assocLookup k m = some v) : k ∈ m.map Prod.fst := by
  induction m with
  | nil => cases h
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [assocLookup_cons] at h
    by_cases hkk : k' == k
    · rw [eq_of_beq hkk]
      exact List.mem_cons_self
    · simp only [hkk, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem assocLookup_eq_none_iff_not_mem (k : BitVec 64) (m : AssocMap) :
    assocLookup k m = none ↔ k ∉ m.map Prod.fst := by
  induction m with
  | nil => simp
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [assocLookup_cons, List.map_cons, List.mem_cons]
    by_cases hkk : k' == k
    · have heq := eq_of_beq hkk
      subst heq
      simp
    · have hne : k ≠ k' := fun h => hkk (beq_iff_eq.mpr h.symm)
      simp [hkk, hne, ih]

@[simp] theorem assocLookup_assocErase_self (k : BitVec 64) (m : AssocMap) :
    assocLookup k (assocErase k m) = none := by
  induction m with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [assocErase_cons]
    by_cases hkk : k' == k
    · simp [hkk, ih]
    · simp [hkk, ih]

theorem assocLookup_assocErase_ne {k k' : BitVec 64} (hne : k' ≠ k) (m : AssocMap) :
    assocLookup k' (assocErase k m) = assocLookup k' m := by
  induction m with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨ka, va⟩
    simp only [assocErase_cons, assocLookup_cons]
    by_cases hak : ka == k
    · have ha_eq := eq_of_beq hak
      subst ha_eq
      have hne_beq : (ka == k') = false := beq_false_of_ne (fun h => hne h.symm)
      simp [hne_beq, ih]
    · simp [hak, ih]

theorem assocLookup_assocErase (k' k : BitVec 64) (m : AssocMap) :
    assocLookup k' (assocErase k m) = if k' == k then none else assocLookup k' m := by
  by_cases h : k' == k
  · rw [eq_of_beq h]
    simp
  · have hne : k' ≠ k := fun he => h (beq_iff_eq.mpr he)
    simp [h, assocLookup_assocErase_ne hne]

@[simp] theorem assocLookup_assocInsert_self (k v : BitVec 64) (m : AssocMap) :
    assocLookup k (assocInsert k v m) = some v := by
  simp [assocInsert]

theorem assocLookup_assocInsert_ne {k k' v : BitVec 64} (hne : k' ≠ k) (m : AssocMap) :
    assocLookup k' (assocInsert k v m) = assocLookup k' m := by
  have hbeq : (k == k') = false := beq_false_of_ne (fun h => hne h.symm)
  simp [assocInsert, hbeq, assocLookup_assocErase_ne hne]

theorem assocLookup_assocInsert (k' k v : BitVec 64) (m : AssocMap) :
    assocLookup k' (assocInsert k v m) = if k' == k then some v else assocLookup k' m := by
  by_cases h : k' == k
  · rw [eq_of_beq h]; simp
  · have hne : k' ≠ k := fun he => h (beq_iff_eq.mpr he)
    simp [h, assocLookup_assocInsert_ne hne]

theorem assocErase_of_not_mem {k : BitVec 64} {m : AssocMap}
    (hnot : k ∉ m.map Prod.fst) : assocErase k m = m := by
  induction m with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hbeq : (k' == k) = false := beq_false_of_ne (fun h => hnot.1 h.symm)
    simp [assocErase_cons, hbeq, ih hnot.2]

theorem assocErase_of_lookup_none {k : BitVec 64} {m : AssocMap}
    (h : assocLookup k m = none) : assocErase k m = m :=
  assocErase_of_not_mem ((assocLookup_eq_none_iff_not_mem k m).mp h)

theorem mem_keys_assocErase {x k : BitVec 64} {m : AssocMap}
    (hx : x ∈ (assocErase k m).map Prod.fst) : x ≠ k ∧ x ∈ m.map Prod.fst := by
  induction m with
  | nil => cases hx
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [assocErase_cons] at hx
    by_cases hkk : k' == k
    · simp only [hkk, ↓reduceIte] at hx
      obtain ⟨hne, hmem⟩ := ih hx
      exact ⟨hne, List.mem_cons_of_mem _ hmem⟩
    · simp only [hkk, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact ⟨fun he => hkk (beq_iff_eq.mpr he), List.mem_cons_self⟩
      · obtain ⟨hne, hmem⟩ := ih hrest
        exact ⟨hne, List.mem_cons_of_mem _ hmem⟩

theorem nodup_keys_assocErase {k : BitVec 64} {m : AssocMap}
    (hnd : (m.map Prod.fst).Nodup) : ((assocErase k m).map Prod.fst).Nodup := by
  induction m with
  | nil => exact List.Pairwise.nil
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    cases hnd with
    | cons hhead htail =>
      simp only [assocErase_cons]
      by_cases hkk : k' == k
      · simp only [hkk, ↓reduceIte]
        exact ih htail
      · simp only [hkk, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        exact List.Pairwise.cons (fun y hy => hhead y (mem_keys_assocErase hy).2) (ih htail)

theorem nodup_keys_assocInsert {k v : BitVec 64} {m : AssocMap}
    (hnd : (m.map Prod.fst).Nodup) : ((assocInsert k v m).map Prod.fst).Nodup := by
  unfold assocInsert
  simp only [List.map_cons]
  exact List.Pairwise.cons (fun y hy heq => (mem_keys_assocErase hy).1 heq.symm)
    (nodup_keys_assocErase hnd)

theorem length_assocErase_of_isSome {k : BitVec 64} {m : AssocMap}
    (hnd : (m.map Prod.fst).Nodup) (hs : (assocLookup k m).isSome = true) :
    (assocErase k m).length + 1 = m.length := by
  induction m with
  | nil => cases hs
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    cases hnd with
    | cons hhead htail =>
      simp only [assocLookup_cons, assocErase_cons] at hs ⊢
      by_cases hkk : k' == k
      · have heq := eq_of_beq hkk
        subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        have hnot : k' ∉ rest.map Prod.fst := fun hm => hhead k' hm rfl
        rw [assocErase_of_not_mem hnot]
        rfl
      · simp only [hkk, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hs ⊢
        have := ih htail hs
        omega

theorem length_assocErase_of_isNone {k : BitVec 64} {m : AssocMap}
    (hn : (assocLookup k m).isSome = false) :
    (assocErase k m).length = m.length := by
  have hnone : assocLookup k m = none := by
    cases h : assocLookup k m with
    | none => rfl
    | some _ => simp [h] at hn
  rw [assocErase_of_lookup_none hnone]

theorem length_assocInsert_of_isSome {k v : BitVec 64} {m : AssocMap}
    (hnd : (m.map Prod.fst).Nodup) (hs : (assocLookup k m).isSome = true) :
    (assocInsert k v m).length = m.length := by
  unfold assocInsert
  simp only [List.length_cons]
  exact length_assocErase_of_isSome hnd hs

theorem length_assocInsert_of_isNone {k v : BitVec 64} {m : AssocMap}
    (hn : (assocLookup k m).isSome = false) :
    (assocInsert k v m).length = m.length + 1 := by
  unfold assocInsert
  simp only [List.length_cons, length_assocErase_of_isNone hn]

theorem RefinesAssocMap_nil : RefinesAssocMap [] [] := by
  refine ⟨List.Pairwise.nil, rfl, fun k v => ?_⟩
  simp [assocLookup]

theorem countP_isFull_replicate_empty (n : Nat) :
    (List.replicate n BucketEntry.empty).countP BucketEntry.isFull = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.countP_cons_of_neg (by decide)]
    exact ih

theorem countP_isDeleted_replicate_empty (n : Nat) :
    (List.replicate n BucketEntry.empty).countP BucketEntry.isDeleted = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.countP_cons_of_neg (by decide)]
    exact ih

theorem RefinesAssocMap_replicate_empty (n : Nat) :
    RefinesAssocMap (List.replicate n BucketEntry.empty) [] := by
  refine ⟨List.Pairwise.nil, countP_isFull_replicate_empty n, fun k v => ?_⟩
  simp only [assocLookup_nil, reduceCtorEq, false_iff]
  rintro ⟨idx, hget⟩
  rw [List.getElem?_replicate] at hget
  split at hget <;> cases hget

theorem RefinesAssocMap_items_eq_length {entries : List BucketEntry} {m : AssocMap}
    {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m) :
    items = m.length := by
  rcases hinv with ⟨ rfl, _, rfl ⟩ | ⟨ _, _, _, _, hitems, _, _, _ ⟩
  · exact href.2.1
  · rw [hitems, href.2.1]

theorem RefinesAssocMap_isEmpty_iff {entries : List BucketEntry} {m : AssocMap}
    {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m) :
    m.isEmpty = (items == 0) := by
  rw [RefinesAssocMap_items_eq_length hinv href]
  cases m <;> rfl

/-! ## 3. Line Splitting & Stdin Byte-Consumption Accounting -/

/-- Total consumed byte budget across processed lines (each line accounts for `line.length + 1`
    bytes including its separator / end-of-stream slack byte). -/
def cliLineConsumed (lines : List (List (BitVec 8))) : Nat :=
  (lines.map (fun l => l.length + 1)).sum

@[simp] theorem cliLineConsumed_nil : cliLineConsumed [] = 0 := rfl

@[simp] theorem cliLineConsumed_cons (l : List (BitVec 8)) (ls : List (List (BitVec 8))) :
    cliLineConsumed (l :: ls) = (l.length + 1) + cliLineConsumed ls := rfl

theorem cliLineConsumed_append (l₁ l₂ : List (List (BitVec 8))) :
    cliLineConsumed (l₁ ++ l₂) = cliLineConsumed l₁ + cliLineConsumed l₂ := by
  unfold cliLineConsumed
  rw [List.map_append, List.sum_append]

theorem splitOnByte_ne_nil (sep : BitVec 8) (bs : List (BitVec 8)) :
    splitOnByte sep bs ≠ [] := by
  cases bs with
  | nil => simp [splitOnByte]
  | cons b bs =>
    unfold splitOnByte
    split
    · exact List.cons_ne_nil _ _
    · split <;> exact List.cons_ne_nil _ _

theorem cliLineConsumed_splitOnByte (sep : BitVec 8) (bs : List (BitVec 8)) :
    cliLineConsumed (splitOnByte sep bs) = bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold splitOnByte
    by_cases hb : b == sep
    · simp only [hb, ↓reduceIte, cliLineConsumed_cons, List.length_nil, List.length_cons]
      omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      cases hsp : splitOnByte sep rest with
      | nil => exact False.elim (splitOnByte_ne_nil sep rest hsp)
      | cons l ls =>
        rw [hsp] at ih
        simp only [cliLineConsumed_cons, List.length_cons] at ih ⊢
        omega

theorem cliLineConsumed_splitCliLines_le (stdin : List (BitVec 8)) :
    cliLineConsumed (splitCliLines stdin) ≤ stdin.length + 1 := by
  unfold splitCliLines
  by_cases hemp : stdin.isEmpty
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [cliLineConsumed_splitOnByte]
    by_cases hlast : stdin.getLast? == some 0x0a#8
    · simp only [hlast, ↓reduceIte, List.length_dropLast]
      omega
    · simp [hlast]

theorem cliLineConsumed_prefix_le {stdin : List (BitVec 8)}
    {pre suf : List (List (BitVec 8))}
    (h : splitCliLines stdin = pre ++ suf) :
    cliLineConsumed pre ≤ stdin.length + 1 := by
  have htot := cliLineConsumed_splitCliLines_le stdin
  rw [h, cliLineConsumed_append] at htot
  omega

/-! ## 4. Decimal Parsing/Formatting Digit Bounds & Command Weights -/

private theorem natToDigits10Aux_length_ge :
    ∀ (fuel : Nat), 1 ≤ fuel → ∀ (n : Nat) (acc : List Nat),
      acc.length + 1 ≤ (Arm64.natToDigits10Aux fuel n acc).length
  | 0, h, _, _ => absurd h (by omega)
  | 1, _, n, acc => by
    unfold Arm64.natToDigits10Aux
    by_cases hn : n < 10
    · simp [hn]
    · simp [hn, Arm64.natToDigits10Aux]
  | fuel + 2, _, n, acc => by
    unfold Arm64.natToDigits10Aux
    by_cases hn : n < 10
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have ih := natToDigits10Aux_length_ge (fuel + 1) (by omega) (n / 10) ((n % 10) :: acc)
      simp only [List.length_cons] at ih
      omega

theorem formatDecimalNat_length_pos (n : Nat) :
    1 ≤ (Arm64.formatDecimalNat n).length := by
  unfold Arm64.formatDecimalNat Arm64.natToDigits10
  rw [List.length_map]
  have h := natToDigits10Aux_length_ge (n + 1) (by omega) n []
  simpa using h

theorem formatDecimalNat_length_ge_five {n : Nat} (hn : 10000 ≤ n) :
    5 ≤ (Arm64.formatDecimalNat n).length := by
  unfold Arm64.formatDecimalNat Arm64.natToDigits10
  rw [List.length_map]
  have hfuel : n + 1 = (n - 3) + 4 := by omega
  rw [hfuel]
  unfold Arm64.natToDigits10Aux
  have h0 : ¬ (n < 10) := by omega
  simp only [h0, ↓reduceIte]
  unfold Arm64.natToDigits10Aux
  have h1 : ¬ (n / 10 < 10) := by omega
  simp only [h1, ↓reduceIte]
  unfold Arm64.natToDigits10Aux
  have h2 : ¬ (n / 10 / 10 < 10) := by omega
  simp only [h2, ↓reduceIte]
  unfold Arm64.natToDigits10Aux
  have h3 : ¬ (n / 10 / 10 / 10 < 10) := by omega
  simp only [h3, ↓reduceIte]
  have hge := natToDigits10Aux_length_ge (n - 3) (by omega) (n / 10 / 10 / 10 / 10)
    [n / 10 / 10 / 10 % 10, n / 10 / 10 % 10, n / 10 % 10, n % 10]
  simpa using hge

private theorem natToDigits10Aux_length_le :
    ∀ (fuel m n : Nat) (acc : List Nat),
      1 ≤ m → n < 10 ^ m →
      (Arm64.natToDigits10Aux fuel n acc).length ≤ acc.length + m
  | 0, _, _, acc, _, _ => by simp [Arm64.natToDigits10Aux]
  | fuel + 1, m, n, acc, hm, hlt => by
    unfold Arm64.natToDigits10Aux
    by_cases hn10 : n < 10
    · simp only [hn10, ↓reduceIte, List.length_cons]
      omega
    · simp only [hn10, ↓reduceIte]
      have hm2 : 2 ≤ m := by
        cases m with
        | zero => omega
        | succ m' =>
          cases m' with
          | zero => simp at hlt; omega
          | succ _ => omega
      have hpow : 10 ^ m = 10 ^ (m - 1) * 10 := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv => lhs; rw [hm_eq, Nat.pow_succ]
      have hdiv : n / 10 < 10 ^ (m - 1) := by
        rw [hpow] at hlt
        exact Nat.div_lt_of_lt_mul (by omega)
      have ih := natToDigits10Aux_length_le fuel (m - 1) (n / 10) ((n % 10) :: acc)
        (by omega) hdiv
      simp only [List.length_cons] at ih
      omega

private theorem foldlM_parseDigit_lt :
    ∀ (bs : List (BitVec 8)) (acc res : Nat),
      (bs.foldlM (init := acc) fun a b =>
        if 0x30#8 ≤ b && b ≤ 0x39#8 then
          some (a * 10 + (b.toNat - 0x30))
        else none) = some res →
      res < (acc + 1) * 10 ^ bs.length
  | [], acc, res, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | b :: bs, acc, res, h => by
    simp only [List.foldlM_cons] at h
    by_cases hdig : (0x30#8 ≤ b && b ≤ 0x39#8) = true
    · simp only [hdig, ↓reduceIte, Option.bind_eq_bind, Option.bind_some] at h
      have hb_hi : b.toNat ≤ 0x39 := by
        have h2 : b ≤ 0x39#8 := by
          simp only [Bool.and_eq_true] at hdig
          exact of_decide_eq_true hdig.2
        simpa [BitVec.le_def] using h2
      have hb_lo : 0x30 ≤ b.toNat := by
        have h1 : 0x30#8 ≤ b := by
          simp only [Bool.and_eq_true] at hdig
          exact of_decide_eq_true hdig.1
        simpa [BitVec.le_def] using h1
      have ih := foldlM_parseDigit_lt bs (acc * 10 + (b.toNat - 0x30)) res h
      have hstep : acc * 10 + (b.toNat - 0x30) + 1 ≤ (acc + 1) * 10 := by omega
      have hmul : (acc * 10 + (b.toNat - 0x30) + 1) * 10 ^ bs.length ≤
          ((acc + 1) * 10) * 10 ^ bs.length :=
        Nat.mul_le_mul_right (10 ^ bs.length) hstep
      simp only [List.length_cons, Nat.pow_succ]
      have hassoc : ((acc + 1) * 10) * 10 ^ bs.length = (acc + 1) * (10 ^ bs.length * 10) := by
        rw [Nat.mul_assoc, Nat.mul_comm 10 (10 ^ bs.length)]
      omega
    · simp [hdig] at h

theorem parseDecimalNat_lt_pow10 {bs : List (BitVec 8)} {n : Nat}
    (hp : Arm64.parseDecimalNat bs = some n) :
    1 ≤ bs.length ∧ n < 10 ^ bs.length := by
  unfold Arm64.parseDecimalNat at hp
  cases bs with
  | nil => simp at hp
  | cons b rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hp
    have hlt := foldlM_parseDigit_lt (b :: rest) 0 n hp
    simp only [Nat.zero_add, Nat.one_mul, List.length_cons] at hlt ⊢
    exact ⟨by omega, hlt⟩

theorem parseDecimalU64_length_ge_format {bs : List (BitVec 8)} {k : BitVec 64}
    (hp : Arm64.parseDecimalU64 bs = some k) :
    (Arm64.formatDecimalNat k.toNat).length ≤ bs.length ∧ 1 ≤ bs.length := by
  unfold Arm64.parseDecimalU64 Arm64.parseDecimalUInt at hp
  cases hpn : Arm64.parseDecimalNat bs with
  | none => simp [hpn] at hp
  | some n =>
    simp only [hpn] at hp
    by_cases hn64 : n < 2 ^ 64
    · simp only [hn64, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      have htoNat : (BitVec.ofNat 64 n).toNat = n := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
      rw [htoNat]
      obtain ⟨hlen, hpow⟩ := parseDecimalNat_lt_pow10 hpn
      unfold Arm64.formatDecimalNat Arm64.natToDigits10
      rw [List.length_map]
      have hle := natToDigits10Aux_length_le (n + 1) bs.length n [] hlen hpow
      simp only [List.length_nil, Nat.zero_add] at hle
      exact ⟨hle, hlen⟩
    · simp [hn64] at hp

theorem keyStdinWeight_ge_eleven (k : BitVec 64) :
    11 ≤ keyStdinWeight k := by
  unfold keyStdinWeight
  have := formatDecimalNat_length_pos k.toNat
  omega

theorem keyStdinWeight_ge_fifteen {k : BitVec 64} (hk : 10000 ≤ k.toNat) :
    15 ≤ keyStdinWeight k := by
  unfold keyStdinWeight
  have := formatDecimalNat_length_ge_five hk
  omega

theorem stripBytePrefix_eq_append :
    ∀ (pfx bs rest : List (BitVec 8)),
      stripBytePrefix pfx bs = some rest → bs = pfx ++ rest
  | [], bs, rest, h => by
    simp only [stripBytePrefix, Option.some.injEq] at h
    subst h; rfl
  | p :: ps, [], _, h => by cases h
  | p :: ps, b :: bs, rest, h => by
    simp only [stripBytePrefix] at h
    by_cases hpb : p == b
    · simp only [hpb, ↓reduceIte] at h
      rw [eq_of_beq hpb, stripBytePrefix_eq_append ps bs rest h]
      rfl
    · simp [hpb] at h

theorem splitFirstByte_eq_append (sep : BitVec 8) :
    ∀ (bs lhs rhs : List (BitVec 8)),
      splitFirstByte sep bs = some (lhs, rhs) → bs = lhs ++ (sep :: rhs)
  | [], _, _, h => by cases h
  | b :: bs, lhs, rhs, h => by
    simp only [splitFirstByte] at h
    by_cases hb : b == sep
    · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [eq_of_beq hb]; rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨l', r'⟩, hrec, hpair⟩
      injection hpair with hl hr
      subst hl; subst hr
      rw [splitFirstByte_eq_append sep bs l' r' hrec]
      rfl

theorem parseCliCommand_insert_weight {line : List (BitVec 8)} {k v : BitVec 64}
    (hp : parseCliCommand line = some (.insert k v)) :
    keyStdinWeight k ≤ line.length + 1 := by
  unfold parseCliCommand at hp
  cases hstrip : stripBytePrefix (bytesOfString "insert ") line with
  | some rest =>
    simp only [hstrip] at hp
    cases hsp : splitFirstByte 0x20#8 rest with
    | none => simp [hsp] at hp
    | some pair =>
      rcases pair with ⟨ks, vs⟩
      simp only [hsp, Option.bind_eq_bind, Option.bind_some] at hp
      cases hpk : parseDecimalU64 ks with
      | none => simp [hpk] at hp
      | some k' =>
        simp only [hpk, Option.bind_some] at hp
        cases hpv : parseDecimalU64 vs with
        | none => simp [hpv] at hp
        | some v' =>
          simp only [hpv, Option.bind_some, pure, Option.some.injEq,
                     PureCliCmd.insert.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩
          have hline := stripBytePrefix_eq_append _ _ _ hstrip
          have hrest := splitFirstByte_eq_append 0x20#8 _ _ _ hsp
          have hpfx_len : (bytesOfString "insert ").length = 7 := by decide
          obtain ⟨hks_fmt, _⟩ := parseDecimalU64_length_ge_format hpk
          obtain ⟨_, hvs_pos⟩ := parseDecimalU64_length_ge_format hpv
          have hlen : line.length = 7 + ks.length + 1 + vs.length := by
            rw [hline, hrest, List.length_append, List.length_append, List.length_cons, hpfx_len]
            omega
          unfold keyStdinWeight
          omega
  | none =>
    simp only [hstrip] at hp
    cases hrem : stripBytePrefix (bytesOfString "remove ") line with
    | some r =>
      simp only [hrem] at hp
      cases hpr : parseDecimalU64 r <;> simp [hpr] at hp
    | none =>
      simp only [hrem] at hp
      cases hget : stripBytePrefix (bytesOfString "get ") line with
      | some r =>
        simp only [hget] at hp
        cases hpr : parseDecimalU64 r <;> simp [hpr] at hp
      | none =>
        simp only [hget] at hp
        cases hcon : stripBytePrefix (bytesOfString "contains ") line with
        | some r =>
          simp only [hcon] at hp
          cases hpr : parseDecimalU64 r <;> simp [hpr] at hp
        | none =>
          simp only [hcon] at hp
          cases hwc : stripBytePrefix (bytesOfString "with_capacity ") line with
          | some r =>
            simp only [hwc] at hp
            cases hpr : parseDecimalU64 r with
            | none => simp [hpr] at hp
            | some c =>
              simp only [hpr, Option.bind_eq_bind, Option.bind_some, guard] at hp
              split at hp <;> cases hp
          | none =>
            simp only [hwc] at hp
            by_cases hl1 : (line == bytesOfString "len") = true
            · simp [hl1] at hp
            · simp only [hl1] at hp
              by_cases hl2 : (line == bytesOfString "is_empty") = true
              · simp [hl2] at hp
              · simp only [hl2] at hp
                by_cases hl3 : (line == bytesOfString "clear") = true <;> simp [hl3] at hp

theorem parseCliCommand_remove_weight {line : List (BitVec 8)} {k : BitVec 64}
    (hp : parseCliCommand line = some (.remove k)) :
    20 ≤ keyStdinWeight k + (line.length + 1) := by
  unfold parseCliCommand at hp
  cases hstrip : stripBytePrefix (bytesOfString "insert ") line with
  | some rest =>
    simp only [hstrip] at hp
    cases hsp : splitFirstByte 0x20#8 rest with
    | none => simp [hsp] at hp
    | some pair =>
      rcases pair with ⟨ks, vs⟩
      simp only [hsp, Option.bind_eq_bind, Option.bind_some] at hp
      cases hpk : parseDecimalU64 ks with
      | none => simp [hpk] at hp
      | some _ =>
        simp only [hpk, Option.bind_some] at hp
        cases hpv : parseDecimalU64 vs <;> simp [hpv] at hp
  | none =>
    simp only [hstrip] at hp
    cases hrem : stripBytePrefix (bytesOfString "remove ") line with
    | some rest =>
      simp only [hrem, Option.bind_eq_bind] at hp
      cases hpk : parseDecimalU64 rest with
      | none => simp [hpk] at hp
      | some k' =>
        simp only [hpk, Option.bind_some, pure, Option.some.injEq,
                   PureCliCmd.remove.injEq] at hp
        subst hp
        have hline := stripBytePrefix_eq_append _ _ _ hrem
        have hpfx_len : (bytesOfString "remove ").length = 7 := by decide
        obtain ⟨_, hrest_pos⟩ := parseDecimalU64_length_ge_format hpk
        have hfmt_pos := formatDecimalNat_length_pos k'.toNat
        have hlen : line.length = 7 + rest.length := by
          rw [hline, List.length_append, hpfx_len]
        unfold keyStdinWeight
        omega
    | none =>
      simp only [hrem] at hp
      cases hget : stripBytePrefix (bytesOfString "get ") line with
      | some r =>
        simp only [hget] at hp
        cases hpr : parseDecimalU64 r <;> simp [hpr] at hp
      | none =>
        simp only [hget] at hp
        cases hcon : stripBytePrefix (bytesOfString "contains ") line with
        | some r =>
          simp only [hcon] at hp
          cases hpr : parseDecimalU64 r <;> simp [hpr] at hp
        | none =>
          simp only [hcon] at hp
          cases hwc : stripBytePrefix (bytesOfString "with_capacity ") line with
          | some r =>
            simp only [hwc] at hp
            cases hpr : parseDecimalU64 r with
            | none => simp [hpr] at hp
            | some c =>
              simp only [hpr, Option.bind_eq_bind, Option.bind_some, guard] at hp
              split at hp <;> cases hp
          | none =>
            simp only [hwc] at hp
            by_cases hl1 : (line == bytesOfString "len") = true
            · simp [hl1] at hp
            · simp only [hl1] at hp
              by_cases hl2 : (line == bytesOfString "is_empty") = true
              · simp [hl2] at hp
              · simp only [hl2] at hp
                by_cases hl3 : (line == bytesOfString "clear") = true <;> simp [hl3] at hp

/-! ## 5. Per-Command Preservation of `assocMapWeight m + 20 * deleted ≤ consumed` -/

@[simp] theorem assocMapWeight_nil : assocMapWeight [] = 0 := rfl

@[simp] theorem assocMapWeight_cons (k v : BitVec 64) (rest : AssocMap) :
    assocMapWeight ((k, v) :: rest) = keyStdinWeight k + assocMapWeight rest := rfl

theorem assocMapWeight_assocErase_le (k : BitVec 64) (m : AssocMap) :
    assocMapWeight (assocErase k m) ≤ assocMapWeight m := by
  induction m with
  | nil => simp
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [assocErase_cons, assocMapWeight_cons]
    by_cases hkk : k' == k
    · simp only [hkk, ↓reduceIte]; omega
    · simp only [hkk, Bool.false_eq_true, ↓reduceIte, assocMapWeight_cons]; omega

theorem assocMapWeight_assocErase_of_isSome {k : BitVec 64} {m : AssocMap}
    (hnd : (m.map Prod.fst).Nodup) (hs : (assocLookup k m).isSome = true) :
    assocMapWeight m = assocMapWeight (assocErase k m) + keyStdinWeight k := by
  induction m with
  | nil => cases hs
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    cases hnd with
    | cons hhead htail =>
      simp only [assocLookup_cons, assocErase_cons, assocMapWeight_cons] at hs ⊢
      by_cases hkk : k' == k
      · have heq := eq_of_beq hkk
        subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        have hnot : k' ∉ rest.map Prod.fst := fun hm => hhead k' hm rfl
        rw [assocErase_of_not_mem hnot]
        omega
      · simp only [hkk, Bool.false_eq_true, ↓reduceIte, assocMapWeight_cons] at hs ⊢
        have := ih htail hs
        omega

theorem assocMapWeight_assocInsert_le (k v : BitVec 64) (m : AssocMap) :
    assocMapWeight (assocInsert k v m) ≤ keyStdinWeight k + assocMapWeight m := by
  unfold assocInsert
  simp only [assocMapWeight_cons]
  have := assocMapWeight_assocErase_le k m
  omega

theorem weightInv_init : assocMapWeight [] + 20 * 0 ≤ 0 := by simp

theorem weightInv_step_insert {m : AssocMap} {deleted deleted' consumed : Nat}
    {line : List (BitVec 8)} {k v : BitVec 64}
    (hinv : assocMapWeight m + 20 * deleted ≤ consumed)
    (hp : parseCliCommand line = some (.insert k v))
    (hdel : deleted' ≤ deleted) :
    assocMapWeight (assocInsert k v m) + 20 * deleted' ≤ consumed + (line.length + 1) := by
  have hline := parseCliCommand_insert_weight hp
  have hins := assocMapWeight_assocInsert_le k v m
  omega

theorem weightInv_step_remove {m : AssocMap} {deleted deleted' consumed : Nat}
    {line : List (BitVec 8)} {k : BitVec 64}
    (hnd : (m.map Prod.fst).Nodup)
    (hinv : assocMapWeight m + 20 * deleted ≤ consumed)
    (hp : parseCliCommand line = some (.remove k))
    (hdel : deleted' ≤ deleted + (if (assocLookup k m).isSome then 1 else 0)) :
    assocMapWeight (assocErase k m) + 20 * deleted' ≤ consumed + (line.length + 1) := by
  have hline := parseCliCommand_remove_weight hp
  by_cases hs : (assocLookup k m).isSome = true
  · simp only [hs, ↓reduceIte] at hdel
    have herase := assocMapWeight_assocErase_of_isSome hnd hs
    omega
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hdel
    have herase := assocMapWeight_assocErase_le k m
    omega

/-- `clear` step invariant preservation using `deleted' ≤ deleted` (covering `RawTable::clear`'s
    `items = 0` early-return fast path where existing tombstones remain in place). -/
theorem weightInv_step_clear {m : AssocMap} {deleted deleted' consumed : Nat}
    (hinv : assocMapWeight m + 20 * deleted ≤ consumed)
    (hdel : deleted' ≤ deleted) (lineLen : Nat) :
    assocMapWeight [] + 20 * deleted' ≤ consumed + (lineLen + 1) := by
  simp only [assocMapWeight_nil, Nat.zero_add]
  omega

theorem weightInv_step_withCapacity (consumed lineLen : Nat) :
    assocMapWeight [] + 20 * 0 ≤ consumed + (lineLen + 1) := by simp

theorem weightInv_step_readonly {m : AssocMap} {deleted deleted' consumed : Nat}
    (hinv : assocMapWeight m + 20 * deleted ≤ consumed)
    (hdel : deleted' ≤ deleted) (lineLen : Nat) :
    assocMapWeight m + 20 * deleted' ≤ consumed + (lineLen + 1) := by
  omega

/-! ## 6. 10,000-Cutoff Pigeonhole Bound & Main Physical-Memory Budget Corollaries -/

private theorem nodup_filter {α : Type} (p : α → Bool) {xs : List α}
    (hnd : xs.Nodup) : (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x rest ih =>
    cases hnd with
    | cons hhead htail =>
      simp only [List.filter_cons]
      by_cases hp : p x = true
      · simp only [hp, ↓reduceIte]
        exact List.Pairwise.cons (fun y hy => hhead y (List.mem_filter.mp hy).1) (ih htail)
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        exact ih htail

private theorem length_le_filter_partition {xs : List Nat} {B : Nat}
    (hlt : ∀ x ∈ xs, x < B + 1) :
    xs.length ≤
      (xs.filter (fun x => decide (x < B))).length +
      (xs.filter (fun x => decide (x = B))).length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hx : x < B + 1 := hlt x List.mem_cons_self
    have hrest : ∀ y ∈ rest, y < B + 1 := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
    have ih' := ih hrest
    simp only [List.length_cons, List.filter_cons]
    by_cases hxb : x < B
    · have hne : ¬ (x = B) := by omega
      simp only [hxb, hne, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
                 List.length_cons]
      omega
    · have heq : x = B := by omega
      subst heq
      have hnb : ¬ (x < x) := by omega
      simp only [hnb, decide_false, decide_true, ↓reduceIte, Bool.false_eq_true,
                 List.length_cons]
      omega

private theorem nodup_eq_const_length_le_one {xs : List Nat} {B : Nat}
    (hnd : xs.Nodup) (heq : ∀ x ∈ xs, x = B) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tail =>
      cases hnd with
      | cons hhead _ =>
        have ha : a = B := heq a List.mem_cons_self
        have hb : b = B := heq b (List.mem_cons_of_mem _ List.mem_cons_self)
        exact False.elim (hhead b List.mem_cons_self (ha.trans hb.symm))

theorem nodup_lt_length_le :
    ∀ (B : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < B) → xs.length ≤ B
  | 0, xs, _, hlt => by
    cases xs with
    | nil => simp
    | cons x _ => have := hlt x List.mem_cons_self; omega
  | B + 1, xs, hnd, hlt => by
    have hpart := length_le_filter_partition hlt
    have hlo := nodup_lt_length_le B (xs.filter (fun x => decide (x < B)))
      (nodup_filter _ hnd)
      (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    have hhi := nodup_eq_const_length_le_one (B := B)
      (nodup_filter _ hnd)
      (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    omega

private theorem nodup_map_toNat {ks : List (BitVec 64)} (hnd : ks.Nodup) :
    (ks.map BitVec.toNat).Nodup := by
  induction ks with
  | nil => exact List.Pairwise.nil
  | cons k rest ih =>
    cases hnd with
    | cons hhead htail =>
      simp only [List.map_cons]
      refine List.Pairwise.cons (fun y hy heq => ?_) (ih htail)
      rcases List.mem_map.mp hy with ⟨k', hk', rfl⟩
      exact hhead k' hk' (BitVec.eq_of_toNat_eq heq)

theorem assocMapWeight_ge_eleven_mul (m : AssocMap) :
    11 * m.length ≤ assocMapWeight m := by
  induction m with
  | nil => simp
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [List.length_cons, assocMapWeight_cons]
    have hk := keyStdinWeight_ge_eleven k
    omega

private theorem assocMapWeight_add_four_small :
    ∀ (m : AssocMap),
      15 * m.length ≤
        assocMapWeight m + 4 * ((m.map Prod.fst).filter (fun k => decide (k.toNat < 10000))).length
  | [] => by simp
  | (k, v) :: rest => by
    have ih := assocMapWeight_add_four_small rest
    simp only [List.length_cons, assocMapWeight_cons, List.map_cons, List.filter_cons]
    by_cases hk : k.toNat < 10000
    · have hw := keyStdinWeight_ge_eleven k
      simp only [hk, decide_true, ↓reduceIte, List.length_cons]
      omega
    · have hw := keyStdinWeight_ge_fifteen (k := k) (by omega)
      simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

theorem assocMapWeight_add_40000_ge_fifteen_mul {m : AssocMap}
    (hnd : (m.map Prod.fst).Nodup) :
    15 * m.length ≤ assocMapWeight m + 40000 := by
  have hbase := assocMapWeight_add_four_small m
  let small := (m.map Prod.fst).filter (fun k => decide (k.toNat < 10000))
  have hsmall_nd : (small.map BitVec.toNat).Nodup :=
    nodup_map_toNat (nodup_filter _ hnd)
  have hsmall_lt : ∀ x ∈ small.map BitVec.toNat, x < 10000 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp hk).2
  have hsmall_len : small.length ≤ 10000 := by
    have h := nodup_lt_length_le 10000 (small.map BitVec.toNat) hsmall_nd hsmall_lt
    simpa [List.length_map] using h
  change 15 * m.length ≤ assocMapWeight m + 4 * small.length at hbase
  omega

/-- Global minimum of `hashbrownNetBudget L` across all `L : Nat` (`≥ 945,936` B, achieved at
    `L = 65,536`). -/
theorem hashbrownNetBudget_ge_945936 (L : Nat) :
    945936 ≤ hashbrownNetBudget L := by
  unfold hashbrownNetBudget hashbrownStdinPhysBound
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · split <;> omega

private theorem capacityToBuckets_le_8192_of_le_4096 {cap : Nat} (hcap : cap ≤ 4096) :
    capacityToBuckets cap = 0 ∨
    capacityToBuckets cap = 4 ∨
    capacityToBuckets cap = 8 ∨
    capacityToBuckets cap = 16 ∨
    capacityToBuckets cap = 32 ∨
    capacityToBuckets cap = 64 ∨
    capacityToBuckets cap = 128 ∨
    capacityToBuckets cap = 256 ∨
    capacityToBuckets cap = 512 ∨
    capacityToBuckets cap = 1024 ∨
    capacityToBuckets cap = 2048 ∨
    capacityToBuckets cap = 4096 ∨
    capacityToBuckets cap = 8192 := by
  unfold capacityToBuckets
  by_cases h0 : cap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases h4 : cap < 4
    · simp [h4]
    · simp only [h4, ↓reduceIte]
      by_cases h8 : cap < 8
      · simp [h8]
      · simp only [h8, ↓reduceIte]
        by_cases h15 : cap < 15
        · simp [h15]
        · simp only [h15, ↓reduceIte]
          -- Unroll `nextPow2BucketsAux` up to `acc = 8192` (`(8192 / 8) * 7 = 7168 ≥ 4096 ≥ cap`).
          unfold nextPow2BucketsAux
          by_cases c32 : cap ≤ (32 / 8) * 7
          · simp [c32]
          · simp only [c32, ↓reduceIte]; unfold nextPow2BucketsAux
            by_cases c64 : cap ≤ (64 / 8) * 7
            · simp [c64]
            · simp only [c64, ↓reduceIte]; unfold nextPow2BucketsAux
              by_cases c128 : cap ≤ (128 / 8) * 7
              · simp [c128]
              · simp only [c128, ↓reduceIte]; unfold nextPow2BucketsAux
                by_cases c256 : cap ≤ (256 / 8) * 7
                · simp [c256]
                · simp only [c256, ↓reduceIte]; unfold nextPow2BucketsAux
                  by_cases c512 : cap ≤ (512 / 8) * 7
                  · simp [c512]
                  · simp only [c512, ↓reduceIte]; unfold nextPow2BucketsAux
                    by_cases c1024 : cap ≤ (1024 / 8) * 7
                    · simp [c1024]
                    · simp only [c1024, ↓reduceIte]; unfold nextPow2BucketsAux
                      by_cases c2048 : cap ≤ (2048 / 8) * 7
                      · simp [c2048]
                      · simp only [c2048, ↓reduceIte]; unfold nextPow2BucketsAux
                        by_cases c4096 : cap ≤ (4096 / 8) * 7
                        · simp [c4096]
                        · simp only [c4096, ↓reduceIte]; unfold nextPow2BucketsAux
                          have c8192 : cap ≤ ((2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * 32)))))))) / 8) * 7 := by
                            omega
                          simp [c8192]

private theorem pureLiveTableCost_replicate (b : Nat) :
    pureLiveTableCost (List.replicate b BucketEntry.empty) =
      if b = 0 then 0 else tableAllocCost (tableAllocBytes b) := by
  unfold pureLiveTableCost
  cases b <;> simp

/-- **Corollary 1 (`with_capacity` budget)**: Every `with_capacity <cap>` with `cap ≤ 4096` fits
    within `hashbrownNetBudget L` (`≤ 524,288 < 945,936 ≤ hashbrownNetBudget L`) for all `L : Nat`. -/
theorem withCapacity_cost_le_netBudget {cap : Nat} (hcap : cap ≤ PureMaxWithCapacity) (L : Nat) :
    pureLiveTableCost (List.replicate (capacityToBuckets cap) BucketEntry.empty) ≤
      hashbrownNetBudget L := by
  have hmin := hashbrownNetBudget_ge_945936 L
  have hcases := capacityToBuckets_le_8192_of_le_4096 hcap
  rw [pureLiveTableCost_replicate]
  have hcost :
      (if capacityToBuckets cap = 0 then 0 else tableAllocCost (tableAllocBytes (capacityToBuckets cap))) ≤
        524288 := by
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      (rw [h]; decide)
  omega

private theorem pairCost_small_le_843776 :
    ∀ k : Fin 15,
      2 ≤ k.val →
      tableAllocCost (tableAllocBytes (2 ^ k.val)) +
        tableAllocCost (tableAllocBytes (2 * 2 ^ k.val)) ≤ 843776 := by decide

private theorem tableAllocCost_large_le {req : Nat} (hreq : 70000 ≤ req) :
    tableAllocCost req ≤ req + 4115 := by
  unfold tableAllocCost
  have h1 : ¬ (req < 8000) := by omega
  have h2 : req ≠ 8712 := by omega
  have h3 : req ≠ 17416 := by omega
  have h4 : req ≠ 34824 := by omega
  have h5 : req ≠ 69640 := by omega
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]
  omega

/-- **Corollary 2 (`reserve_rehash` / `InsertBudgetOk` budget)**: Whenever an allocated table
    (`entries ≠ []`) has `growthLeft = 0` (`countP isFull + countP isDeleted = fullCapacity B`) and
    satisfies `assocMapWeight m + 20 * countP isDeleted ≤ L + 1` with `L ≤ 10 GiB`:
    1. `entries.length ≤ 2 ^ 29` (doubling `2 * entries.length ≤ 2 ^ 30` never overflows), and
    2. `tableAllocCost (tableAllocBytes entries.length) + tableAllocCost (tableAllocBytes (2 * entries.length)) ≤ hashbrownNetBudget L`. -/
theorem resize_budget_of_weightInv {entries : List BucketEntry} {m : AssocMap}
    {items L : Nat}
    (hinv : SwissTableInv entries 0 items)
    (href : RefinesAssocMap entries m)
    (hne : entries ≠ [])
    (hweight : assocMapWeight m + 20 * entries.countP BucketEntry.isDeleted ≤ L + 1)
    (hmax : L ≤ PureMaxStdin) :
    entries.length ≤ 2 ^ 29 ∧
    tableAllocCost (tableAllocBytes entries.length) +
      tableAllocCost (tableAllocBytes (2 * entries.length)) ≤ hashbrownNetBudget L := by
  rcases hinv with ⟨rfl, _, _⟩ | ⟨k, hk2, hk30, hlen, hitems, hcap, _, _⟩
  · exact False.elim (hne rfl)
  · obtain ⟨hnd, hfull_eq, _⟩ := href
    have h40k := assocMapWeight_add_40000_ge_fifteen_mul hnd
    have htot_eq : m.length + entries.countP BucketEntry.isDeleted = fullCapacity (2 ^ k) := by
      omega
    have h15_cap : 15 * fullCapacity (2 ^ k) ≤ L + 40001 := by
      omega
    -- Step 1: Rule out `k = 30` (`fullCapacity (2^30) = 7 * 2^27 = 939,524,096`).
    have hk29 : k ≤ 29 := by
      by_cases hk_lt : k ≤ 29
      · exact hk_lt
      · have hk_eq : k = 30 := by omega
        subst hk_eq
        have hfc30 : fullCapacity (2 ^ 30) = 939524096 := by
          unfold fullCapacity
          split
          · omega
          · split <;> omega
        unfold PureMaxStdin at hmax
        rw [hfc30] at h15_cap
        omega
    have hlen_bound : entries.length ≤ 2 ^ 29 := by
      rw [hlen]
      exact Nat.pow_le_pow_right (by omega) hk29
    refine ⟨hlen_bound, ?_⟩
    rw [hlen]
    -- Step 2: Split into `k ≤ 14` (unconditional `≤ 843,776 ≤ 945,936`) vs `15 ≤ k ≤ 29` (linear `L ≥ 131,052`).
    by_cases hk14 : k ≤ 14
    · have hsmall := pairCost_small_le_843776 ⟨k, by omega⟩ hk2
      dsimp only at hsmall
      have hmin := hashbrownNetBudget_ge_945936 L
      omega
    · have hk15 : 15 ≤ k := by omega
      have hpow_split : 2 ^ k = 8 * 2 ^ (k - 3) := by
        have hk_eq : k = (k - 3) + 3 := by omega
        conv => lhs; rw [hk_eq, Nat.pow_add]
        omega
      have hpow_ge : 4096 ≤ 2 ^ (k - 3) := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 12 ≤ k - 3 by omega)
        omega
      have hfc_eq : fullCapacity (2 ^ k) = 7 * 2 ^ (k - 3) := by
        unfold fullCapacity
        have hne0 : 2 ^ k ≠ 0 := by rw [hpow_split]; omega
        have hgt8 : ¬ (2 ^ k ≤ 8) := by rw [hpow_split]; omega
        simp only [hne0, hgt8, ↓reduceIte]
        rw [hpow_split]
        omega
      rw [hfc_eq] at h15_cap
      have hL_ge : 131052 ≤ L := by omega
      have hnet_eq : hashbrownNetBudget L = 331648 + 5 * L := by
        unfold hashbrownNetBudget hashbrownStdinPhysBound
        have c1 : ¬ (L ≤ 4095) := by omega
        have c2 : ¬ (L ≤ 16383) := by omega
        have c3 : ¬ (L ≤ 32767) := by omega
        have c4 : ¬ (L ≤ 65535) := by omega
        have c5 : ¬ (L < 131052) := by omega
        simp only [c1, c2, c3, c4, c5, ↓reduceIte]
        omega
      have hc1 : tableAllocCost (tableAllocBytes (2 ^ k)) ≤ 17 * 2 ^ k + 4123 := by
        unfold tableAllocBytes
        have hge : 70000 ≤ 17 * 2 ^ k + 8 := by rw [hpow_split]; omega
        have hle := tableAllocCost_large_le hge
        omega
      have hc2 : tableAllocCost (tableAllocBytes (2 * 2 ^ k)) ≤ 34 * 2 ^ k + 4123 := by
        unfold tableAllocBytes
        have hge : 70000 ≤ 17 * (2 * 2 ^ k) + 8 := by rw [hpow_split]; omega
        have hle := tableAllocCost_large_le hge
        omega
      rw [hnet_eq]
      rw [hpow_split] at hc1 hc2 ⊢
      omega

/-- Direct `pureLiveTableCost` wrapper matching `MapSpecs.InsertBudgetOk` when `liveUsed = pureLiveTableCost entries`. -/
theorem insertBudgetOk_of_weightInv {entries : List BucketEntry} {m : AssocMap}
    {growthLeft items L : Nat}
    (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m)
    (hlive : pureLiveTableCost entries ≤ hashbrownNetBudget L)
    (hweight : assocMapWeight m + 20 * entries.countP BucketEntry.isDeleted ≤ L + 1)
    (hmax : L ≤ PureMaxStdin) :
    pureLiveTableCost entries ≤ pureLiveTableCost entries ∧
    pureLiveTableCost entries ≤ hashbrownNetBudget L ∧
    (fullCapacity entries.length / 2 < entries.countP BucketEntry.isFull + 1 →
      entries ≠ [] →
      entries.countP BucketEntry.isFull + entries.countP BucketEntry.isDeleted =
        fullCapacity entries.length →
      entries.length ≤ 2 ^ 29 ∧
        pureLiveTableCost entries + tableAllocCost (tableAllocBytes (2 * entries.length)) ≤
          hashbrownNetBudget L) := by
  refine ⟨Nat.le_refl _, hlive, fun _ hne hfull_cap => ?_⟩
  have hinv0 : SwissTableInv entries 0 items := by
    rcases hinv with ⟨rfl, _, _⟩ | ⟨k, hk2, hk30, hlen, hitems, hcap, hnd, hprobe⟩
    · exact False.elim (hne rfl)
    · have hgl0 : growthLeft = 0 := by
        rw [hlen] at hfull_cap
        omega
      subst hgl0
      exact Or.inr ⟨k, hk2, hk30, hlen, hitems, hcap, hnd, hprobe⟩
  obtain ⟨hb29, hsum⟩ := resize_budget_of_weightInv hinv0 href hne hweight hmax
  have heq : pureLiveTableCost entries = tableAllocCost (tableAllocBytes entries.length) := by
    unfold pureLiveTableCost
    cases entries with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp
  rw [heq]
  exact ⟨hb29, hsum⟩

end CaseStudies.Hashbrown.Pure

end
