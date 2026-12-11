/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Auxiliary-Vector Scan & Path Basename Model (`VerifiedLibraries.MuslRust.Proofs.Pure.Auxv`)

Pure specification and loop-invariant lemmas for musl's `__init_libc` stack scan in `MuslRust`:
1. Scanning `(tag, val)` auxiliary-vector pairs into the 38-slot stack array `aux[0..37]`
   (`0x130 = 304` bytes), updating `aux[tag.toNat] := val` whenever `tag ≤ 0x25#64`.
2. Finding the last `'/'` (`0x2f#8`) byte in a NUL-terminated `argv[0]`/`AT_EXECFN` byte string
   to compute `__progname_full` and `__progname`.

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Pure

/-- Number of 64-bit slots in musl's `__init_libc` stack `auxv` table (`AUX_CNT = 38`, `304` B). -/
def auxCnt : Nat := 38

/-- Update slot `tag.toNat` of `tbl` when `tag.toNat < auxCnt`, leaving `tbl` unchanged otherwise. -/
def updateAuxSlot (tbl : List (BitVec 64)) (tag val : BitVec 64) : List (BitVec 64) :=
  if tag.toNat < auxCnt then tbl.set tag.toNat val else tbl

/-- Pure fold over non-`AT_NULL` `(tag, val)` auxiliary-vector entries matching `__init_libc`. -/
def scanAuxvPairs (pairs : List (BitVec 64 × BitVec 64)) (tbl : List (BitVec 64)) :
    List (BitVec 64) :=
  pairs.foldl (fun acc p => updateAuxSlot acc p.1 p.2) tbl

/-- Initial zeroed `aux[0..37]` table produced by `memset(sp + 0x60, 0, 0x130)`. -/
def initAuxTable : List (BitVec 64) :=
  List.replicate auxCnt 0#64

@[simp] theorem initAuxTable_length : initAuxTable.length = auxCnt := by
  simp [initAuxTable, auxCnt]

@[simp] theorem updateAuxSlot_length (tbl : List (BitVec 64)) (tag val : BitVec 64) :
    (updateAuxSlot tbl tag val).length = tbl.length := by
  unfold updateAuxSlot
  split <;> simp

@[simp] theorem scanAuxvPairs_length (pairs : List (BitVec 64 × BitVec 64))
    (tbl : List (BitVec 64)) :
    (scanAuxvPairs pairs tbl).length = tbl.length := by
  induction pairs generalizing tbl with
  | nil => rfl
  | cons p ps ih =>
    change (scanAuxvPairs ps (updateAuxSlot tbl p.1 p.2)).length = tbl.length
    rw [ih, updateAuxSlot_length]

@[simp] theorem scanAuxvPairs_nil (tbl : List (BitVec 64)) :
    scanAuxvPairs [] tbl = tbl := rfl

@[simp] theorem scanAuxvPairs_cons (p : BitVec 64 × BitVec 64)
    (ps : List (BitVec 64 × BitVec 64)) (tbl : List (BitVec 64)) :
    scanAuxvPairs (p :: ps) tbl = scanAuxvPairs ps (updateAuxSlot tbl p.1 p.2) := rfl

theorem updateAuxSlot_getElem_same {tbl : List (BitVec 64)} {tag val : BitVec 64}
    (htbl : tbl.length = auxCnt) (htag : tag.toNat < auxCnt) :
    (updateAuxSlot tbl tag val)[tag.toNat]'(by simp [htbl, htag]) = val := by
  have h : updateAuxSlot tbl tag val = tbl.set tag.toNat val := by simp [updateAuxSlot, htag]
  simp [h]

theorem updateAuxSlot_getElem_ne {tbl : List (BitVec 64)} {tag val : BitVec 64} {idx : Nat}
    (htbl : tbl.length = auxCnt) (hidx : idx < auxCnt) (hne : idx ≠ tag.toNat) :
    (updateAuxSlot tbl tag val)[idx]'(by simp [htbl, hidx]) =
      tbl[idx]'(by omega) := by
  by_cases htag : tag.toNat < auxCnt
  · have h : updateAuxSlot tbl tag val = tbl.set tag.toNat val := by simp [updateAuxSlot, htag]
    simp [h, List.getElem_set_ne (Ne.symm hne)]
  · have h : updateAuxSlot tbl tag val = tbl := by simp [updateAuxSlot, htag]
    simp [h]

/-- If `idx < auxCnt` does not match any tag in `pairs`, `scanAuxvPairs` preserves `tbl[idx]`. -/
theorem scanAuxvPairs_getElem_not_mem {pairs : List (BitVec 64 × BitVec 64)}
    {tbl : List (BitVec 64)} {idx : Nat}
    (htbl : tbl.length = auxCnt) (hidx : idx < auxCnt)
    (habs : ∀ p ∈ pairs, p.1.toNat ≠ idx) :
    (scanAuxvPairs pairs tbl)[idx]'(by simp [htbl, hidx]) = tbl[idx]'(by omega) := by
  induction pairs generalizing tbl with
  | nil => rfl
  | cons p ps ih =>
    have hp : idx ≠ p.1.toNat := Ne.symm (habs p (List.mem_cons_self ..))
    have hps : ∀ q ∈ ps, q.1.toNat ≠ idx := fun q hq => habs q (List.mem_cons_of_mem _ hq)
    simp only [scanAuxvPairs_cons]
    rw [ih (by simp [htbl]) hps, updateAuxSlot_getElem_ne htbl hidx hp]

/-- If `(tag, val) ∈ pairs`, `tag.toNat < auxCnt`, and tags in `pairs` are pairwise distinct,
    then `(scanAuxvPairs pairs tbl)[tag.toNat] = val`. -/
theorem scanAuxvPairs_getElem_of_mem {pairs : List (BitVec 64 × BitVec 64)}
    {tbl : List (BitVec 64)} {tag val : BitVec 64}
    (htbl : tbl.length = auxCnt) (htag : tag.toNat < auxCnt)
    (hnodup : (pairs.map Prod.fst).Pairwise (· ≠ ·))
    (hmem : (tag, val) ∈ pairs) :
    (scanAuxvPairs pairs tbl)[tag.toNat]'(by simp [htbl, htag]) = val := by
  induction pairs generalizing tbl with
  | nil => cases hmem
  | cons p ps ih =>
    rw [List.map_cons, List.pairwise_cons] at hnodup
    rcases hnodup with ⟨hnot_ps, hpw_ps⟩
    rcases List.mem_cons.mp hmem with rfl | hmem_ps
    · simp only [scanAuxvPairs_cons]
      rw [scanAuxvPairs_getElem_not_mem (by simp [htbl]) htag]
      · exact updateAuxSlot_getElem_same htbl htag
      · intro q hq hEq
        have hq_fst : q.1 ∈ ps.map Prod.fst := List.mem_map.mpr ⟨q, hq, rfl⟩
        have hne : tag ≠ q.1 := hnot_ps q.1 hq_fst
        exact hne (BitVec.eq_of_toNat_eq hEq.symm)
    · simp only [scanAuxvPairs_cons]
      exact ih (by simp [htbl]) hpw_ps hmem_ps

/-- Unset slots in `scanAuxvPairs pairs initAuxTable` remain `0#64`. -/
theorem scanAuxvPairs_init_zero_of_not_mem {pairs : List (BitVec 64 × BitVec 64)} {idx : Nat}
    (hidx : idx < auxCnt) (habs : ∀ p ∈ pairs, p.1.toNat ≠ idx) :
    (scanAuxvPairs pairs initAuxTable)[idx]'(by simp [hidx]) = 0#64 := by
  rw [scanAuxvPairs_getElem_not_mem initAuxTable_length hidx habs]
  simp [initAuxTable]

/-- Equivalence for musl's `cmp x19, #0x25; b.hi` range guard (`tag ≤ 0x25#64 ↔ tag.toNat < 38`). -/
theorem ule_0x25_iff_toNat_lt_auxCnt (tag : BitVec 64) :
    tag ≤ 0x25#64 ↔ tag.toNat < auxCnt := by
  have h25 : (0x25#64 : BitVec 64).toNat = 37 := by decide
  have hcnt : auxCnt = 38 := rfl
  rw [BitVec.le_def, h25, hcnt]
  omega

/-! ## Basename Scan (`for (s = p; *s; s++) if (*s == '/') p = s + 1`) -/

/-- Offset one past the last `'/'` (`0x2f#8`) in `bs.take k` (starting from `cur`). -/
def lastSlashAfterStep (cur idx : Nat) (b : BitVec 8) : Nat :=
  if b == 0x2f#8 then idx + 1 else cur

/-- Pure loop model of musl's `__progname` scan over a NUL-free byte string `bs`. -/
def basenameOffsetLoop (bs : List (BitVec 8)) (idx cur : Nat) : Nat :=
  match bs with
  | [] => cur
  | b :: rest =>
    let cur' := lastSlashAfterStep cur idx b
    basenameOffsetLoop rest (idx + 1) cur'

theorem basenameOffsetLoop_le (bs : List (BitVec 8)) (idx cur : Nat)
    (hcur : cur ≤ idx) :
    cur ≤ basenameOffsetLoop bs idx cur ∧
      basenameOffsetLoop bs idx cur ≤ idx + bs.length := by
  induction bs generalizing idx cur with
  | nil =>
    simp only [basenameOffsetLoop, List.length_nil, Nat.add_zero]
    exact ⟨Nat.le_refl _, hcur⟩
  | cons b rest ih =>
    simp only [basenameOffsetLoop, lastSlashAfterStep, List.length_cons]
    by_cases hb : (b == 0x2f#8) = true
    · simp only [hb, ite_true]
      have ⟨h1, h2⟩ := ih (idx + 1) (idx + 1) (Nat.le_refl _)
      exact ⟨by omega, by omega⟩
    · simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_eq_true, ite_false]
      have ⟨h1, h2⟩ := ih (idx + 1) cur (by omega)
      exact ⟨h1, by omega⟩

end VerifiedLibraries.MuslRust.Pure
end
