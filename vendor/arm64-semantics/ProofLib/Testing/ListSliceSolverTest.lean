/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Solvers

/-!
# Regression & Negative Tests for `list_solve` / `list_norm` (`ProofLib.Testing.ListSliceSolverTest`)

- **Layer / Role**: Untrusted tactic regression test suite (`ProofLib:Testing`).
- **Purpose**: Exercises positive real-corpus `List` / slice / `readSlice` / `writeSlice` /
  `set` / `replicate` / `map` / indexing / little-endian roundtrip goals, `list_norm`, negative
  `#guard_msgs` failure diagnostics, and kernel axiom hygiene.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.ListSliceSolverTest

open AtomSep.Pure

/-! ## 1. Slice Partitioning, Coalescing, & Concatenation -/

theorem take_append_drop_take {α : Type} (bs : List α) (n m : Nat) :
    bs.take n ++ (bs.drop n).take m = bs.take (n + m) := by
  list_solve

theorem three_way_split {α : Type} (bs : List α) (a b : Nat) :
    bs.take a ++ (bs.drop a).take b ++ bs.drop (a + b) = bs := by
  list_solve

theorem drop_take_succ_cons {α : Type} (bs : List α) {off rem : Nat}
    (hoff : off < bs.length) :
    (bs.drop off).take (rem + 1) = bs[off]'hoff :: (bs.drop (off + 1)).take rem := by
  list_solve

theorem drop_take_succ_getD {α : Type} (bs : List α) {off rem : Nat} (d : α)
    (hoff : off < bs.length) :
    (bs.drop off).take (rem + 1) = bs.getD off d :: (bs.drop (off + 1)).take rem := by
  list_solve

theorem replicate_padding_coalesce (k : List (BitVec 8)) (n : Nat)
    (h : k.length + n ≤ 64) :
    k ++ List.replicate n 0#8 ++ List.replicate (64 - (k ++ List.replicate n 0#8).length) 0#8 =
      k ++ List.replicate (64 - k.length) 0#8 := by
  list_solve

theorem extract_adjacent_coalesce {α : Type} (xs : List α) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    xs.extract a b ++ xs.extract b c = xs.extract a c := by
  list_solve

theorem take_over_length {α : Type} (xs : List α) (k : Nat) :
    xs.take (xs.length + k) = xs := by
  list_solve

theorem map_take_append_map_drop {α β : Type} (f : α → β) (bs : List α) (k : Nat) :
    (bs.take k).map f ++ (bs.drop k).map f = bs.map f := by
  list_solve

theorem mapPrefix_set_step_1line (f : BitVec 8 → BitVec 8) {i : Nat} {bs : List (BitVec 8)}
    (hi : i < bs.length) :
    (mapPrefix f i bs).set i (f bs[i]) = mapPrefix f (i + 1) bs := by
  list_solve [mapPrefix]

theorem copyPrefix_set_step_1line {src dst : List (BitVec 8)} {i : Nat}
    (hsrc : i < src.length) (hdst : i < dst.length) :
    (copyPrefix src dst i).set i src[i] = copyPrefix src dst (i + 1) := by
  list_solve [copyPrefix]

theorem fillPrefix_set_step_1line (b : BitVec 8) {dst : List (BitVec 8)} {i : Nat}
    (hdst : i < dst.length) :
    (fillPrefix b i dst).set i b = fillPrefix b (i + 1) dst := by
  list_solve [fillPrefix]

/-! ## 2. `readSlice` / `writeSlice` / `List.set` Algebra -/

theorem test_readSlice_writeSlice_same (bs patch : List (BitVec 8)) (off : Nat)
    (h : off + patch.length ≤ bs.length) :
    readSlice (writeSlice bs off patch) off patch.length = patch := by
  list_solve

theorem test_readSlice_writeSlice_disjoint_left (bs patch : List (BitVec 8))
    (wOff rOff rLen : Nat)
    (hw : wOff + patch.length ≤ bs.length)
    (hleft : rOff + rLen ≤ wOff) :
    readSlice (writeSlice bs wOff patch) rOff rLen = readSlice bs rOff rLen := by
  list_solve

theorem test_readSlice_writeSlice_disjoint_right (bs patch : List (BitVec 8))
    (wOff rOff rLen : Nat)
    (hw : wOff + patch.length ≤ bs.length)
    (hright : wOff + patch.length ≤ rOff) :
    readSlice (writeSlice bs wOff patch) rOff rLen = readSlice bs rOff rLen := by
  list_solve

theorem test_writeSlice_writeSlice_same (bs patch₁ patch₂ : List (BitVec 8)) (off : Nat)
    (hw : off + patch₁.length ≤ bs.length)
    (hlen : patch₁.length = patch₂.length) :
    writeSlice (writeSlice bs off patch₁) off patch₂ = writeSlice bs off patch₂ := by
  list_solve

theorem test_writeSlice_writeSlice_comm (bs p₁ p₂ : List (BitVec 8)) (o₁ o₂ : Nat)
    (h1 : o₁ + p₁.length ≤ bs.length)
    (h2 : o₂ + p₂.length ≤ bs.length)
    (hdisj : o₁ + p₁.length ≤ o₂) :
    writeSlice (writeSlice bs o₁ p₁) o₂ p₂ = writeSlice (writeSlice bs o₂ p₂) o₁ p₁ := by
  list_solve

theorem test_split_slice_three (bs : List (BitVec 8)) (off len : Nat) :
    bs = bs.take off ++ readSlice bs off len ++ bs.drop (off + len) := by
  list_solve

theorem test_readSlice_append_middle (bs1 bs2 : List (BitVec 8)) (v : BitVec 64) :
    readSlice (bs1 ++ Arm64.leBytes64 v ++ bs2) bs1.length 8 = Arm64.leBytes64 v := by
  list_solve

theorem test_writeSlice_append_left (a b patch : List (BitVec 8)) (off : Nat)
    (h : off + patch.length ≤ a.length) :
    writeSlice (a ++ b) off patch = writeSlice a off patch ++ b := by
  list_solve

theorem test_writeSlice_append_right (a b patch : List (BitVec 8)) (off : Nat)
    (h : a.length ≤ off) :
    writeSlice (a ++ b) off patch = a ++ writeSlice b (off - a.length) patch := by
  list_solve

theorem test_set_comm {α : Type} (xs : List α) {i j : Nat} (v w : α) (hne : i ≠ j) :
    (xs.set i v).set j w = (xs.set j w).set i v := by
  list_solve

/-! ## 3. Little-Endian Word ↔ Byte-List Roundtrips & Splits -/

theorem test_leBytes64_word64_split_16 (blk : List (BitVec 8)) (h : blk.length = 16) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE blk 0) ++
      Arm64.leBytes64 (Arm64.word64OfBytesLE blk 8) = blk := by
  list_solve

theorem test_leBytes64_of_leBytes32_pair (a b : BitVec 32) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE (Arm64.leBytes32 a ++ Arm64.leBytes32 b) 0) =
      Arm64.leBytes32 a ++ Arm64.leBytes32 b := by
  list_solve

theorem test_leBytes128_append_pair (hi lo : BitVec 64) :
    Arm64.leBytes128 (hi ++ lo) = Arm64.leBytes64 lo ++ Arm64.leBytes64 hi := by
  list_solve

theorem test_leBytes128_eq_split64 (w : BitVec 128) :
    Arm64.leBytes128 w =
      Arm64.leBytes64 (w.extractLsb' 0 64) ++ Arm64.leBytes64 (w.extractLsb' 64 64) := by
  list_solve

/-! ## 4. Length, Empty/Non-Empty, & Element Indexing (`[i]`, `[i]?`, `getD`) -/

theorem test_length_compound (a b : List (BitVec 8)) (v : BitVec 64) (n : Nat)
    (h : n ≤ a.length) :
    (a.take n ++ Arm64.leBytes64 v ++ b.drop 3).length = n + 8 + (b.length - 3) := by
  list_solve

theorem test_eq_nil_by_length {α : Type} (xs : List α) (n : Nat) (h : xs.length ≤ n) :
    xs.drop n = [] := by
  list_solve

theorem test_ne_nil_by_length (xs : List (BitVec 8)) (v : BitVec 64) :
    xs ++ Arm64.leBytes64 v ≠ [] := by
  list_solve

theorem test_getD_take_lt {α : Type} (xs : List α) (n i : Nat) (d : α) (h : i < n) :
    (xs.take n).getD i d = xs.getD i d := by
  list_solve

theorem test_getElem?_append_three_mid {α : Type} (a b c : List α) (i : Nat)
    (h1 : a.length ≤ i) (h2 : i < a.length + b.length) :
    (a ++ b ++ c)[i]? = b[i - a.length]? := by
  list_solve

theorem test_getElem?_replicate_in_bounds {α : Type} (xs : List α) (n i : Nat) (v : α)
    (h1 : xs.length ≤ i) (h2 : i < xs.length + n) :
    (xs ++ List.replicate n v)[i]? = some v := by
  list_solve

theorem test_getElem?_replicate_oob {α : Type} (xs : List α) (n i : Nat) (v : α)
    (h : xs.length + n ≤ i) :
    (xs ++ List.replicate n v)[i]? = none := by
  list_solve

theorem test_getElem?_extract_coalesce {α : Type} (xs : List α) (a b c i : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) (hi : i < c - a) :
    (xs.extract a b ++ xs.extract b c)[i]? = xs[a + i]? := by
  list_solve

theorem test_multi_goal_scoped {α : Type} (xs : List α) (n : Nat) :
    xs.take n ++ xs.drop n = xs ∧ xs.drop xs.length = [] := by
  constructor
  · list_solve
  · list_solve

theorem test_getElem_slice {α : Type} (bs : List α) (off len i : Nat)
    (hi : i < ((bs.drop off).take len).length)
    (hb : off + i < bs.length) :
    ((bs.drop off).take len)[i]'hi = bs[off + i]'hb := by
  list_solve

theorem test_getElem_writeSlice_inside (bs patch : List (BitVec 8)) (off i : Nat)
    (hw : off + patch.length ≤ bs.length)
    (hi1 : off ≤ i) (hi2 : i < off + patch.length)
    (h1 : i < (writeSlice bs off patch).length)
    (h2 : i - off < patch.length) :
    (writeSlice bs off patch)[i]'h1 = patch[i - off]'h2 := by
  list_solve

theorem test_getElem_writeSlice_outside (bs patch : List (BitVec 8)) (off i : Nat)
    (hi : i < off)
    (h1 : i < (writeSlice bs off patch).length)
    (h2 : i < bs.length) :
    (writeSlice bs off patch)[i]'h1 = bs[i]'h2 := by
  list_solve

theorem test_getElem_set_other {α : Type} (xs : List α) (i j k : Nat) (v w : α)
    (hki : k ≠ i) (hkj : k ≠ j)
    (h1 : k < ((xs.set i v).set j w).length)
    (h2 : k < xs.length) :
    ((xs.set i v).set j w)[k]'h1 = xs[k]'h2 := by
  list_solve

theorem test_list_norm_in_place {α : Type} (xs ys : List α) (n : Nat) (h : xs = ys) :
    xs.take n ++ xs.drop n = ys := by
  list_norm
  simp only [AtomSep.Solvers.sliceSeg, h, List.drop_zero, List.take_length]
  exact List.take_of_length_le (l := ys) (i := n + (ys.length - n)) (by omega)

/-! ## 5. Negative Tests (`#guard_msgs`) -/

/--
error: list_solve: could not prove list equality
  LHS: xs ++ ys
  RHS: ys ++ xs
-/
#guard_msgs in
theorem neg_append_comm {α : Type} (xs ys : List α) : xs ++ ys = ys ++ xs := by
  list_solve

/--
error: list_solve: could not prove list equality
  LHS: List.take n xs
  RHS: List.take m xs
-/
#guard_msgs in
theorem neg_take_unrelated {α : Type} (xs : List α) (n m : Nat) : xs.take n = xs.take m := by
  list_solve

/-! ## 6. Axiom Hygiene Check (Standard Axioms Only) -/

/--
info: 'ProofLib.Testing.ListSliceSolverTest.mapPrefix_set_step_1line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mapPrefix_set_step_1line

/--
info: 'ProofLib.Testing.ListSliceSolverTest.test_writeSlice_writeSlice_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_writeSlice_writeSlice_comm

/--
info: 'ProofLib.Testing.ListSliceSolverTest.test_leBytes64_word64_split_16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_leBytes64_word64_split_16

end ProofLib.Testing.ListSliceSolverTest
