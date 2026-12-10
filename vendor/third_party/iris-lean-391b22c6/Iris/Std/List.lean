/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zongyuan Liu, Markus de Medeiros
-/
-- Modified by Google LLC: Remove `Batteries.Data.List.{Basic,Perm}` imports and unused `List.Forall₂` lemmas.
module

public import Iris.Std.FromMathlib
public import Iris.Std.Classes
public import Iris.Std.Option

/-! # List Lemmas -/

@[expose] public section

namespace List

/-- List equivalence relation parameterized by an element equivalence relation. -/
inductive Equiv {α : Type _} (R : α → α → Prop) : List α → List α → Prop where
  | nil : Equiv R [] []
  | cons {x y : α} {l k : List α} : R x y → Equiv R l k → Equiv R (x :: l) (y :: k)

def zipIdxInt {α : Type _} (l : List α) (n : Int) : List (α × Int) :=
  l.mapIdx (fun i v => (v, (i : Int) + n))

/-- `inserts i k l` overwrites `l` at the consecutive positions `i, i+1, …` with the
elements of `k`. Indices past the end of `l` are no-ops (as for `List.set`), so `l`'s
length is unchanged. This is the Lean counterpart of stdpp's `list_inserts`. -/
def inserts {α : Type _} (i : Nat) : List α → List α → List α
  | [],     l => l
  | x :: k, l => (inserts (i + 1) k l).set i x

theorem mem_le_foldr_max (x : Int) (L : List Int) (h : x ∈ L) :
    x ≤ L.foldr max 0 := by induction L <;> grind

theorem nodup_map_of_injective {B : Type _} {f : A → B} {l : List A}
    (hinj : f.Injective) (hnodup : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp [List.Nodup]
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [List.nodup_cons] at hnodup ⊢
    simp only [List.mem_map]
    refine ⟨?_, ih hnodup.2⟩
    intro ⟨y, hy, heq⟩
    cases hinj heq.symm
    exact hnodup.1 hy

@[grind =]
theorem getElem?_some_iff_append
{a : α} {i : Nat} {l : List α} : l[i]? = some a ↔ ∃ s t : List α, l = s ++ a :: t ∧ s.length = i := by
  refine ⟨fun h => ?_, ?_⟩
  · induction i generalizing l with
    | zero =>
      rcases l with _ | ⟨hd, tl⟩
      · simp at h
      · simpa using h
    | succ i IH =>
      rcases l with _ | ⟨hd, tl⟩
      · simp at h
      simp at h
      grind only [=_ List.cons_append, = List.length_cons]
  · rintro ⟨ps, ss, rfl, h2⟩
    grind only [= List.getElem?_append, = List.getElem?_cons]

end List
