/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zongyuan Liu, Markus de Medeiros
-/
-- Modified by Google LLC: Remove `Batteries.Data.List.Basic` import, drop unused `forall₂_zip`, and add `nodup_length_le_of_subset` using Lean `Init` list lemmas.
module

public import Iris.Init

@[expose] public section

namespace FromMathlib

/-- NB. Copied from Mathlib -/
theorem List.Nodup.of_map (f : α → β) {l : List α} : List.Nodup (List.map f l) → List.Nodup l := by
  refine (List.Pairwise.of_map f) fun _ _ => mt <| fun a => (congrArg f ∘ fun _ => a) α

/-- NB. Copied from Mathlib -/
theorem Pairwise.forall {l : List α} {R : α → α → Prop} (hR : ∀ {a b}, R a b ↔ a ≠ b)
    (hl : l.Pairwise (· ≠ ·)) : ∀ ⦃a⦄, a ∈ l → ∀ ⦃b⦄, b ∈ l → a ≠ b → R a b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons]
    rintro x (rfl | hx) y (rfl | hy)
    · simp
    · exact fun a => hR.mpr a
    · exact fun a => hR.mpr a
    · refine ih (List.Pairwise.of_cons hl) hx hy

/-- NB. Copied from Mathlib -/
theorem inj_on_of_nodup_map {f : α → β} {l : List α} (d : List.Nodup (List.map f l)) :
    ∀ ⦃x⦄, x ∈ l → ∀ ⦃y⦄, y ∈ l → f x = f y → x = y := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map, List.nodup_cons, List.mem_map, not_exists, not_and, ← Ne.eq_def] at d
    simp only [List.mem_cons]
    rintro _ (rfl | h₁) _ (rfl | h₂) h₃
    · rfl
    · apply (d.1 _ h₂ h₃.symm).elim
    · apply (d.1 _ h₁ h₃).elim
    · apply ih d.2 h₁ h₂ h₃

/-- NB. Copied from Mathlib -/
theorem Nodup.map_on {f : α → β} (H : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (d : List.Nodup l) :
    (List.map f l).Nodup :=
  List.Pairwise.map _ (fun a b ⟨ma, mb, n⟩ e => n (H a ma b mb e)) (List.Pairwise.and_mem.1 d)

/-- NB. Copied from Mathlib -/
 theorem Nodup.filterMap {f : α → Option β} (h : ∀ a a' b, b ∈ f a → b ∈ f a' → a = a') :
    List.Nodup l → List.Nodup (List.filterMap f l) :=
  (List.Pairwise.filterMap f) @fun a a' n b bm b' bm' e => n <| h a a' b' (by rw [← e]; exact bm) bm'

/-- NB. Copied from Mathlib -/
theorem Nodup.filter (p : α → Bool) {l} : List.Nodup l → List.Nodup (List.filter p l) := by
  simpa using! List.Pairwise.filter p

inductive Relation.ReflTransGen (r : α → α → Prop) (a : α) : α → Prop
  | refl : ReflTransGen r a a
  | tail {b c : α} : ReflTransGen r a b → r b c → ReflTransGen r a c

namespace Relation.ReflTransGen

theorem head (hab : r a b) (hbc : ReflTransGen r b c) : ReflTransGen r a c := by
  induction hbc with
  | refl => exact refl.tail hab
  | tail _ hcd hac => exact hac.tail hcd

@[elab_as_elim]
theorem head_induction_on {motive : ∀ a : α, ReflTransGen r a b → Prop} {a : α}
    (h : ReflTransGen r a b) (refl : motive b refl)
    (head : ∀ {a c} (h' : r a c) (h : ReflTransGen r c b), motive c h → motive a (h.head h')) :
    motive a h := by
  induction h with
  | refl => exact refl
  | @tail b c _ hbc ih =>
  apply ih
  · exact head hbc _ refl
  · exact fun h1 h2 ↦ head h1 (h2.tail hbc)

theorem cases_head (h : ReflTransGen r a b) : a = b ∨ ∃ c, r a c ∧ ReflTransGen r c b := by
  induction h using ReflTransGen.head_induction_on <;> grind

theorem trans (hab : ReflTransGen r a b) (hbc : ReflTransGen r b c) : ReflTransGen r a c := by
  induction hbc with
  | refl => exact hab
  | tail _ hcd ih => exact ih.tail hcd

/-- NB. Copied from Mathlib -/
instance {α} {r : α → α → Prop} :
    Trans (ReflTransGen r) (ReflTransGen r) (ReflTransGen r) := ⟨trans⟩

/-- NB. Copied from Mathlib -/
theorem single (hab : r a b) : ReflTransGen r a b :=
  refl.tail hab

end Relation.ReflTransGen

/-! ### Lemmas about `Relation.TransGen` (defined in Lean core, `Init.Core`).

The transitive closure itself is in `_root_.Relation.TransGen`; we add a few
helper lemmas here under `FromMathlib.Relation.TransGen` (mirroring Mathlib's
names without colliding when Mathlib is also imported), bridging to our local
`FromMathlib.Relation.ReflTransGen`. -/

namespace Relation.TransGen

/-- NB. Copied from Mathlib -/
theorem to_reflTransGen {α} {r : α → α → Prop} {a b}
    (h : _root_.Relation.TransGen r a b) : Relation.ReflTransGen r a b := by
  induction h with
  | single h => exact Relation.ReflTransGen.single h
  | tail _ bc ab => exact Relation.ReflTransGen.tail ab bc

/-- NB. Copied from Mathlib -/
theorem trans_left {α} {r : α → α → Prop} {a b c}
    (hab : _root_.Relation.TransGen r a b) (hbc : Relation.ReflTransGen r b c) :
    _root_.Relation.TransGen r a c := by
  induction hbc with
  | refl => exact hab
  | tail _ hcd hac => exact hac.tail hcd

/-- NB. Copied from Mathlib -/
theorem head' {α} {r : α → α → Prop} {a b c}
    (hab : r a b) (hbc : Relation.ReflTransGen r b c) :
    _root_.Relation.TransGen r a c :=
  trans_left (.single hab) hbc

/-- NB. Copied from Mathlib -/
theorem head {α} {r : α → α → Prop} {a b c}
    (hab : r a b) (hbc : _root_.Relation.TransGen r b c) :
    _root_.Relation.TransGen r a c :=
  head' hab (to_reflTransGen hbc)

end Relation.TransGen

namespace List

@[elab_as_elim]
def reverseCases {motive : List α → Sort _} (nil : motive [])
    (append_singleton : ∀ (l : List α) (a : α), motive (l ++ [a])) : ∀ l, motive l
  | [] => nil
  | a :: l => (List.dropLast_concat_getLast (List.cons_ne_nil a l)) ▸
    append_singleton _ _

@[elab_as_elim]
def reverseRec {motive : List α → Sort _} (nil : motive [])
    (append_singleton : ∀ (l : List α) (a : α), motive l → motive (l ++ [a])) : ∀ l, motive l
  | [] => nil
  | a :: l => (List.dropLast_concat_getLast (List.cons_ne_nil a l)) ▸
    append_singleton _ _ (List.reverseRec nil append_singleton (a :: l).dropLast)
  termination_by l => l.length

end List

theorem nodup_length_le_of_subset {l₁ l₂ : _root_.List α}
    (hnd : l₁.Nodup) (hsub : l₁ ⊆ l₂) : l₁.length ≤ l₂.length := by
  letI : DecidableEq α := Classical.typeDecidableEq α
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨ha_not_mem, hnd_l⟩ := _root_.List.nodup_cons.mp hnd
    have ha_in : a ∈ l₂ := hsub (by simp)
    have hsub_erase : l ⊆ l₂.erase a := fun x hx =>
      (_root_.List.mem_erase_of_ne (by intro h; subst h; exact ha_not_mem hx)).mpr
        (hsub (by simp [hx]))
    have hlen_erase := _root_.List.length_erase_of_mem ha_in
    have hih := ih hnd_l hsub_erase
    cases l₂ with
    | nil => cases ha_in
    | cons _ _ => simp only [_root_.List.length_cons] at hlen_erase ⊢; omega

end FromMathlib
