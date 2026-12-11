/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic.Core
public import ProofLib.Pure.Slice

/-!
# Architecture-Neutral Separation-Logic World Interface for `VDec` (`VDec.IR.World`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Abstracts the separation-logic proposition carrier (`Prop_`), connectives
  (`emp`, `pure`, `sepConj`, `sepExists`, `bupd`), byte-slice points-to resources (`ptsTo`,
  `ptsToUninit`, optional `exclFuel`), and minimal BI + byte-slice algebraic laws into a single
  `VDecWorld` structure so `WPGeneric`, `Extract.SoundW`, `Extract.StateSoundW`, and
  `Extract.MonadicSoundW` are proved once across multiple target architectures.
-/

public section

set_option autoImplicit false

namespace VDec.IR

open AtomSep

/-- Minimal architecture-neutral separation-logic interface required by `VDec` weakest
    preconditions (`WPGeneric`) and once-and-for-all extractor soundness (`Extract.*SoundW`). -/
structure VDecWorld where
  /-- Proposition carrier type (e.g. an architecture's sealed `SepProp`). -/
  Prop_ : Type
  /-- Separation-logic entailment relation. -/
  Entails : Prop_ → Prop_ → Prop
  /-- Unit of separating conjunction. -/
  emp : Prop_
  /-- Pure proposition embedding. -/
  pure : Prop → Prop_
  /-- Separating conjunction. -/
  sepConj : Prop_ → Prop_ → Prop_
  /-- Separation-logic existential quantifier. -/
  sepExists : {α : Type} → (α → Prop_) → Prop_
  /-- Frame-preserving basic update modality. -/
  bupd : Prop_ → Prop_
  /-- Byte-slice initialized memory ownership. -/
  ptsTo : BitVec 64 → Dfrac → List (BitVec 8) → Prop_
  /-- Contiguous uninitialized byte-range ownership. -/
  ptsToUninit : BitVec 64 → Nat → Prop_
  /-- Optional exclusive-store contention fuel resource (defaults to `fun _ => emp`). -/
  exclFuel : Nat → Prop_ := fun _ => emp
  /-- Canonical user virtual-address space upper bound (e.g. `2^48` or `2^47`). -/
  vaLimit : Nat := 2 ^ 48
  /-- The user virtual-address bound fits in 64 bits. -/
  vaLimit_le : vaLimit ≤ 2 ^ 64 := by decide
  -- Entailment preorder
  entails_refl : ∀ {P : Prop_}, Entails P P
  entails_trans : ∀ {P Q R : Prop_}, Entails P Q → Entails Q R → Entails P R
  -- Separating conjunction monoid + monotonicity + affine weakening
  sepConj_assoc : ∀ (P Q R : Prop_), sepConj (sepConj P Q) R = sepConj P (sepConj Q R)
  sepConj_comm : ∀ (P Q : Prop_), sepConj P Q = sepConj Q P
  emp_sepConj : ∀ (P : Prop_), sepConj emp P = P
  sepConj_mono : ∀ {P P' Q Q' : Prop_},
    Entails P P' → Entails Q Q' → Entails (sepConj P Q) (sepConj P' Q')
  sepConj_elim_left : ∀ (P Q : Prop_), Entails (sepConj P Q) P
  -- Pure rules
  pure_true : pure True = emp
  pure_intro : ∀ {P : Prop_} {φ : Prop}, φ → Entails P (pure φ)
  pure_elim : ∀ {φ : Prop} {Q : Prop_}, (φ → Entails emp Q) → Entails (pure φ) Q
  pure_sepConj_elim_left : ∀ {φ : Prop} {P Q : Prop_},
    (φ → Entails P Q) → Entails (sepConj (pure φ) P) Q
  pure_sepConj_intro_left : ∀ {φ : Prop} {P Q : Prop_},
    φ → Entails P Q → Entails P (sepConj (pure φ) Q)
  assert_pure_left : ∀ {P : Prop_} {φ : Prop},
    Entails P (pure φ) → Entails P (sepConj (pure φ) P)
  -- Existential rules
  sepExists_elim : ∀ {α : Type} {Φ : α → Prop_} {Q : Prop_},
    (∀ x, Entails (Φ x) Q) → Entails (sepExists Φ) Q
  sepExists_intro : ∀ {α : Type} {P : Prop_} {Φ : α → Prop_} (x : α),
    Entails P (Φ x) → Entails P (sepExists Φ)
  sepExists_sepConj_l : ∀ {α : Type} (Φ : α → Prop_) (Q : Prop_),
    sepConj (sepExists Φ) Q = sepExists (fun x => sepConj (Φ x) Q)
  -- Basic update modality rules
  bupd_intro : ∀ (P : Prop_), Entails P (bupd P)
  bupd_mono : ∀ {P Q : Prop_}, Entails P Q → Entails (bupd P) (bupd Q)
  bupd_idemp : ∀ (P : Prop_), Entails (bupd (bupd P)) (bupd P)
  bupd_frame_r : ∀ (P Q : Prop_), Entails (sepConj (bupd P) Q) (bupd (sepConj P Q))
  bupd_pure_elim : ∀ {φ : Prop}, Entails (bupd (pure φ)) (pure φ)
  -- Byte-slice `ptsTo` / `ptsToUninit` laws
  ptsTo_nil : ∀ (addr : BitVec 64) (dq : Dfrac), ptsTo addr dq [] = emp
  ptsTo_append : ∀ {addr : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)},
    bs1.length + bs2.length ≤ 2 ^ 64 →
    ptsTo addr dq (bs1 ++ bs2) =
      sepConj (ptsTo addr dq bs1) (ptsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2)
  ptsTo_length_le : ∀ (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)),
    Entails (ptsTo addr dq bs) (pure (bs.length ≤ 2 ^ 64))
  ptsToUninit_zero : ∀ (addr : BitVec 64), ptsToUninit addr 0 = emp
  ptsToUninit_add : ∀ {addr : BitVec 64} {n m : Nat},
    n + m ≤ 2 ^ 64 →
    ptsToUninit addr (n + m) =
      sepConj (ptsToUninit addr n) (ptsToUninit (addr + BitVec.ofNat 64 n) m)
  ptsToUninit_length_le : ∀ (addr : BitVec 64) (n : Nat),
    Entails (ptsToUninit addr n) (pure (n ≤ 2 ^ 64))
  ptsTo_uninit_of_full : ∀ (addr : BitVec 64) (bs : List (BitVec 8)),
    Entails (ptsTo addr .full bs) (bupd (ptsToUninit addr bs.length))
  ptsTo_va_bound : ∀ {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)},
    bs ≠ [] → Entails (ptsTo addr dq bs) (pure (addr.toNat + bs.length ≤ vaLimit))
  ptsToUninit_va_bound : ∀ {addr : BitVec 64} {n : Nat},
    0 < n → Entails (ptsToUninit addr n) (pure (addr.toNat + n ≤ vaLimit))
  ptsToUninit_disjoint_ptsTo : ∀ {a1 : BitVec 64} {n : Nat} {a2 : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)},
    Entails (sepConj (ptsToUninit a1 n) (ptsTo a2 dq bs))
      (pure (n = 0 ∨ bs.length = 0 ∨ a1.toNat + n ≤ a2.toNat ∨ a2.toNat + bs.length ≤ a1.toNat))
  ptsToUninit_disjoint_uninit : ∀ {a1 : BitVec 64} {n1 : Nat} {a2 : BitVec 64} {n2 : Nat},
    Entails (sepConj (ptsToUninit a1 n1) (ptsToUninit a2 n2))
      (pure (n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat))

/-! ## Derived BI & Byte-Slice Lemmas for Any `W : VDecWorld` -/

namespace VDecWorld

theorem entails_of_eq (W : VDecWorld) {P Q : W.Prop_} (h : P = Q) : W.Entails P Q := by
  subst h; exact W.entails_refl

theorem sepConj_emp (W : VDecWorld) (P : W.Prop_) : W.sepConj P W.emp = P := by
  rw [W.sepConj_comm, W.emp_sepConj]

theorem sepConj_left_comm (W : VDecWorld) (P Q R : W.Prop_) :
    W.sepConj P (W.sepConj Q R) = W.sepConj Q (W.sepConj P R) := by
  rw [← W.sepConj_assoc, W.sepConj_comm P Q, W.sepConj_assoc]

theorem sepConj_mono_left (W : VDecWorld) {P P' : W.Prop_} (Q : W.Prop_)
    (h : W.Entails P P') : W.Entails (W.sepConj P Q) (W.sepConj P' Q) :=
  W.sepConj_mono h W.entails_refl

theorem sepConj_mono_right (W : VDecWorld) (P : W.Prop_) {Q Q' : W.Prop_}
    (h : W.Entails Q Q') : W.Entails (W.sepConj P Q) (W.sepConj P Q') :=
  W.sepConj_mono W.entails_refl h

theorem sepConj_elim_right (W : VDecWorld) (P Q : W.Prop_) : W.Entails (W.sepConj P Q) Q := by
  rw [W.sepConj_comm]; exact W.sepConj_elim_left Q P

theorem affine_elim (W : VDecWorld) (P : W.Prop_) : W.Entails P W.emp := by
  have h : W.Entails (W.sepConj W.emp P) W.emp := W.sepConj_elim_left W.emp P
  rwa [W.emp_sepConj] at h

theorem false_elim (W : VDecWorld) (Q : W.Prop_) : W.Entails (W.pure False) Q :=
  W.pure_elim (fun h => False.elim h)

theorem pure_false_sepConj_elim (W : VDecWorld) (P Q : W.Prop_) :
    W.Entails (W.sepConj (W.pure False) P) Q :=
  W.pure_sepConj_elim_left (fun h => False.elim h)

theorem pure_sepConj_elim_right (W : VDecWorld) {φ : Prop} {P Q : W.Prop_}
    (h : φ → W.Entails P Q) : W.Entails (W.sepConj P (W.pure φ)) Q := by
  rw [W.sepConj_comm]; exact W.pure_sepConj_elim_left h

theorem bupd_bind (W : VDecWorld) {P Q : W.Prop_} (h : W.Entails P (W.bupd Q)) :
    W.Entails (W.bupd P) (W.bupd Q) :=
  W.entails_trans (W.bupd_mono h) (W.bupd_idemp Q)

theorem bupd_frame_l (W : VDecWorld) (P Q : W.Prop_) :
    W.Entails (W.sepConj P (W.bupd Q)) (W.bupd (W.sepConj P Q)) := by
  rw [W.sepConj_comm P (W.bupd Q), W.sepConj_comm P Q]
  exact W.bupd_frame_r Q P

theorem bupd_sepConj (W : VDecWorld) (P Q : W.Prop_) :
    W.Entails (W.sepConj (W.bupd P) (W.bupd Q)) (W.bupd (W.sepConj P Q)) :=
  W.entails_trans (W.bupd_frame_r P (W.bupd Q)) (W.bupd_bind (W.bupd_frame_l P Q))

theorem sepExists_sepConj_r (W : VDecWorld) {α : Type} (P : W.Prop_) (Φ : α → W.Prop_) :
    W.sepConj P (W.sepExists Φ) = W.sepExists (fun x => W.sepConj P (Φ x)) := by
  rw [W.sepConj_comm, W.sepExists_sepConj_l]
  congr 1; funext x; exact W.sepConj_comm (Φ x) P

theorem pure_eq_emp_of_true (W : VDecWorld) {φ : Prop} (h : φ) : W.pure φ = W.emp := by
  rw [propext ⟨fun _ => trivial, fun _ => h⟩, W.pure_true]

/-- Focus a sub-slice `[off, off + len)` out of `W.ptsTo base dq bs` and restore it unchanged,
    derived once-and-for-all from `W.ptsTo_append` and `W.ptsTo_length_le`. -/
theorem ptsTo_focus (W : VDecWorld) {base addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {off len : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ bs.length) :
    ∃ R : W.Prop_,
      W.Entails (W.ptsTo base dq bs)
        (W.sepConj (W.ptsTo addr dq (AtomSep.Pure.readSlice bs off len)) R) ∧
      W.Entails (W.sepConj (W.ptsTo addr dq (AtomSep.Pure.readSlice bs off len)) R)
        (W.ptsTo base dq bs) := by
  let pre := bs.take off
  let mid := AtomSep.Pure.readSlice bs off len
  let suf := bs.drop (off + len)
  have hsplit : bs = pre ++ mid ++ suf := AtomSep.Pure.split_slice_three hbnd
  have hpreLen : pre.length = off := List.length_take_of_le (by omega)
  have hmidLen : mid.length = len := AtomSep.Pure.readSlice_length hbnd
  have hsufLen : suf.length = bs.length - (off + len) := List.length_drop
  let R := W.sepConj (W.pure (bs.length ≤ 2 ^ 64))
    (W.sepConj (W.ptsTo base dq pre) (W.ptsTo (base + BitVec.ofNat 64 (off + len)) dq suf))
  have hdecomp : ∀ (h64 : bs.length ≤ 2 ^ 64),
      W.ptsTo base dq bs =
        W.sepConj (W.ptsTo addr dq mid)
          (W.sepConj (W.ptsTo base dq pre)
            (W.ptsTo (base + BitVec.ofNat 64 (off + len)) dq suf)) := by
    intro h64
    have hlen1 : (pre ++ mid).length + suf.length ≤ 2 ^ 64 := by
      rw [List.length_append]; omega
    have hlen2 : pre.length + mid.length ≤ 2 ^ 64 := by omega
    have hpremidLen : (pre ++ mid).length = off + len := by
      rw [List.length_append, hpreLen, hmidLen]
    have h1 : W.ptsTo base dq bs = W.ptsTo base dq ((pre ++ mid) ++ suf) :=
      congrArg (W.ptsTo base dq) hsplit
    rw [h1, W.ptsTo_append hlen1, hpremidLen, W.ptsTo_append hlen2, hpreLen, ← haddr,
      W.sepConj_assoc, W.sepConj_left_comm]
  refine ⟨R, ?_, ?_⟩
  · refine W.entails_trans (W.assert_pure_left (W.ptsTo_length_le base dq bs)) ?_
    refine W.pure_sepConj_elim_left fun h64 => ?_
    rw [hdecomp h64]
    refine W.sepConj_mono_right _ ?_
    exact W.pure_sepConj_intro_left h64 W.entails_refl
  · dsimp only [R]
    rw [W.sepConj_left_comm]
    refine W.pure_sepConj_elim_left fun h64 => ?_
    rw [hdecomp h64]
    exact W.entails_refl

end VDecWorld

end VDec.IR
