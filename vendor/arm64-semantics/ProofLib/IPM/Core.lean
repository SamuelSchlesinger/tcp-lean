/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic.Core
public import ProofLib.Logic.SepProp
public import ProofLib.Logic.World

/-!
# Deterministic Iris Proof Mode Core (`ProofLib.IPM.Core`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**:
  - `IpmLogic Prop_` abstracts the BI connectives, persistence, basic updates, and byte-slice
    `ptsTo`/`ptsToUninit` laws over any sealed separation-logic carrier (`AtomSep.SepProp` or
    other ISA separation-logic carriers), so `Env`, `EnvsEntails`, `ElimBupd`, `ElimUninit`,
    framing rules, and byte-slice focusing are proved once and shared across target architectures.
  - Balanced named hypothesis environment `Env Prop_` (`empty | leaf name P | node l r`) so
    extracting, replacing, or framing any named hypothesis in a 100-atom context emits an
    `O(log n)` kernel proof term without `ac_rfl` or quadratic typeclass search.
  - `EnvsEntails Δp Δs Q := (□ Δp.interp ∗ Δs.interp) ⊢ Q` represents the IPM proof state over
    any sealed `IpmLogic` carrier without unfolding `SepProp`.
  - `WpAt` embeds `AtomSep.Reaches` as a first-class `AtomSep.SepProp` (`reaches_iff_wpAt`), and
    `ElimBupd` / `ElimUninit` unify view-shift and uninit-materialization elimination across
    `|==>`, `ExecAt`, `WpAt`, and `VDec.V2` weakest preconditions.
-/

public section

set_option autoImplicit false

namespace AtomSep.IPM

open Arm64 Arm64.Process AtomSep

/-! ## 0. Architecture-Neutral Separation-Logic Algebra (`IpmLogic`) -/

/-- Architecture-neutral separation-logic interface powering the shared deterministic IPM engine
    (`Env`, `EnvsEntails`, `ElimBupd`, `ElimUninit`, byte-slice focusing, and `VDec.V2`). -/
class IpmLogic (Prop_ : Type) where
  Entails : Prop_ → Prop_ → Prop
  emp : Prop_
  pure : Prop → Prop_
  sepConj : Prop_ → Prop_ → Prop_
  sepImp : Prop_ → Prop_ → Prop_
  sepAnd : Prop_ → Prop_ → Prop_
  sepOr : Prop_ → Prop_ → Prop_
  pers : Prop_ → Prop_
  bupd : Prop_ → Prop_
  sepExistsT : {α : Type} → (α → Prop_) → Prop_
  sepForallT : {α : Type} → (α → Prop_) → Prop_
  Persistent : Prop_ → Prop
  ptsTo : BitVec 64 → Dfrac → List (BitVec 8) → Prop_
  ptsToUninit : BitVec 64 → Nat → Prop_
  -- Entailment preorder & antisymmetry
  entails_refl : ∀ (P : Prop_), Entails P P
  entails_trans : ∀ {P Q R : Prop_}, Entails P Q → Entails Q R → Entails P R
  entails_antisymm : ∀ {P Q : Prop_}, Entails P Q → Entails Q P → P = Q
  -- Separating conjunction monoid + monotonicity + affine weakening
  sepConj_assoc : ∀ (P Q R : Prop_), sepConj (sepConj P Q) R = sepConj P (sepConj Q R)
  sepConj_comm : ∀ (P Q : Prop_), sepConj P Q = sepConj Q P
  emp_sepConj : ∀ (P : Prop_), sepConj emp P = P
  sepConj_mono : ∀ {P1 P2 Q1 Q2 : Prop_},
    Entails P1 P2 → Entails Q1 Q2 → Entails (sepConj P1 Q1) (sepConj P2 Q2)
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
  -- Wand, conjunction, disjunction
  sepImp_intro : ∀ {P Q R : Prop_}, Entails (sepConj P Q) R → Entails P (sepImp Q R)
  sepImp_elim : ∀ {P Q R : Prop_}, Entails P (sepImp Q R) → Entails (sepConj P Q) R
  sepAnd_intro : ∀ {P Q R : Prop_}, Entails P Q → Entails P R → Entails P (sepAnd Q R)
  sepAnd_elim_left : ∀ (P Q : Prop_), Entails (sepAnd P Q) P
  sepAnd_elim_right : ∀ (P Q : Prop_), Entails (sepAnd P Q) Q
  sepOr_intro_left : ∀ (P Q : Prop_), Entails P (sepOr P Q)
  sepOr_intro_right : ∀ (P Q : Prop_), Entails Q (sepOr P Q)
  sepOr_elim : ∀ {P Q R : Prop_}, Entails P R → Entails Q R → Entails (sepOr P Q) R
  sepOr_sepConj_left : ∀ (P Q R : Prop_),
    sepConj (sepOr P Q) R = sepOr (sepConj P R) (sepConj Q R)
  sepOr_sepConj_right : ∀ (P Q R : Prop_),
    sepConj P (sepOr Q R) = sepOr (sepConj P Q) (sepConj P R)
  -- `Type 0` quantifiers
  sepExistsT_intro : ∀ {α : Type} (Φ : α → Prop_) (x : α), Entails (Φ x) (sepExistsT Φ)
  sepExistsT_elim : ∀ {α : Type} {Φ : α → Prop_} {Q : Prop_},
    (∀ x, Entails (Φ x) Q) → Entails (sepExistsT Φ) Q
  sepExistsT_sepConj_left : ∀ {α : Type} (Φ : α → Prop_) (Q : Prop_),
    sepConj (sepExistsT Φ) Q = sepExistsT (fun x => sepConj (Φ x) Q)
  sepForallT_intro : ∀ {α : Type} {P : Prop_} {Φ : α → Prop_},
    (∀ x, Entails P (Φ x)) → Entails P (sepForallT Φ)
  sepForallT_elim : ∀ {α : Type} (Φ : α → Prop_) (x : α), Entails (sepForallT Φ) (Φ x)
  -- Persistence modality
  pers_elim : ∀ (P : Prop_), Entails (pers P) P
  pers_mono : ∀ {P Q : Prop_}, Entails P Q → Entails (pers P) (pers Q)
  pers_idem : ∀ (P : Prop_), pers (pers P) = pers P
  pers_emp : pers emp = emp
  pers_pure : ∀ (φ : Prop), pers (pure φ) = pure φ
  pers_sepConj : ∀ (P Q : Prop_), pers (sepConj P Q) = sepConj (pers P) (pers Q)
  pers_dup_box : ∀ (P : Prop_), pers P = sepConj (pers P) (pers P)
  pers_eq_self : ∀ (P : Prop_), Persistent P → pers P = P
  -- Basic update modality
  bupd_intro : ∀ (P : Prop_), Entails P (bupd P)
  bupd_mono : ∀ {P Q : Prop_}, Entails P Q → Entails (bupd P) (bupd Q)
  bupd_idemp : ∀ (P : Prop_), Entails (bupd (bupd P)) (bupd P)
  bupd_frame_r : ∀ (P R : Prop_), Entails (sepConj (bupd P) R) (bupd (sepConj P R))
  bupd_sepConj : ∀ (P Q : Prop_), Entails (sepConj (bupd P) (bupd Q)) (bupd (sepConj P Q))
  -- Byte-slice `ptsTo` / `ptsToUninit`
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

namespace IpmLogic

variable {Prop_ : Type} [L : IpmLogic Prop_]

theorem entails_rfl {P : Prop_} : L.Entails P P := L.entails_refl P

theorem entails_of_eq {P Q : Prop_} (h : P = Q) : L.Entails P Q := by
  subst h; exact L.entails_refl P

theorem sepConj_emp (P : Prop_) : L.sepConj P L.emp = P := by
  rw [L.sepConj_comm, L.emp_sepConj]

theorem sepConj_left_comm (P Q R : Prop_) :
    L.sepConj P (L.sepConj Q R) = L.sepConj Q (L.sepConj P R) := by
  rw [← L.sepConj_assoc, L.sepConj_comm P Q, L.sepConj_assoc]

theorem sepConj_right_comm (P Q R : Prop_) :
    L.sepConj (L.sepConj P Q) R = L.sepConj (L.sepConj P R) Q := by
  rw [L.sepConj_assoc, L.sepConj_comm Q R, ← L.sepConj_assoc]

theorem sepConj_mono_left {P1 P2 : Prop_} (Q : Prop_) (h : L.Entails P1 P2) :
    L.Entails (L.sepConj P1 Q) (L.sepConj P2 Q) :=
  L.sepConj_mono h (L.entails_refl Q)

theorem sepConj_mono_right (P : Prop_) {Q1 Q2 : Prop_} (h : L.Entails Q1 Q2) :
    L.Entails (L.sepConj P Q1) (L.sepConj P Q2) :=
  L.sepConj_mono (L.entails_refl P) h

theorem sepConj_elim_right (P Q : Prop_) : L.Entails (L.sepConj P Q) Q := by
  rw [L.sepConj_comm]; exact L.sepConj_elim_left Q P

theorem affine_elim (P : Prop_) : L.Entails P L.emp := by
  have h := L.sepConj_elim_left L.emp P
  rwa [L.emp_sepConj] at h

theorem sepImp_mp (P Q : Prop_) : L.Entails (L.sepConj (L.sepImp P Q) P) Q :=
  L.sepImp_elim (L.entails_refl (L.sepImp P Q))

theorem sepImp_mp_symm (P Q : Prop_) : L.Entails (L.sepConj P (L.sepImp P Q)) Q := by
  rw [L.sepConj_comm]; exact sepImp_mp P Q

theorem sepImp_mono {P1 P2 Q1 Q2 : Prop_}
    (hp : L.Entails P2 P1) (hq : L.Entails Q1 Q2) :
    L.Entails (L.sepImp P1 Q1) (L.sepImp P2 Q2) := by
  apply L.sepImp_intro
  exact L.entails_trans (sepConj_mono_right _ hp) (L.entails_trans (sepImp_mp P1 Q1) hq)

theorem bupd_frame_l (P Q : Prop_) :
    L.Entails (L.sepConj P (L.bupd Q)) (L.bupd (L.sepConj P Q)) := by
  rw [L.sepConj_comm P (L.bupd Q), L.sepConj_comm P Q]
  exact L.bupd_frame_r Q P

end IpmLogic

/-- `IpmLogic` instance for sealed AArch64 `AtomSep.SepProp`. -/
@[reducible] instance instIpmLogicAtomSep : IpmLogic AtomSep.SepProp where
  Entails := AtomSep.Entails
  emp := AtomSep.emp
  pure := AtomSep.pure
  sepConj := AtomSep.sepConj
  sepImp := AtomSep.sepImp
  sepAnd := AtomSep.sepAnd
  sepOr := AtomSep.sepOr
  pers := AtomSep.pers
  bupd := AtomSep.bupd
  sepExistsT := fun Φ => AtomSep.sepExists Φ
  sepForallT := fun Φ => AtomSep.sepForall Φ
  Persistent := AtomSep.SepPersistent
  ptsTo := AtomSep.ptsTo
  ptsToUninit := AtomSep.ptsToUninit
  entails_refl := AtomSep.Entails.refl
  entails_trans := AtomSep.Entails.trans
  entails_antisymm := AtomSep.Entails.antisymm
  sepConj_assoc := AtomSep.sepConj_assoc
  sepConj_comm := AtomSep.sepConj_comm
  emp_sepConj := AtomSep.emp_sepConj
  sepConj_mono := AtomSep.sepConj_mono
  sepConj_elim_left := AtomSep.sepConj_elim_left
  pure_true := AtomSep.pure_true
  pure_intro := AtomSep.pure_intro
  pure_elim := AtomSep.pure_elim
  pure_sepConj_elim_left := AtomSep.pure_sepConj_elim_left
  pure_sepConj_intro_left := AtomSep.pure_sepConj_intro_left
  assert_pure_left := AtomSep.assert_pure_left
  sepImp_intro := AtomSep.sepImp_intro
  sepImp_elim := AtomSep.sepImp_elim
  sepAnd_intro := AtomSep.sepAnd_intro
  sepAnd_elim_left := AtomSep.sepAnd_elim_left
  sepAnd_elim_right := AtomSep.sepAnd_elim_right
  sepOr_intro_left := AtomSep.sepOr_intro_left
  sepOr_intro_right := AtomSep.sepOr_intro_right
  sepOr_elim := AtomSep.sepOr_elim
  sepOr_sepConj_left := AtomSep.sepOr_sepConj_left
  sepOr_sepConj_right := AtomSep.sepOr_sepConj_right
  sepExistsT_intro := fun Φ x => AtomSep.sepExists_intro Φ x
  sepExistsT_elim := fun h => AtomSep.sepExists_elim h
  sepExistsT_sepConj_left := fun Φ Q => AtomSep.sepExists_sepConj_left Φ Q
  sepForallT_intro := fun h => AtomSep.sepForall_intro h
  sepForallT_elim := fun Φ x => AtomSep.sepForall_elim Φ x
  pers_elim := AtomSep.pers_elim
  pers_mono := AtomSep.pers_mono
  pers_idem := AtomSep.pers_idem
  pers_emp := AtomSep.pers_emp
  pers_pure := AtomSep.pers_pure
  pers_sepConj := AtomSep.pers_sepConj
  pers_dup_box := AtomSep.pers_dup_box
  pers_eq_self := fun P h => @AtomSep.pers_eq_self P h
  bupd_intro := AtomSep.bupd_intro
  bupd_mono := AtomSep.bupd_mono
  bupd_idemp := fun P => AtomSep.Entails.of_eq (AtomSep.bupd_trans P)
  bupd_frame_r := AtomSep.bupd_frame_r
  bupd_sepConj := AtomSep.bupd_sepConj
  ptsTo_nil := AtomSep.ptsTo_nil
  ptsTo_append := AtomSep.ptsTo_append
  ptsTo_length_le := AtomSep.ptsTo_length_le
  ptsToUninit_zero := AtomSep.ptsToUninit_zero
  ptsToUninit_add := AtomSep.ptsToUninit_add
  ptsToUninit_length_le := AtomSep.ptsToUninit_length_le

/-! ## 1. Goal Modality Typeclasses (`ElimBupd`, `ElimUninit`) & `AtomSep.IPM.WpAt` -/

/-- `Q` absorbs a basic update / view shift (`|==> Q ⊢ Q`). -/
class ElimBupd {Prop_ : Type} [L : IpmLogic Prop_] (Q : Prop_) : Prop where
  elim_bupd : L.Entails (L.bupd Q) Q

/-- `Q` allows materializing `ptsToUninit addr len` into existential initialized bytes. -/
class ElimUninit {Prop_ : Type} [L : IpmLogic Prop_] (Q : Prop_) : Prop where
  elim_uninit : ∀ (addr : BitVec 64) (len : Nat) (P : Prop_),
    (∀ bs : List (BitVec 8), bs.length = len → L.Entails (L.sepConj (L.ptsTo addr .full bs) P) Q) →
    L.Entails (L.sepConj (L.ptsToUninit addr len) P) Q

instance instElimBupdBupd {Prop_ : Type} [L : IpmLogic Prop_] (Q : Prop_) :
    ElimBupd (L.bupd Q) where
  elim_bupd := L.bupd_idemp Q

instance instElimBupdBupdAtomSep (Q : AtomSep.SepProp) : ElimBupd (|==> Q) where
  elim_bupd := Entails.of_eq (bupd_trans Q)

instance instElimBupdExecAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    ElimBupd (ExecAt onExit pc) where
  elim_bupd := ExecAt.bupd

instance instElimBupdSepImp {Prop_ : Type} [L : IpmLogic Prop_] (P Q : Prop_) [ElimBupd Q] :
    ElimBupd (L.sepImp P Q) where
  elim_bupd := by
    apply L.sepImp_intro
    exact L.entails_trans (L.bupd_frame_r (L.sepImp P Q) P)
      (L.entails_trans (L.bupd_mono (IpmLogic.sepImp_mp P Q)) ElimBupd.elim_bupd)

instance instElimBupdSepImpAtomSep (P Q : AtomSep.SepProp) [ElimBupd Q] : ElimBupd (P -∗ Q) :=
  instElimBupdSepImp (Prop_ := AtomSep.SepProp) P Q

instance instElimBupdSepForallT {Prop_ : Type} [L : IpmLogic Prop_] {α : Type}
    (Φ : α → Prop_) [∀ x, ElimBupd (Φ x)] :
    ElimBupd (L.sepForallT Φ) where
  elim_bupd := by
    apply L.sepForallT_intro; intro x
    exact L.entails_trans (L.bupd_mono (L.sepForallT_elim Φ x)) ElimBupd.elim_bupd

instance instElimBupdSepForall {α : Sort _} (Φ : α → AtomSep.SepProp) [∀ x, ElimBupd (Φ x)] :
    ElimBupd (∀ₛ x, Φ x) where
  elim_bupd := by
    apply sepForall_intro; intro x
    exact Entails.trans (bupd_mono (sepForall_elim Φ x))
      (ElimBupd.elim_bupd (Prop_ := AtomSep.SepProp) (Q := Φ x))

instance instElimUninitExecAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    ElimUninit (ExecAt onExit pc) where
  elim_uninit addr len _ h := ExecAt.materialize_uninit addr len h

instance instElimUninitSepImp {Prop_ : Type} [L : IpmLogic Prop_] (A Q : Prop_) [ElimUninit Q] :
    ElimUninit (L.sepImp A Q) where
  elim_uninit addr len P h := by
    apply L.sepImp_intro
    rw [L.sepConj_assoc]
    refine ElimUninit.elim_uninit addr len (L.sepConj P A) fun bs hbs => ?_
    rw [← L.sepConj_assoc]
    exact L.sepImp_elim (h bs hbs)

instance instElimUninitSepImpAtomSep (A Q : AtomSep.SepProp) [ElimUninit Q] : ElimUninit (A -∗ Q) :=
  instElimUninitSepImp (Prop_ := AtomSep.SepProp) A Q

/-- Open Rocq-IPM-style modality elimination class: a spatial hypothesis `P` can be eliminated
    into `P'` when proving goal `Q`. Unifies `|==>` updates (`ElimBupd`) and domain-specific
    modalities such as `ptsToUninit` materialization (`ElimUninit`) without bespoke tactics. -/
class ElimModal {Prop_ : Type} [L : IpmLogic Prop_]
    (P : Prop_) (P' : outParam Prop_) (Q : Prop_) : Prop where
  elim_modal : ∀ {R : Prop_}, L.Entails (L.sepConj P' R) Q → L.Entails (L.sepConj P R) Q

instance instElimModalBupd {Prop_ : Type} [L : IpmLogic Prop_] (P Q : Prop_) [ElimBupd Q] :
    ElimModal (L.bupd P) P Q where
  elim_modal {R} h :=
    L.entails_trans (IpmLogic.bupd_frame_r P R) (L.entails_trans (L.bupd_mono h) ElimBupd.elim_bupd)

instance instElimModalBupdAtomSep (P Q : AtomSep.SepProp) [ElimBupd Q] :
    ElimModal (|==> P) P Q :=
  instElimModalBupd (Prop_ := AtomSep.SepProp) P Q

/-- Open Rocq-IPM-style hypothesis combination class: `P1 ∗ P2` combines into `Q`.
    Defaults to `L.sepConj P1 P2` at low priority; domain libraries (e.g., `ProofLib.IPM.Memory`)
    register instances to merge adjacent `ptsToUninit` or `ptsTo` slices automatically. -/
class CombineSepAs {Prop_ : Type} [L : IpmLogic Prop_]
    (P1 P2 : Prop_) (Q : outParam Prop_) : Prop where
  combine_sep_as : L.Entails (L.sepConj P1 P2) Q

instance (priority := low - 1) instCombineSepAsDefault {Prop_ : Type} [L : IpmLogic Prop_]
    (P1 P2 : Prop_) : CombineSepAs P1 P2 (L.sepConj P1 P2) where
  combine_sep_as := L.entails_refl _

instance (priority := low) instCombineSepAsDefaultAtomSep (P1 P2 : AtomSep.SepProp) :
    CombineSepAs P1 P2 (P1 ∗ P2) where
  combine_sep_as := Entails.rfl

/-- First-class `AtomSep.SepProp`-valued machine weakest precondition equivalent to `AtomSep.Reaches`. -/
@[expose] def WpAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (post : BitVec 64 → AtomSep.SepProp) : AtomSep.SepProp :=
  (∀ₛ pc', post pc' -∗ ExecAt onExit pc') -∗ ExecAt onExit pc

instance instElimBupdWpAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (post : BitVec 64 → AtomSep.SepProp) : ElimBupd (WpAt onExit pc post) := by
  unfold WpAt; infer_instance

instance instElimUninitWpAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (post : BitVec 64 → AtomSep.SepProp) : ElimUninit (WpAt onExit pc post) := by
  unfold WpAt; infer_instance

/-- Exact equivalence between `AtomSep.Reaches` and `P ⊢ WpAt onExit pc post`. -/
theorem reaches_iff_wpAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : AtomSep.SepProp} {post : BitVec 64 → AtomSep.SepProp} :
    Reaches onExit pc P post ↔ (P ⊢ WpAt onExit pc post) := by
  rw [Reaches.iff_execAt]
  constructor
  · intro h; exact sepImp_intro h
  · intro h; exact sepImp_elim h

theorem reaches_of_wpAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : AtomSep.SepProp} {post : BitVec 64 → AtomSep.SepProp}
    (h : P ⊢ WpAt onExit pc post) : Reaches onExit pc P post :=
  reaches_iff_wpAt.mpr h

theorem wpAt_of_reaches {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : AtomSep.SepProp} {post : BitVec 64 → AtomSep.SepProp}
    (h : Reaches onExit pc P post) : P ⊢ WpAt onExit pc post :=
  reaches_iff_wpAt.mp h

theorem wpAt_mono {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {post1 post2 : BitVec 64 → AtomSep.SepProp}
    (hpost : ∀ pc', post1 pc' ⊢ post2 pc') :
    WpAt onExit pc post1 ⊢ WpAt onExit pc post2 := by
  unfold WpAt
  refine sepImp_mono ?_ Entails.rfl
  apply sepForall_intro; intro pc'
  exact Entails.trans (sepForall_elim _ pc') (sepImp_mono (hpost pc') Entails.rfl)

theorem wpAt_wand {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {post1 post2 : BitVec 64 → AtomSep.SepProp} :
    (WpAt onExit pc post1 ∗ (∀ₛ pc', post1 pc' -∗ post2 pc')) ⊢ WpAt onExit pc post2 := by
  unfold WpAt
  apply sepImp_intro
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ ?_) (sepImp_mp _ _)
  apply sepForall_intro; intro pc'
  apply sepImp_intro
  rw [sepConj_assoc, sepConj_comm (∀ₛ pc', post2 pc' -∗ ExecAt onExit pc') _, ← sepConj_assoc]
  refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc')) (sepImp_mp _ _))) ?_
  rw [sepConj_comm]
  exact Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc')) (sepImp_mp _ _)

theorem wpAt_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {post : BitVec 64 → AtomSep.SepProp} (R : AtomSep.SepProp) :
    (WpAt onExit pc post ∗ R) ⊢ WpAt onExit pc (fun pc' => post pc' ∗ R) := by
  refine Entails.trans (sepConj_mono_right _ ?_) wpAt_wand
  apply sepForall_intro; intro pc'
  apply sepImp_intro
  rw [sepConj_comm]
  exact Entails.rfl

theorem wpAt_bind {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {post1 post2 : BitVec 64 → AtomSep.SepProp} :
    (WpAt onExit pc post1 ∗ (∀ₛ pc', post1 pc' -∗ WpAt onExit pc' post2)) ⊢
      WpAt onExit pc post2 := by
  unfold WpAt
  apply sepImp_intro
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ ?_) (sepImp_mp _ _)
  apply sepForall_intro; intro pc'
  apply sepImp_intro
  rw [sepConj_assoc, sepConj_comm (∀ₛ pc', post2 pc' -∗ ExecAt onExit pc') _, ← sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_left _
      (Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc')) (sepImp_mp _ _))) ?_
  exact sepImp_mp _ _

theorem wpAt_refl {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (post : BitVec 64 → AtomSep.SepProp) :
    post pc ⊢ WpAt onExit pc post :=
  wpAt_of_reaches (Reaches.refl_post onExit pc post)

/-! ## 2. Balanced Named Hypothesis Environment (`Env`) -/

/-- Named balanced binary tree of separation-logic hypotheses over any proposition carrier `Prop_`. -/
inductive Env (Prop_ : Type) where
  | empty
  | leaf (name : String) (P : Prop_)
  | node (l r : Env Prop_)

/-- Interpretation of an `Env Prop_` as a balanced separating conjunction. -/
@[expose] def Env.interp {Prop_ : Type} [L : IpmLogic Prop_] : Env Prop_ → Prop_
  | .empty => L.emp
  | .leaf _ P => P
  | .node l r => L.sepConj l.interp r.interp

/-- Smart constructor avoiding redundant `.empty` children. -/
@[expose] def Env.mkNode {Prop_ : Type} (l r : Env Prop_) : Env Prop_ :=
  match l, r with
  | .empty, r => r
  | l, .empty => l
  | l, r => .node l r

section EnvLaws

variable {Prop_ : Type} [L : IpmLogic Prop_]

theorem Env.interp_mkNode (l r : Env Prop_) :
    (Env.mkNode l r).interp = L.sepConj l.interp r.interp := by
  cases l <;> cases r <;> simp [Env.mkNode, Env.interp, L.emp_sepConj, IpmLogic.sepConj_emp]

/-- `O(1)` leaf extraction to front. -/
theorem Env.pull_leaf (name : String) (P : Prop_) :
    (Env.leaf name P).interp = L.sepConj P (Env.empty : Env Prop_).interp := by
  simp [Env.interp, IpmLogic.sepConj_emp]

/-- `O(1)` step pulling an extracted atom up through a left child. -/
theorem Env.pull_node_left {l l' r : Env Prop_} {P : Prop_}
    (h : l.interp = L.sepConj P l'.interp) :
    (Env.node l r).interp = L.sepConj P (Env.node l' r).interp := by
  simp only [Env.interp, h, L.sepConj_assoc]

/-- `O(1)` step pulling an extracted atom up through a left child when `l'` is `.empty`. -/
theorem Env.pull_node_left_empty {l r : Env Prop_} {P : Prop_}
    (h : l.interp = L.sepConj P (Env.empty : Env Prop_).interp) :
    (Env.node l r).interp = L.sepConj P r.interp := by
  simp only [Env.interp, IpmLogic.sepConj_emp] at h ⊢
  rw [h]

/-- `O(1)` step pulling an extracted atom up through a right child. -/
theorem Env.pull_node_right {l r r' : Env Prop_} {P : Prop_}
    (h : r.interp = L.sepConj P r'.interp) :
    (Env.node l r).interp = L.sepConj P (Env.node l r').interp := by
  simp only [Env.interp, h, IpmLogic.sepConj_left_comm]

/-- `O(1)` step pulling an extracted atom up through a right child when `r'` is `.empty`. -/
theorem Env.pull_node_right_empty {l r : Env Prop_} {P : Prop_}
    (h : r.interp = L.sepConj P (Env.empty : Env Prop_).interp) :
    (Env.node l r).interp = L.sepConj P l.interp := by
  simp only [Env.interp, IpmLogic.sepConj_emp] at h ⊢
  rw [h, L.sepConj_comm]

/-- Duplicate a persistent hypothesis from `□ e.interp` given an extraction equality `e.interp = P ∗ e'.interp`. -/
theorem Env.pers_dup_of_pull {e e' : Env Prop_} {P : Prop_}
    (h : e.interp = L.sepConj P e'.interp) :
    L.Entails (L.pers e.interp) (L.sepConj (L.pers P) (L.pers e.interp)) := by
  refine L.entails_trans (IpmLogic.entails_of_eq (L.pers_dup_box e.interp)) ?_
  refine IpmLogic.sepConj_mono_left _ ?_
  rw [h, L.pers_sepConj]
  exact L.sepConj_elim_left _ _

/-- Partition lemmas (`e.interp = l.interp ∗ r.interp`) for `iSplitL` / `iSplitR`. -/
theorem Env.split_empty :
    (Env.empty : Env Prop_).interp = L.sepConj (Env.empty : Env Prop_).interp (Env.empty : Env Prop_).interp := by
  simp [Env.interp, L.emp_sepConj]

theorem Env.split_leaf_left (n : String) (P : Prop_) :
    (Env.leaf n P).interp = L.sepConj (Env.leaf n P).interp (Env.empty : Env Prop_).interp := by
  simp [Env.interp, IpmLogic.sepConj_emp]

theorem Env.split_leaf_right (n : String) (P : Prop_) :
    (Env.leaf n P).interp = L.sepConj (Env.empty : Env Prop_).interp (Env.leaf n P).interp := by
  simp [Env.interp, L.emp_sepConj]

theorem Env.split_node {l l1 l2 r r1 r2 : Env Prop_}
    (hl : l.interp = L.sepConj l1.interp l2.interp)
    (hr : r.interp = L.sepConj r1.interp r2.interp) :
    (Env.node l r).interp = L.sepConj (Env.mkNode l1 r1).interp (Env.mkNode l2 r2).interp := by
  simp only [Env.interp, Env.interp_mkNode, hl, hr]
  rw [L.sepConj_assoc, ← L.sepConj_assoc l2.interp r1.interp r2.interp,
      L.sepConj_comm l2.interp r1.interp, L.sepConj_assoc r1.interp l2.interp r2.interp,
      ← L.sepConj_assoc]

/-- Push a new leaf onto an `Env` cleanly without leaving `.empty` wrappers. -/
theorem Env.push_empty (name : String) (P : Prop_) :
    L.sepConj P (Env.empty : Env Prop_).interp = (Env.leaf name P).interp := by
  simp [Env.interp, IpmLogic.sepConj_emp]

theorem Env.push_nonempty (e : Env Prop_) (name : String) (P : Prop_) :
    L.sepConj P e.interp = (Env.node e (.leaf name P)).interp := by
  simp [Env.interp, L.sepConj_comm]

theorem Env.push_mkNode (e : Env Prop_) (name : String) (P : Prop_) :
    L.sepConj P e.interp = (Env.mkNode e (.leaf name P)).interp := by
  rw [Env.interp_mkNode, Env.interp, L.sepConj_comm]

end EnvLaws

/-! ## 3. IPM Proof State (`EnvsEntails`) & Core Rules -/

/-- IPM proof-mode judgment: persistent context `Δp` and spatial context `Δs` entail `Q`. -/
@[expose] def EnvsEntails {Prop_ : Type} [L : IpmLogic Prop_]
    (Δp Δs : Env Prop_) (Q : Prop_) : Prop :=
  L.Entails (L.sepConj (L.pers Δp.interp) Δs.interp) Q

namespace EnvsEntails

section GenericRules

variable {Prop_ : Type} [L : IpmLogic Prop_]

/-! ### Entering and Exiting IPM -/

theorem start_entails {P Q : Prop_} (name : String)
    (h : EnvsEntails .empty (.leaf name P) Q) : L.Entails P Q := by
  unfold EnvsEntails at h
  simpa [Env.interp, L.pers_emp, L.emp_sepConj] using h

theorem start_entails_emp {Q : Prop_}
    (h : EnvsEntails .empty .empty Q) : L.Entails L.emp Q := by
  unfold EnvsEntails at h
  simpa [Env.interp, L.pers_emp, L.emp_sepConj] using h

theorem stop {Δp Δs : Env Prop_} {Q : Prop_}
    (h : L.Entails (L.sepConj (L.pers Δp.interp) Δs.interp) Q) : EnvsEntails Δp Δs Q := h

theorem conseq_goal {Δp Δs : Env Prop_} {Q Q' : Prop_}
    (hgoal : L.Entails Q' Q) (h : EnvsEntails Δp Δs Q') : EnvsEntails Δp Δs Q :=
  L.entails_trans h hgoal

theorem conseq_goal_eq {Δp Δs : Env Prop_} {Q Q' : Prop_}
    (hgoal : Q = Q') (h : EnvsEntails Δp Δs Q') : EnvsEntails Δp Δs Q :=
  hgoal ▸ h

/-! ### Goal Introduction Rules -/

theorem emp_intro {Δp Δs : Env Prop_} : EnvsEntails Δp Δs L.emp :=
  IpmLogic.affine_elim _

theorem pure_intro {Δp Δs : Env Prop_} {φ : Prop} (h : φ) : EnvsEntails Δp Δs (L.pure φ) :=
  L.pure_intro h

/-- Universe-polymorphic generic `∀ₛ`-introduction over any `IpmLogic` carrier. -/
theorem forall_introG {α : Sort _} (fa : (α → Prop_) → Prop_)
    (hfa : ∀ {P : Prop_} {Φ : α → Prop_}, (∀ x, L.Entails P (Φ x)) → L.Entails P (fa Φ))
    {Δp Δs : Env Prop_} {Φ : α → Prop_}
    (h : ∀ x, EnvsEntails Δp Δs (Φ x)) : EnvsEntails Δp Δs (fa Φ) :=
  hfa h

/-- Universe-polymorphic generic `∃ₛ`-introduction over any `IpmLogic` carrier. -/
theorem exists_introG {α : Sort _} (ex : (α → Prop_) → Prop_)
    (hex : ∀ (Φ : α → Prop_) (x : α), L.Entails (Φ x) (ex Φ))
    {Δp Δs : Env Prop_} {Φ : α → Prop_} (x : α)
    (h : EnvsEntails Δp Δs (Φ x)) : EnvsEntails Δp Δs (ex Φ) :=
  L.entails_trans h (hex Φ x)

theorem wand_intro_spatial (name : String) {Δp Δs : Env Prop_} {P Q : Prop_}
    (h : EnvsEntails Δp (Env.mkNode Δs (.leaf name P)) Q) :
    EnvsEntails Δp Δs (L.sepImp P Q) := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  apply L.sepImp_intro
  rw [L.sepConj_assoc]
  exact h

theorem wand_intro_persG (name : String) {Δp Δs : Env Prop_} {P Q : Prop_}
    (hp : L.Persistent P)
    (h : EnvsEntails (Env.mkNode Δp (.leaf name P)) Δs Q) :
    EnvsEntails Δp Δs (L.sepImp P Q) := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  apply L.sepImp_intro
  rw [IpmLogic.sepConj_right_comm, ← L.pers_eq_self P hp, ← L.pers_sepConj]
  exact h

theorem wand_intro_box (name : String) {Δp Δs : Env Prop_} {P Q : Prop_}
    (h : EnvsEntails (Env.mkNode Δp (.leaf name P)) Δs Q) :
    EnvsEntails Δp Δs (L.sepImp (L.pers P) Q) := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  apply L.sepImp_intro
  rw [IpmLogic.sepConj_right_comm, ← L.pers_sepConj]
  exact h

theorem wand_intro_pure {Δp Δs : Env Prop_} {φ : Prop} {Q : Prop_}
    (h : φ → EnvsEntails Δp Δs Q) : EnvsEntails Δp Δs (L.sepImp (L.pure φ) Q) := by
  unfold EnvsEntails at h ⊢
  apply L.sepImp_intro
  rw [L.sepConj_comm]
  exact L.pure_sepConj_elim_left h

theorem wand_intro_drop {Δp Δs : Env Prop_} {P Q : Prop_}
    (h : EnvsEntails Δp Δs Q) : EnvsEntails Δp Δs (L.sepImp P Q) := by
  unfold EnvsEntails at h ⊢
  apply L.sepImp_intro
  exact L.entails_trans (L.sepConj_elim_left _ _) h

theorem pers_intro {Δp Δs : Env Prop_} {Q : Prop_}
    (h : EnvsEntails Δp .empty Q) : EnvsEntails Δp Δs (L.pers Q) := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp, IpmLogic.sepConj_emp] at h
  refine L.entails_trans (L.sepConj_elim_left _ _) ?_
  rw [← L.pers_idem Δp.interp]
  exact L.pers_mono h

theorem bupd_intro {Δp Δs : Env Prop_} {Q : Prop_}
    (h : EnvsEntails Δp Δs Q) : EnvsEntails Δp Δs (L.bupd Q) :=
  L.entails_trans h (L.bupd_intro Q)

theorem sepAnd_intro {Δp Δs : Env Prop_} {Q1 Q2 : Prop_}
    (h1 : EnvsEntails Δp Δs Q1) (h2 : EnvsEntails Δp Δs Q2) :
    EnvsEntails Δp Δs (L.sepAnd Q1 Q2) :=
  L.sepAnd_intro h1 h2

theorem sepOr_intro_left {Δp Δs : Env Prop_} {Q1 Q2 : Prop_}
    (h : EnvsEntails Δp Δs Q1) : EnvsEntails Δp Δs (L.sepOr Q1 Q2) :=
  L.entails_trans h (L.sepOr_intro_left Q1 Q2)

theorem sepOr_intro_right {Δp Δs : Env Prop_} {Q1 Q2 : Prop_}
    (h : EnvsEntails Δp Δs Q2) : EnvsEntails Δp Δs (L.sepOr Q1 Q2) :=
  L.entails_trans h (L.sepOr_intro_right Q1 Q2)

theorem sepConj_intro {Δp Δs Δs1 Δs2 : Env Prop_} {Q1 Q2 : Prop_}
    (hsplit : Δs.interp = L.sepConj Δs1.interp Δs2.interp)
    (h1 : EnvsEntails Δp Δs1 Q1) (h2 : EnvsEntails Δp Δs2 Q2) :
    EnvsEntails Δp Δs (L.sepConj Q1 Q2) := by
  unfold EnvsEntails at h1 h2 ⊢
  rw [hsplit, L.pers_dup_box Δp.interp]
  have hrearr :
      L.sepConj (L.sepConj (L.pers Δp.interp) (L.pers Δp.interp)) (L.sepConj Δs1.interp Δs2.interp) =
        L.sepConj (L.sepConj (L.pers Δp.interp) Δs1.interp) (L.sepConj (L.pers Δp.interp) Δs2.interp) := by
    rw [L.sepConj_assoc, IpmLogic.sepConj_left_comm (L.pers Δp.interp) Δs1.interp Δs2.interp,
        ← L.sepConj_assoc]
  rw [hrearr]
  exact L.sepConj_mono h1 h2

theorem pure_sepConj_intro {Δp Δs : Env Prop_} {φ : Prop} {Q : Prop_}
    (hφ : φ) (hQ : EnvsEntails Δp Δs Q) : EnvsEntails Δp Δs (L.sepConj (L.pure φ) Q) :=
  L.entails_trans hQ (L.pure_sepConj_intro_left hφ (L.entails_refl _))

theorem sepConj_pure_intro {Δp Δs : Env Prop_} {P : Prop_} {φ : Prop}
    (hP : EnvsEntails Δp Δs P) (hφ : φ) : EnvsEntails Δp Δs (L.sepConj P (L.pure φ)) := by
  rw [L.sepConj_comm]
  exact pure_sepConj_intro hφ hP

/-- `O(1)` split sending `Env.empty` to the left subgoal and all of `Δs` to the right subgoal
    (used by `iSplit` when the left conjunct is persistent). -/
theorem sepConj_intro_left_empty {Δp Δs : Env Prop_} {Q1 Q2 : Prop_}
    (h1 : EnvsEntails Δp .empty Q1) (h2 : EnvsEntails Δp Δs Q2) :
    EnvsEntails Δp Δs (L.sepConj Q1 Q2) :=
  sepConj_intro (by simp [Env.interp, L.emp_sepConj]) h1 h2

/-- `O(1)` split sending all of `Δs` to the left subgoal and `Env.empty` to the right subgoal
    (used by `iSplit` when the right conjunct is persistent). -/
theorem sepConj_intro_right_empty {Δp Δs : Env Prop_} {Q1 Q2 : Prop_}
    (h1 : EnvsEntails Δp Δs Q1) (h2 : EnvsEntails Δp .empty Q2) :
    EnvsEntails Δp Δs (L.sepConj Q1 Q2) :=
  sepConj_intro (by simp [Env.interp, IpmLogic.sepConj_emp]) h1 h2

/-! ### Spatial Hypothesis Elimination Rules -/

theorem elim_spatial_exact {Δp Δs Δs' : Env Prop_} {P Q : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp) (he : L.Entails P Q) : EnvsEntails Δp Δs Q := by
  unfold EnvsEntails
  rw [hpull]
  exact L.entails_trans (IpmLogic.sepConj_elim_right _ _)
    (L.entails_trans (L.sepConj_elim_left _ _) he)

theorem elim_spatial_clear {Δp Δs Δs' : Env Prop_} {P Q : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp) (h : EnvsEntails Δp Δs' Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [hpull, IpmLogic.sepConj_left_comm]
  exact L.entails_trans (IpmLogic.sepConj_elim_right _ _) h

theorem elim_spatial_emp {Δp Δs Δs' : Env Prop_} {Q : Prop_}
    (hpull : Δs.interp = L.sepConj L.emp Δs'.interp) (h : EnvsEntails Δp Δs' Q) :
    EnvsEntails Δp Δs Q :=
  elim_spatial_clear hpull h

theorem elim_spatial_pure {Δp Δs Δs' : Env Prop_} {φ : Prop} {Q : Prop_}
    (hpull : Δs.interp = L.sepConj (L.pure φ) Δs'.interp) (h : φ → EnvsEntails Δp Δs' Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [hpull, IpmLogic.sepConj_left_comm]
  exact L.pure_sepConj_elim_left h

theorem elim_spatial_sepConj (n1 n2 : String) {Δp Δs Δs' : Env Prop_} {P1 P2 Q : Prop_}
    (hpull : Δs.interp = L.sepConj (L.sepConj P1 P2) Δs'.interp)
    (h : EnvsEntails Δp (Env.mkNode (Env.mkNode Δs' (.leaf n1 P1)) (.leaf n2 P2)) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp_mkNode, Env.interp, Env.interp] at h
  rw [hpull]
  have heq : L.sepConj (L.sepConj P1 P2) Δs'.interp = L.sepConj (L.sepConj Δs'.interp P1) P2 := by
    rw [L.sepConj_comm (L.sepConj P1 P2) Δs'.interp, ← L.sepConj_assoc]
  rw [heq]
  exact h

/-- Universe-polymorphic generic spatial `∃ₛ`-elimination over any `IpmLogic` carrier. -/
theorem elim_spatial_existsG {α : Sort _} (ex : (α → Prop_) → Prop_)
    (hex_elim : ∀ {Φ : α → Prop_} {R : Prop_}, (∀ x, L.Entails (Φ x) R) → L.Entails (ex Φ) R)
    (hex_l : ∀ (Φ : α → Prop_) (R : Prop_), L.sepConj (ex Φ) R = ex (fun x => L.sepConj (Φ x) R))
    (name : String) {Δp Δs Δs' : Env Prop_} {Φ : α → Prop_} {Q : Prop_}
    (hpull : Δs.interp = L.sepConj (ex Φ) Δs'.interp)
    (h : ∀ x, EnvsEntails Δp (Env.mkNode Δs' (.leaf name (Φ x))) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [hpull, hex_l, L.sepConj_comm (L.pers Δp.interp), hex_l]
  refine hex_elim fun x => ?_
  have hx := h x
  rw [Env.interp_mkNode, Env.interp, L.sepConj_comm Δs'.interp (Φ x)] at hx
  rw [L.sepConj_comm (L.sepConj (Φ x) Δs'.interp) (L.pers Δp.interp)]
  exact hx

theorem elim_spatial_or (n1 n2 : String) {Δp Δs Δs' : Env Prop_} {P1 P2 Q : Prop_}
    (hpull : Δs.interp = L.sepConj (L.sepOr P1 P2) Δs'.interp)
    (h1 : EnvsEntails Δp (Env.mkNode Δs' (.leaf n1 P1)) Q)
    (h2 : EnvsEntails Δp (Env.mkNode Δs' (.leaf n2 P2)) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h1 h2 ⊢
  rw [hpull, L.sepOr_sepConj_left, L.sepOr_sepConj_right]
  refine L.sepOr_elim ?_ ?_
  · rw [Env.interp_mkNode, Env.interp, L.sepConj_comm Δs'.interp P1] at h1; exact h1
  · rw [Env.interp_mkNode, Env.interp, L.sepConj_comm Δs'.interp P2] at h2; exact h2

theorem elim_spatial_box (name : String) {Δp Δs Δs' : Env Prop_} {P Q : Prop_}
    (hpull : Δs.interp = L.sepConj (L.pers P) Δs'.interp)
    (h : EnvsEntails (Env.mkNode Δp (.leaf name P)) Δs' Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  rw [hpull, ← L.sepConj_assoc, ← L.pers_sepConj]
  exact h

theorem elim_spatial_persistentG (name : String) {Δp Δs Δs' : Env Prop_} {P Q : Prop_}
    (hp : L.Persistent P)
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (h : EnvsEntails (Env.mkNode Δp (.leaf name P)) Δs' Q) :
    EnvsEntails Δp Δs Q := by
  rw [← L.pers_eq_self P hp] at hpull
  exact elim_spatial_box name hpull h

theorem elim_spatial_entails (name : String) {Δp Δs Δs' : Env Prop_} {P P' Q : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (he : L.Entails P P')
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name P')) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [hpull]
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_left _ he)) ?_
  rw [Env.interp_mkNode, Env.interp, L.sepConj_comm Δs'.interp P'] at h
  exact h

theorem elim_spatial_bupd (name : String) {Δp Δs Δs' : Env Prop_} {P Q : Prop_} [ElimBupd Q]
    (hpull : Δs.interp = L.sepConj (L.bupd P) Δs'.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name P)) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp, L.sepConj_comm Δs'.interp P] at h
  rw [hpull, IpmLogic.sepConj_left_comm]
  refine L.entails_trans (L.bupd_frame_r P _) ?_
  refine L.entails_trans (L.bupd_mono ?_) ElimBupd.elim_bupd
  rw [IpmLogic.sepConj_left_comm]
  exact h

theorem elim_spatial_bupd_entails (name : String) {Δp Δs Δs' : Env Prop_} {P P' Q : Prop_}
    [ElimBupd Q]
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (he : L.Entails P (L.bupd P'))
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name P')) Q) :
    EnvsEntails Δp Δs Q := by
  refine elim_spatial_entails name hpull he ?_
  exact elim_spatial_bupd name (by rw [Env.interp_mkNode, Env.interp, L.sepConj_comm]) h

theorem elim_spatial_uninit (name : String) {Δp Δs Δs' : Env Prop_}
    {addr : BitVec 64} {len : Nat} {Q : Prop_} [ElimUninit Q]
    (hpull : Δs.interp = L.sepConj (L.ptsToUninit addr len) Δs'.interp)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      EnvsEntails Δp (Env.mkNode Δs' (.leaf name (L.ptsTo addr .full bs))) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [hpull, IpmLogic.sepConj_left_comm]
  refine ElimUninit.elim_uninit addr len _ fun bs hbs => ?_
  have h1 := h bs hbs
  rw [Env.interp_mkNode, Env.interp, L.sepConj_comm Δs'.interp _] at h1
  rw [IpmLogic.sepConj_left_comm]
  exact h1

theorem elim_spatial_uninit_with (pts : BitVec 64 → Dfrac → List (BitVec 8) → Prop_)
    (hpts : pts = L.ptsTo) (name : String) {Δp Δs Δs' : Env Prop_}
    {addr : BitVec 64} {len : Nat} {Q : Prop_} [ElimUninit Q]
    (hpull : Δs.interp = L.sepConj (L.ptsToUninit addr len) Δs'.interp)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      EnvsEntails Δp (Env.mkNode Δs' (.leaf name (pts addr .full bs))) Q) :
    EnvsEntails Δp Δs Q := by
  subst hpts
  exact elim_spatial_uninit name hpull h

/-- Universe-polymorphic generic spatial `∀ₛ`-specialization over any `IpmLogic` carrier. -/
theorem elim_spatial_forallG {α : Sort _} (fa : (α → Prop_) → Prop_)
    (hfa_elim : ∀ (Φ : α → Prop_) (x : α), L.Entails (fa Φ) (Φ x))
    (name : String) {Δp Δs Δs' : Env Prop_} {Φ : α → Prop_} {Q : Prop_}
    (hpull : Δs.interp = L.sepConj (fa Φ) Δs'.interp) (x : α)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name (Φ x))) Q) :
    EnvsEntails Δp Δs Q :=
  elim_spatial_entails name hpull (hfa_elim Φ x) h

theorem elim_spatial_and_left (name : String) {Δp Δs Δs' : Env Prop_} {P1 P2 Q : Prop_}
    (hpull : Δs.interp = L.sepConj (L.sepAnd P1 P2) Δs'.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name P1)) Q) :
    EnvsEntails Δp Δs Q :=
  elim_spatial_entails name hpull (L.sepAnd_elim_left P1 P2) h

theorem elim_spatial_and_right (name : String) {Δp Δs Δs' : Env Prop_} {P1 P2 Q : Prop_}
    (hpull : Δs.interp = L.sepConj (L.sepAnd P1 P2) Δs'.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name P2)) Q) :
    EnvsEntails Δp Δs Q :=
  elim_spatial_entails name hpull (L.sepAnd_elim_right P1 P2) h

/-- Combine two spatial hypotheses into one named `P1 ∗ P2` leaf. -/
theorem combine_spatial (name : String) {Δp Δs Δs1 Δs2 : Env Prop_} {P1 P2 Q : Prop_}
    (hpull1 : Δs.interp = L.sepConj P1 Δs1.interp)
    (hpull2 : Δs1.interp = L.sepConj P2 Δs2.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs2 (.leaf name (L.sepConj P1 P2))) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp, L.sepConj_comm Δs2.interp (L.sepConj P1 P2)] at h
  rw [hpull1, hpull2, ← L.sepConj_assoc P1 P2 Δs2.interp]
  exact h

/-! ### Persistent Hypothesis Elimination Rules -/

theorem elim_pers_exact {Δp Δp' Δs : Env Prop_} {P Q : Prop_}
    (hpull : Δp.interp = L.sepConj P Δp'.interp) (he : L.Entails P Q) : EnvsEntails Δp Δs Q := by
  unfold EnvsEntails
  refine L.entails_trans (L.sepConj_elim_left _ _) ?_
  rw [hpull, L.pers_sepConj]
  exact L.entails_trans (L.sepConj_elim_left _ _) (L.entails_trans (L.pers_elim P) he)

theorem elim_pers_exact_box {Δp Δp' Δs : Env Prop_} {P Q : Prop_}
    (hpull : Δp.interp = L.sepConj P Δp'.interp) (he : L.Entails (L.pers P) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails
  refine L.entails_trans (L.sepConj_elim_left _ _) ?_
  rw [hpull, L.pers_sepConj]
  exact L.entails_trans (L.sepConj_elim_left _ _) he

theorem copy_pers_to_spatial (name : String) {Δp Δp' Δs : Env Prop_} {P Q : Prop_}
    (hpull : Δp.interp = L.sepConj P Δp'.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs (.leaf name P)) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (Env.pers_dup_of_pull hpull)) ?_
  rw [L.sepConj_assoc, IpmLogic.sepConj_left_comm (L.pers P) (L.pers Δp.interp) Δs.interp]
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_left _ (L.pers_elim P))) ?_
  rw [Env.interp_mkNode, Env.interp, L.sepConj_comm Δs.interp P] at h
  exact h

theorem copy_pers_entails (name : String) {Δp Δp' Δs : Env Prop_} {P P' Q : Prop_}
    (hpull : Δp.interp = L.sepConj P Δp'.interp) (he : L.Entails P P')
    (h : EnvsEntails (Env.mkNode Δp (.leaf name P')) Δs Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (Env.pers_dup_of_pull hpull)) ?_
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_left _ (L.pers_mono he))) ?_
  rw [L.sepConj_comm (L.pers P') (L.pers Δp.interp), ← L.pers_sepConj]
  exact h

theorem copy_pers_pure {Δp Δp' Δs : Env Prop_} {φ : Prop} {Q : Prop_}
    (hpull : Δp.interp = L.sepConj (L.pure φ) Δp'.interp)
    (h : φ → EnvsEntails Δp Δs Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (Env.pers_dup_of_pull hpull)) ?_
  rw [L.pers_pure, L.sepConj_assoc]
  exact L.pure_sepConj_elim_left h

/-- Universe-polymorphic generic persistent `∀ₛ`-specialization over any `IpmLogic` carrier. -/
theorem copy_pers_forallG {α : Sort _} (fa : (α → Prop_) → Prop_)
    (hfa_elim : ∀ (Φ : α → Prop_) (x : α), L.Entails (fa Φ) (Φ x))
    (name : String) {Δp Δp' Δs : Env Prop_} {Φ : α → Prop_} {Q : Prop_}
    (hpull : Δp.interp = L.sepConj (fa Φ) Δp'.interp) (x : α)
    (h : EnvsEntails (Env.mkNode Δp (.leaf name (Φ x))) Δs Q) :
    EnvsEntails Δp Δs Q :=
  copy_pers_entails name hpull (hfa_elim Φ x) h

theorem elim_pers_clear {Δp Δp' Δs : Env Prop_} {P Q : Prop_}
    (hpull : Δp.interp = L.sepConj P Δp'.interp)
    (h : EnvsEntails Δp' Δs Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [hpull, L.pers_sepConj]
  exact L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_elim_right _ _)) h

/-! ### Deterministic Framing Rules -/

/-- Frame a spatial hypothesis `P` matching the left conjunct of `Q1 ∗ Q2`. -/
theorem frame_spatial_left {Δp Δs Δs' : Env Prop_} {P Q1 Q2 : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (he : L.Entails P Q1)
    (hrest : EnvsEntails Δp Δs' Q2) :
    EnvsEntails Δp Δs (L.sepConj Q1 Q2) := by
  unfold EnvsEntails at hrest ⊢
  rw [hpull, IpmLogic.sepConj_left_comm]
  exact L.sepConj_mono he hrest

/-- Frame a spatial hypothesis `P` matching the right conjunct of `Q1 ∗ Q2`. -/
theorem frame_spatial_right {Δp Δs Δs' : Env Prop_} {P Q1 Q2 : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (he : L.Entails P Q2)
    (hrest : EnvsEntails Δp Δs' Q1) :
    EnvsEntails Δp Δs (L.sepConj Q1 Q2) := by
  rw [L.sepConj_comm]
  exact frame_spatial_left hpull he hrest

/-- Frame a persistent hypothesis `P` matching the left conjunct of `Q1 ∗ Q2` (without removing `P`). -/
theorem frame_pers_left {Δp Δp' Δs : Env Prop_} {P Q1 Q2 : Prop_}
    (hpull : Δp.interp = L.sepConj P Δp'.interp)
    (he : L.Entails P Q1)
    (hrest : EnvsEntails Δp Δs Q2) :
    EnvsEntails Δp Δs (L.sepConj Q1 Q2) := by
  unfold EnvsEntails at hrest ⊢
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (Env.pers_dup_of_pull hpull)) ?_
  rw [L.sepConj_assoc]
  exact L.sepConj_mono (L.entails_trans (L.pers_elim P) he) hrest

/-- Frame a persistent hypothesis `P` matching a boxed left conjunct `□ Q1`. -/
theorem frame_pers_box_left {Δp Δp' Δs : Env Prop_} {P Q1 Q2 : Prop_}
    (hpull : Δp.interp = L.sepConj P Δp'.interp)
    (he : L.Entails P Q1)
    (hrest : EnvsEntails Δp Δs Q2) :
    EnvsEntails Δp Δs (L.sepConj (L.pers Q1) Q2) := by
  unfold EnvsEntails at hrest ⊢
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (Env.pers_dup_of_pull hpull)) ?_
  rw [L.sepConj_assoc]
  exact L.sepConj_mono (L.pers_mono he) hrest

/-- Frame a persistent hypothesis `P` matching the right conjunct of `Q1 ∗ Q2` (without removing `P`). -/
theorem frame_pers_right {Δp Δp' Δs : Env Prop_} {P Q1 Q2 : Prop_}
    (hpull : Δp.interp = L.sepConj P Δp'.interp)
    (he : L.Entails P Q2)
    (hrest : EnvsEntails Δp Δs Q1) :
    EnvsEntails Δp Δs (L.sepConj Q1 Q2) := by
  rw [L.sepConj_comm]
  exact frame_pers_left hpull he hrest

/-- Frame a persistent hypothesis `P` matching a boxed right conjunct `□ Q2`. -/
theorem frame_pers_box_right {Δp Δp' Δs : Env Prop_} {P Q1 Q2 : Prop_}
    (hpull : Δp.interp = L.sepConj P Δp'.interp)
    (he : L.Entails P Q2)
    (hrest : EnvsEntails Δp Δs Q1) :
    EnvsEntails Δp Δs (L.sepConj Q1 (L.pers Q2)) := by
  rw [L.sepConj_comm]
  exact frame_pers_box_left hpull he hrest

/-- Frame a spatial hypothesis `P` directly inside `|==> (Q1 ∗ Q2)`. -/
theorem frame_spatial_bupd_left {Δp Δs Δs' : Env Prop_} {P Q1 Q2 : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (he : L.Entails P (L.bupd Q1))
    (hrest : EnvsEntails Δp Δs' (L.bupd Q2)) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj Q1 Q2)) := by
  unfold EnvsEntails at hrest ⊢
  rw [hpull, IpmLogic.sepConj_left_comm]
  exact L.entails_trans (L.sepConj_mono he hrest) (L.bupd_sepConj Q1 Q2)

/-- Frame a spatial hypothesis `P` directly across a top-level `|==>` when `Q` is `P ∗ Q2` under `|==>`. -/
theorem frame_spatial_into_bupd_left {Δp Δs Δs' : Env Prop_} {P Q1 Q2 : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (he : L.Entails P Q1)
    (hrest : EnvsEntails Δp Δs' (L.bupd Q2)) :
    EnvsEntails Δp Δs (L.bupd (L.sepConj Q1 Q2)) :=
  frame_spatial_bupd_left hpull (L.entails_trans he (L.bupd_intro Q1)) hrest

/-- Rewrite `Q` via `Q1 ∗ (Q2 ∗ Q3) = ...` helpers for deep goal-tree framing. -/
theorem goal_pull_left {Δp Δs : Env Prop_} {A B C : Prop_}
    (h : EnvsEntails Δp Δs (L.sepConj B (L.sepConj A C))) :
    EnvsEntails Δp Δs (L.sepConj A (L.sepConj B C)) := by
  rw [IpmLogic.sepConj_left_comm]; exact h

theorem goal_assoc_r {Δp Δs : Env Prop_} {A B C : Prop_}
    (h : EnvsEntails Δp Δs (L.sepConj A (L.sepConj B C))) :
    EnvsEntails Δp Δs (L.sepConj (L.sepConj A B) C) := by
  rw [L.sepConj_assoc]; exact h

theorem goal_emp_left {Δp Δs : Env Prop_} {Q : Prop_}
    (h : EnvsEntails Δp Δs Q) : EnvsEntails Δp Δs (L.sepConj L.emp Q) := by
  rw [L.emp_sepConj]; exact h

theorem goal_emp_right {Δp Δs : Env Prop_} {Q : Prop_}
    (h : EnvsEntails Δp Δs Q) : EnvsEntails Δp Δs (L.sepConj Q L.emp) := by
  rw [IpmLogic.sepConj_emp]; exact h

theorem goal_comm {Δp Δs : Env Prop_} {A B : Prop_}
    (h : EnvsEntails Δp Δs (L.sepConj B A)) : EnvsEntails Δp Δs (L.sepConj A B) := by
  rw [L.sepConj_comm]; exact h

/-- Order-preserving `∗`-tree pull equalities for deep goal-tree framing without scrambling
    the relative left-to-right order of unframed conjuncts. -/
theorem goal_pull_here_l (A B : Prop_) : L.sepConj A B = L.sepConj A B := rfl

theorem goal_pull_here_r (A B : Prop_) : L.sepConj A B = L.sepConj B A := L.sepConj_comm A B

theorem goal_pull_in_r {A B T R : Prop_} (h : B = L.sepConj T R) :
    L.sepConj A B = L.sepConj T (L.sepConj A R) := by
  rw [h, IpmLogic.sepConj_left_comm]

theorem goal_pull_in_l {A B T R : Prop_} (h : A = L.sepConj T R) :
    L.sepConj A B = L.sepConj T (L.sepConj R B) := by
  rw [h, L.sepConj_assoc]

/-! ### Wand Application & Specialization Rules -/

/-- Uncurry a chained magic wand `(P1 -∗ P2 -∗ Q) ⊢ ((P1 ∗ P2) -∗ Q)`. -/
theorem wand_uncurry (P1 P2 Q : Prop_) :
    L.Entails (L.sepImp P1 (L.sepImp P2 Q)) (L.sepImp (L.sepConj P1 P2) Q) := by
  apply L.sepImp_intro
  rw [← L.sepConj_assoc]
  exact L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp P1 (L.sepImp P2 Q)))
    (IpmLogic.sepImp_mp P2 Q)

/-- Apply a spatial wand `P -∗ Q'` from `Δs` when `Q' ⊢ Q`. -/
theorem apply_spatial_wand {Δp Δs Δs' : Env Prop_} {P Q' Q : Prop_}
    (hpull : Δs.interp = L.sepConj (L.sepImp P Q') Δs'.interp)
    (hq : L.Entails Q' Q)
    (hp : EnvsEntails Δp Δs' P) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at hp ⊢
  rw [hpull, IpmLogic.sepConj_left_comm]
  exact L.entails_trans (IpmLogic.sepConj_mono_right _ hp)
    (L.entails_trans (IpmLogic.sepImp_mp P Q') hq)

/-- Apply a persistent wand `P -∗ Q'` from `Δp` when `Q' ⊢ Q`. -/
theorem apply_pers_wand {Δp Δp' Δs : Env Prop_} {P Q' Q : Prop_}
    (hpull : Δp.interp = L.sepConj (L.sepImp P Q') Δp'.interp)
    (hq : L.Entails Q' Q)
    (hp : EnvsEntails Δp Δs P) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at hp ⊢
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (Env.pers_dup_of_pull hpull)) ?_
  rw [L.sepConj_assoc]
  exact L.entails_trans (L.sepConj_mono (L.pers_elim _) hp)
    (L.entails_trans (IpmLogic.sepImp_mp P Q') hq)

/-- Specialize a spatial wand `P -∗ R` using a partition `Δs' = ΔsArg ∗ ΔsKeep`,
    replacing it with a fresh named leaf `R`. -/
theorem specialize_spatial_wand (name : String) {Δp Δs Δs' ΔsArg ΔsKeep : Env Prop_}
    {P R Q : Prop_}
    (hpull : Δs.interp = L.sepConj (L.sepImp P R) Δs'.interp)
    (hsplit : Δs'.interp = L.sepConj ΔsArg.interp ΔsKeep.interp)
    (harg : EnvsEntails Δp ΔsArg P)
    (hcont : EnvsEntails Δp (Env.mkNode ΔsKeep (.leaf name R)) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at harg hcont ⊢
  rw [Env.interp_mkNode, Env.interp] at hcont
  rw [hpull, hsplit]
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.entails_of_eq (L.pers_dup_box Δp.interp))) ?_
  have h1 : L.sepConj (L.pers Δp.interp) (L.sepConj ΔsArg.interp ΔsKeep.interp) =
      L.sepConj ΔsKeep.interp (L.sepConj (L.pers Δp.interp) ΔsArg.interp) := by
    rw [← L.sepConj_assoc, L.sepConj_comm (L.sepConj (L.pers Δp.interp) ΔsArg.interp) ΔsKeep.interp]
  have hrearr :
      L.sepConj (L.sepConj (L.pers Δp.interp) (L.pers Δp.interp))
        (L.sepConj (L.sepImp P R) (L.sepConj ΔsArg.interp ΔsKeep.interp)) =
      L.sepConj (L.sepConj (L.pers Δp.interp) ΔsKeep.interp)
        (L.sepConj (L.sepImp P R) (L.sepConj (L.pers Δp.interp) ΔsArg.interp)) := by
    rw [L.sepConj_assoc (L.pers Δp.interp),
        IpmLogic.sepConj_left_comm (L.pers Δp.interp) (L.sepImp P R),
        h1,
        IpmLogic.sepConj_left_comm (L.sepImp P R) ΔsKeep.interp,
        ← L.sepConj_assoc]
  rw [hrearr]
  refine L.entails_trans (IpmLogic.sepConj_mono_right _
    (L.entails_trans (IpmLogic.sepConj_mono_right _ harg) (IpmLogic.sepImp_mp P R))) ?_
  rw [L.sepConj_assoc]
  exact hcont

/-- Specialize a persistent wand `P -∗ R` using `ΔsArg`, adding `R` to `ΔsKeep`. -/
theorem specialize_pers_wand (name : String) {Δp Δp' Δs ΔsArg ΔsKeep : Env Prop_}
    {P R Q : Prop_}
    (hpull : Δp.interp = L.sepConj (L.sepImp P R) Δp'.interp)
    (hsplit : Δs.interp = L.sepConj ΔsArg.interp ΔsKeep.interp)
    (harg : EnvsEntails Δp ΔsArg P)
    (hcont : EnvsEntails Δp (Env.mkNode ΔsKeep (.leaf name R)) Q) :
    EnvsEntails Δp Δs Q := by
  refine copy_pers_to_spatial "__tmp_wand" hpull ?_
  refine specialize_spatial_wand name
    (by rw [Env.interp_mkNode, Env.interp, L.sepConj_comm]) hsplit harg hcont

/-- Assert a cut `R` using `Δs1`, adding `R` as a fresh spatial hypothesis `name` alongside `Δs2`. -/
theorem assert_spatial (name : String) {Δp Δs Δs1 Δs2 : Env Prop_} {R Q : Prop_}
    (hsplit : Δs.interp = L.sepConj Δs1.interp Δs2.interp)
    (hR : EnvsEntails Δp Δs1 R)
    (hcont : EnvsEntails Δp (Env.mkNode Δs2 (.leaf name R)) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at hR hcont ⊢
  rw [Env.interp_mkNode, Env.interp] at hcont
  rw [hsplit]
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.entails_of_eq (L.pers_dup_box Δp.interp))) ?_
  have hrearr :
      L.sepConj (L.sepConj (L.pers Δp.interp) (L.pers Δp.interp)) (L.sepConj Δs1.interp Δs2.interp) =
        L.sepConj (L.sepConj (L.pers Δp.interp) Δs2.interp) (L.sepConj (L.pers Δp.interp) Δs1.interp) := by
    rw [L.sepConj_assoc, ← L.sepConj_assoc (L.pers Δp.interp) Δs1.interp Δs2.interp,
        L.sepConj_comm (L.sepConj (L.pers Δp.interp) Δs1.interp) Δs2.interp, ← L.sepConj_assoc]
  rw [hrearr]
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ hR) ?_
  rw [L.sepConj_assoc]
  exact hcont

/-- Assert a persistent cut `R` (proved from `Δp` alone), adding `R` to `Δp`. -/
theorem assert_pers (name : String) {Δp Δs : Env Prop_} {R Q : Prop_}
    (hR : EnvsEntails Δp .empty R)
    (hcont : EnvsEntails (Env.mkNode Δp (.leaf name R)) Δs Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at hR hcont ⊢
  rw [Env.interp_mkNode, Env.interp] at hcont
  rw [Env.interp, IpmLogic.sepConj_emp] at hR
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.entails_of_eq (L.pers_dup_box Δp.interp))) ?_
  have hbox : L.Entails (L.pers Δp.interp) (L.pers R) := by
    rw [← L.pers_idem Δp.interp]; exact L.pers_mono hR
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_right _ hbox)) ?_
  rw [← L.pers_sepConj]
  exact hcont

/-! ### Generic Focus / Byte-Slice Zipper Helpers (`ptsTo_focus_*G`) -/

/-- Architecture-neutral read-write sub-slice focusing for `iFocus`. -/
theorem ptsTo_focus_wandG {base : BitVec 64} {bs : List (BitVec 8)} {off len endOff : Nat}
    (hend : off + len = endOff) (hbound : off + len ≤ bs.length) :
    L.Entails (L.ptsTo base .full bs)
      (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len))
        (L.sepForallT fun bs' : List (BitVec 8) =>
          L.sepImp (L.pure (bs'.length = len))
            (L.sepImp (L.ptsTo (base + BitVec.ofNat 64 off) .full bs')
              (L.ptsTo base .full (bs.take off ++ bs' ++ bs.drop endOff))))) := by
  subst hend
  refine L.entails_trans (L.assert_pure_left (L.ptsTo_length_le base .full bs)) ?_
  refine L.pure_sepConj_elim_left fun hlen64 => ?_
  have hsplit : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
    have h2 : bs.drop off = (bs.drop off).take len ++ (bs.drop off).drop len :=
      (List.take_append_drop len (bs.drop off)).symm
    rw [List.drop_drop] at h2
    rw [← h2]; exact h1
  have htake_len : (bs.take off).length = off := by simp [List.length_take]; omega
  have hmid_len : ((bs.drop off).take len).length = len := by
    simp [List.length_take, List.length_drop]; omega
  have hdrop_len : (bs.drop (off + len)).length = bs.length - (off + len) := by
    simp [List.length_drop]
  have h1 := L.ptsTo_append (addr := base) (dq := .full)
    (bs1 := bs.take off) (bs2 := (bs.drop off).take len ++ bs.drop (off + len))
    (by simp [htake_len, hmid_len, hdrop_len]; omega)
  have h2 := L.ptsTo_append (addr := base + BitVec.ofNat 64 off) (dq := .full)
    (bs1 := (bs.drop off).take len) (bs2 := bs.drop (off + len))
    (by simp [hmid_len, hdrop_len]; omega)
  rw [htake_len] at h1
  rw [hmid_len] at h2
  have heq : L.ptsTo base .full bs =
      L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len))
        (L.sepConj (L.ptsTo base .full (bs.take off))
          (L.ptsTo (base + BitVec.ofNat 64 off + BitVec.ofNat 64 len) .full (bs.drop (off + len)))) := by
    calc L.ptsTo base .full bs
      _ = L.ptsTo base .full (bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len))) :=
            congrArg (L.ptsTo base .full) hsplit
      _ = L.sepConj (L.ptsTo base .full (bs.take off))
            (L.ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len ++ bs.drop (off + len))) := h1
      _ = L.sepConj (L.ptsTo base .full (bs.take off))
            (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len))
              (L.ptsTo (base + BitVec.ofNat 64 off + BitVec.ofNat 64 len) .full (bs.drop (off + len)))) := by rw [h2]
      _ = _ := by rw [IpmLogic.sepConj_left_comm]
  rw [heq]
  refine IpmLogic.sepConj_mono_right _ ?_
  apply L.sepForallT_intro; intro bs'
  apply L.sepImp_intro; rw [L.sepConj_comm]; refine L.pure_sepConj_elim_left fun hlen' => ?_
  apply L.sepImp_intro
  have h3 := L.ptsTo_append (addr := base) (dq := .full)
    (bs1 := bs.take off) (bs2 := bs' ++ bs.drop (off + len))
    (by simp [htake_len, hlen', hdrop_len]; omega)
  have h4 := L.ptsTo_append (addr := base + BitVec.ofNat 64 off) (dq := .full)
    (bs1 := bs') (bs2 := bs.drop (off + len))
    (by simp [hlen', hdrop_len]; omega)
  rw [htake_len] at h3
  rw [hlen'] at h4
  have hre : L.ptsTo base .full (bs.take off ++ bs' ++ bs.drop (off + len)) =
      L.sepConj
        (L.sepConj (L.ptsTo base .full (bs.take off))
          (L.ptsTo (base + BitVec.ofNat 64 off + BitVec.ofNat 64 len) .full (bs.drop (off + len))))
        (L.ptsTo (base + BitVec.ofNat 64 off) .full bs') := by
    rw [List.append_assoc, h3, h4, L.sepConj_comm (L.ptsTo (base + BitVec.ofNat 64 off) .full bs') _,
        ← L.sepConj_assoc]
  rw [hre]
  exact L.entails_refl _

/-- Offset-0 architecture-neutral read-write sub-slice focusing. -/
theorem ptsTo_focus_zero_wandG {base : BitVec 64} {bs : List (BitVec 8)} {len : Nat}
    (hbound : len ≤ bs.length) :
    L.Entails (L.ptsTo base .full bs)
      (L.sepConj (L.ptsTo base .full (bs.take len))
        (L.sepForallT fun bs' : List (BitVec 8) =>
          L.sepImp (L.pure (bs'.length = len))
            (L.sepImp (L.ptsTo base .full bs')
              (L.ptsTo base .full (bs' ++ bs.drop len))))) := by
  have h := ptsTo_focus_wandG (Prop_ := Prop_) (base := base) (bs := bs) (off := 0) (len := len)
    (endOff := len) (Nat.zero_add len) (by simpa using hbound)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    List.drop_zero, List.take_zero, List.nil_append] using h

/-- Architecture-neutral read-only / polymorphic-`Dfrac` sub-slice focusing for `iFocusRo`. -/
theorem ptsTo_focus_ro_wandG {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off len : Nat} (hbound : off + len ≤ bs.length) :
    L.Entails (L.ptsTo base dq bs)
      (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len))
        (L.sepImp (L.ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len))
          (L.ptsTo base dq bs))) := by
  refine L.entails_trans (L.assert_pure_left (L.ptsTo_length_le base dq bs)) ?_
  refine L.pure_sepConj_elim_left fun hlen64 => ?_
  have hsplit : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
    have h2 : bs.drop off = (bs.drop off).take len ++ (bs.drop off).drop len :=
      (List.take_append_drop len (bs.drop off)).symm
    rw [List.drop_drop] at h2
    rw [← h2]; exact h1
  have htake_len : (bs.take off).length = off := by simp [List.length_take]; omega
  have hmid_len : ((bs.drop off).take len).length = len := by
    simp [List.length_take, List.length_drop]; omega
  have hdrop_len : (bs.drop (off + len)).length = bs.length - (off + len) := by
    simp [List.length_drop]
  have h1 := L.ptsTo_append (addr := base) (dq := dq)
    (bs1 := bs.take off) (bs2 := (bs.drop off).take len ++ bs.drop (off + len))
    (by simp [htake_len, hmid_len, hdrop_len]; omega)
  have h2 := L.ptsTo_append (addr := base + BitVec.ofNat 64 off) (dq := dq)
    (bs1 := (bs.drop off).take len) (bs2 := bs.drop (off + len))
    (by simp [hmid_len, hdrop_len]; omega)
  rw [htake_len] at h1
  rw [hmid_len] at h2
  have heq : L.ptsTo base dq bs =
      L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len))
        (L.sepConj (L.ptsTo base dq (bs.take off))
          (L.ptsTo (base + BitVec.ofNat 64 off + BitVec.ofNat 64 len) dq (bs.drop (off + len)))) := by
    calc L.ptsTo base dq bs
      _ = L.ptsTo base dq (bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len))) :=
            congrArg (L.ptsTo base dq) hsplit
      _ = L.sepConj (L.ptsTo base dq (bs.take off))
            (L.ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len ++ bs.drop (off + len))) := h1
      _ = L.sepConj (L.ptsTo base dq (bs.take off))
            (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len))
              (L.ptsTo (base + BitVec.ofNat 64 off + BitVec.ofNat 64 len) dq (bs.drop (off + len)))) := by rw [h2]
      _ = _ := by rw [IpmLogic.sepConj_left_comm]
  rw [heq]
  refine IpmLogic.sepConj_mono_right _ ?_
  apply L.sepImp_intro
  rw [L.sepConj_comm]
  exact L.entails_refl _

/-- Offset-0 architecture-neutral read-only sub-slice focusing. -/
theorem ptsTo_focus_ro_zero_wandG {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {len : Nat} (hbound : len ≤ bs.length) :
    L.Entails (L.ptsTo base dq bs)
      (L.sepConj (L.ptsTo base dq (bs.take len))
        (L.sepImp (L.ptsTo base dq (bs.take len)) (L.ptsTo base dq bs))) := by
  have h := ptsTo_focus_ro_wandG (Prop_ := Prop_) (base := base) (dq := dq) (bs := bs) (off := 0)
    (len := len) (by simpa using hbound)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, List.drop_zero] using h

/-- Architecture-neutral persistent/read-only sub-slice projection. -/
theorem ptsTo_focus_ro_persG {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off len : Nat} (hbound : off + len ≤ bs.length) :
    L.Entails (L.ptsTo base dq bs) (L.ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len)) :=
  L.entails_trans (ptsTo_focus_ro_wandG hbound) (L.sepConj_elim_left _ _)

/-- Offset-0 architecture-neutral persistent/read-only sub-slice projection. -/
theorem ptsTo_focus_ro_zero_persG {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {len : Nat} (hbound : len ≤ bs.length) :
    L.Entails (L.ptsTo base dq bs) (L.ptsTo base dq (bs.take len)) :=
  L.entails_trans (ptsTo_focus_ro_zero_wandG hbound) (L.sepConj_elim_left _ _)

/-- Architecture-neutral single-byte read-only focusing exposing `[bs[off]]` directly. -/
theorem ptsTo_focus_byte_roG {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} (hlt : off < bs.length) :
    L.Entails (L.ptsTo base dq bs)
      (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) dq [bs[off]])
        (L.sepImp (L.ptsTo (base + BitVec.ofNat 64 off) dq [bs[off]]) (L.ptsTo base dq bs))) := by
  have htake : (bs.drop off).take 1 = [bs[off]] := by
    have hcons : bs.drop off = bs[off] :: bs.drop (off + 1) := List.drop_eq_getElem_cons hlt
    rw [hcons]; rfl
  have h := ptsTo_focus_ro_wandG (Prop_ := Prop_) (base := base) (dq := dq) (bs := bs) (off := off)
    (len := 1) (by omega)
  rwa [htake] at h

/-- Architecture-neutral single-byte read-write focusing exposing `[bs[off]]` directly. -/
theorem ptsTo_focus_byte_rwG {base : BitVec 64} {bs : List (BitVec 8)}
    {off : Nat} (hlt : off < bs.length) :
    L.Entails (L.ptsTo base .full bs)
      (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) .full [bs[off]])
        (L.sepForallT fun b : BitVec 8 =>
          L.sepImp (L.ptsTo (base + BitVec.ofNat 64 off) .full [b])
            (L.ptsTo base .full (bs.set off b)))) := by
  have htake : (bs.drop off).take 1 = [bs[off]] := by
    have hcons : bs.drop off = bs[off] :: bs.drop (off + 1) := List.drop_eq_getElem_cons hlt
    rw [hcons]; rfl
  have h := ptsTo_focus_wandG (Prop_ := Prop_) (base := base) (bs := bs) (off := off) (len := 1)
    (endOff := off + 1) rfl (by omega)
  rw [htake] at h
  refine L.entails_trans h (IpmLogic.sepConj_mono_right _ ?_)
  apply L.sepForallT_intro; intro b
  refine L.entails_trans (L.sepForallT_elim _ [b]) ?_
  apply L.sepImp_intro
  refine L.entails_trans (IpmLogic.sepConj_mono_left _
    (L.entails_trans (L.pure_sepConj_intro_left rfl (L.entails_refl _))
      (IpmLogic.sepImp_mp_symm _ _))) ?_
  have hset : bs.take off ++ [b] ++ bs.drop (off + 1) = bs.set off b := by
    simp [List.set_eq_take_append_cons_drop, hlt, List.append_assoc]
  rw [← hset]
  exact IpmLogic.sepImp_mp _ _

/-- Architecture-neutral offset-0 single-byte read-only focusing. -/
theorem ptsTo_focus_byte_ro_zeroG {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlt : 0 < bs.length) :
    L.Entails (L.ptsTo base dq bs)
      (L.sepConj (L.ptsTo base dq [bs[0]])
        (L.sepImp (L.ptsTo base dq [bs[0]]) (L.ptsTo base dq bs))) := by
  have h := ptsTo_focus_byte_roG (Prop_ := Prop_) (base := base) (dq := dq) (bs := bs) (off := 0) hlt
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h

/-- Architecture-neutral offset-0 single-byte read-write focusing. -/
theorem ptsTo_focus_byte_rw_zeroG {base : BitVec 64} {bs : List (BitVec 8)}
    (hlt : 0 < bs.length) :
    L.Entails (L.ptsTo base .full bs)
      (L.sepConj (L.ptsTo base .full [bs[0]])
        (L.sepForallT fun b : BitVec 8 =>
          L.sepImp (L.ptsTo base .full [b]) (L.ptsTo base .full (bs.set 0 b)))) := by
  have h := ptsTo_focus_byte_rwG (Prop_ := Prop_) (base := base) (bs := bs) (off := 0) hlt
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h

/-- Architecture-neutral `ptsTo` cons split. -/
theorem ptsTo_cons_eqG (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8) (rest : List (BitVec 8))
    (hlen : rest.length + 1 ≤ 2 ^ 64) :
    L.ptsTo addr dq (b :: rest) = L.sepConj (L.ptsTo addr dq [b]) (L.ptsTo (addr + 1#64) dq rest) := by
  have h := L.ptsTo_append (addr := addr) (dq := dq) (bs1 := [b]) (bs2 := rest) (by simp; omega)
  simpa only [List.singleton_append, List.length_singleton,
    show BitVec.ofNat 64 1 = 1#64 from rfl] using h

/-- Apply a spatial magic wand `hWand : P -∗ R` to a spatial argument `hArg : P`,
    replacing both with `hOut : R`. -/
theorem elim_spatial_wand_mp (name : String) {Δp Δs Δs1 Δs2 : Env Prop_} {P R Q : Prop_}
    (hpullW : Δs.interp = L.sepConj (L.sepImp P R) Δs1.interp)
    (hpullA : Δs1.interp = L.sepConj P Δs2.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs2 (.leaf name R)) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [hpullW, hpullA]
  rw [Env.interp_mkNode, Env.interp] at h
  refine L.entails_trans ?_ h
  refine IpmLogic.sepConj_mono_right _ ?_
  rw [← L.sepConj_assoc (L.sepImp P R) P Δs2.interp,
      L.sepConj_comm (L.sepConj (L.sepImp P R) P) Δs2.interp]
  exact IpmLogic.sepConj_mono_right _ (IpmLogic.sepImp_mp P R)

/-- Apply a spatial magic wand `hWand : P -∗ R` to a persistent argument `hArg : P`,
    replacing `hWand` with `hOut : R` while keeping `hArg` in `Δp`. -/
theorem elim_spatial_wand_mp_pers (name : String) {Δp Δp' Δs Δs' : Env Prop_} {P R Q : Prop_}
    (hpullW : Δs.interp = L.sepConj (L.sepImp P R) Δs'.interp)
    (hpullA : Δp.interp = L.sepConj P Δp'.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name R)) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [hpullW]
  rw [Env.interp_mkNode, Env.interp] at h
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.entails_of_eq (L.pers_dup_box Δp.interp))) ?_
  have hP : L.Entails (L.pers Δp.interp) P := by
    rw [hpullA, L.pers_sepConj]
    exact L.entails_trans (L.sepConj_elim_left _ _) (L.pers_elim P)
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_right _ hP)) ?_
  rw [L.sepConj_assoc (L.pers Δp.interp) P (L.sepConj (L.sepImp P R) Δs'.interp),
      ← L.sepConj_assoc P (L.sepImp P R) Δs'.interp]
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp_symm P R))) ?_
  rw [L.sepConj_comm R Δs'.interp]
  exact h

/-- Non-consuming pure fact extraction from a spatial hypothesis `h : P` via `he : P ⊢ ⌜φ⌝`. -/
theorem elim_spatial_assert_pure {Δp Δs Δs' : Env Prop_} {P Q : Prop_} {φ : Prop}
    (hpull : Δs.interp = L.sepConj P Δs'.interp) (he : L.Entails P (L.pure φ))
    (h : φ → EnvsEntails Δp Δs Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [hpull]
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_left _ (L.assert_pure_left he))) ?_
  rw [← L.sepConj_assoc, IpmLogic.sepConj_left_comm (L.pers Δp.interp) (L.pure φ) P,
      L.sepConj_assoc (L.pure φ) (L.sepConj (L.pers Δp.interp) P) Δs'.interp]
  refine L.pure_sepConj_elim_left fun hφ => ?_
  have h' := h hφ
  rw [hpull] at h'
  rw [L.sepConj_assoc]
  exact h'

/-- Non-consuming pure fact extraction from a persistent hypothesis `h : P` via `he : P ⊢ ⌜φ⌝`. -/
theorem elim_pers_assert_pure {Δp Δp' Δs : Env Prop_} {P Q : Prop_} {φ : Prop}
    (hpull : Δp.interp = L.sepConj P Δp'.interp) (he : L.Entails P (L.pure φ))
    (h : φ → EnvsEntails Δp Δs Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.entails_of_eq (L.pers_dup_box Δp.interp))) ?_
  have hφ : L.Entails (L.pers Δp.interp) (L.pure φ) := by
    rw [hpull, L.pers_sepConj]
    exact L.entails_trans (L.sepConj_elim_left _ _) (L.entails_trans (L.pers_elim P) he)
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_right _ hφ)) ?_
  rw [L.sepConj_comm (L.pers Δp.interp) (L.pure φ), L.sepConj_assoc]
  exact L.pure_sepConj_elim_left h

/-- Split a separating conjunction `P1 ∗ P2` inside the persistent context `Δp` into two leaves. -/
theorem elim_pers_sepConj (n1 n2 : String) {Δp Δp' Δs : Env Prop_} {P1 P2 Q : Prop_}
    (hpull : Δp.interp = L.sepConj (L.sepConj P1 P2) Δp'.interp)
    (h : EnvsEntails (Env.mkNode (Env.mkNode Δp' (.leaf n1 P1)) (.leaf n2 P2)) Δs Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [hpull]
  rw [Env.interp_mkNode, Env.interp_mkNode, Env.interp, Env.interp] at h
  have hEq : L.sepConj (L.sepConj P1 P2) Δp'.interp = L.sepConj (L.sepConj Δp'.interp P1) P2 := by
    rw [L.sepConj_comm (L.sepConj P1 P2) Δp'.interp, ← L.sepConj_assoc]
  rw [hEq]
  exact h

/-- Drop an `emp` leaf from the persistent context `Δp`. -/
theorem elim_pers_emp {Δp Δp' Δs : Env Prop_} {Q : Prop_}
    (hpull : Δp.interp = L.sepConj L.emp Δp'.interp)
    (h : EnvsEntails Δp' Δs Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [hpull, L.emp_sepConj]
  exact h

/-- Unwrap a redundant `□ P` leaf inside the persistent context `Δp`. -/
theorem elim_pers_box (name : String) {Δp Δp' Δs : Env Prop_} {P Q : Prop_}
    (hpull : Δp.interp = L.sepConj (L.pers P) Δp'.interp)
    (h : EnvsEntails (Env.mkNode Δp' (.leaf name P)) Δs Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [hpull]
  rw [Env.interp_mkNode, Env.interp] at h
  have hEq : L.pers (L.sepConj (L.pers P) Δp'.interp) = L.pers (L.sepConj Δp'.interp P) := by
    rw [L.pers_sepConj, L.pers_idem, L.sepConj_comm, ← L.pers_sepConj]
  rw [hEq]
  exact h

/-- Discharge a leading pure precondition `⌜φ⌝ -∗ R` on a spatial hypothesis using `hφ : φ`. -/
theorem elim_spatial_wand_pure (name : String) {Δp Δs Δs' : Env Prop_} {φ : Prop} {R Q : Prop_}
    (hpull : Δs.interp = L.sepConj (L.sepImp (L.pure φ) R) Δs'.interp) (hφ : φ)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name R)) Q) :
    EnvsEntails Δp Δs Q := by
  have he : L.Entails (L.sepImp (L.pure φ) R) R := by
    rw [← IpmLogic.sepConj_emp (L.sepImp (L.pure φ) R)]
    exact L.entails_trans (IpmLogic.sepConj_mono_right _ (L.pure_intro hφ)) (IpmLogic.sepImp_mp _ _)
  exact elim_spatial_entails name hpull he h

/-- Discharge a leading pure precondition `⌜φ⌝ -∗ R` on a persistent hypothesis using `hφ : φ`. -/
theorem copy_pers_wand_pure (name : String) {Δp Δp' Δs : Env Prop_} {φ : Prop} {R Q : Prop_}
    (hpull : Δp.interp = L.sepConj (L.sepImp (L.pure φ) R) Δp'.interp) (hφ : φ)
    (h : EnvsEntails (Env.mkNode Δp (.leaf name R)) Δs Q) :
    EnvsEntails Δp Δs Q := by
  have he : L.Entails (L.sepImp (L.pure φ) R) R := by
    rw [← IpmLogic.sepConj_emp (L.sepImp (L.pure φ) R)]
    exact L.entails_trans (IpmLogic.sepConj_mono_right _ (L.pure_intro hφ)) (IpmLogic.sepImp_mp _ _)
  exact copy_pers_entails name hpull he h

end GenericRules

/-! ### `AtomSep.SepProp` Specializations (Zero-Friction Backwards Compatibility) -/

theorem start_reaches {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : AtomSep.SepProp} {post : BitVec 64 → AtomSep.SepProp} (name : String)
    (h : EnvsEntails .empty (.leaf name P) (WpAt onExit pc post)) :
    Reaches onExit pc P post :=
  reaches_of_wpAt (start_entails name h)

theorem forall_intro {α : Sort _} {Δp Δs : Env AtomSep.SepProp} {Φ : α → AtomSep.SepProp}
    (h : ∀ x, EnvsEntails Δp Δs (Φ x)) : EnvsEntails Δp Δs (∀ₛ x, Φ x) :=
  forall_introG AtomSep.sepForall (fun h' => AtomSep.sepForall_intro h') h

theorem exists_intro {α : Sort _} {Δp Δs : Env AtomSep.SepProp} {Φ : α → AtomSep.SepProp} (x : α)
    (h : EnvsEntails Δp Δs (Φ x)) : EnvsEntails Δp Δs (∃ₛ x, Φ x) :=
  exists_introG AtomSep.sepExists AtomSep.sepExists_intro x h

theorem wand_intro_pers (name : String) {Δp Δs : Env AtomSep.SepProp} {P Q : AtomSep.SepProp}
    [hp : SepPersistent P]
    (h : EnvsEntails (Env.mkNode Δp (.leaf name P)) Δs Q) :
    EnvsEntails Δp Δs (P -∗ Q) :=
  wand_intro_persG name hp h

theorem elim_spatial_exists {α : Sort _} (name : String) {Δp Δs Δs' : Env AtomSep.SepProp}
    {Φ : α → AtomSep.SepProp} {Q : AtomSep.SepProp}
    (hpull : Δs.interp = (∃ₛ x, Φ x) ∗ Δs'.interp)
    (h : ∀ x, EnvsEntails Δp (Env.mkNode Δs' (.leaf name (Φ x))) Q) :
    EnvsEntails Δp Δs Q :=
  elim_spatial_existsG AtomSep.sepExists (fun h' => AtomSep.sepExists_elim h')
    AtomSep.sepExists_sepConj_left name hpull h

theorem elim_spatial_persistent (name : String) {Δp Δs Δs' : Env AtomSep.SepProp}
    {P Q : AtomSep.SepProp} [hp : SepPersistent P]
    (hpull : Δs.interp = P ∗ Δs'.interp)
    (h : EnvsEntails (Env.mkNode Δp (.leaf name P)) Δs' Q) :
    EnvsEntails Δp Δs Q :=
  elim_spatial_persistentG name hp hpull h

theorem elim_spatial_forall {α : Sort _} (name : String) {Δp Δs Δs' : Env AtomSep.SepProp}
    {Φ : α → AtomSep.SepProp} {Q : AtomSep.SepProp}
    (hpull : Δs.interp = (∀ₛ x, Φ x) ∗ Δs'.interp) (x : α)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name (Φ x))) Q) :
    EnvsEntails Δp Δs Q :=
  elim_spatial_forallG AtomSep.sepForall AtomSep.sepForall_elim name hpull x h

theorem copy_pers_forall {α : Sort _} (name : String) {Δp Δp' Δs : Env AtomSep.SepProp}
    {Φ : α → AtomSep.SepProp} {Q : AtomSep.SepProp}
    (hpull : Δp.interp = (∀ₛ x, Φ x) ∗ Δp'.interp) (x : α)
    (h : EnvsEntails (Env.mkNode Δp (.leaf name (Φ x))) Δs Q) :
    EnvsEntails Δp Δs Q :=
  copy_pers_forallG AtomSep.sepForall AtomSep.sepForall_elim name hpull x h

/-- Focus a sub-slice `[off, off + len)` out of `AtomSep.ptsTo base .full bs`. -/
theorem ptsTo_focus_wand {base : BitVec 64} {bs : List (BitVec 8)} {off len endOff : Nat}
    (hend : off + len = endOff) (hbound : off + len ≤ bs.length) :
    ptsTo base .full bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len) ∗
      (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = len⌝ -∗
        ptsTo (base + BitVec.ofNat 64 off) .full bs' -∗
        ptsTo base .full (bs.take off ++ bs' ++ bs.drop endOff)) :=
  ptsTo_focus_wandG (Prop_ := AtomSep.SepProp) hend hbound

/-- Offset-0 specialized version of `ptsTo_focus_wand`. -/
theorem ptsTo_focus_zero_wand {base : BitVec 64} {bs : List (BitVec 8)} {len : Nat}
    (hbound : len ≤ bs.length) :
    ptsTo base .full bs ⊢
      ptsTo base .full (bs.take len) ∗
      (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = len⌝ -∗
        ptsTo base .full bs' -∗
        ptsTo base .full (bs' ++ bs.drop len)) :=
  ptsTo_focus_zero_wandG (Prop_ := AtomSep.SepProp) hbound

/-- Read-only / polymorphic-`Dfrac` sub-slice focusing for `AtomSep.ptsTo`. -/
theorem ptsTo_focus_ro_wand {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off len : Nat} (hbound : off + len ≤ bs.length) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
      (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) -∗ ptsTo base dq bs) :=
  ptsTo_focus_ro_wandG (Prop_ := AtomSep.SepProp) hbound

/-- Offset-0 specialized read-only slice focusing for `AtomSep.ptsTo`. -/
theorem ptsTo_focus_ro_zero_wand {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {len : Nat} (hbound : len ≤ bs.length) :
    ptsTo base dq bs ⊢
      ptsTo base dq (bs.take len) ∗
      (ptsTo base dq (bs.take len) -∗ ptsTo base dq bs) :=
  ptsTo_focus_ro_zero_wandG (Prop_ := AtomSep.SepProp) hbound

/-- Single-byte read-only focusing exposing `[bs[off]]` directly. -/
theorem ptsTo_focus_byte_ro {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} (hlt : off < bs.length) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) dq [bs[off]] ∗
      (ptsTo (base + BitVec.ofNat 64 off) dq [bs[off]] -∗ ptsTo base dq bs) :=
  ptsTo_focus_byte_roG (Prop_ := AtomSep.SepProp) hlt

/-- Single-byte read-write focusing exposing `[bs[off]]` directly and restoring `bs.set off b`. -/
theorem ptsTo_focus_byte_rw {base : BitVec 64} {bs : List (BitVec 8)}
    {off : Nat} (hlt : off < bs.length) :
    ptsTo base .full bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full [bs[off]] ∗
      (∀ₛ b : BitVec 8,
        ptsTo (base + BitVec.ofNat 64 off) .full [b] -∗
        ptsTo base .full (bs.set off b)) :=
  ptsTo_focus_byte_rwG (Prop_ := AtomSep.SepProp) hlt

/-- Offset-0 single-byte read-only focusing exposing `[bs[0]]` directly at `base`. -/
theorem ptsTo_focus_byte_ro_zero {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlt : 0 < bs.length) :
    ptsTo base dq bs ⊢
      ptsTo base dq [bs[0]] ∗ (ptsTo base dq [bs[0]] -∗ ptsTo base dq bs) :=
  ptsTo_focus_byte_ro_zeroG (Prop_ := AtomSep.SepProp) hlt

/-- Offset-0 single-byte read-write focusing exposing `[bs[0]]` directly at `base`. -/
theorem ptsTo_focus_byte_rw_zero {base : BitVec 64} {bs : List (BitVec 8)}
    (hlt : 0 < bs.length) :
    ptsTo base .full bs ⊢
      ptsTo base .full [bs[0]] ∗
      (∀ₛ b : BitVec 8, ptsTo base .full [b] -∗ ptsTo base .full (bs.set 0 b)) :=
  ptsTo_focus_byte_rw_zeroG (Prop_ := AtomSep.SepProp) hlt

/-- Split a non-empty `AtomSep.ptsTo addr dq (b :: rest)` into its head byte and tail buffer. -/
theorem ptsTo_cons_eq (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8) (rest : List (BitVec 8))
    (hlen : rest.length + 1 ≤ 2 ^ 64) :
    ptsTo addr dq (b :: rest) = ptsTo addr dq [b] ∗ ptsTo (addr + 1#64) dq rest :=
  ptsTo_cons_eqG (Prop_ := AtomSep.SepProp) addr dq b rest hlen

/-- Persistent/read-only sub-slice projection (drops the restoration wand). -/
theorem ptsTo_focus_ro_pers {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off len : Nat} (hbound : off + len ≤ bs.length) :
    ptsTo base dq bs ⊢ ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) :=
  ptsTo_focus_ro_persG (Prop_ := AtomSep.SepProp) hbound

/-- Offset-0 persistent/read-only sub-slice projection (drops the restoration wand). -/
theorem ptsTo_focus_ro_zero_pers {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {len : Nat} (hbound : len ≤ bs.length) :
    ptsTo base dq bs ⊢ ptsTo base dq (bs.take len) :=
  ptsTo_focus_ro_zero_persG (Prop_ := AtomSep.SepProp) hbound

/-- Generic `ElimModal` elimination on a spatial hypothesis `h : P` into `h' : P'`. -/
theorem elim_spatial_modal {Prop_ : Type} [L : IpmLogic Prop_]
    (name : String) {Δp Δs Δs' : Env Prop_} {P P' Q : Prop_}
    [ElimModal P P' Q]
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name P')) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [hpull]
  rw [Env.interp_mkNode, Env.interp] at h
  rw [IpmLogic.sepConj_left_comm (L.pers Δp.interp) P Δs'.interp]
  refine ElimModal.elim_modal (P := P) (P' := P') (Q := Q) (R := L.sepConj (L.pers Δp.interp) Δs'.interp) ?_
  rw [IpmLogic.sepConj_left_comm P' (L.pers Δp.interp) Δs'.interp, L.sepConj_comm P' Δs'.interp]
  exact h

/-- Typeclass-driven combination of two spatial hypotheses via `CombineSepAs`. -/
theorem combine_spatial_as {Prop_ : Type} [L : IpmLogic Prop_]
    (name : String) {Δp Δs Δs1 Δs2 : Env Prop_} {P1 P2 R Q : Prop_}
    [CombineSepAs P1 P2 R]
    (hpull1 : Δs.interp = L.sepConj P1 Δs1.interp)
    (hpull2 : Δs1.interp = L.sepConj P2 Δs2.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs2 (.leaf name R)) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [hpull1, hpull2]
  rw [Env.interp_mkNode, Env.interp] at h
  refine L.entails_trans ?_ h
  refine IpmLogic.sepConj_mono_right _ ?_
  rw [← L.sepConj_assoc P1 P2 Δs2.interp, L.sepConj_comm (L.sepConj P1 P2) Δs2.interp]
  exact IpmLogic.sepConj_mono_right _ CombineSepAs.combine_sep_as

/-- Law `□ P ∧ₛ Q = □ P ∗ Q` for non-consuming persistent borrowing from spatial hypotheses. -/
class HasPersAndSep (Prop_ : Type) [L : IpmLogic Prop_] : Prop where
  pers_and_eq_sepConj : ∀ (P Q : Prop_), L.sepAnd (L.pers P) Q = L.sepConj (L.pers P) Q

instance instHasPersAndSepAtomSep : HasPersAndSep AtomSep.SepProp where
  pers_and_eq_sepConj := fun P Q => AtomSep.pers_and_eq_sepConj (□ P) Q

/-- Non-consuming persistent projection from a spatial hypothesis `h : P` via `he : P ⊢ R`
    where `hp : L.Persistent R`. Keeps `h : P` intact and adds `R` to `Δp`. -/
theorem elim_spatial_borrow_persG {Prop_ : Type} [L : IpmLogic Prop_] [H : HasPersAndSep Prop_]
    (name : String) {Δp Δs Δs' : Env Prop_} {P R Q : Prop_}
    (hp : L.Persistent R)
    (hpull : Δs.interp = L.sepConj P Δs'.interp) (he : L.Entails P R)
    (h : EnvsEntails (Env.mkNode Δp (.leaf name R)) Δs Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  have hdup : L.Entails P (L.sepConj (L.pers R) P) := by
    have h1 : L.Entails P (L.sepAnd R P) := L.sepAnd_intro he (L.entails_refl _)
    rw [← L.pers_eq_self R hp] at h1
    rw [H.pers_and_eq_sepConj R P] at h1
    exact h1
  rw [hpull]
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_left _ hdup)) ?_
  rw [← L.sepConj_assoc, ← L.sepConj_assoc, ← L.pers_sepConj Δp.interp R,
      L.sepConj_assoc (L.pers (L.sepConj Δp.interp R)) P Δs'.interp]
  rw [hpull] at h
  exact h

/-- AArch64-concrete wrapper for `elim_spatial_borrow_persG`. -/
theorem elim_spatial_borrow_pers (name : String) {Δp Δs Δs' : Env AtomSep.SepProp}
    {P R Q : AtomSep.SepProp} [hp : SepPersistent R]
    (hpull : Δs.interp = P ∗ Δs'.interp) (he : P ⊢ R)
    (h : EnvsEntails (Env.mkNode Δp (.leaf name R)) Δs Q) :
    EnvsEntails Δp Δs Q :=
  elim_spatial_borrow_persG name hp hpull he h

/-- Split a separating conjunction `P ∗ Q` when `P` is `□ P'` (using only `Δp` for the left). -/
theorem pers_sepConj_intro {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δs : Env Prop_} {P Q : Prop_}
    (h1 : EnvsEntails Δp .empty P)
    (h2 : EnvsEntails Δp Δs Q) :
    EnvsEntails Δp Δs (L.sepConj (L.pers P) Q) := by
  unfold EnvsEntails at h1 h2 ⊢
  rw [Env.interp, IpmLogic.sepConj_emp] at h1
  have hBox : L.Entails (L.pers Δp.interp) (L.pers P) :=
    L.entails_trans (IpmLogic.entails_of_eq (L.pers_idem Δp.interp).symm) (L.pers_mono h1)
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.entails_of_eq (IpmLogic.pers_dup_box Δp.interp))) ?_
  rw [L.sepConj_assoc]
  exact L.sepConj_mono hBox h2

/-- Apply a persistent magic wand `hWand : P -∗ R` to a spatial argument `hArg : P`,
    consuming `hArg` and introducing `hOut : R` spatially while keeping `hWand` in `Δp`. -/
theorem copy_pers_wand_mp {Prop_ : Type} [L : IpmLogic Prop_]
    (name : String) {Δp Δp' Δs Δs' : Env Prop_} {P R Q : Prop_}
    (hpullW : Δp.interp = L.sepConj (L.sepImp P R) Δp'.interp)
    (hpullA : Δs.interp = L.sepConj P Δs'.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name R)) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [hpullA]
  rw [Env.interp_mkNode, Env.interp] at h
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.entails_of_eq (IpmLogic.pers_dup_box Δp.interp))) ?_
  have hW : L.Entails (L.pers Δp.interp) (L.sepImp P R) := by
    rw [hpullW, L.pers_sepConj]
    exact L.entails_trans (IpmLogic.sepConj_elim_left _ _) (L.pers_elim _)
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_right _ hW)) ?_
  rw [L.sepConj_assoc (L.pers Δp.interp) (L.sepImp P R) (L.sepConj P Δs'.interp),
      ← L.sepConj_assoc (L.sepImp P R) P Δs'.interp]
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp P R))) ?_
  rw [L.sepConj_comm R Δs'.interp]
  exact h

/-- Replace a persistent leaf `P` in `Δp` in-place via `he : P ⊢ P'` under name `name`. -/
theorem elim_pers_entails {Prop_ : Type} [L : IpmLogic Prop_]
    (name : String) {Δp Δp' Δs : Env Prop_} {P P' Q : Prop_}
    (hpull : Δp.interp = L.sepConj P Δp'.interp) (he : L.Entails P P')
    (h : EnvsEntails (Env.mkNode Δp' (.leaf name P')) Δs Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  rw [hpull, L.pers_sepConj, L.sepConj_comm (L.pers P) (L.pers Δp'.interp)]
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_right _ (L.pers_mono he))) ?_
  rw [← L.pers_sepConj]
  exact h

/-- Apply a persistent magic wand `hWand : P -∗ R` from `Δp` to a persistent argument `hArg : P`
    from `Δp`, adding `R` to `Δp` while keeping both intact. -/
theorem copy_pers_wand_mp_pers {Prop_ : Type} [L : IpmLogic Prop_]
    (name : String) {Δp Δp1 Δp2 Δs : Env Prop_} {P R Q : Prop_}
    (hpullW : Δp.interp = L.sepConj (L.sepImp P R) Δp1.interp)
    (hpullA : Δp.interp = L.sepConj P Δp2.interp)
    (h : EnvsEntails (Env.mkNode Δp (.leaf name R)) Δs Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  have hWR : L.Entails (L.pers Δp.interp) (L.pers R) := by
    refine L.entails_trans (IpmLogic.entails_of_eq (L.pers_dup_box Δp.interp)) ?_
    have h1 : L.Entails (L.pers Δp.interp) (L.pers (L.sepImp P R)) := by
      rw [hpullW, L.pers_sepConj]; exact L.sepConj_elim_left _ _
    have h2 : L.Entails (L.pers Δp.interp) (L.pers P) := by
      rw [hpullA, L.pers_sepConj]; exact L.sepConj_elim_left _ _
    refine L.entails_trans (L.sepConj_mono h1 h2) ?_
    rw [← L.pers_sepConj]
    exact L.pers_mono (IpmLogic.sepImp_mp P R)
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.entails_of_eq (L.pers_dup_box Δp.interp))) ?_
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepConj_mono_right _ hWR)) ?_
  rw [← L.pers_sepConj]
  exact h

/-- Apply a persistent magic wand `hWand : P -∗ R` from `Δp` to a spatial argument `hArg : P`
    from `Δs`, consuming `hArg` and adding `R` to `Δs` while keeping `hWand` in `Δp`. -/
theorem copy_pers_wand_mp_spatial {Prop_ : Type} [L : IpmLogic Prop_]
    (name : String) {Δp Δp' Δs Δs' : Env Prop_} {P R Q : Prop_}
    (hpullW : Δp.interp = L.sepConj (L.sepImp P R) Δp'.interp)
    (hpullA : Δs.interp = L.sepConj P Δs'.interp)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name R)) Q) :
    EnvsEntails Δp Δs Q := by
  unfold EnvsEntails at h ⊢
  rw [Env.interp_mkNode, Env.interp] at h
  rw [hpullA]
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (Env.pers_dup_of_pull hpullW)) ?_
  rw [L.sepConj_assoc (L.pers (L.sepImp P R)) (L.pers Δp.interp) (L.sepConj P Δs'.interp),
      IpmLogic.sepConj_left_comm (L.pers (L.sepImp P R)) (L.pers Δp.interp) (L.sepConj P Δs'.interp),
      ← L.sepConj_assoc (L.pers (L.sepImp P R)) P Δs'.interp]
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_left _
    (L.entails_trans (IpmLogic.sepConj_mono_left _ (L.pers_elim _)) (IpmLogic.sepImp_mp P R)))) ?_
  rw [L.sepConj_comm R Δs'.interp]
  exact h

/-- Focus an uninitialized sub-slice `[off, off + len)` out of `ptsToUninit base cap`,
    yielding `ptsToUninit (base + off) len` and a restoration wand back to `ptsToUninit base cap`. -/
theorem ptsToUninit_focus_wand {base : BitVec 64} {cap off len : Nat}
    (hbound : off + len ≤ cap) :
    ptsToUninit base cap ⊢
      ptsToUninit (base + BitVec.ofNat 64 off) len ∗
      (ptsToUninit (base + BitVec.ofNat 64 off) len -∗ ptsToUninit base cap) := by
  refine Entails.trans (assert_pure_left (ptsToUninit_length_le base cap)) ?_
  refine pure_sepConj_elim_left fun hcap64 => ?_
  have hcapEq : cap = off + (len + (cap - (off + len))) := by omega
  have h1 := ptsToUninit_add (addr := base) (m := off) (n := len + (cap - (off + len))) (by omega)
  have h2 := ptsToUninit_add (addr := base + BitVec.ofNat 64 off) (m := len)
    (n := cap - (off + len)) (by omega)
  have heq : ptsToUninit base cap =
      ptsToUninit (base + BitVec.ofNat 64 off) len ∗
      (ptsToUninit base off ∗
       ptsToUninit (base + BitVec.ofNat 64 off + BitVec.ofNat 64 len) (cap - (off + len))) := by
    calc ptsToUninit base cap
      _ = ptsToUninit base (off + (len + (cap - (off + len)))) := congrArg (ptsToUninit base) hcapEq
      _ = ptsToUninit base off ∗
            ptsToUninit (base + BitVec.ofNat 64 off) (len + (cap - (off + len))) := h1
      _ = ptsToUninit base off ∗
            (ptsToUninit (base + BitVec.ofNat 64 off) len ∗
             ptsToUninit (base + BitVec.ofNat 64 off + BitVec.ofNat 64 len) (cap - (off + len))) := by
            rw [h2]
      _ = _ := by rw [sepConj_left_comm]
  rw [heq]
  refine sepConj_mono_right _ ?_
  apply sepImp_intro
  rw [sepConj_comm]
  exact Entails.rfl

/-- Offset-0 specialized version of `ptsToUninit_focus_wand` avoiding `+ 0#64` noise. -/
theorem ptsToUninit_focus_zero_wand {base : BitVec 64} {cap len : Nat}
    (hbound : len ≤ cap) :
    ptsToUninit base cap ⊢
      ptsToUninit base len ∗
      (ptsToUninit base len -∗ ptsToUninit base cap) := by
  have h := ptsToUninit_focus_wand (base := base) (cap := cap) (off := 0) (len := len)
    (by simpa using hbound)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h

/-- Reclaim exclusive `ptsToU8 addr .full v` into `ptsToUninit addr 1` via `|==>`. -/
theorem ptsToU8_uninit_of_full (addr : BitVec 64) (v : BitVec 8) :
    ptsToU8 addr .full v ⊢ |==> ptsToUninit addr 1 :=
  ptsTo_uninit_of_full addr [v]

/-- Reclaim exclusive `ptsToU16 addr .full v` into `ptsToUninit addr 2` via `|==>`. -/
theorem ptsToU16_uninit_of_full (addr : BitVec 64) (v : BitVec 16) :
    ptsToU16 addr .full v ⊢ |==> ptsToUninit addr 2 := by
  simpa only [ptsToU16, length_leBytes16] using ptsTo_uninit_of_full addr (leBytes16 v)

/-- Reclaim exclusive `ptsToU32 addr .full v` into `ptsToUninit addr 4` via `|==>`. -/
theorem ptsToU32_uninit_of_full (addr : BitVec 64) (v : BitVec 32) :
    ptsToU32 addr .full v ⊢ |==> ptsToUninit addr 4 := by
  simpa only [ptsToU32, length_leBytes32] using ptsTo_uninit_of_full addr (leBytes32 v)

/-- Reclaim exclusive `ptsToU64 addr .full v` into `ptsToUninit addr 8` via `|==>`. -/
theorem ptsToU64_uninit_of_full (addr : BitVec 64) (v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  simpa only [ptsToU64, length_leBytes64] using ptsTo_uninit_of_full addr (leBytes64 v)

/-- Reclaim exclusive `ptsToU128 addr .full v` into `ptsToUninit addr 16` via `|==>`. -/
theorem ptsToU128_uninit_of_full (addr : BitVec 64) (v : BitVec 128) :
    ptsToU128 addr .full v ⊢ |==> ptsToUninit addr 16 := by
  simpa only [ptsToU128, length_leBytes128] using ptsTo_uninit_of_full addr (leBytes128 v)

/-- Merge two adjacent `ptsToUninit` ranges into `ptsToUninit a1 outCap`, automatically deriving
    `outCap ≤ 2 ^ 64` from `ptsToUninit_length_le` / `ptsToUninit_va_bound`. -/
theorem ptsToUninit_merge_entails {a1 a2 : BitVec 64} {n1 n2 outCap : Nat}
    (haddr : a1 + BitVec.ofNat 64 n1 = a2)
    (hsum : n1 + n2 = outCap) :
    (ptsToUninit a1 n1 ∗ ptsToUninit a2 n2) ⊢ ptsToUninit a1 outCap := by
  subst haddr; subst hsum
  by_cases h1 : n1 = 0
  · subst h1
    refine Entails.trans (assert_pure_left
      (Entails.trans (sepConj_elim_right _ _) (ptsToUninit_length_le _ n2))) ?_
    refine pure_sepConj_elim_left fun h64 => ?_
    exact Entails.of_eq (ptsToUninit_add (by omega)).symm
  · by_cases h2 : n2 = 0
    · subst h2
      refine Entails.trans (assert_pure_left
        (Entails.trans (sepConj_elim_left _ _) (ptsToUninit_length_le _ n1))) ?_
      refine pure_sepConj_elim_left fun h64 => ?_
      exact Entails.of_eq (ptsToUninit_add (by omega)).symm
    · have hp1 : (ptsToUninit a1 n1 ∗ ptsToUninit (a1 + BitVec.ofNat 64 n1) n2) ⊢
          ⌜a1.toNat + n1 ≤ USER_VA_LIMIT⌝ :=
        Entails.trans (sepConj_elim_left _ _) (ptsToUninit_va_bound (by omega))
      have hp2 : (ptsToUninit a1 n1 ∗ ptsToUninit (a1 + BitVec.ofNat 64 n1) n2) ⊢
          ⌜(a1 + BitVec.ofNat 64 n1).toNat + n2 ≤ USER_VA_LIMIT⌝ :=
        Entails.trans (sepConj_elim_right _ _) (ptsToUninit_va_bound (by omega))
      refine Entails.trans (assert_pure_left hp1) ?_
      refine pure_sepConj_elim_left fun hv1 => ?_
      refine Entails.trans (assert_pure_left hp2) ?_
      refine pure_sepConj_elim_left fun hv2 => ?_
      have h64 : n1 + n2 ≤ 2 ^ 64 := by
        simp only [USER_VA_LIMIT] at hv1 hv2
        omega
      exact Entails.of_eq (ptsToUninit_add h64).symm

/-- Merge two adjacent spatial `ptsToUninit` hypotheses in `Δs` into one `ptsToUninit a1 outCap` leaf. -/
theorem merge_spatial_uninit (name : String) {Δp Δs Δs1 Δs2 : Env AtomSep.SepProp}
    {a1 a2 : BitVec 64} {n1 n2 outCap : Nat} {Q : AtomSep.SepProp}
    (hpull1 : Δs.interp = ptsToUninit a1 n1 ∗ Δs1.interp)
    (hpull2 : Δs1.interp = ptsToUninit a2 n2 ∗ Δs2.interp)
    (haddr : a1 + BitVec.ofNat 64 n1 = a2)
    (hsum : n1 + n2 = outCap)
    (h : EnvsEntails Δp (Env.mkNode Δs2 (.leaf name (ptsToUninit a1 outCap))) Q) :
    EnvsEntails Δp Δs Q := by
  refine combine_spatial "__merge_uninit" hpull1 hpull2 ?_
  refine elim_spatial_entails name
    (by rw [Env.interp_mkNode, Env.interp]; exact AtomSep.sepConj_comm Δs2.interp _)
    (ptsToUninit_merge_entails haddr hsum) h

end EnvsEntails

end AtomSep.IPM
