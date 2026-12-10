/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.BV.Regs
public import ProofLib.Core.SyscallDefs
public import ProofLib.Core.SyscallFsDefs
public import ProofLib.Core.GroundDefs
import ProofLib.Core.Model
import ProofLib.Core.ModelEffects
import ProofLib.Core.GroundBridge
import ProofLib.Core.ModelVmRemap
import ProofLib.Core.ModelVmBrkMadvise
import ProofLib.Core.ModelAtomics
import ProofLib.Core.ModelOracleSyscalls
import ProofLib.Core.ModelFileSyscalls

/-!
# Sealed Separation Logic & Operational Hoare Core (`ProofLib.Logic.Core`)

- **Layer / Role**: Sealed public logic boundary (`ProofLib:Proof`).
- **Purpose**: Wraps the internal step-indexed camera model (`ProofLib.Core.Model`, imported
  privately) behind an opaque proposition type `SepProp` (`private mk ::`), exposing algebraic
  propositional equalities, persistent assertions, basic updates (`|==>`), dynamic ghost state,
  machine resource assertions, and the continuation-passing operational judgment `Reaches`.
-/

public section

namespace AtomSep

open Arm64 Arm64.Process

/-! ## Positive Fractions (`Qp`) & Discardable Fractions (`Dfrac`) -/

/-- Strictly positive rational fraction (`0 < val`), used for fractional ownership assertions. -/
@[ext]
structure Qp where
  val : Rat
  pos : 0 < val
  deriving DecidableEq, Repr

instance : Inhabited Qp := ⟨⟨1, by decide⟩⟩

namespace Qp

/-- Full ownership fraction (`1`). -/
@[expose] def full : Qp := ⟨1, by decide⟩

/-- Half ownership fraction (`1 / 2`). -/
@[expose] def half : Qp := ⟨(1 : Rat) / 2, by grind⟩

/-- Sum of two positive fractions. -/
@[expose] def add (q1 q2 : Qp) : Qp :=
  ⟨q1.val + q2.val, by have h1 := q1.pos; have h2 := q2.pos; grind⟩

instance : HAdd Qp Qp Qp := ⟨Qp.add⟩

/-- Halve any positive fraction (`q = q.div2 + q.div2`). -/
@[expose] def div2 (q : Qp) : Qp :=
  ⟨q.val / 2, by have hq := q.pos; grind⟩

/-- Split a positive fraction into two equal halves. -/
@[expose] def split (q : Qp) : Qp × Qp := (q.div2, q.div2)

theorem add_comm (q1 q2 : Qp) : q1 + q2 = q2 + q1 := by
  ext; show q1.val + q2.val = q2.val + q1.val; grind

theorem add_assoc (q1 q2 q3 : Qp) : q1 + q2 + q3 = q1 + (q2 + q3) := by
  ext; show (q1.val + q2.val) + q3.val = q1.val + (q2.val + q3.val); grind

theorem eq_div2_add_div2 (q : Qp) : q = q.div2 + q.div2 := by
  ext; show q.val = q.val / 2 + q.val / 2; grind

theorem split_eq (q : Qp) : q.split.1 + q.split.2 = q :=
  (eq_div2_add_div2 q).symm

theorem full_eq_half_add_half : Qp.full = Qp.half + Qp.half := by
  ext; show (1 : Rat) = (1 : Rat) / 2 + (1 : Rat) / 2; grind

end Qp

/-- Discardable ownership fraction: either positive fraction `.own q` or persistent `.discarded`. -/
inductive Dfrac where
  | own (q : Qp)
  | discarded
  deriving DecidableEq, Repr, Inhabited

/-- Exclusive full ownership (`Dfrac.own Qp.full`). -/
abbrev Dfrac.full : Dfrac := Dfrac.own Qp.full

private def Qp.toIris (q : Qp) : Iris.Qp := ⟨q.val, q.pos⟩

private theorem Qp.toIris_full : Qp.full.toIris = (1 : Iris.Qp) :=
  Subtype.ext rfl

private theorem Qp.toIris_add (q1 q2 : Qp) : (q1 + q2).toIris = q1.toIris + q2.toIris :=
  Subtype.ext rfl

private def Dfrac.toIris : Dfrac → Iris.DFrac
  | .own q => .own q.toIris
  | .discarded => .discard

@[simp] private theorem Dfrac.toIris_full : Dfrac.full.toIris = .own 1 :=
  congrArg Iris.DFrac.own Qp.toIris_full

private theorem Dfrac.toIris_own_add (q1 q2 : Qp) :
    (Dfrac.own (q1 + q2)).toIris = (Dfrac.own q1).toIris • (Dfrac.own q2).toIris :=
  congrArg Iris.DFrac.own (Qp.toIris_add q1 q2)

@[simp] private theorem Dfrac.toIris_discarded : Dfrac.discarded.toIris = .discard := rfl

/-! ## Sealed `SepProp` & Separation-Logic Connectives -/

private structure WorldSeal where
  Carrier : Type
  toU : Carrier → Iris.UPred WorldUR
  ofU : Iris.UPred WorldUR → Carrier
  to_of : ∀ u, toU (ofU u) = u
  of_to : ∀ c, ofU (toU c) = c

private opaque worldSeal : WorldSeal :=
  { Carrier := Iris.UPred WorldUR
    toU := id
    ofU := id
    to_of := fun _ => rfl
    of_to := fun _ => rfl }

/-- Sealed separation-logic assertion over the ARM64 Linux user-space machine and ghost state. -/
structure SepProp where
  private mk ::
  private raw : worldSeal.Carrier

private def SepProp.toU (P : SepProp) : Iris.UPred WorldUR :=
  worldSeal.toU P.raw

private def SepProp.ofU (u : Iris.UPred WorldUR) : SepProp :=
  ⟨worldSeal.ofU u⟩

@[simp] private theorem SepProp.toU_ofU (u : Iris.UPred WorldUR) :
    (SepProp.ofU u).toU = u :=
  worldSeal.to_of u

@[simp] private theorem SepProp.ofU_toU (P : SepProp) :
    SepProp.ofU P.toU = P := by
  cases P
  exact congrArg SepProp.mk (worldSeal.of_to _)

private opaque emp_seal : { x : SepProp // x = SepProp.ofU Iris.BI.BIBase.emp } :=
  ⟨SepProp.ofU Iris.BI.BIBase.emp, rfl⟩

/-- Empty separation-logic assertion. -/
def emp : SepProp := emp_seal.1

private theorem emp_unseal : emp = SepProp.ofU Iris.BI.BIBase.emp := emp_seal.2
@[simp] private theorem emp_toU : emp.toU = Iris.BI.BIBase.emp := by rw [emp_unseal, SepProp.toU_ofU]

instance : Inhabited SepProp := ⟨emp⟩

private opaque pure_seal :
    { f : Prop → SepProp // f = fun φ => SepProp.ofU (Iris.BI.BIBase.pure φ) } :=
  ⟨fun φ => SepProp.ofU (Iris.BI.BIBase.pure φ), rfl⟩

/-- Pure Lean proposition lifted into `SepProp` (affine). -/
def pure (φ : Prop) : SepProp := pure_seal.1 φ

private theorem pure_unseal (φ : Prop) : pure φ = SepProp.ofU (Iris.BI.BIBase.pure φ) :=
  congrFun pure_seal.2 φ
@[simp] private theorem pure_toU (φ : Prop) : (pure φ).toU = Iris.BI.BIBase.pure φ := by
  rw [pure_unseal, SepProp.toU_ofU]

private opaque sepConj_seal :
    { f : SepProp → SepProp → SepProp //
      f = fun P Q => SepProp.ofU (Iris.BI.BIBase.sep P.toU Q.toU) } :=
  ⟨fun P Q => SepProp.ofU (Iris.BI.BIBase.sep P.toU Q.toU), rfl⟩

/-- Separating conjunction (`P ∗ Q`). -/
def sepConj (P Q : SepProp) : SepProp := sepConj_seal.1 P Q

private theorem sepConj_unseal (P Q : SepProp) :
    sepConj P Q = SepProp.ofU (Iris.BI.BIBase.sep P.toU Q.toU) :=
  congrFun (congrFun sepConj_seal.2 P) Q
@[simp] private theorem sepConj_toU (P Q : SepProp) :
    (sepConj P Q).toU = Iris.BI.BIBase.sep P.toU Q.toU := by
  rw [sepConj_unseal, SepProp.toU_ofU]

private opaque sepImp_seal :
    { f : SepProp → SepProp → SepProp //
      f = fun P Q => SepProp.ofU (Iris.BI.BIBase.wand P.toU Q.toU) } :=
  ⟨fun P Q => SepProp.ofU (Iris.BI.BIBase.wand P.toU Q.toU), rfl⟩

/-- Separating implication / magic wand (`P -∗ Q`). -/
def sepImp (P Q : SepProp) : SepProp := sepImp_seal.1 P Q

private theorem sepImp_unseal (P Q : SepProp) :
    sepImp P Q = SepProp.ofU (Iris.BI.BIBase.wand P.toU Q.toU) :=
  congrFun (congrFun sepImp_seal.2 P) Q
@[simp] private theorem sepImp_toU (P Q : SepProp) :
    (sepImp P Q).toU = Iris.BI.BIBase.wand P.toU Q.toU := by
  rw [sepImp_unseal, SepProp.toU_ofU]

private opaque sepAnd_seal :
    { f : SepProp → SepProp → SepProp //
      f = fun P Q => SepProp.ofU (Iris.BI.BIBase.and P.toU Q.toU) } :=
  ⟨fun P Q => SepProp.ofU (Iris.BI.BIBase.and P.toU Q.toU), rfl⟩

/-- Logical conjunction in `SepProp` (`P ∧ₛ Q`). -/
def sepAnd (P Q : SepProp) : SepProp := sepAnd_seal.1 P Q

private theorem sepAnd_unseal (P Q : SepProp) :
    sepAnd P Q = SepProp.ofU (Iris.BI.BIBase.and P.toU Q.toU) :=
  congrFun (congrFun sepAnd_seal.2 P) Q
@[simp] private theorem sepAnd_toU (P Q : SepProp) :
    (sepAnd P Q).toU = Iris.BI.BIBase.and P.toU Q.toU := by
  rw [sepAnd_unseal, SepProp.toU_ofU]

private opaque sepOr_seal :
    { f : SepProp → SepProp → SepProp //
      f = fun P Q => SepProp.ofU (Iris.BI.BIBase.or P.toU Q.toU) } :=
  ⟨fun P Q => SepProp.ofU (Iris.BI.BIBase.or P.toU Q.toU), rfl⟩

/-- Logical disjunction in `SepProp` (`P ∨ₛ Q`). -/
def sepOr (P Q : SepProp) : SepProp := sepOr_seal.1 P Q

private theorem sepOr_unseal (P Q : SepProp) :
    sepOr P Q = SepProp.ofU (Iris.BI.BIBase.or P.toU Q.toU) :=
  congrFun (congrFun sepOr_seal.2 P) Q
@[simp] private theorem sepOr_toU (P Q : SepProp) :
    (sepOr P Q).toU = Iris.BI.BIBase.or P.toU Q.toU := by
  rw [sepOr_unseal, SepProp.toU_ofU]

private opaque sepExists_seal.{u} :
    { f : (α : Sort u) → (α → SepProp) → SepProp //
      f = fun α Φ => SepProp.ofU (Iris.BI.BIBase.exists (fun x : α => (Φ x).toU)) } :=
  ⟨fun α Φ => SepProp.ofU (Iris.BI.BIBase.exists (fun x : α => (Φ x).toU)), rfl⟩

/-- Existential quantification in `SepProp` (`∃ₛ x, Φ x`). -/
def sepExists.{u} {α : Sort u} (Φ : α → SepProp) : SepProp :=
  sepExists_seal.{u}.1 α Φ

private theorem sepExists_unseal.{u} {α : Sort u} (Φ : α → SepProp) :
    sepExists Φ = SepProp.ofU (Iris.BI.BIBase.exists (fun x => (Φ x).toU)) :=
  congrFun (congrFun sepExists_seal.{u}.2 α) Φ
@[simp] private theorem sepExists_toU.{u} {α : Sort u} (Φ : α → SepProp) :
    (sepExists Φ).toU = Iris.BI.BIBase.exists (fun x => (Φ x).toU) := by
  rw [sepExists_unseal, SepProp.toU_ofU]

private opaque sepForall_seal.{u} :
    { f : (α : Sort u) → (α → SepProp) → SepProp //
      f = fun α Φ => SepProp.ofU (Iris.BI.BIBase.forall (fun x : α => (Φ x).toU)) } :=
  ⟨fun α Φ => SepProp.ofU (Iris.BI.BIBase.forall (fun x : α => (Φ x).toU)), rfl⟩

/-- Universal quantification in `SepProp` (`∀ₛ x, Φ x`). -/
def sepForall.{u} {α : Sort u} (Φ : α → SepProp) : SepProp :=
  sepForall_seal.{u}.1 α Φ

private theorem sepForall_unseal.{u} {α : Sort u} (Φ : α → SepProp) :
    sepForall Φ = SepProp.ofU (Iris.BI.BIBase.forall (fun x => (Φ x).toU)) :=
  congrFun (congrFun sepForall_seal.{u}.2 α) Φ
@[simp] private theorem sepForall_toU.{u} {α : Sort u} (Φ : α → SepProp) :
    (sepForall Φ).toU = Iris.BI.BIBase.forall (fun x => (Φ x).toU) := by
  rw [sepForall_unseal, SepProp.toU_ofU]

private opaque pers_seal :
    { f : SepProp → SepProp //
      f = fun P => SepProp.ofU (Iris.BI.BIBase.persistently P.toU) } :=
  ⟨fun P => SepProp.ofU (Iris.BI.BIBase.persistently P.toU), rfl⟩

/-- Persistence modality (`□ P`). -/
def pers (P : SepProp) : SepProp := pers_seal.1 P

private theorem pers_unseal (P : SepProp) :
    pers P = SepProp.ofU (Iris.BI.BIBase.persistently P.toU) :=
  congrFun pers_seal.2 P
@[simp] private theorem pers_toU (P : SepProp) :
    (pers P).toU = Iris.BI.BIBase.persistently P.toU := by
  rw [pers_unseal, SepProp.toU_ofU]

private opaque bupd_seal :
    { f : SepProp → SepProp //
      f = fun P => SepProp.ofU (Iris.BUpd.bupd P.toU) } :=
  ⟨fun P => SepProp.ofU (Iris.BUpd.bupd P.toU), rfl⟩

/-- Frame-preserving basic update modality (`|==> P`). -/
def bupd (P : SepProp) : SepProp := bupd_seal.1 P

private theorem bupd_unseal (P : SepProp) :
    bupd P = SepProp.ofU (Iris.BUpd.bupd P.toU) :=
  congrFun bupd_seal.2 P
@[simp] private theorem bupd_toU (P : SepProp) :
    (bupd P).toU = Iris.BUpd.bupd P.toU := by
  rw [bupd_unseal, SepProp.toU_ofU]

private opaque Entails_seal :
    { f : SepProp → SepProp → Prop //
      f = fun P Q => Iris.BI.BIBase.Entails P.toU Q.toU } :=
  ⟨fun P Q => Iris.BI.BIBase.Entails P.toU Q.toU, rfl⟩

/-- Separation-logic entailment (`P ⊢ Q`). -/
def Entails (P Q : SepProp) : Prop := Entails_seal.1 P Q

@[simp] private theorem Entails_unseal (P Q : SepProp) :
    Entails P Q = Iris.BI.BIBase.Entails P.toU Q.toU :=
  congrFun (congrFun Entails_seal.2 P) Q

infixr:60 " ∗ " => sepConj
infixr:55 " -∗ " => sepImp
infixr:62 " ∧ₛ " => sepAnd
infixr:58 " ∨ₛ " => sepOr
notation "⌜" φ "⌝" => pure φ
notation:max "□ " P:75 => pers P
prefix:70 "|==> " => bupd
infix:50 " ⊢ " => Entails

macro "∃ₛ " xs:Lean.explicitBinders ", " b:term : term => do
  return ⟨← Lean.expandExplicitBinders ``sepExists xs b⟩

macro "∀ₛ " xs:Lean.explicitBinders ", " b:term : term => do
  return ⟨← Lean.expandExplicitBinders ``sepForall xs b⟩

local macro "unseal_sep0" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU, sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU, Dfrac.toIris_full, Dfrac.toIris_discarded] at *)

private theorem sepProp_eq_of_raw {P Q : SepProp} {Pu Qu : Iris.UPred WorldUR}
    (h : Pu = Qu)
    (hP : P.toU = Pu := by (try simp +zetaDelta); try rfl)
    (hQ : Q.toU = Qu := by (try simp +zetaDelta); try rfl) : P = Q := by
  rw [← SepProp.ofU_toU P, hP, h, ← hQ, SepProp.ofU_toU]

private theorem sepProp_eq_of_bientails {P Q : SepProp} {Pu Qu : Iris.UPred WorldUR}
    (h : Iris.BI.BIBase.BiEntails Pu Qu)
    (hP : P.toU = Pu := by (try simp +zetaDelta); try rfl)
    (hQ : Q.toU = Qu := by (try simp +zetaDelta); try rfl) : P = Q :=
  sepProp_eq_of_raw h.to_eq hP hQ

/-! ## Entailment Preorder, Antisymmetry, & Propositional Equality Laws -/

namespace Entails

theorem refl (P : SepProp) : P ⊢ P := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.BIBase.Entails.refl P.toU)

theorem rfl {P : SepProp} : P ⊢ P := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.BIBase.Entails.refl P.toU)

theorem trans {P Q R : SepProp} (hpq : P ⊢ Q) (hqr : Q ⊢ R) : P ⊢ R := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.BIBase.Entails.trans hpq hqr)

theorem antisymm {P Q : SepProp} (hpq : P ⊢ Q) (hqp : Q ⊢ P) : P = Q := by
  rw [Entails_unseal] at hpq hqp
  exact sepProp_eq_of_bientails ⟨hpq, hqp⟩

theorem of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := by
  subst h; exact rfl

end Entails

theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) :=
  sepProp_eq_of_bientails Iris.BI.sep_assoc

theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) :=
  sepProp_eq_of_bientails Iris.BI.sep_comm

theorem sepConj_left_comm (P Q R : SepProp) : (P ∗ (Q ∗ R)) = (Q ∗ (P ∗ R)) := by
  rw [← sepConj_assoc, sepConj_comm P Q, sepConj_assoc]

theorem sepConj_right_comm (P Q R : SepProp) : ((P ∗ Q) ∗ R) = ((P ∗ R) ∗ Q) := by
  rw [sepConj_assoc, sepConj_comm Q R, ← sepConj_assoc]

@[simp]
theorem emp_sepConj (P : SepProp) : (emp ∗ P) = P :=
  sepProp_eq_of_bientails Iris.BI.emp_sep

@[simp]
theorem sepConj_emp (P : SepProp) : (P ∗ emp) = P :=
  sepProp_eq_of_bientails Iris.BI.sep_emp

instance : Std.Associative sepConj := ⟨sepConj_assoc⟩
instance : Std.Commutative sepConj := ⟨sepConj_comm⟩

@[simp]
theorem pure_true : (⌜True⌝ : SepProp) = emp :=
  sepProp_eq_of_bientails Iris.BI.true_emp

theorem affine_elim (P : SepProp) : P ⊢ emp := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.Affine.affine)

theorem sepConj_elim_left (P Q : SepProp) : (P ∗ Q) ⊢ P := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.sep_elim_left)

theorem sepConj_elim_right (P Q : SepProp) : (P ∗ Q) ⊢ Q := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.sep_elim_right)

theorem sepConj_mono {P1 P2 Q1 Q2 : SepProp} (hp : P1 ⊢ P2) (hq : Q1 ⊢ Q2) :
    (P1 ∗ Q1) ⊢ (P2 ∗ Q2) := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.sep_mono hp hq)

theorem sepConj_mono_left {P1 P2 : SepProp} (Q : SepProp) (hp : P1 ⊢ P2) :
    (P1 ∗ Q) ⊢ (P2 ∗ Q) := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.sep_mono_left hp)

theorem sepConj_mono_right (P : SepProp) {Q1 Q2 : SepProp} (hq : Q1 ⊢ Q2) :
    (P ∗ Q1) ⊢ (P ∗ Q2) := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.sep_mono_right hq)

theorem pure_intro {P : SepProp} {φ : Prop} (hφ : φ) : P ⊢ ⌜φ⌝ := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.pure_intro hφ)

theorem pure_elim {φ : Prop} {P : SepProp} (h : φ → (emp ⊢ P)) : (⌜φ⌝ : SepProp) ⊢ P := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.pure_elim' fun hφ => Iris.BI.true_emp.mp.trans (h hφ))

theorem false_elim (P : SepProp) : (⌜False⌝ : SepProp) ⊢ P :=
  pure_elim False.elim

theorem pure_sepConj_intro_left {φ : Prop} {P Q : SepProp} (hφ : φ) (h : P ⊢ Q) :
    P ⊢ (⌜φ⌝ ∗ Q) := by
  try (unseal_sep0)
  first | done | exact (AtomSep.pure_sep_intro_l hφ h)

theorem pure_sepConj_elim_left {φ : Prop} {P Q : SepProp} (h : φ → (P ⊢ Q)) :
    (⌜φ⌝ ∗ P) ⊢ Q := by
  try (unseal_sep0)
  first | done | exact (AtomSep.pure_sep_elim_l h)

theorem pure_sepConj_left_iff {φ : Prop} {P Q : SepProp} :
    ((⌜φ⌝ ∗ P) ⊢ Q) ↔ (φ → (P ⊢ Q)) :=
  ⟨fun h hφ => Entails.trans (pure_sepConj_intro_left hφ Entails.rfl) h,
   pure_sepConj_elim_left⟩

theorem pure_sepConj_pure (φ ψ : Prop) : ((⌜φ⌝ : SepProp) ∗ ⌜ψ⌝) = ⌜φ ∧ ψ⌝ := by
  apply Entails.antisymm
  · exact pure_sepConj_elim_left fun hφ =>
      pure_elim fun hψ => pure_intro ⟨hφ, hψ⟩
  · exact pure_elim fun ⟨hφ, hψ⟩ =>
      pure_sepConj_intro_left hφ (pure_intro hψ)

@[simp]
theorem pure_false_sepConj (P : SepProp) : ((⌜False⌝ : SepProp) ∗ P) = ⌜False⌝ :=
  Entails.antisymm (pure_sepConj_elim_left False.elim) (false_elim _)

@[simp]
theorem sepConj_pure_false (P : SepProp) : (P ∗ (⌜False⌝ : SepProp)) = ⌜False⌝ := by
  rw [sepConj_comm, pure_false_sepConj]

@[simp]
theorem pers_idem (P : SepProp) : (□ □ P) = (□ P) :=
  sepProp_eq_of_bientails Iris.BI.persistently_idem

@[simp]
theorem pers_emp : (□ emp) = emp :=
  sepProp_eq_of_bientails
    ⟨Iris.BI.persistently_elim,
     Iris.BI.true_emp.mpr.trans Iris.BI.persistently_true.mpr⟩

@[simp]
theorem pers_pure (φ : Prop) : (□ (⌜φ⌝ : SepProp)) = ⌜φ⌝ :=
  sepProp_eq_of_bientails Iris.BI.persistently_pure

theorem pers_sepConj (P Q : SepProp) : (□ (P ∗ Q)) = ((□ P) ∗ (□ Q)) :=
  sepProp_eq_of_bientails Iris.BI.persistently_sep

theorem sepExists_sepConj_left {α : Sort _} (Φ : α → SepProp) (Q : SepProp) :
    ((∃ₛ x, Φ x) ∗ Q) = (∃ₛ x, Φ x ∗ Q) :=
  sepProp_eq_of_bientails Iris.BI.sep_exists_right

theorem sepExists_sepConj_right {α : Sort _} (P : SepProp) (Φ : α → SepProp) :
    (P ∗ (∃ₛ x, Φ x)) = (∃ₛ x, P ∗ Φ x) :=
  sepProp_eq_of_bientails Iris.BI.sep_exists_left

theorem sepOr_sepConj_left (P Q R : SepProp) :
    ((P ∨ₛ Q) ∗ R) = ((P ∗ R) ∨ₛ (Q ∗ R)) :=
  sepProp_eq_of_bientails Iris.BI.sep_or_right

theorem sepOr_sepConj_right (P Q R : SepProp) :
    (P ∗ (Q ∨ₛ R)) = ((P ∗ Q) ∨ₛ (P ∗ R)) :=
  sepProp_eq_of_bientails Iris.BI.sep_or_left

theorem assert_pure_left {φ : Prop} {P : SepProp} (h : P ⊢ ⌜φ⌝) :
    P ⊢ (⌜φ⌝ ∗ P) := by
  try (unseal_sep0)
  first | done | exact (AtomSep.assert_pure_l h)

/-- Introduction rule (currying) for magic wand (`-∗` / `sepImp`): derive `P ⊢ (Q -∗ R)` from `(P ∗ Q) ⊢ R`. -/
theorem sepImp_intro {P Q R : SepProp} (h : (P ∗ Q) ⊢ R) : P ⊢ (Q -∗ R) := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.wand_intro h)

/-- Elimination rule (uncurrying) for magic wand (`-∗` / `sepImp`): derive `(P ∗ Q) ⊢ R` from `P ⊢ (Q -∗ R)`. -/
theorem sepImp_elim {P Q R : SepProp} (h : P ⊢ (Q -∗ R)) : (P ∗ Q) ⊢ R := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.wand_elim h)

/-- Modus ponens for magic wand (`-∗` / `sepImp`) with the wand on the left: `((P -∗ Q) ∗ P) ⊢ Q`. -/
theorem sepImp_mp (P Q : SepProp) : ((P -∗ Q) ∗ P) ⊢ Q := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.wand_elim_left)

/-- Modus ponens for magic wand (`-∗` / `sepImp`) with the wand on the right: `(P ∗ (P -∗ Q)) ⊢ Q`. -/
theorem sepImp_mp_symm (P Q : SepProp) : (P ∗ (P -∗ Q)) ⊢ Q := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.wand_elim_right)

/-- Variance / monotonicity of magic wand (`-∗` / `sepImp`): contravariant on the left, covariant on the right. -/
theorem sepImp_mono {P1 P2 Q1 Q2 : SepProp} (hp : P2 ⊢ P1) (hq : Q1 ⊢ Q2) :
    (P1 -∗ Q1) ⊢ (P2 -∗ Q2) := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.wand_mono hp hq)

theorem sepExists_intro {α : Sort _} (Φ : α → SepProp) (x : α) :
    Φ x ⊢ (∃ₛ y, Φ y) := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.exists_intro (Ψ := fun y => (Φ y).toU) x)

theorem sepExists_elim {α : Sort _} {Φ : α → SepProp} {Q : SepProp}
    (h : ∀ x, Φ x ⊢ Q) : (∃ₛ x, Φ x) ⊢ Q := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.exists_elim h)

theorem sepForall_intro {α : Sort _} {P : SepProp} {Φ : α → SepProp}
    (h : ∀ x, P ⊢ Φ x) : P ⊢ (∀ₛ x, Φ x) := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.forall_intro h)

theorem sepForall_elim {α : Sort _} (Φ : α → SepProp) (x : α) :
    (∀ₛ y, Φ y) ⊢ Φ x := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.forall_elim x)

theorem sepAnd_intro {P Q R : SepProp} (hq : P ⊢ Q) (hr : P ⊢ R) : P ⊢ (Q ∧ₛ R) := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.and_intro hq hr)

theorem sepAnd_elim_left (P Q : SepProp) : (P ∧ₛ Q) ⊢ P := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.and_elim_l)

theorem sepAnd_elim_right (P Q : SepProp) : (P ∧ₛ Q) ⊢ Q := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.and_elim_r)

theorem sepOr_intro_left (P Q : SepProp) : P ⊢ (P ∨ₛ Q) := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.or_intro_l)

theorem sepOr_intro_right (P Q : SepProp) : Q ⊢ (P ∨ₛ Q) := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.or_intro_r)

theorem sepOr_elim {P Q R : SepProp} (hp : P ⊢ R) (hq : Q ⊢ R) : (P ∨ₛ Q) ⊢ R := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.or_elim hp hq)

theorem pers_elim (P : SepProp) : (□ P) ⊢ P := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.persistently_elim)

theorem pers_mono {P Q : SepProp} (h : P ⊢ Q) : (□ P) ⊢ (□ Q) := by
  try (unseal_sep0)
  first | done | exact (Iris.BI.persistently_mono h)

theorem pers_dup_box (P : SepProp) : (□ P) = ((□ P) ∗ (□ P)) :=
  sepProp_eq_of_bientails Iris.BI.persistently_sep_persistently.symm

/-! ## Public Persistence Typeclass (`SepPersistent`) -/

/-- Assertion `P` is persistent (`P ⊢ □ P`), and therefore freely duplicable (`P = P ∗ P`) in the
    affine separation logic. -/
class SepPersistent (P : SepProp) : Prop where
  persistent : P ⊢ □ P

private theorem sepPersistent_of_coreId {P : SepProp} {a : WorldUR}
    (hc : Iris.CMRA.CoreId a) (hP : P.toU = UPred.ownM a := by (try simp); try rfl) :
    SepPersistent P where
  persistent := by
    have : Iris.CMRA.CoreId a := hc
    rw [Entails_unseal, pers_toU, hP]
    try (unseal_sep0)
    exact Iris.BI.Persistent.persistent

instance sepPersistent_emp : SepPersistent emp where
  persistent := Entails.of_eq pers_emp.symm

instance sepPersistent_pure (φ : Prop) : SepPersistent ⌜φ⌝ where
  persistent := Entails.of_eq (pers_pure φ).symm

instance sepPersistent_pers (P : SepProp) : SepPersistent (□ P) where
  persistent := Entails.of_eq (pers_idem P).symm

instance sepPersistent_sepConj (P Q : SepProp) [hp : SepPersistent P] [hq : SepPersistent Q] :
    SepPersistent (P ∗ Q) where
  persistent := by
    rw [pers_sepConj]
    exact sepConj_mono hp.persistent hq.persistent

instance sepPersistent_sepAnd (P Q : SepProp) [hp : SepPersistent P] [hq : SepPersistent Q] :
    SepPersistent (P ∧ₛ Q) where
  persistent := by
    have hp' := hp.persistent; have hq' := hq.persistent
    unseal_sep0
    try (unseal_sep0)
    exact (Iris.BI.and_mono hp' hq').trans Iris.BI.persistently_and.mpr

instance sepPersistent_sepOr (P Q : SepProp) [hp : SepPersistent P] [hq : SepPersistent Q] :
    SepPersistent (P ∨ₛ Q) where
  persistent := by
    have hp' := hp.persistent; have hq' := hq.persistent
    unseal_sep0
    try (unseal_sep0)
    exact (Iris.BI.or_mono hp' hq').trans Iris.BI.persistently_or.mpr

instance sepPersistent_sepExists {α : Sort _} (Φ : α → SepProp)
    [h : ∀ x, SepPersistent (Φ x)] : SepPersistent (∃ₛ x, Φ x) where
  persistent :=
    sepExists_elim fun x =>
      Entails.trans (h x).persistent (pers_mono (sepExists_intro Φ x))

instance sepPersistent_sepForall {α : Sort _} (Φ : α → SepProp)
    [h : ∀ x, SepPersistent (Φ x)] : SepPersistent (∀ₛ x, Φ x) where
  persistent := by
    have h' : ∀ x, (Φ x).toU ⊢ Iris.BI.BIBase.persistently (Φ x).toU := fun x => by
      have hx := (h x).persistent; unseal_sep0; exact hx
    unseal_sep0
    try (unseal_sep0)
    exact (Iris.BI.forall_mono h').trans Iris.BI.persistently_forall.mpr

@[simp]
theorem pers_eq_self (P : SepProp) [hp : SepPersistent P] : (□ P) = P :=
  Entails.antisymm (pers_elim P) hp.persistent

/-- Any persistent assertion is propositionally equal to its separating-conjunction square. -/
theorem pers_dup (P : SepProp) [SepPersistent P] : P = (P ∗ P) := by
  have hbox := pers_dup_box P
  rwa [pers_eq_self P] at hbox

theorem pers_and_eq_sepConj (P Q : SepProp) [hp : SepPersistent P] :
    (P ∧ₛ Q) = (P ∗ Q) := by
  apply Entails.antisymm
  · have hp' := hp.persistent; unseal_sep0
    try (unseal_sep0)
    exact (Iris.BI.and_mono_left hp').trans
      (Iris.BI.persistently_and_imp_sep.trans (Iris.BI.sep_mono_left Iris.BI.persistently_elim))
  · exact sepAnd_intro (sepConj_elim_left P Q) (sepConj_elim_right P Q)

/-! ## Frame-Preserving Basic Update (`bupd`, `|==>`) Laws -/

/-- Monadic return / introduction for basic update / view shift (`|==>` / `bupd`): `P ⊢ |==> P`. -/
theorem bupd_intro (P : SepProp) : P ⊢ |==> P := by
  try (unseal_sep0)
  first | done | exact (Iris.bupd_intro)

/-- Monotonicity of basic update / view shift (`|==>` / `bupd`) under entailment. -/
theorem bupd_mono {P Q : SepProp} (h : P ⊢ Q) : (|==> P) ⊢ (|==> Q) := by
  try (unseal_sep0)
  first | done | exact (Iris.bupd_mono h)

/-- Idempotence / flattening of nested basic updates / view shifts (`|==> |==> P = |==> P`). -/
@[simp]
theorem bupd_trans (P : SepProp) : (|==> |==> P) = (|==> P) :=
  sepProp_eq_of_bientails Iris.bupd_idem

/-- Frame a right-hand resource `R` into a basic update / view shift (`|==>` / `bupd`). -/
theorem bupd_frame_r (P R : SepProp) : ((|==> P) ∗ R) ⊢ |==> (P ∗ R) := by
  try (unseal_sep0)
  first | done | exact (Iris.bupd_frame_right)

/-- Frame a left-hand resource `P` into a basic update / view shift (`|==>` / `bupd`). -/
theorem bupd_frame_l (P Q : SepProp) : (P ∗ (|==> Q)) ⊢ |==> (P ∗ Q) := by
  try (unseal_sep0)
  first | done | exact (Iris.bupd_frame_left)

/-- Combine two separating basic updates / view shifts (`|==>` / `bupd`) into one. -/
theorem bupd_sepConj (P Q : SepProp) : ((|==> P) ∗ (|==> Q)) ⊢ |==> (P ∗ Q) := by
  try (unseal_sep0)
  first | done | exact (Iris.bupd_sep)

/-- Pull a basic update / view shift (`|==>` / `bupd`) out of an existential quantifier (`∃ₛ`). -/
theorem bupd_sepExists {α : Sort _} (Φ : α → SepProp) :
    (∃ₛ x, |==> Φ x) ⊢ |==> (∃ₛ x, Φ x) := by
  try (unseal_sep0)
  first | done | exact (Iris.bupd_exist)

/-- Eliminate a basic update / view shift (`|==>` / `bupd`) around a pure proposition (`⌜φ⌝`). -/
theorem bupd_pure_elim_sep {φ : Prop} : (|==> (⌜φ⌝ : SepProp)) ⊢ ⌜φ⌝ := by
  try (unseal_sep0)
  first | done | exact (AtomSep.bupd_pure_elim)

/-- A basic update / view shift (`|==>` / `bupd`) over a pure proposition (`⌜φ⌝`) simplifies to `⌜φ⌝`. -/
@[simp]
theorem bupd_pure (φ : Prop) : (|==> (⌜φ⌝ : SepProp)) = ⌜φ⌝ :=
  Entails.antisymm bupd_pure_elim_sep (bupd_intro ⌜φ⌝)

/-- Strip a basic update / view shift (`|==>` / `bupd`) from a leading pure conjunct (`⌜φ⌝`). -/
theorem bupd_pure_left {φ : Prop} {P : SepProp} :
    ((|==> (⌜φ⌝ : SepProp)) ∗ P) ⊢ (⌜φ⌝ ∗ P) := by
  rw [bupd_pure]; exact Entails.rfl

/-! ## Dynamic Ghost Heap Assertions & Updates (`GName := Nat`) -/

/-- Fresh ghost slot identifier (`Nat`). -/
abbrev GName : Type := Nat

private opaque ownGhostSep_seal :
    { f : (s : GhostSchemaRaw) → GName → GhostSlotCMRA s → SepProp //
      f = fun s γ x => SepProp.ofU (ownGhostSlot s γ x) } :=
  ⟨fun s γ x => SepProp.ofU (ownGhostSlot s γ x), rfl⟩

private def ownGhostSep (s : GhostSchemaRaw) (γ : GName) (x : GhostSlotCMRA s) : SepProp :=
  ownGhostSep_seal.1 s γ x

private theorem ownGhostSep_unseal (s : GhostSchemaRaw) (γ : GName) (x : GhostSlotCMRA s) :
    ownGhostSep s γ x = SepProp.ofU (ownGhostSlot s γ x) :=
  congrFun (congrFun (congrFun ownGhostSep_seal.2 s) γ) x

@[simp] private theorem ownGhostSep_toU (s : GhostSchemaRaw) (γ : GName) (x : GhostSlotCMRA s) :
    (ownGhostSep s γ x).toU = ownGhostSlot s γ x := by
  rw [ownGhostSep_unseal, SepProp.toU_ofU]

local macro "unseal_ghost0" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU, sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU, Dfrac.toIris_full, Dfrac.toIris_discarded, ownGhostSep_toU] at *)

private theorem ownGhostSep_op (s : GhostSchemaRaw) (γ : GName) (x y : GhostSlotCMRA s) :
    ownGhostSep s γ (x • y) = (ownGhostSep s γ x ∗ ownGhostSep s γ y) :=
  sepProp_eq_of_raw (ownGhostSlot_op s γ x y)

private theorem ownGhostSep_validN_zero {s : GhostSchemaRaw} {γ : GName} {x : GhostSlotCMRA s} :
    ownGhostSep s γ x ⊢ ⌜✓{0} x⌝ := by
  try (unseal_ghost0)
  first | done | exact (ownGhostSlot_validN_zero)

private opaque ghostExclNat_seal :
    { f : GName → Nat → SepProp // f = fun (γ : GName) (v : Nat) => ownGhostSep .exclNat γ (.excl ⟨v⟩) } :=
  ⟨fun (γ : GName) (v : Nat) => ownGhostSep .exclNat γ (.excl ⟨v⟩), rfl⟩

/-- Exclusive `Nat` ghost token. -/
def ghostExclNat (γ : GName) (v : Nat) : SepProp :=
  ghostExclNat_seal.1 γ v

private theorem ghostExclNat_unseal (γ : GName) (v : Nat) :
    ghostExclNat γ v = (ownGhostSep .exclNat γ (.excl ⟨v⟩)) :=
  congrFun (congrFun (ghostExclNat_seal.2) γ) v
@[simp] private theorem ghostExclNat_toU (γ : GName) (v : Nat) :
    (ghostExclNat γ v).toU = ownGhostSlot .exclNat γ (.excl ⟨v⟩) := by
  rw [ghostExclNat_unseal, ownGhostSep_toU]

private opaque ghostExclBytes_seal :
    { f : GName → List (BitVec 8) → SepProp // f = fun (γ : GName) (bs : List (BitVec 8)) => ownGhostSep .exclBytes γ (.excl ⟨bs⟩) } :=
  ⟨fun (γ : GName) (bs : List (BitVec 8)) => ownGhostSep .exclBytes γ (.excl ⟨bs⟩), rfl⟩

/-- Exclusive byte-list ghost token. -/
def ghostExclBytes (γ : GName) (bs : List (BitVec 8)) : SepProp :=
  ghostExclBytes_seal.1 γ bs

private theorem ghostExclBytes_unseal (γ : GName) (bs : List (BitVec 8)) :
    ghostExclBytes γ bs = (ownGhostSep .exclBytes γ (.excl ⟨bs⟩)) :=
  congrFun (congrFun (ghostExclBytes_seal.2) γ) bs
@[simp] private theorem ghostExclBytes_toU (γ : GName) (bs : List (BitVec 8)) :
    (ghostExclBytes γ bs).toU = ownGhostSlot .exclBytes γ (.excl ⟨bs⟩) := by
  rw [ghostExclBytes_unseal, ownGhostSep_toU]

private opaque ghostAgreeBytes_seal :
    { f : GName → List (BitVec 8) → SepProp // f = fun (γ : GName) (bs : List (BitVec 8)) => ownGhostSep .agreeBytes γ (Iris.toAgree ⟨bs⟩) } :=
  ⟨fun (γ : GName) (bs : List (BitVec 8)) => ownGhostSep .agreeBytes γ (Iris.toAgree ⟨bs⟩), rfl⟩

/-- Persistent agreement byte-list ghost token. -/
def ghostAgreeBytes (γ : GName) (bs : List (BitVec 8)) : SepProp :=
  ghostAgreeBytes_seal.1 γ bs

private theorem ghostAgreeBytes_unseal (γ : GName) (bs : List (BitVec 8)) :
    ghostAgreeBytes γ bs = (ownGhostSep .agreeBytes γ (Iris.toAgree ⟨bs⟩)) :=
  congrFun (congrFun (ghostAgreeBytes_seal.2) γ) bs
@[simp] private theorem ghostAgreeBytes_toU (γ : GName) (bs : List (BitVec 8)) :
    (ghostAgreeBytes γ bs).toU = ownGhostSlot .agreeBytes γ (Iris.toAgree ⟨bs⟩) := by
  rw [ghostAgreeBytes_unseal, ownGhostSep_toU]

private opaque ghostDfracNat_seal :
    { f : GName → Dfrac → Nat → SepProp // f = fun (γ : GName) (dq : Dfrac) (v : Nat) => ownGhostSep .dfracNat γ (dq.toIris, Iris.toAgree ⟨v⟩) } :=
  ⟨fun (γ : GName) (dq : Dfrac) (v : Nat) => ownGhostSep .dfracNat γ (dq.toIris, Iris.toAgree ⟨v⟩), rfl⟩

/-- Discardable-fraction `Nat` ghost token. -/
def ghostDfracNat (γ : GName) (dq : Dfrac) (v : Nat) : SepProp :=
  ghostDfracNat_seal.1 γ dq v

private theorem ghostDfracNat_unseal (γ : GName) (dq : Dfrac) (v : Nat) :
    ghostDfracNat γ dq v = (ownGhostSep .dfracNat γ (dq.toIris, Iris.toAgree ⟨v⟩)) :=
  congrFun (congrFun (congrFun (ghostDfracNat_seal.2) γ) dq) v
@[simp] private theorem ghostDfracNat_toU (γ : GName) (dq : Dfrac) (v : Nat) :
    (ghostDfracNat γ dq v).toU = ownGhostSlot .dfracNat γ (dq.toIris, Iris.toAgree ⟨v⟩) := by
  rw [ghostDfracNat_unseal, ownGhostSep_toU]

private opaque ghostDfracBytes_seal :
    { f : GName → Dfrac → List (BitVec 8) → SepProp // f = fun (γ : GName) (dq : Dfrac) (bs : List (BitVec 8)) => ownGhostSep .dfracBytes γ (dq.toIris, Iris.toAgree ⟨bs⟩) } :=
  ⟨fun (γ : GName) (dq : Dfrac) (bs : List (BitVec 8)) => ownGhostSep .dfracBytes γ (dq.toIris, Iris.toAgree ⟨bs⟩), rfl⟩

/-- Discardable-fraction byte-list ghost token. -/
def ghostDfracBytes (γ : GName) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  ghostDfracBytes_seal.1 γ dq bs

private theorem ghostDfracBytes_unseal (γ : GName) (dq : Dfrac) (bs : List (BitVec 8)) :
    ghostDfracBytes γ dq bs = (ownGhostSep .dfracBytes γ (dq.toIris, Iris.toAgree ⟨bs⟩)) :=
  congrFun (congrFun (congrFun (ghostDfracBytes_seal.2) γ) dq) bs
@[simp] private theorem ghostDfracBytes_toU (γ : GName) (dq : Dfrac) (bs : List (BitVec 8)) :
    (ghostDfracBytes γ dq bs).toU = ownGhostSlot .dfracBytes γ (dq.toIris, Iris.toAgree ⟨bs⟩) := by
  rw [ghostDfracBytes_unseal, ownGhostSep_toU]

private opaque ghostNatMapAuth_seal :
    { f : GName → (Nat → Option (List (BitVec 8))) → SepProp // f = fun (γ : GName) (m : Nat → Option (List (BitVec 8))) => ownGhostSep .authNatMap γ (View.Auth (.own 1) ⟨m⟩) } :=
  ⟨fun (γ : GName) (m : Nat → Option (List (BitVec 8))) => ownGhostSep .authNatMap γ (View.Auth (.own 1) ⟨m⟩), rfl⟩

/-- Authoritative `Nat → Option (List (BitVec 8))` ghost map ownership. -/
def ghostNatMapAuth (γ : GName) (m : Nat → Option (List (BitVec 8))) : SepProp :=
  ghostNatMapAuth_seal.1 γ m

private theorem ghostNatMapAuth_unseal (γ : GName) (m : Nat → Option (List (BitVec 8))) :
    ghostNatMapAuth γ m = (ownGhostSep .authNatMap γ (View.Auth (.own 1) ⟨m⟩)) :=
  congrFun (congrFun (ghostNatMapAuth_seal.2) γ) m
@[simp] private theorem ghostNatMapAuth_toU (γ : GName) (m : Nat → Option (List (BitVec 8))) :
    (ghostNatMapAuth γ m).toU = ownGhostSlot .authNatMap γ (View.Auth (.own 1) ⟨m⟩) := by
  rw [ghostNatMapAuth_unseal, ownGhostSep_toU]

private opaque ghostNatMapFrag_seal :
    { f : GName → Nat → Dfrac → List (BitVec 8) → SepProp // f = fun (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) => ownGhostSep .authNatMap γ (View.Frag (Iris.GenMap.singleton k (dq.toIris, Iris.toAgree ⟨bs⟩))) } :=
  ⟨fun (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) => ownGhostSep .authNatMap γ (View.Frag (Iris.GenMap.singleton k (dq.toIris, Iris.toAgree ⟨bs⟩))), rfl⟩

/-- Per-key fragment of a `Nat → Option (List (BitVec 8))` ghost map. -/
def ghostNatMapFrag (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  ghostNatMapFrag_seal.1 γ k dq bs

private theorem ghostNatMapFrag_unseal (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) :
    ghostNatMapFrag γ k dq bs = (ownGhostSep .authNatMap γ (View.Frag (Iris.GenMap.singleton k (dq.toIris, Iris.toAgree ⟨bs⟩)))) :=
  congrFun (congrFun (congrFun (congrFun (ghostNatMapFrag_seal.2) γ) k) dq) bs
@[simp] private theorem ghostNatMapFrag_toU (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) :
    (ghostNatMapFrag γ k dq bs).toU = ownGhostSlot .authNatMap γ (View.Frag (Iris.GenMap.singleton k (dq.toIris, Iris.toAgree ⟨bs⟩))) := by
  rw [ghostNatMapFrag_unseal, ownGhostSep_toU]

local macro "unseal_ghost" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU, sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU, Dfrac.toIris_full, Dfrac.toIris_discarded, ownGhostSep_toU, ghostExclNat_toU, ghostExclBytes_toU, ghostAgreeBytes_toU, ghostDfracNat_toU, ghostDfracBytes_toU, ghostNatMapAuth_toU, ghostNatMapFrag_toU] at *)

instance sepPersistent_ghostAgreeBytes (γ : GName) (bs : List (BitVec 8)) :
    SepPersistent (ghostAgreeBytes γ bs) :=
  sepPersistent_of_coreId (coreId_ownGhostSlot (s := .agreeBytes) (γ := γ)
    (x := Iris.toAgree ⟨bs⟩))

instance sepPersistent_ghostDfracNat_discarded (γ : GName) (v : Nat) :
    SepPersistent (ghostDfracNat γ .discarded v) :=
  sepPersistent_of_coreId (coreId_ownGhostSlot (s := .dfracNat) (γ := γ)
    (x := (.discard, Iris.toAgree ⟨v⟩)))

instance sepPersistent_ghostDfracBytes_discarded (γ : GName) (bs : List (BitVec 8)) :
    SepPersistent (ghostDfracBytes γ .discarded bs) :=
  sepPersistent_of_coreId (coreId_ownGhostSlot (s := .dfracBytes) (γ := γ)
    (x := (.discard, Iris.toAgree ⟨bs⟩)))

instance sepPersistent_ghostNatMapFrag_discarded (γ : GName) (k : Nat) (bs : List (BitVec 8)) :
    SepPersistent (ghostNatMapFrag γ k .discarded bs) := by
  refine sepPersistent_of_coreId ?_
  have hfrag : Iris.CMRA.CoreId
      (View.Frag (Iris.GenMap.singleton k ((.discard : Iris.DFrac), Iris.toAgree (DiscreteVal.mk bs))) :
        View NatMapViewRel) := by
    refine ⟨congrArg Option.some (congrArg View.Frag ?_)⟩
    apply Iris.GenMap.ext; funext k'
    change ((Iris.GenMap.singleton k ((.discard : Iris.DFrac), Iris.toAgree (DiscreteVal.mk bs))).car k').bind
      Iris.CMRA.pcore = _
    by_cases hk : k' = k
    · subst hk; rw [Iris.GenMap.singleton_map_in]; rfl
    · rw [Iris.GenMap.singleton_map_none hk]; rfl
  exact coreId_ownGhostSlot (s := .authNatMap) (γ := γ) (hx := hfrag)

theorem ghostExclNat_alloc (v : Nat) :
    emp ⊢ |==> ∃ₛ γ, ghostExclNat γ v := by
  try (unseal_ghost)
  first | done | exact (ownGhostSlot_alloc .exclNat (.excl ⟨v⟩) trivial)

theorem ghostExclNat_update (γ : GName) (v v' : Nat) :
    ghostExclNat γ v ⊢ |==> ghostExclNat γ v' := by
  try (unseal_ghost)
  first | done | exact (ownGhostSlot_bupd_update (excl_update v v'))

theorem ghostExclNat_disjoint (γ : GName) (v1 v2 : Nat) :
    (ghostExclNat γ v1 ∗ ghostExclNat γ v2) ⊢ ⌜False⌝ := by
  simp only [ghostExclNat_unseal]
  rw [← ownGhostSep_op]
  exact Entails.trans ownGhostSep_validN_zero (pure_elim fun hv => False.elim hv)

theorem ghostExclBytes_alloc (bs : List (BitVec 8)) :
    emp ⊢ |==> ∃ₛ γ, ghostExclBytes γ bs := by
  try (unseal_ghost)
  first | done | exact (ownGhostSlot_alloc .exclBytes (.excl ⟨bs⟩) trivial)

theorem ghostExclBytes_update (γ : GName) (bs bs' : List (BitVec 8)) :
    ghostExclBytes γ bs ⊢ |==> ghostExclBytes γ bs' := by
  try (unseal_ghost)
  first | done | exact (ownGhostSlot_bupd_update (excl_update bs bs'))

theorem ghostExclBytes_disjoint (γ : GName) (bs1 bs2 : List (BitVec 8)) :
    (ghostExclBytes γ bs1 ∗ ghostExclBytes γ bs2) ⊢ ⌜False⌝ := by
  simp only [ghostExclBytes_unseal]
  rw [← ownGhostSep_op]
  exact Entails.trans ownGhostSep_validN_zero (pure_elim fun hv => False.elim hv)

theorem ghostAgreeBytes_alloc (bs : List (BitVec 8)) :
    emp ⊢ |==> ∃ₛ γ, ghostAgreeBytes γ bs := by
  try (unseal_ghost)
  first | done | exact (ownGhostSlot_alloc .agreeBytes (Iris.toAgree ⟨bs⟩) Iris.Agree.toAgree_valid)

theorem ghostAgreeBytes_agree (γ : GName) (bs1 bs2 : List (BitVec 8)) :
    (ghostAgreeBytes γ bs1 ∗ ghostAgreeBytes γ bs2) ⊢ ⌜bs1 = bs2⌝ := by
  simp only [ghostAgreeBytes_unseal]
  rw [← ownGhostSep_op]
  refine Entails.trans ownGhostSep_validN_zero (pure_elim fun hv => pure_intro ?_)
  exact congrArg DiscreteVal.val (Iris.toAgree.inj (Iris.Agree.op_invN hv))

theorem ghostDfracNat_alloc (v : Nat) :
    emp ⊢ |==> ∃ₛ γ, ghostDfracNat γ .full v := by
  simp only [ghostDfracNat_unseal]
  simp only [Dfrac.toIris_full]
  try (unseal_ghost)
  exact ownGhostSlot_alloc .dfracNat (.own 1, Iris.toAgree ⟨v⟩)
    ⟨Iris.DFrac.valid_own_one, Iris.Agree.toAgree_valid⟩

theorem ghostDfracNat_split_own (γ : GName) (q1 q2 : Qp) (v : Nat) :
    ghostDfracNat γ (.own (q1 + q2)) v =
      (ghostDfracNat γ (.own q1) v ∗ ghostDfracNat γ (.own q2) v) := by
  simp only [ghostDfracNat_unseal]
  rw [← ownGhostSep_op]
  exact congrArg (ownGhostSep .dfracNat γ)
    (Prod.ext (Dfrac.toIris_own_add q1 q2) (Iris.Agree.idemp (x := Iris.toAgree (DiscreteVal.mk v))).symm)

theorem ghostDfracNat_persist (γ : GName) (dq : Dfrac) (v : Nat) :
    ghostDfracNat γ dq v ⊢ |==> ghostDfracNat γ .discarded v := by
  try (unseal_ghost)
  first | done | exact (ownGhostSlot_bupd_update (dfrac_agree_persist_update dq.toIris v))

theorem ghostDfracNat_update (γ : GName) (v v' : Nat) :
    ghostDfracNat γ .full v ⊢ |==> ghostDfracNat γ .full v' := by
  simp only [ghostDfracNat_unseal]
  rw [Dfrac.toIris_full]
  try (unseal_ghost)
  exact ownGhostSlot_bupd_update (dfrac_agree_own_one_update v v')

theorem ghostDfracNat_agree (γ : GName) (dq1 dq2 : Dfrac) (v1 v2 : Nat) :
    (ghostDfracNat γ dq1 v1 ∗ ghostDfracNat γ dq2 v2) ⊢ ⌜v1 = v2⌝ := by
  simp only [ghostDfracNat_unseal]
  rw [← ownGhostSep_op]
  refine Entails.trans ownGhostSep_validN_zero (pure_elim fun hv => pure_intro ?_)
  exact congrArg DiscreteVal.val (Iris.toAgree.inj (Iris.Agree.op_invN hv.2))

theorem ghostDfracBytes_alloc (bs : List (BitVec 8)) :
    emp ⊢ |==> ∃ₛ γ, ghostDfracBytes γ .full bs := by
  simp only [ghostDfracBytes_unseal]
  simp only [Dfrac.toIris_full]
  try (unseal_ghost)
  exact ownGhostSlot_alloc .dfracBytes (.own 1, Iris.toAgree ⟨bs⟩)
    ⟨Iris.DFrac.valid_own_one, Iris.Agree.toAgree_valid⟩

theorem ghostDfracBytes_split_own (γ : GName) (q1 q2 : Qp) (bs : List (BitVec 8)) :
    ghostDfracBytes γ (.own (q1 + q2)) bs =
      (ghostDfracBytes γ (.own q1) bs ∗ ghostDfracBytes γ (.own q2) bs) := by
  simp only [ghostDfracBytes_unseal]
  rw [← ownGhostSep_op]
  exact congrArg (ownGhostSep .dfracBytes γ)
    (Prod.ext (Dfrac.toIris_own_add q1 q2) (Iris.Agree.idemp (x := Iris.toAgree (DiscreteVal.mk bs))).symm)

theorem ghostDfracBytes_persist (γ : GName) (dq : Dfrac) (bs : List (BitVec 8)) :
    ghostDfracBytes γ dq bs ⊢ |==> ghostDfracBytes γ .discarded bs := by
  try (unseal_ghost)
  first | done | exact (ownGhostSlot_bupd_update (dfrac_agree_persist_update dq.toIris bs))

theorem ghostDfracBytes_update (γ : GName) (bs bs' : List (BitVec 8)) :
    ghostDfracBytes γ .full bs ⊢ |==> ghostDfracBytes γ .full bs' := by
  simp only [ghostDfracBytes_unseal]
  rw [Dfrac.toIris_full]
  try (unseal_ghost)
  exact ownGhostSlot_bupd_update (dfrac_agree_own_one_update bs bs')

theorem ghostDfracBytes_agree (γ : GName) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    (ghostDfracBytes γ dq1 bs1 ∗ ghostDfracBytes γ dq2 bs2) ⊢ ⌜bs1 = bs2⌝ := by
  simp only [ghostDfracBytes_unseal]
  rw [← ownGhostSep_op]
  refine Entails.trans ownGhostSep_validN_zero (pure_elim fun hv => pure_intro ?_)
  exact congrArg DiscreteVal.val (Iris.toAgree.inj (Iris.Agree.op_invN hv.2))

theorem ghostNatMap_alloc_empty :
    emp ⊢ |==> ∃ₛ γ, ghostNatMapAuth γ (fun _ => none) := by
  try (unseal_ghost)
  first | done | exact (ownGhostSlot_alloc .authNatMap (View.Auth (.own 1) ⟨fun _ => none⟩) natMap_auth_empty_valid)

theorem ghostNatMap_insert {γ : GName} {m : Nat → Option (List (BitVec 8))}
    {k : Nat} (bs : List (BitVec 8)) (hfresh : m k = none) :
    ghostNatMapAuth γ m ⊢
      |==> (ghostNatMapAuth γ (fun k' => if k' = k then some bs else m k') ∗
            ghostNatMapFrag γ k .full bs) := by
  simp only [ghostNatMapAuth_unseal, ghostNatMapFrag_unseal]
  rw [Dfrac.toIris_full, ← ownGhostSep_op]
  try (unseal_ghost)
  exact ownGhostSlot_bupd_update (natMap_insert_update m k bs hfresh)

theorem ghostNatMap_update {γ : GName} {m : Nat → Option (List (BitVec 8))}
    {k : Nat} (bs bs' : List (BitVec 8)) :
    (ghostNatMapAuth γ m ∗ ghostNatMapFrag γ k .full bs) ⊢
      |==> (ghostNatMapAuth γ (fun k' => if k' = k then some bs' else m k') ∗
            ghostNatMapFrag γ k .full bs') := by
  simp only [ghostNatMapAuth_unseal, ghostNatMapFrag_unseal]
  rw [Dfrac.toIris_full, ← ownGhostSep_op, ← ownGhostSep_op]
  try (unseal_ghost)
  exact ownGhostSlot_bupd_update (natMap_update_key m k bs bs')

theorem ghostNatMap_lookup {γ : GName} {m : Nat → Option (List (BitVec 8))}
    {k : Nat} {dq : Dfrac} {bs : List (BitVec 8)} :
    (ghostNatMapAuth γ m ∗ ghostNatMapFrag γ k dq bs) ⊢ ⌜m k = some bs⌝ := by
  simp only [ghostNatMapAuth_unseal, ghostNatMapFrag_unseal]
  rw [← ownGhostSep_op]
  exact Entails.trans ownGhostSep_validN_zero (pure_elim fun hv => pure_intro (natMap_lookup_validN_zero hv))

theorem ghostNatMapFrag_persist (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) :
    ghostNatMapFrag γ k dq bs ⊢ |==> ghostNatMapFrag γ k .discarded bs := by
  try (unseal_ghost)
  first | done | exact (ownGhostSlot_bupd_update (natMap_frag_persist_update k dq.toIris bs))

theorem ghostNatMapFrag_split_own (γ : GName) (k : Nat) (q1 q2 : Qp) (bs : List (BitVec 8)) :
    ghostNatMapFrag γ k (.own (q1 + q2)) bs =
      (ghostNatMapFrag γ k (.own q1) bs ∗ ghostNatMapFrag γ k (.own q2) bs) := by
  simp only [ghostNatMapFrag_unseal]
  rw [← ownGhostSep_op]
  apply congrArg (ownGhostSep .authNatMap γ)
  apply congrArg View.Frag
  rw [Iris.GenMap.singleton_map_op]
  exact congrArg (Iris.GenMap.singleton k)
    (Prod.ext (Dfrac.toIris_own_add q1 q2) (Iris.Agree.idemp (x := Iris.toAgree (DiscreteVal.mk bs))).symm)

/-! ## Machine Resource Assertions & Splitting / Freezing / Agreement Laws -/

private opaque ownFragSep_seal :
    { fn : MachineFrag → SepProp // fn = fun f => SepProp.ofU (ownFrag f) } :=
  ⟨fun f => SepProp.ofU (ownFrag f), rfl⟩

private def ownFragSep (f : MachineFrag) : SepProp :=
  ownFragSep_seal.1 f

private theorem ownFragSep_unseal (f : MachineFrag) :
    ownFragSep f = SepProp.ofU (ownFrag f) :=
  congrFun ownFragSep_seal.2 f

@[simp] private theorem ownFragSep_toU (f : MachineFrag) :
    (ownFragSep f).toU = ownFrag f := by
  rw [ownFragSep_unseal, SepProp.toU_ofU]

local macro "unseal_frag0" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU, sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU, Dfrac.toIris_full, Dfrac.toIris_discarded, ownGhostSep_toU, ghostExclNat_toU, ghostExclBytes_toU, ghostAgreeBytes_toU, ghostDfracNat_toU, ghostDfracBytes_toU, ghostNatMapAuth_toU, ghostNatMapFrag_toU, ownFragSep_toU] at *)

private theorem ownFragSep_unit : ownFragSep ({} : MachineFrag) = emp :=
  sepProp_eq_of_raw ownFrag_unit

private theorem ownFragSep_op (f1 f2 : MachineFrag) :
    ownFragSep (f1 • f2) = (ownFragSep f1 ∗ ownFragSep f2) :=
  sepProp_eq_of_raw (ownFrag_op f1 f2)

/-- Count of closed (`none`) dynamic file-descriptor slots in `[3, 1024)`. -/
@[expose] def countFreeDynamicFds (fs : FsState) : Nat :=
  (List.range (FsState.maxOpenFds - 3)).countP fun i =>
    fs.fds (BitVec.ofNat 64 (i + 3)) == none

private noncomputable opaque countFreeVaSlotsAt_seal :
    { f : VaGranularity → Memory → Nat // f = fun (g : VaGranularity) (m : Memory) => freeVaSlotsAt g m } :=
  ⟨fun (g : VaGranularity) (m : Memory) => freeVaSlotsAt g m, rfl⟩

/-- Count of completely unmapped virtual-address slots at granularity `g`. -/
noncomputable def countFreeVaSlotsAt (g : VaGranularity) (m : Memory) : Nat :=
  countFreeVaSlotsAt_seal.1 g m

private theorem countFreeVaSlotsAt_unseal (g : VaGranularity) (m : Memory) :
    countFreeVaSlotsAt g m = (freeVaSlotsAt g m) :=
  congrFun (congrFun (countFreeVaSlotsAt_seal.2) g) m

/-- Count of completely unmapped 64 GiB virtual-address slots in `[2^36, 2^48 - 2^36)`. -/
noncomputable def countFreeVaSlots (m : Memory) : Nat :=
  countFreeVaSlotsAt .gib64 m

@[simp] theorem countFreeVaSlotsAt_gib64 (m : Memory) :
    countFreeVaSlotsAt .gib64 m = countFreeVaSlots m := by
  unfold countFreeVaSlots; rfl

/-- If every virtual address `≥ 2 ^ 38` outside a contiguous window `[wLo, wLo + wLen)` of length
    `wLen ≤ 2 * g.slotBytes` is unmapped (`m.perm a = none`), then at least `g.initSupply` VA slots
    at granularity `g` are free. -/
theorem countFreeVaSlotsAt_ge_initSupply_of_window2 (g : VaGranularity) {m : Memory}
    {wLo wLen : Nat}
    (hwLen : wLen ≤ 2 * g.slotBytes)
    (hunm : ∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat →
      (a.toNat < wLo ∨ wLo + wLen ≤ a.toNat) → m.perm a = none) :
    g.initSupply ≤ countFreeVaSlotsAt g m := by
  simp only [countFreeVaSlotsAt_unseal]
  exact freeVaSlotsAt_ge_initSupply_of_window2 g hwLen hunm

/-- If every virtual address `≥ 2 ^ 38` outside a contiguous window `[wLo, wLo + wLen)` of length
    `wLen ≤ g.slotBytes` is unmapped (`m.perm a = none`), then at least `g.initSupply` VA slots at
    granularity `g` are free (`3998` at `.gib64`, `130800` at `.gib2`). -/
theorem countFreeVaSlotsAt_ge_initSupply_of_window (g : VaGranularity) {m : Memory}
    {wLo wLen : Nat}
    (hwLen : wLen ≤ g.slotBytes)
    (hunm : ∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat →
      (a.toNat < wLo ∨ wLo + wLen ≤ a.toNat) → m.perm a = none) :
    g.initSupply ≤ countFreeVaSlotsAt g m := by
  simp only [countFreeVaSlotsAt_unseal]
  exact freeVaSlotsAt_ge_initSupply_of_window g hwLen hunm

/-- If every virtual address `≥ 2 ^ 38` outside a contiguous window `[wLo, wLo + wLen)` of length
    `wLen ≤ 2 ^ 36` is unmapped (`m.perm a = none`), then at least `3998` 64 GiB VA slots are free. -/
theorem countFreeVaSlots_ge_3998_of_window {m : Memory} {wLo wLen : Nat}
    (hwLen : wLen ≤ 2 ^ 36)
    (hunm : ∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat →
      (a.toNat < wLo ∨ wLo + wLen ≤ a.toNat) → m.perm a = none) :
    3998 ≤ countFreeVaSlots m := by
  unfold countFreeVaSlots
  exact countFreeVaSlotsAt_ge_initSupply_of_window .gib64 hwLen hunm

/-- Standard input descriptor entry (`fd = 0`) at byte offset `pos`. -/
@[expose] def stdinFdEntry (pos : Nat) : FdEntry :=
  { path := "", accMode := .rdonly, append := false, cloexec := false, offset := pos, kind := .stdio }

/-- Standard output/error descriptor entry (`fd = 1` or `fd = 2`). -/
@[expose] def stdioOutFdEntry : FdEntry :=
  { path := "", accMode := .wronly, append := true, cloexec := false, offset := 0, kind := .stdio }

/-- Canonical 32-bit machine encoding of `SVC #0` (`0xd4000001`). -/
@[expose] def svc0InstrWord : BitVec 32 := 0xd4000001#32

/-- Half-open virtual-address range predicate `[addr, addr + len)` modulo `2 ^ 64`. -/
@[expose] def addrRangeDom (addr : BitVec 64) (len : Nat) : BitVec 64 → Bool :=
  fun a => decide ((a - addr).toNat < len)

private opaque regsOwn_seal :
    { f : MachineRegs → SepProp // f = fun (rb : MachineRegs) => ownFragSep (fragRegs rb) } :=
  ⟨fun (rb : MachineRegs) => ownFragSep (fragRegs rb), rfl⟩

/-- Exclusive ownership of the architectural GPR/SIMD/NZCV/FPSR register bank `rb`. -/
def regsOwn (rb : MachineRegs) : SepProp :=
  regsOwn_seal.1 rb

private theorem regsOwn_unseal (rb : MachineRegs) :
    regsOwn rb = (ownFragSep (fragRegs rb)) :=
  congrFun (regsOwn_seal.2) rb
@[simp] private theorem regsOwn_toU (rb : MachineRegs) :
    (regsOwn rb).toU = ownFrag (fragRegs rb) := by
  rw [regsOwn_unseal, ownFragSep_toU]

private opaque tpidrOwn_seal :
    { f : Dfrac → BitVec 64 → SepProp // f = fun (dq : Dfrac) (tp : BitVec 64) => ownFragSep (fragTpidr dq.toIris tp) } :=
  ⟨fun (dq : Dfrac) (tp : BitVec 64) => ownFragSep (fragTpidr dq.toIris tp), rfl⟩

/-- Discardable-fraction ownership of `TPIDR_EL0`. -/
def tpidrOwn (dq : Dfrac) (tp : BitVec 64) : SepProp :=
  tpidrOwn_seal.1 dq tp

private theorem tpidrOwn_unseal (dq : Dfrac) (tp : BitVec 64) :
    tpidrOwn dq tp = (ownFragSep (fragTpidr dq.toIris tp)) :=
  congrFun (congrFun (tpidrOwn_seal.2) dq) tp
@[simp] private theorem tpidrOwn_toU (dq : Dfrac) (tp : BitVec 64) :
    (tpidrOwn dq tp).toU = ownFrag (fragTpidr dq.toIris tp) := by
  rw [tpidrOwn_unseal, ownFragSep_toU]

private opaque ptsTo_seal :
    { f : BitVec 64 → Dfrac → List (BitVec 8) → SepProp // f = fun (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) => ownFragSep (fragPtsTo addr dq.toIris bs) } :=
  ⟨fun (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) => ownFragSep (fragPtsTo addr dq.toIris bs), rfl⟩

/--Initialized byte-granular memory slice `[addr, addr + bs.length)` with fraction `dq`. -/
def ptsTo (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  ptsTo_seal.1 addr dq bs

private theorem ptsTo_unseal (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs = (ownFragSep (fragPtsTo addr dq.toIris bs)) :=
  congrFun (congrFun (congrFun (ptsTo_seal.2) addr) dq) bs
@[simp] private theorem ptsTo_toU (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    (ptsTo addr dq bs).toU = ownFrag (fragPtsTo addr dq.toIris bs) := by
  rw [ptsTo_unseal, ownFragSep_toU]

private opaque ptsToUninit_seal :
    { f : BitVec 64 → Nat → SepProp // f = fun (addr : BitVec 64) (len : Nat) => ownFragSep (fragPtsToUninit addr len) } :=
  ⟨fun (addr : BitVec 64) (len : Nat) => ownFragSep (fragPtsToUninit addr len), rfl⟩

/-- Uninitialized writable byte-granular memory slice `[addr, addr + len)` (`Perm.rw`, arbitrary
    byte contents and `lazyFree` state). -/
def ptsToUninit (addr : BitVec 64) (len : Nat) : SepProp :=
  ptsToUninit_seal.1 addr len

private theorem ptsToUninit_unseal (addr : BitVec 64) (len : Nat) :
    ptsToUninit addr len = (ownFragSep (fragPtsToUninit addr len)) :=
  congrFun (congrFun (ptsToUninit_seal.2) addr) len
@[simp] private theorem ptsToUninit_toU (addr : BitVec 64) (len : Nat) :
    (ptsToUninit addr len).toU = ownFrag (fragPtsToUninit addr len) := by
  rw [ptsToUninit_unseal, ownFragSep_toU]

private opaque codeAt_seal :
    { f : BitVec 64 → List (BitVec 8) → SepProp // f = fun (addr : BitVec 64) (bs : List (BitVec 8)) => ownFragSep (fragCodeAt addr bs) } :=
  ⟨fun (addr : BitVec 64) (bs : List (BitVec 8)) => ownFragSep (fragCodeAt addr bs), rfl⟩

/-- Persistent executable code slice `[addr, addr + bs.length)` (`Perm.rx`). -/
def codeAt (addr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  codeAt_seal.1 addr bs

private theorem codeAt_unseal (addr : BitVec 64) (bs : List (BitVec 8)) :
    codeAt addr bs = (ownFragSep (fragCodeAt addr bs)) :=
  congrFun (congrFun (codeAt_seal.2) addr) bs
@[simp] private theorem codeAt_toU (addr : BitVec 64) (bs : List (BitVec 8)) :
    (codeAt addr bs).toU = ownFrag (fragCodeAt addr bs) := by
  rw [codeAt_unseal, ownFragSep_toU]

private opaque protNoneRange_seal :
    { f : BitVec 64 → Nat → SepProp // f = fun (addr : BitVec 64) (len : Nat) => ownFragSep (fragProtNone addr len) } :=
  ⟨fun (addr : BitVec 64) (len : Nat) => ownFragSep (fragProtNone addr len), rfl⟩

/-- Exclusive `PROT_NONE` guard/reservation slice `[addr, addr + len)` (`Perm.protNone`, non-frozen). -/
def protNoneRange (addr : BitVec 64) (len : Nat) : SepProp :=
  protNoneRange_seal.1 addr len

private theorem protNoneRange_unseal (addr : BitVec 64) (len : Nat) :
    protNoneRange addr len = (ownFragSep (fragProtNone addr len)) :=
  congrFun (congrFun (protNoneRange_seal.2) addr) len
@[simp] private theorem protNoneRange_toU (addr : BitVec 64) (len : Nat) :
    (protNoneRange addr len).toU = ownFrag (fragProtNone addr len) := by
  rw [protNoneRange_unseal, ownFragSep_toU]

private opaque anonRange_seal :
    { f : BitVec 64 → Nat → SepProp // f = fun (addr : BitVec 64) (len : Nat) => ownFragSep (fragAnonRange addr len) } :=
  ⟨fun (addr : BitVec 64) (len : Nat) => ownFragSep (fragAnonRange addr len), rfl⟩

/-- Exclusive witness that `[addr, addr + len)` consists of anonymous VM pages (`isAnon = true`). -/
def anonRange (addr : BitVec 64) (len : Nat) : SepProp :=
  anonRange_seal.1 addr len

private theorem anonRange_unseal (addr : BitVec 64) (len : Nat) :
    anonRange addr len = (ownFragSep (fragAnonRange addr len)) :=
  congrFun (congrFun (anonRange_seal.2) addr) len
@[simp] private theorem anonRange_toU (addr : BitVec 64) (len : Nat) :
    (anonRange addr len).toU = ownFrag (fragAnonRange addr len) := by
  rw [anonRange_unseal, ownFragSep_toU]

private opaque vaSlotsAt_seal :
    { f : VaGranularity → Nat → SepProp // f = fun (g : VaGranularity) (k : Nat) => ownFragSep (fragVaSlotsAt g k) } :=
  ⟨fun (g : VaGranularity) (k : Nat) => ownFragSep (fragVaSlotsAt g k), rfl⟩

/-- Additive credit for unmapped virtual-address space at granularity `g`. -/
def vaSlotsAt (g : VaGranularity) (k : Nat) : SepProp :=
  vaSlotsAt_seal.1 g k

private theorem vaSlotsAt_unseal (g : VaGranularity) (k : Nat) :
    vaSlotsAt g k = (ownFragSep (fragVaSlotsAt g k)) :=
  congrFun (congrFun (vaSlotsAt_seal.2) g) k
@[simp] private theorem vaSlotsAt_toU (g : VaGranularity) (k : Nat) :
    (vaSlotsAt g k).toU = ownFrag (fragVaSlotsAt g k) := by
  rw [vaSlotsAt_unseal, ownFragSep_toU]

/-- Additive credit for unmapped 64 GiB virtual-address slots (`VaSlotUnmapped`). -/
def vaSlots (k : Nat) : SepProp :=
  vaSlotsAt .gib64 k

private theorem vaSlots_unseal (k : Nat) : vaSlots k = ownFragSep (fragVaSlots k) := vaSlotsAt_unseal .gib64 k
@[simp] private theorem vaSlots_toU (k : Nat) : (vaSlots k).toU = ownFrag (fragVaSlots k) := vaSlotsAt_toU .gib64 k

/-- Specializing `vaSlotsAt` to 64 GiB granularity (`.gib64`) equals `vaSlots`. -/
@[simp] theorem vaSlotsAt_gib64 (k : Nat) : vaSlotsAt .gib64 k = vaSlots k := by rfl

private opaque vmaTokenAt_seal :
    { f : VaGranularity → BitVec 64 → Nat → SepProp // f = fun (g : VaGranularity) (addr : BitVec 64) (size : Nat) => ownFragSep (fragVmaTokenAt g addr size) } :=
  ⟨fun (g : VaGranularity) (addr : BitVec 64) (size : Nat) => ownFragSep (fragVmaTokenAt g addr size), rfl⟩

/-- Redeemable VA-slot accounting token at granularity `g` for `[addr, addr + size)`
    (`size ≤ g.slotBytes`), minted by `step_sys_mmap_anon_rw_vma_at` /
    `step_sys_mmap_anon_rw_zero_vma_at` in exchange for `vaSlotsAt g 2` and redeemed by
    `step_sys_munmap_vma_at` back into `vaSlotsAt g 2`. -/
def vmaTokenAt (g : VaGranularity) (addr : BitVec 64) (size : Nat) : SepProp :=
  vmaTokenAt_seal.1 g addr size

private theorem vmaTokenAt_unseal (g : VaGranularity) (addr : BitVec 64) (size : Nat) :
    vmaTokenAt g addr size = (ownFragSep (fragVmaTokenAt g addr size)) :=
  congrFun (congrFun (congrFun (vmaTokenAt_seal.2) g) addr) size
@[simp] private theorem vmaTokenAt_toU (g : VaGranularity) (addr : BitVec 64) (size : Nat) :
    (vmaTokenAt g addr size).toU = ownFrag (fragVmaTokenAt g addr size) := by
  rw [vmaTokenAt_unseal, ownFragSep_toU]

/-- Redeemable VA-slot accounting token for `[addr, addr + size)` (`size ≤ 2 ^ 36`), minted by
    `step_sys_mmap_anon_rw_vma` / `step_sys_mmap_anon_rw_zero_vma` in exchange for `vaSlots 2`
    and redeemed by `step_sys_munmap_vma` back into `vaSlots 2`. -/
def vmaToken (addr : BitVec 64) (size : Nat) : SepProp :=
  vmaTokenAt .gib64 addr size

private theorem vmaToken_unseal (addr : BitVec 64) (size : Nat) : vmaToken addr size = ownFragSep (fragVmaToken addr size) := vmaTokenAt_unseal .gib64 addr size
@[simp] private theorem vmaToken_toU (addr : BitVec 64) (size : Nat) : (vmaToken addr size).toU = ownFrag (fragVmaToken addr size) := vmaTokenAt_toU .gib64 addr size

/-- Specializing `vmaTokenAt` to 64 GiB granularity (`.gib64`) equals `vmaToken`. -/
@[simp] theorem vmaTokenAt_gib64 (addr : BitVec 64) (size : Nat) :
    vmaTokenAt .gib64 addr size = vmaToken addr size := by rfl

private opaque sigActionsOwn_seal :
    { f : (BitVec 32 → SigAction) → SepProp // f = fun (acts : BitVec 32 → SigAction) => ownFragSep (fragSigActions acts) } :=
  ⟨fun (acts : BitVec 32 → SigAction) => ownFragSep (fragSigActions acts), rfl⟩

/-- Exclusive ownership of the Linux signal-disposition table (`s.sigActions`). -/
def sigActionsOwn (acts : BitVec 32 → SigAction) : SepProp :=
  sigActionsOwn_seal.1 acts

private theorem sigActionsOwn_unseal (acts : BitVec 32 → SigAction) :
    sigActionsOwn acts = (ownFragSep (fragSigActions acts)) :=
  congrFun (sigActionsOwn_seal.2) acts
@[simp] private theorem sigActionsOwn_toU (acts : BitVec 32 → SigAction) :
    (sigActionsOwn acts).toU = ownFrag (fragSigActions acts) := by
  rw [sigActionsOwn_unseal, ownFragSep_toU]

private opaque sigAltStackOwn_seal :
    { f : SigAltStack → SepProp // f = fun (sas : SigAltStack) => ownFragSep (fragSigAltStack sas) } :=
  ⟨fun (sas : SigAltStack) => ownFragSep (fragSigAltStack sas), rfl⟩

/-- Exclusive ownership of the Linux `sigaltstack` state (`s.sigAltStack`). -/
def sigAltStackOwn (sas : SigAltStack) : SepProp :=
  sigAltStackOwn_seal.1 sas

private theorem sigAltStackOwn_unseal (sas : SigAltStack) :
    sigAltStackOwn sas = (ownFragSep (fragSigAltStack sas)) :=
  congrFun (sigAltStackOwn_seal.2) sas
@[simp] private theorem sigAltStackOwn_toU (sas : SigAltStack) :
    (sigAltStackOwn sas).toU = ownFrag (fragSigAltStack sas) := by
  rw [sigAltStackOwn_unseal, ownFragSep_toU]

private opaque sigMaskOwn_seal :
    { f : BitVec 64 → SepProp // f = fun (mask : BitVec 64) => ownFragSep (fragSigMask mask) } :=
  ⟨fun (mask : BitVec 64) => ownFragSep (fragSigMask mask), rfl⟩

/-- Exclusive ownership of the per-thread blocked signal mask (`s.sigMask`). -/
def sigMaskOwn (mask : BitVec 64) : SepProp :=
  sigMaskOwn_seal.1 mask

private theorem sigMaskOwn_unseal (mask : BitVec 64) :
    sigMaskOwn mask = (ownFragSep (fragSigMask mask)) :=
  congrFun (sigMaskOwn_seal.2) mask
@[simp] private theorem sigMaskOwn_toU (mask : BitVec 64) :
    (sigMaskOwn mask).toU = ownFrag (fragSigMask mask) := by
  rw [sigMaskOwn_unseal, ownFragSep_toU]

private opaque sigPendingOwn_seal :
    { f : BitVec 64 → SepProp // f = fun (pend : BitVec 64) => ownFragSep (fragSigPending pend) } :=
  ⟨fun (pend : BitVec 64) => ownFragSep (fragSigPending pend), rfl⟩

/-- Exclusive ownership of the per-thread pending blocked signals bitmask (`s.sigPending`). -/
def sigPendingOwn (pend : BitVec 64) : SepProp :=
  sigPendingOwn_seal.1 pend

private theorem sigPendingOwn_unseal (pend : BitVec 64) :
    sigPendingOwn pend = (ownFragSep (fragSigPending pend)) :=
  congrFun (sigPendingOwn_seal.2) pend
@[simp] private theorem sigPendingOwn_toU (pend : BitVec 64) :
    (sigPendingOwn pend).toU = ownFrag (fragSigPending pend) := by
  rw [sigPendingOwn_unseal, ownFragSep_toU]

private opaque exclFuel_seal :
    { f : Nat → SepProp // f = fun (k : Nat) => ownFragSep (fragExclFuel k) } :=
  ⟨fun (k : Nat) => ownFragSep (fragExclFuel k), rfl⟩

/-- Persistent upper-bound token on remaining `STXR`/`STLXR` exclusive-monitor failures
    (`s.exclFails.length ≤ k`), introduced on demand via `Reaches.intro_exclFuel`. -/
def exclFuel (k : Nat) : SepProp :=
  exclFuel_seal.1 k

private theorem exclFuel_unseal (k : Nat) :
    exclFuel k = (ownFragSep (fragExclFuel k)) :=
  congrFun (exclFuel_seal.2) k
@[simp] private theorem exclFuel_toU (k : Nat) :
    (exclFuel k).toU = ownFrag (fragExclFuel k) := by
  rw [exclFuel_unseal, ownFragSep_toU]

private opaque brkOwn_seal :
    { f : BitVec 64 → BitVec 64 → SepProp // f = fun (brkStart : BitVec 64) (brk : BitVec 64) => ownFragSep (fragBrk brkStart brk) } :=
  ⟨fun (brkStart : BitVec 64) (brk : BitVec 64) => ownFragSep (fragBrk brkStart brk), rfl⟩

/-- Exclusive ownership of `(brkStart, brk)`. -/
def brkOwn (brkStart : BitVec 64) (brk : BitVec 64) : SepProp :=
  brkOwn_seal.1 brkStart brk

private theorem brkOwn_unseal (brkStart : BitVec 64) (brk : BitVec 64) :
    brkOwn brkStart brk = (ownFragSep (fragBrk brkStart brk)) :=
  congrFun (congrFun (brkOwn_seal.2) brkStart) brk
@[simp] private theorem brkOwn_toU (brkStart : BitVec 64) (brk : BitVec 64) :
    (brkOwn brkStart brk).toU = ownFrag (fragBrk brkStart brk) := by
  rw [brkOwn_unseal, ownFragSep_toU]

private opaque physMem_seal :
    { f : Nat → SepProp // f = fun (bytes : Nat) => ownFragSep (fragPhysMem bytes) } :=
  ⟨fun (bytes : Nat) => ownFragSep (fragPhysMem bytes), rfl⟩

/-- Additive physical-memory byte budget credit (`≤ s.physMemAvail`). -/
def physMem (bytes : Nat) : SepProp :=
  physMem_seal.1 bytes

private theorem physMem_unseal (bytes : Nat) :
    physMem bytes = (ownFragSep (fragPhysMem bytes)) :=
  congrFun (physMem_seal.2) bytes
@[simp] private theorem physMem_toU (bytes : Nat) :
    (physMem bytes).toU = ownFrag (fragPhysMem bytes) := by
  rw [physMem_unseal, ownFragSep_toU]

private opaque fdOwn_seal :
    { f : BitVec 64 → Dfrac → FdEntry → SepProp // f = fun (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) => ownFragSep (fragFdOwn fd dq.toIris entry) } :=
  ⟨fun (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) => ownFragSep (fragFdOwn fd dq.toIris entry), rfl⟩

/-- Discardable-fraction ownership of non-stdin file descriptor `fd` (`fd ≠ 0#64`). -/
def fdOwn (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) : SepProp :=
  fdOwn_seal.1 fd dq entry

private theorem fdOwn_unseal (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) :
    fdOwn fd dq entry = (ownFragSep (fragFdOwn fd dq.toIris entry)) :=
  congrFun (congrFun (congrFun (fdOwn_seal.2) fd) dq) entry
@[simp] private theorem fdOwn_toU (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) :
    (fdOwn fd dq entry).toU = ownFrag (fragFdOwn fd dq.toIris entry) := by
  rw [fdOwn_unseal, ownFragSep_toU]

private opaque fdCredit_seal :
    { f : Nat → SepProp // f = fun (k : Nat) => ownFragSep (fragFdCredit k) } :=
  ⟨fun (k : Nat) => ownFragSep (fragFdCredit k), rfl⟩

/-- Additive credit for closed dynamic file-descriptor slots in `[3, 1024)`. -/
def fdCredit (k : Nat) : SepProp :=
  fdCredit_seal.1 k

private theorem fdCredit_unseal (k : Nat) :
    fdCredit k = (ownFragSep (fragFdCredit k)) :=
  congrFun (fdCredit_seal.2) k
@[simp] private theorem fdCredit_toU (k : Nat) :
    (fdCredit k).toU = ownFrag (fragFdCredit k) := by
  rw [fdCredit_unseal, ownFragSep_toU]

private opaque stdinStream_seal :
    { f : List (BitVec 8) → SepProp // f = fun (bs : List (BitVec 8)) => ownFragSep (fragStdin bs) } :=
  ⟨fun (bs : List (BitVec 8)) => ownFragSep (fragStdin bs), rfl⟩

/-- Exclusive ownership of remaining unread `stdin` bytes. -/
def stdinStream (bs : List (BitVec 8)) : SepProp :=
  stdinStream_seal.1 bs

private theorem stdinStream_unseal (bs : List (BitVec 8)) :
    stdinStream bs = (ownFragSep (fragStdin bs)) :=
  congrFun (stdinStream_seal.2) bs
@[simp] private theorem stdinStream_toU (bs : List (BitVec 8)) :
    (stdinStream bs).toU = ownFrag (fragStdin bs) := by
  rw [stdinStream_unseal, ownFragSep_toU]

private opaque stdoutStream_seal :
    { f : List (BitVec 8) → SepProp // f = fun (bs : List (BitVec 8)) => ownFragSep (fragStdout bs) } :=
  ⟨fun (bs : List (BitVec 8)) => ownFragSep (fragStdout bs), rfl⟩

/-- Exclusive ownership of accumulated `stdout` trace bytes. -/
def stdoutStream (bs : List (BitVec 8)) : SepProp :=
  stdoutStream_seal.1 bs

private theorem stdoutStream_unseal (bs : List (BitVec 8)) :
    stdoutStream bs = (ownFragSep (fragStdout bs)) :=
  congrFun (stdoutStream_seal.2) bs
@[simp] private theorem stdoutStream_toU (bs : List (BitVec 8)) :
    (stdoutStream bs).toU = ownFrag (fragStdout bs) := by
  rw [stdoutStream_unseal, ownFragSep_toU]

private opaque stderrStream_seal :
    { f : List (BitVec 8) → SepProp // f = fun (bs : List (BitVec 8)) => ownFragSep (fragStderr bs) } :=
  ⟨fun (bs : List (BitVec 8)) => ownFragSep (fragStderr bs), rfl⟩

/-- Exclusive ownership of accumulated `stderr` trace bytes. -/
def stderrStream (bs : List (BitVec 8)) : SepProp :=
  stderrStream_seal.1 bs

private theorem stderrStream_unseal (bs : List (BitVec 8)) :
    stderrStream bs = (ownFragSep (fragStderr bs)) :=
  congrFun (stderrStream_seal.2) bs
@[simp] private theorem stderrStream_toU (bs : List (BitVec 8)) :
    (stderrStream bs).toU = ownFrag (fragStderr bs) := by
  rw [stderrStream_unseal, ownFragSep_toU]

private opaque fsEntries_seal :
    { f : Dfrac → (FsPath → Option FsEntry) → SepProp // f = fun (dq : Dfrac) (entries : FsPath → Option FsEntry) => ownFragSep (fragFsEntries dq.toIris entries) } :=
  ⟨fun (dq : Dfrac) (entries : FsPath → Option FsEntry) => ownFragSep (fragFsEntries dq.toIris entries), rfl⟩

/-- Discardable-fraction ownership of working-directory filesystem entries. -/
def fsEntries (dq : Dfrac) (entries : FsPath → Option FsEntry) : SepProp :=
  fsEntries_seal.1 dq entries

private theorem fsEntries_unseal (dq : Dfrac) (entries : FsPath → Option FsEntry) :
    fsEntries dq entries = (ownFragSep (fragFsEntries dq.toIris entries)) :=
  congrFun (congrFun (fsEntries_seal.2) dq) entries
@[simp] private theorem fsEntries_toU (dq : Dfrac) (entries : FsPath → Option FsEntry) :
    (fsEntries dq entries).toU = ownFrag (fragFsEntries dq.toIris entries) := by
  rw [fsEntries_unseal, ownFragSep_toU]

private opaque memPool_seal :
    { f : Memory → (BitVec 64 → Bool) → SepProp // f = fun (m : Memory) (dom : BitVec 64 → Bool) => ownFragSep (memPoolFrag m dom) } :=
  ⟨fun (m : Memory) (dom : BitVec 64 → Bool) => ownFragSep (memPoolFrag m dom), rfl⟩

/-- Domain-filtered initial memory pool over `m : Memory`. -/
def memPool (m : Memory) (dom : BitVec 64 → Bool) : SepProp :=
  memPool_seal.1 m dom

private theorem memPool_unseal (m : Memory) (dom : BitVec 64 → Bool) :
    memPool m dom = (ownFragSep (memPoolFrag m dom)) :=
  congrFun (congrFun (memPool_seal.2) m) dom
@[simp] private theorem memPool_toU (m : Memory) (dom : BitVec 64 → Bool) :
    (memPool m dom).toU = ownFrag (memPoolFrag m dom) := by
  rw [memPool_unseal, ownFragSep_toU]

private noncomputable opaque stateBaseWorldAt_seal :
    { f : VaGranularity → State → SepProp // f = fun (g : VaGranularity) (s : State) => ownFragSep (stateBaseFragAt g s) } :=
  ⟨fun (g : VaGranularity) (s : State) => ownFragSep (stateBaseFragAt g s), rfl⟩

/-- Unconditional initial separation-logic world for `s : State` at VA slot granularity `g`
    (excluding `fds 0/1/2`). -/
noncomputable def stateBaseWorldAt (g : VaGranularity) (s : State) : SepProp :=
  stateBaseWorldAt_seal.1 g s

private theorem stateBaseWorldAt_unseal (g : VaGranularity) (s : State) :
    stateBaseWorldAt g s = (ownFragSep (stateBaseFragAt g s)) :=
  congrFun (congrFun (stateBaseWorldAt_seal.2) g) s
@[simp] private theorem stateBaseWorldAt_toU (g : VaGranularity) (s : State) :
    (stateBaseWorldAt g s).toU = ownFrag (stateBaseFragAt g s) := by
  rw [stateBaseWorldAt_unseal, ownFragSep_toU]

/-- Unconditional initial separation-logic world for `s : State` (excluding `fds 0/1/2`). -/
noncomputable def stateBaseWorld (s : State) : SepProp :=
  stateBaseWorldAt .gib64 s

private theorem stateBaseWorld_unseal (s : State) : stateBaseWorld s = ownFragSep (stateBaseFrag s) := stateBaseWorldAt_unseal .gib64 s
@[simp] private theorem stateBaseWorld_toU (s : State) : (stateBaseWorld s).toU = ownFrag (stateBaseFrag s) := stateBaseWorldAt_toU .gib64 s

@[simp] theorem stateBaseWorldAt_gib64 (s : State) :
    stateBaseWorldAt .gib64 s = stateBaseWorld s := by rfl

private noncomputable opaque fullStateWorldAt_seal :
    { f : VaGranularity → State → SepProp // f = fun (g : VaGranularity) (s : State) => ownFragSep (fullStateFragAt g s) } :=
  ⟨fun (g : VaGranularity) (s : State) => ownFragSep (fullStateFragAt g s), rfl⟩

/-- Full initial separation-logic world at VA slot granularity `g` for a freshly loaded process
    state `s : State`. -/
noncomputable def fullStateWorldAt (g : VaGranularity) (s : State) : SepProp :=
  fullStateWorldAt_seal.1 g s

private theorem fullStateWorldAt_unseal (g : VaGranularity) (s : State) :
    fullStateWorldAt g s = (ownFragSep (fullStateFragAt g s)) :=
  congrFun (congrFun (fullStateWorldAt_seal.2) g) s
@[simp] private theorem fullStateWorldAt_toU (g : VaGranularity) (s : State) :
    (fullStateWorldAt g s).toU = ownFrag (fullStateFragAt g s) := by
  rw [fullStateWorldAt_unseal, ownFragSep_toU]

/-- Full initial separation-logic world for a freshly loaded process state `s : State`. -/
noncomputable def fullStateWorld (s : State) : SepProp :=
  fullStateWorldAt .gib64 s

private theorem fullStateWorld_unseal (s : State) : fullStateWorld s = ownFragSep (fullStateFrag s) := fullStateWorldAt_unseal .gib64 s
@[simp] private theorem fullStateWorld_toU (s : State) : (fullStateWorld s).toU = ownFrag (fullStateFrag s) := fullStateWorldAt_toU .gib64 s

@[simp] theorem fullStateWorldAt_gib64 (s : State) :
    fullStateWorldAt .gib64 s = fullStateWorld s := by rfl

instance sepPersistent_codeAt (addr : BitVec 64) (bs : List (BitVec 8)) :
    SepPersistent (codeAt addr bs) :=
  sepPersistent_of_coreId (coreId_fragCodeAt addr bs)

instance sepPersistent_ptsTo_discarded (addr : BitVec 64) (bs : List (BitVec 8)) :
    SepPersistent (ptsTo addr .discarded bs) :=
  sepPersistent_of_coreId (coreId_fragPtsTo_discard addr bs)

instance sepPersistent_tpidrOwn_discarded (tp : BitVec 64) :
    SepPersistent (tpidrOwn .discarded tp) :=
  sepPersistent_of_coreId (coreId_fragTpidr_discard tp)

instance sepPersistent_fdOwn_discarded (fd : BitVec 64) (entry : FdEntry) :
    SepPersistent (fdOwn fd .discarded entry) :=
  sepPersistent_of_coreId (coreId_fragFdOwn_discard fd entry)

instance sepPersistent_fsEntries_discarded (entries : FsPath → Option FsEntry) :
    SepPersistent (fsEntries .discarded entries) :=
  sepPersistent_of_coreId (coreId_fragFsEntries_discard entries)

instance sepPersistent_exclFuel (k : Nat) :
    SepPersistent (exclFuel k) :=
  sepPersistent_of_coreId (coreId_fragExclFuel k)

instance sepPersistent_anonRange (addr : BitVec 64) (len : Nat) :
    SepPersistent (anonRange addr len) :=
  sepPersistent_of_coreId (coreId_fragAnonRange addr len)

private opaque stopAllowed_seal :
    { f : (State → Prop) → SepProp // f = fun (onStop : State → Prop) => SepProp.ofU (ownStopAllowed onStop) } :=
  ⟨fun (onStop : State → Prop) => SepProp.ofU (ownStopAllowed onStop), rfl⟩

/-- Persistent permission to stop execution cleanly at any `.Running` state `u` satisfying
    `onStop u`, seeded by `elf_loadState_adequacy_or_stop_at` / `stateBaseWorldAt_adequacy_or_stop`. -/
def stopAllowed (onStop : State → Prop) : SepProp :=
  stopAllowed_seal.1 onStop

private theorem stopAllowed_unseal (onStop : State → Prop) :
    stopAllowed onStop = (SepProp.ofU (ownStopAllowed onStop)) :=
  congrFun (stopAllowed_seal.2) onStop
@[simp] private theorem stopAllowed_toU (onStop : State → Prop) :
    (stopAllowed onStop).toU = (ownStopAllowed onStop) := by
  rw [stopAllowed_unseal, SepProp.toU_ofU]

local macro "unseal_res" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU, sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU, Dfrac.toIris_full, Dfrac.toIris_discarded, ownGhostSep_toU, ghostExclNat_toU, ghostExclBytes_toU, ghostAgreeBytes_toU, ghostDfracNat_toU, ghostDfracBytes_toU, ghostNatMapAuth_toU, ghostNatMapFrag_toU, ownFragSep_toU, regsOwn_toU, tpidrOwn_toU, ptsTo_toU, ptsToUninit_toU, codeAt_toU, protNoneRange_toU, anonRange_toU, vaSlotsAt_toU, vaSlots_toU, vmaTokenAt_toU, vmaToken_toU, sigActionsOwn_toU, sigAltStackOwn_toU, sigMaskOwn_toU, sigPendingOwn_toU, exclFuel_toU, brkOwn_toU, physMem_toU, fdOwn_toU, fdCredit_toU, stdinStream_toU, stdoutStream_toU, stderrStream_toU, fsEntries_toU, memPool_toU, stateBaseWorldAt_toU, stateBaseWorld_toU, fullStateWorldAt_toU, fullStateWorld_toU, stopAllowed_toU] at *)

/-- `SepPersistent` instance for `stopAllowed`. -/
instance sepPersistent_stopAllowed (onStop : State → Prop) :
    SepPersistent (stopAllowed onStop) :=
  sepPersistent_of_coreId (coreId_stopTraceWorld_fragStopAllowed onStop)

/-- Typeclass witnessing that `P : SepProp` does not depend on `stopAllowed` (satisfied by all
    machine ownership atoms, dynamic ghost state, and logical connectives). -/
class SepNoStop (P : SepProp) : Prop where
  private noStop : NoStopUPred P.toU

/-- Transport `SepNoStop` across bi-entailment (`P ⊢ Q` and `Q ⊢ P`). -/
theorem SepNoStop.of_bientails {P Q : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ P)
    [hq : SepNoStop Q] : SepNoStop P where
  noStop n w hv hp := by
    rw [Entails_unseal] at h1 h2
    exact h2 n ⟨stripStop w, stripStop_validN hv⟩ (hq.noStop n w hv (h1 n ⟨w, hv⟩ hp))

/-- Transport `SepNoStop` across propositional equality `P = Q`. -/
theorem SepNoStop.of_eq {P Q : SepProp} (heq : P = Q) [hq : SepNoStop Q] : SepNoStop P :=
  heq ▸ hq

private theorem sepNoStop_ownFragSep (f : MachineFrag) : SepNoStop (ownFragSep f) :=
  ⟨by simp only [ownFragSep_toU]; exact noStopUPred_ownFrag f⟩

private theorem sepNoStop_ownGhostSep (s : GhostSchemaRaw) (γ : GName) (x : GhostSlotCMRA s) :
    SepNoStop (ownGhostSep s γ x) :=
  ⟨by simp only [ownGhostSep_toU]; exact noStopUPred_ownGhostSlot s γ x⟩

/-- `SepNoStop` instance for `emp`. -/
instance sepNoStop_emp : SepNoStop emp := ⟨by simp only [emp_toU]; exact noStopUPred_emp⟩
/-- `SepNoStop` instance for `⌜φ⌝`. -/
instance sepNoStop_pure (φ : Prop) : SepNoStop ⌜φ⌝ := ⟨by simp only [pure_toU]; exact noStopUPred_pure φ⟩
/-- `SepNoStop` instance for `□ P`. -/
instance sepNoStop_pers (P : SepProp) [hp : SepNoStop P] : SepNoStop (□ P) :=
  ⟨by simp only [pers_toU]; exact noStopUPred_pers hp.noStop⟩
/-- `SepNoStop` instance for `P ∗ Q`. -/
instance sepNoStop_sepConj (P Q : SepProp) [hp : SepNoStop P] [hq : SepNoStop Q] :
    SepNoStop (P ∗ Q) := ⟨by simp only [sepConj_toU]; exact noStopUPred_sep hp.noStop hq.noStop⟩
/-- `SepNoStop` instance for `P ∧ₛ Q`. -/
instance sepNoStop_sepAnd (P Q : SepProp) [hp : SepNoStop P] [hq : SepNoStop Q] :
    SepNoStop (P ∧ₛ Q) := ⟨by simp only [sepAnd_toU]; exact noStopUPred_and hp.noStop hq.noStop⟩
/-- `SepNoStop` instance for `P ∨ₛ Q`. -/
instance sepNoStop_sepOr (P Q : SepProp) [hp : SepNoStop P] [hq : SepNoStop Q] :
    SepNoStop (P ∨ₛ Q) := ⟨by simp only [sepOr_toU]; exact noStopUPred_or hp.noStop hq.noStop⟩
/-- `SepNoStop` instance for `∃ₛ x, Φ x`. -/
instance sepNoStop_sepExists {α : Sort _} (Φ : α → SepProp) [h : ∀ x, SepNoStop (Φ x)] :
    SepNoStop (∃ₛ x, Φ x) := ⟨by simp only [sepExists_toU]; exact noStopUPred_exist fun x => (h x).noStop⟩
/-- `SepNoStop` instance for `∀ₛ x, Φ x`. -/
instance sepNoStop_sepForall {α : Sort _} (Φ : α → SepProp) [h : ∀ x, SepNoStop (Φ x)] :
    SepNoStop (∀ₛ x, Φ x) := ⟨by simp only [sepForall_toU]; exact noStopUPred_forall fun x => (h x).noStop⟩

/-- `SepNoStop` instance for `ghostExclNat`. -/
instance sepNoStop_ghostExclNat (γ : GName) (v : Nat) : SepNoStop (ghostExclNat γ v) :=
  ⟨by simp; exact noStopUPred_ownGhostSlot _ _ _⟩
/-- `SepNoStop` instance for `ghostExclBytes`. -/
instance sepNoStop_ghostExclBytes (γ : GName) (bs : List (BitVec 8)) :
    SepNoStop (ghostExclBytes γ bs) := ⟨by simp; exact noStopUPred_ownGhostSlot _ _ _⟩
/-- `SepNoStop` instance for `ghostAgreeBytes`. -/
instance sepNoStop_ghostAgreeBytes (γ : GName) (bs : List (BitVec 8)) :
    SepNoStop (ghostAgreeBytes γ bs) := ⟨by simp; exact noStopUPred_ownGhostSlot _ _ _⟩
/-- `SepNoStop` instance for `ghostDfracNat`. -/
instance sepNoStop_ghostDfracNat (γ : GName) (dq : Dfrac) (v : Nat) :
    SepNoStop (ghostDfracNat γ dq v) := ⟨by simp; exact noStopUPred_ownGhostSlot _ _ _⟩
/-- `SepNoStop` instance for `ghostDfracBytes`. -/
instance sepNoStop_ghostDfracBytes (γ : GName) (dq : Dfrac) (bs : List (BitVec 8)) :
    SepNoStop (ghostDfracBytes γ dq bs) := ⟨by simp; exact noStopUPred_ownGhostSlot _ _ _⟩
/-- `SepNoStop` instance for `ghostNatMapAuth`. -/
instance sepNoStop_ghostNatMapAuth (γ : GName) (m : Nat → Option (List (BitVec 8))) :
    SepNoStop (ghostNatMapAuth γ m) := ⟨by simp; exact noStopUPred_ownGhostSlot _ _ _⟩
/-- `SepNoStop` instance for `ghostNatMapFrag`. -/
instance sepNoStop_ghostNatMapFrag (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) :
    SepNoStop (ghostNatMapFrag γ k dq bs) := ⟨by simp; exact noStopUPred_ownGhostSlot _ _ _⟩

/-- `SepNoStop` instance for `regsOwn`. -/
instance sepNoStop_regsOwn (rb : MachineRegs) : SepNoStop (regsOwn rb) :=
  ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `tpidrOwn`. -/
instance sepNoStop_tpidrOwn (dq : Dfrac) (tp : BitVec 64) : SepNoStop (tpidrOwn dq tp) :=
  ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `ptsTo`. -/
instance sepNoStop_ptsTo (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    SepNoStop (ptsTo addr dq bs) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `ptsToUninit`. -/
instance sepNoStop_ptsToUninit (addr : BitVec 64) (len : Nat) :
    SepNoStop (ptsToUninit addr len) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `codeAt`. -/
instance sepNoStop_codeAt (addr : BitVec 64) (bs : List (BitVec 8)) :
    SepNoStop (codeAt addr bs) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `protNoneRange`. -/
instance sepNoStop_protNoneRange (addr : BitVec 64) (len : Nat) :
    SepNoStop (protNoneRange addr len) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `anonRange`. -/
instance sepNoStop_anonRange (addr : BitVec 64) (len : Nat) :
    SepNoStop (anonRange addr len) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `vaSlotsAt`. -/
instance sepNoStop_vaSlotsAt (g : VaGranularity) (n : Nat) : SepNoStop (vaSlotsAt g n) :=
  ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `vaSlots`. -/
instance sepNoStop_vaSlots (n : Nat) : SepNoStop (vaSlots n) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `vmaTokenAt`. -/
instance sepNoStop_vmaTokenAt (g : VaGranularity) (base : BitVec 64) (len : Nat) :
    SepNoStop (vmaTokenAt g base len) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `vmaToken`. -/
instance sepNoStop_vmaToken (base : BitVec 64) (len : Nat) : SepNoStop (vmaToken base len) :=
  ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `sigActionsOwn`. -/
instance sepNoStop_sigActionsOwn (acts : BitVec 32 → SigAction) :
    SepNoStop (sigActionsOwn acts) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `sigAltStackOwn`. -/
instance sepNoStop_sigAltStackOwn (stk : SigAltStack) : SepNoStop (sigAltStackOwn stk) :=
  ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `sigMaskOwn`. -/
instance sepNoStop_sigMaskOwn (mask : BitVec 64) : SepNoStop (sigMaskOwn mask) :=
  ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `sigPendingOwn`. -/
instance sepNoStop_sigPendingOwn (pend : BitVec 64) : SepNoStop (sigPendingOwn pend) :=
  ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `exclFuel`. -/
instance sepNoStop_exclFuel (k : Nat) : SepNoStop (exclFuel k) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `brkOwn`. -/
instance sepNoStop_brkOwn (brkStart brk : BitVec 64) : SepNoStop (brkOwn brkStart brk) :=
  ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `physMem`. -/
instance sepNoStop_physMem (avail : Nat) : SepNoStop (physMem avail) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `fdOwn`. -/
instance sepNoStop_fdOwn (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) :
    SepNoStop (fdOwn fd dq entry) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `fdCredit`. -/
instance sepNoStop_fdCredit (n : Nat) : SepNoStop (fdCredit n) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `stdinStream`. -/
instance sepNoStop_stdinStream (rem : List (BitVec 8)) : SepNoStop (stdinStream rem) :=
  ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `stdoutStream`. -/
instance sepNoStop_stdoutStream (bs : List (BitVec 8)) : SepNoStop (stdoutStream bs) :=
  ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `stderrStream`. -/
instance sepNoStop_stderrStream (bs : List (BitVec 8)) : SepNoStop (stderrStream bs) :=
  ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `fsEntries`. -/
instance sepNoStop_fsEntries (dq : Dfrac) (entries : FsPath → Option FsEntry) :
    SepNoStop (fsEntries dq entries) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `memPool`. -/
instance sepNoStop_memPool (m : Memory) (dom : BitVec 64 → Bool) : SepNoStop (memPool m dom) :=
  ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `stateBaseWorldAt`. -/
instance sepNoStop_stateBaseWorldAt (g : VaGranularity) (s : State) :
    SepNoStop (stateBaseWorldAt g s) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `stateBaseWorld`. -/
instance sepNoStop_stateBaseWorld (s : State) : SepNoStop (stateBaseWorld s) :=
  ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `fullStateWorldAt`. -/
instance sepNoStop_fullStateWorldAt (g : VaGranularity) (s : State) :
    SepNoStop (fullStateWorldAt g s) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `fullStateWorld`. -/
instance sepNoStop_fullStateWorld (s : State) : SepNoStop (fullStateWorld s) :=
  ⟨by simp; exact noStopUPred_ownFrag _⟩

/-- Empty byte slice points-to (`ptsTo addr dq []`) simplifies to `emp`. -/
@[simp] theorem ptsTo_nil (addr : BitVec 64) (dq : Dfrac) : ptsTo addr dq [] = emp := by
  simp only [ptsTo_unseal]; rw [fragPtsTo_nil, ownFragSep_unit]

/-- Zero-length uninitialized writable memory (`ptsToUninit addr 0`) simplifies to `emp`. -/
@[simp] theorem ptsToUninit_zero (addr : BitVec 64) : ptsToUninit addr 0 = emp := by
  simp only [ptsToUninit_unseal]; rw [fragPtsToUninit_zero, ownFragSep_unit]

/-- Zero-length `PROT_NONE` guard range (`protNoneRange addr 0`) simplifies to `emp`. -/
@[simp] theorem protNoneRange_zero (addr : BitVec 64) : protNoneRange addr 0 = emp := by
  simp only [protNoneRange_unseal]; rw [fragProtNone_zero, ownFragSep_unit]

/-- Zero-length anonymous mapping range (`anonRange addr 0`) simplifies to `emp`. -/
@[simp] theorem anonRange_zero (addr : BitVec 64) : anonRange addr 0 = emp := by
  simp only [anonRange_unseal]; rw [fragAnonRange_zero, ownFragSep_unit]

/-- Empty executable code slice (`codeAt addr []`) simplifies to `emp`. -/
@[simp] theorem codeAt_nil (addr : BitVec 64) : codeAt addr [] = emp := by
  simp only [codeAt_unseal]; rw [fragCodeAt_nil, ownFragSep_unit]

/-- Zero virtual-address slots (`vaSlotsAt g 0`) simplify to `emp`. -/
@[simp] theorem vaSlotsAt_zero (g : VaGranularity) : vaSlotsAt g 0 = emp := by
  simp only [vaSlotsAt_unseal]; rw [fragVaSlotsAt_zero, ownFragSep_unit]

/-- Zero 64 GiB virtual-address slots (`vaSlots 0`) simplify to `emp`. -/
@[simp] theorem vaSlots_zero : vaSlots 0 = emp := by
  simp only [vaSlots_unseal]; rw [fragVaSlots_zero, ownFragSep_unit]

/-- Zero-size VMA accounting token (`vmaTokenAt g addr 0`) simplifies to `emp`. -/
@[simp] theorem vmaTokenAt_zero (g : VaGranularity) (addr : BitVec 64) :
    vmaTokenAt g addr 0 = emp := by
  simp only [vmaTokenAt_unseal]; rw [fragVmaTokenAt_zero, ownFragSep_unit]

/-- Zero-size 64 GiB VMA accounting token (`vmaToken addr 0`) simplifies to `emp`. -/
@[simp] theorem vmaToken_zero (addr : BitVec 64) : vmaToken addr 0 = emp := by
  simp only [vmaToken_unseal]; rw [fragVmaToken_zero, ownFragSep_unit]

/-- Zero bytes of physical memory credit (`physMem 0`) simplify to `emp`. -/
@[simp] theorem physMem_zero : physMem 0 = emp := by
  simp only [physMem_unseal]; rw [fragPhysMem_zero, ownFragSep_unit]

@[simp] theorem fdCredit_zero : fdCredit 0 = emp := by
  simp only [fdCredit_unseal]; rw [fragFdCredit_zero, ownFragSep_unit]

/-- Split or combine virtual-address slot credits (`vaSlotsAt`) additively. -/
theorem vaSlotsAt_add (g : VaGranularity) (m n : Nat) :
    vaSlotsAt g (m + n) = (vaSlotsAt g m ∗ vaSlotsAt g n) := by
  simp only [vaSlotsAt_unseal]; rw [fragVaSlotsAt_add, ownFragSep_op]

/-- Extract the upper bound `k ≤ g.numSlots` from virtual-address slot ownership (`vaSlotsAt g k`). -/
theorem vaSlotsAt_le_numSlots (g : VaGranularity) (k : Nat) :
    vaSlotsAt g k ⊢ ⌜k ≤ g.numSlots⌝ := by
  simp only [vaSlotsAt_unseal]
  try (unseal_res)
  exact ownFrag_pure_of_rel fun _ hrel =>
    vaSlotsRel_le_numSlots g hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Extract the pure bound `k ≤ g.numSlots` while retaining `vaSlotsAt g k`. -/
theorem vaSlotsAt_with_le_numSlots (g : VaGranularity) (k : Nat) :
    vaSlotsAt g k ⊢ ⌜k ≤ g.numSlots⌝ ∗ vaSlotsAt g k :=
  (sepAnd_intro (vaSlotsAt_le_numSlots g k) (Entails.refl _)).trans
    (Entails.of_eq (pers_and_eq_sepConj (⌜k ≤ g.numSlots⌝ : SepProp) (vaSlotsAt g k)))

/-- Positive `vaSlotsAt` credits at two distinct VA granularities are mutually exclusive (`False`). -/
theorem vaSlotsAt_disjoint {g1 g2 : VaGranularity} {k1 k2 : Nat}
    (hne : g1 ≠ g2) (h1 : 0 < k1) (h2 : 0 < k2) :
    (vaSlotsAt g1 k1 ∗ vaSlotsAt g2 k2) ⊢ ⌜False⌝ := by
  simp only [vaSlotsAt_unseal, ← ownFragSep_op]
  try (unseal_res)
  exact ownFrag_pure_of_rel fun _ hrel =>
    vaSlotsRel_disjoint_granularity hne h1 h2 hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Split or combine 64 GiB virtual-address slot credits (`vaSlots`) additively. -/
theorem vaSlots_add (m n : Nat) : vaSlots (m + n) = (vaSlots m ∗ vaSlots n) := by
  simp only [vaSlots_unseal]; rw [fragVaSlots_add, ownFragSep_op]

/-- Split or combine physical memory byte credits (`physMem`) additively. -/
theorem physMem_add (m n : Nat) : physMem (m + n) = (physMem m ∗ physMem n) := by
  simp only [physMem_unseal]; rw [fragPhysMem_add, ownFragSep_op]

theorem fdCredit_add (m n : Nat) : fdCredit (m + n) = (fdCredit m ∗ fdCredit n) := by
  simp only [fdCredit_unseal]; rw [fragFdCredit_add, ownFragSep_op]

/-- Split or combine initialized byte-slice points-to (`ptsTo`) across list append (`++`). -/
theorem ptsTo_append {addr : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsTo addr dq (bs1 ++ bs2) =
      (ptsTo addr dq bs1 ∗ ptsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2) := by
  simp only [ptsTo_unseal]; rw [fragPtsTo_append h, ownFragSep_op]

/-- Split or combine uninitialized writable memory (`ptsToUninit`) across contiguous ranges (`m + n`). -/
theorem ptsToUninit_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    ptsToUninit addr (m + n) =
      (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) := by
  simp only [ptsToUninit_unseal]; rw [fragPtsToUninit_add h, ownFragSep_op]

/-- Split or combine `PROT_NONE` guard ranges (`protNoneRange`) across contiguous sub-ranges (`m + n`). -/
theorem protNoneRange_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    protNoneRange addr (m + n) =
      (protNoneRange addr m ∗ protNoneRange (addr + BitVec.ofNat 64 m) n) := by
  simp only [protNoneRange_unseal]; rw [fragProtNone_add h, ownFragSep_op]

/-- Split or combine anonymous mapping provenance (`anonRange`) across contiguous sub-ranges (`m + n`). -/
theorem anonRange_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    anonRange addr (m + n) =
      (anonRange addr m ∗ anonRange (addr + BitVec.ofNat 64 m) n) := by
  simp only [anonRange_unseal]; rw [fragAnonRange_add h, ownFragSep_op]

/-- Split or combine persistent executable code slices (`codeAt`) across list append (`++`). -/
theorem codeAt_append {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    codeAt addr (bs1 ++ bs2) =
      (codeAt addr bs1 ∗ codeAt (addr + BitVec.ofNat 64 bs1.length) bs2) := by
  simp only [codeAt_unseal]; rw [fragCodeAt_append h, ownFragSep_op]

/-- Split or combine fractional ownership (`Dfrac.own (q1 + q2)`) of initialized bytes (`ptsTo`). -/
theorem ptsTo_split_own (addr : BitVec 64) (q1 q2 : Qp) (bs : List (BitVec 8)) :
    ptsTo addr (.own (q1 + q2)) bs = (ptsTo addr (.own q1) bs ∗ ptsTo addr (.own q2) bs) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_own_add, fragPtsTo_op_dfrac, ownFragSep_op]

/-- Halve fractional ownership (`q.div2`) of initialized bytes (`ptsTo`) into two equal read shares. -/
theorem ptsTo_halve (addr : BitVec 64) (q : Qp) (bs : List (BitVec 8)) :
    ptsTo addr (.own q) bs = (ptsTo addr (.own q.div2) bs ∗ ptsTo addr (.own q.div2) bs) := by
  conv => lhs; rw [Qp.eq_div2_add_div2 q]
  exact ptsTo_split_own addr q.div2 q.div2 bs

theorem tpidrOwn_split_own (q1 q2 : Qp) (tp : BitVec 64) :
    tpidrOwn (.own (q1 + q2)) tp = (tpidrOwn (.own q1) tp ∗ tpidrOwn (.own q2) tp) := by
  simp only [tpidrOwn_unseal]; rw [Dfrac.toIris_own_add, fragTpidr_op_dfrac, ownFragSep_op]

theorem fdOwn_split_own (fd : BitVec 64) (q1 q2 : Qp) (entry : FdEntry) :
    fdOwn fd (.own (q1 + q2)) entry = (fdOwn fd (.own q1) entry ∗ fdOwn fd (.own q2) entry) := by
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_own_add, fragFdOwn_op_dfrac, ownFragSep_op]

theorem fsEntries_split_own (q1 q2 : Qp) (entries : FsPath → Option FsEntry) :
    fsEntries (.own (q1 + q2)) entries =
      (fsEntries (.own q1) entries ∗ fsEntries (.own q2) entries) := by
  simp only [fsEntries_unseal]; rw [Dfrac.toIris_own_add, fragFsEntries_op_dfrac, ownFragSep_op]

/-- Extract the 64-bit address-space length bound (`bs.length ≤ 2 ^ 64`) from `ptsTo`. -/
theorem ptsTo_length_le (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs ⊢ ⌜bs.length ≤ 2 ^ 64⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_pure_of_rel fun _ hrel => (machineRelProp_fragPtsTo_read8 hrel).1)

/-- Extract the 64-bit address-space length bound (`len ≤ 2 ^ 64`) from `ptsToUninit`. -/
theorem ptsToUninit_length_le (addr : BitVec 64) (len : Nat) :
    ptsToUninit addr len ⊢ ⌜len ≤ 2 ^ 64⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_pure_of_rel fun s hrel => by
    have hrel' : MachineRelProp s (fragPtsToUninit addr len • Iris.UCMRA.unit) := by
      rwa [Iris.CMRA.comm, Iris.UCMRA.unit_left_id]
    exact (canWrite_of_fragPtsToUninit hrel').1)

/-- Non-empty `ptsTo` lies within the user virtual-address space without 64-bit wraparound (`addr.toNat + bs.length ≤ USER_VA_LIMIT`). -/
theorem ptsTo_va_bound {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hne : bs ≠ []) :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length ≤ USER_VA_LIMIT⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_pure_of_rel_va fun s hva hrel => by
    have hrel' : MachineRelProp s (fragPtsTo addr dq.toIris bs • Iris.UCMRA.unit) := by
      rwa [Iris.CMRA.comm, Iris.UCMRA.unit_left_id]
    obtain ⟨hlen, hcr, _, _⟩ := canRead_and_readBytes_of_fragPtsTo hrel'
    exact va_bound_of_canRead hva (by cases bs <;> simp_all) hlen hcr)

/-- Positive-length `ptsToUninit` lies within the user virtual-address space without 64-bit wraparound (`addr.toNat + len ≤ USER_VA_LIMIT`). -/
theorem ptsToUninit_va_bound {addr : BitVec 64} {len : Nat}
    (hpos : 0 < len) :
    ptsToUninit addr len ⊢ ⌜addr.toNat + len ≤ USER_VA_LIMIT⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_pure_of_rel_va fun s hva hrel => by
    have hrel' : MachineRelProp s (fragPtsToUninit addr len • Iris.UCMRA.unit) := by
      rwa [Iris.CMRA.comm, Iris.UCMRA.unit_left_id]
    obtain ⟨hlen, hcw⟩ := canWrite_of_fragPtsToUninit hrel'
    exact va_bound_of_canWrite hva hpos hlen hcw)

/-- Freeze / persist initialized bytes (`ptsTo`) into a discarded read-only share (`Dfrac.discarded`) via `|==>`. -/
theorem ptsTo_persist (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs ⊢ |==> ptsTo addr .discarded bs := by
  try (unseal_res)
  first | done | exact (ownFrag_fragPtsTo_persist addr dq.toIris bs)

/-- Reclaim / forget exclusive initialized bytes (`ptsTo addr .full bs`) into uninitialized writable memory (`ptsToUninit`) via `|==>`. -/
theorem ptsTo_uninit_of_full (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr bs.length := by
  simp only [ptsTo_unseal, ptsToUninit_unseal]
  rw [Dfrac.toIris_full]
  try (unseal_res)
  exact ownFrag_fragPtsTo_uninit_of_full addr bs

/-- View persistent executable code (`codeAt`) as discarded read-only data bytes (`ptsTo addr .discarded bs`) via `|==>`. -/
theorem codeAt_to_ptsTo_discarded (addr : BitVec 64) (bs : List (BitVec 8)) :
    codeAt addr bs ⊢ |==> ptsTo addr .discarded bs := by
  try (unseal_res)
  first | done | exact (ownFrag_fragCodeAt_to_fragPtsTo_discard addr bs)

theorem tpidrOwn_persist (dq : Dfrac) (tp : BitVec 64) :
    tpidrOwn dq tp ⊢ |==> tpidrOwn .discarded tp := by
  try (unseal_res)
  first | done | exact (ownFrag_fragTpidr_persist dq.toIris tp)

theorem fdOwn_persist (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) :
    fdOwn fd dq entry ⊢ |==> fdOwn fd .discarded entry := by
  try (unseal_res)
  first | done | exact (ownFrag_fragFdOwn_persist fd dq.toIris entry)

theorem fsEntries_persist (dq : Dfrac) (entries : FsPath → Option FsEntry) :
    fsEntries dq entries ⊢ |==> fsEntries .discarded entries := by
  try (unseal_res)
  first | done | exact (ownFrag_fragFsEntries_persist dq.toIris entries)

/-- Agreement of two co-occurring `ptsTo` shares at the same address and equal length (`bs1 = bs2`). -/
theorem ptsTo_agree {addr : BitVec 64} {dq1 dq2 : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length = bs2.length) :
    (ptsTo addr dq1 bs1 ∗ ptsTo addr dq2 bs2) ⊢ ⌜bs1 = bs2⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_fragPtsTo_agree hlen)

/-- Exclusivity / non-aliasing of full `ptsTo addr .full` against any non-empty `ptsTo` at the same address (`False`). -/
theorem ptsTo_disjoint_full {addr : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (h1 : 0 < bs1.length) (h2 : 0 < bs2.length) :
    (ptsTo addr .full bs1 ∗ ptsTo addr dq bs2) ⊢ ⌜False⌝ := by
  simp only [ptsTo_unseal]
  rw [Dfrac.toIris_full]
  try (unseal_res)
  exact ownFrag_fragPtsTo_disjoint_full h1 h2

/-- Address-range disjointness (non-overlapping) between `ptsToUninit` and `ptsTo`. -/
theorem ptsToUninit_disjoint_ptsTo {a1 a2 : BitVec 64} {n1 : Nat} {dq : Dfrac}
    {bs : List (BitVec 8)} :
    (ptsToUninit a1 n1 ∗ ptsTo a2 dq bs) ⊢
      ⌜n1 = 0 ∨ bs.length = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + bs.length ≤ a1.toNat⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_fragPtsToUninit_disjoint_ptsTo)

/-- Address-range disjointness (non-overlapping) between two `protNoneRange` guard regions. -/
theorem protNoneRange_disjoint {a1 a2 : BitVec 64} {n1 n2 : Nat} :
    (protNoneRange a1 n1 ∗ protNoneRange a2 n2) ⊢
      ⌜n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_fragProtNone_disjoint)

/-- Address-range disjointness (non-overlapping) between `ptsToUninit` and `protNoneRange`. -/
theorem ptsToUninit_disjoint_protNone {a1 a2 : BitVec 64} {n1 n2 : Nat} :
    (ptsToUninit a1 n1 ∗ protNoneRange a2 n2) ⊢
      ⌜n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_fragPtsToUninit_disjoint_protNone)

/-- Address-range disjointness (non-overlapping) between `ptsTo` and `protNoneRange`. -/
theorem ptsTo_disjoint_protNone {a1 a2 : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {n2 : Nat} :
    (ptsTo a1 dq bs ∗ protNoneRange a2 n2) ⊢
      ⌜bs.length = 0 ∨ n2 = 0 ∨ a1.toNat + bs.length ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_fragPtsTo_disjoint_protNone)

/-- Address-range disjointness (non-overlapping) between two `ptsToUninit` regions. -/
theorem ptsToUninit_disjoint_uninit {a1 a2 : BitVec 64} {n1 n2 : Nat} :
    (ptsToUninit a1 n1 ∗ ptsToUninit a2 n2) ⊢
      ⌜n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_fragPtsToUninit_disjoint_uninit)

/-- Disjointness of executable code (`codeAt`) from any fractional owned data (`ptsTo addr (.own q)`). -/
theorem codeAt_disjoint_ptsTo_own {addr : BitVec 64} {q : Qp} {bs1 bs2 : List (BitVec 8)}
    (h1 : 0 < bs1.length) (h2 : 0 < bs2.length) :
    (codeAt addr bs1 ∗ ptsTo addr (.own q) bs2) ⊢ ⌜False⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_fragCodeAt_disjoint_ptsTo_own (q := q.toIris) h1 h2)

/-- Discard anonymous-mapping provenance (`anonRange`) via basic update (`|==> emp`). -/
theorem anonRange_drop (addr : BitVec 64) (len : Nat) :
    anonRange addr len ⊢ |==> emp := by
  simp only [anonRange_unseal]
  rw [← ownFragSep_unit]
  try (unseal_res)
  exact ownFrag_fragAnonRange_drop addr len

/-- Disjointness of executable code (`codeAt`) from uninitialized writable memory (`ptsToUninit`). -/
theorem codeAt_disjoint_uninit {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h1 : 0 < bs.length) (h2 : 0 < n) :
    (codeAt addr bs ∗ ptsToUninit addr n) ⊢ ⌜False⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_fragCodeAt_disjoint_uninit h1 h2)

/-- Disjointness of executable code (`codeAt`) from a `PROT_NONE` guard region (`protNoneRange`). -/
theorem codeAt_disjoint_protNone {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h1 : 0 < bs.length) (h2 : 0 < n) :
    (codeAt addr bs ∗ protNoneRange addr n) ⊢ ⌜False⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_fragCodeAt_disjoint_protNone h1 h2)

theorem tpidrOwn_agree {dq1 dq2 : Dfrac} {tp1 tp2 : BitVec 64} :
    (tpidrOwn dq1 tp1 ∗ tpidrOwn dq2 tp2) ⊢ ⌜tp1 = tp2⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_fragTpidr_agree)

theorem fdOwn_agree {fd : BitVec 64} {dq1 dq2 : Dfrac} {e1 e2 : FdEntry} :
    (fdOwn fd dq1 e1 ∗ fdOwn fd dq2 e2) ⊢ ⌜e1 = e2⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_fragFdOwn_agree)

theorem fsEntries_agree {dq1 dq2 : Dfrac} {e1 e2 : FsPath → Option FsEntry} :
    (fsEntries dq1 e1 ∗ fsEntries dq2 e2) ⊢ ⌜e1 = e2⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_fragFsEntries_agree)

theorem sigActionsOwn_disjoint {a1 a2 : BitVec 32 → SigAction} :
    (sigActionsOwn a1 ∗ sigActionsOwn a2) ⊢ ⌜False⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_fragSigActions_disjoint)

theorem sigAltStackOwn_disjoint {s1 s2 : SigAltStack} :
    (sigAltStackOwn s1 ∗ sigAltStackOwn s2) ⊢ ⌜False⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_fragSigAltStack_disjoint)

theorem sigMaskOwn_disjoint {m1 m2 : BitVec 64} :
    (sigMaskOwn m1 ∗ sigMaskOwn m2) ⊢ ⌜False⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_fragSigMask_disjoint)

theorem sigPendingOwn_disjoint {p1 p2 : BitVec 64} :
    (sigPendingOwn p1 ∗ sigPendingOwn p2) ⊢ ⌜False⌝ := by
  try (unseal_res)
  first | done | exact (ownFrag_fragSigPending_disjoint)

theorem memPool_false (m : Memory) : memPool m (fun _ => false) = emp := by
  simp only [memPool_unseal]; rw [memPoolFrag_false]; exact ownFragSep_unit

theorem memPool_disjoint (m : Memory) {dom1 dom2 : BitVec 64 → Bool}
    (hdisj : ∀ a, !(dom1 a && dom2 a) = true) :
    memPool m (fun a => dom1 a || dom2 a) = (memPool m dom1 ∗ memPool m dom2) := by
  simp only [memPool_unseal]; rw [memPoolFrag_disjoint m hdisj, ownFragSep_op]

theorem memPool_carve (m : Memory) {dom sub : BitVec 64 → Bool}
    (hsub : ∀ a, sub a = true → dom a = true) :
    memPool m dom = (memPool m sub ∗ memPool m (fun a => dom a && !sub a)) := by
  simp only [memPool_unseal]; rw [memPoolFrag_carve m hsub, ownFragSep_op]

/-- Carve a read-execute (`Perm.rx`) memory pool range into persistent `codeAt` and discarded read-only `ptsTo`. -/
theorem memPool_range_rx (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hrx : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool m (addrRangeDom addr bs.length) = (codeAt addr bs ∗ ptsTo addr .discarded bs) := by
  rw [memPool_unseal, codeAt_unseal, ptsTo_unseal]; unfold addrRangeDom
  change ownFragSep (memPoolFrag m (rangeDom addr bs.length)) = _
  rw [memPoolFrag_range_rx m addr bs hlen hrx, ownFragSep_op]; rfl

/-- Carve a read-only (`Perm.ro`) memory pool range into discarded persistent `ptsTo addr .discarded bs`. -/
theorem memPool_range_ro (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hro : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.ro ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool m (addrRangeDom addr bs.length) = ptsTo addr .discarded bs := by
  rw [memPool_unseal, ptsTo_unseal]; unfold addrRangeDom
  change ownFragSep (memPoolFrag m (rangeDom addr bs.length)) = _
  rw [memPoolFrag_range_ro m addr bs hlen hro]; rfl

/-- Carve a read-write (`Perm.rw`) memory pool range into exclusive initialized `ptsTo addr .full bs`. -/
theorem memPool_range_rw (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hrw : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool m (addrRangeDom addr bs.length) = ptsTo addr .full bs := by
  rw [memPool_unseal, ptsTo_unseal]; unfold addrRangeDom
  change ownFragSep (memPoolFrag m (rangeDom addr bs.length)) = _
  rw [Dfrac.toIris_full, memPoolFrag_range_rw m addr bs hlen hrw]

/-- Unfold `stateBaseWorldAt g s` into the separating conjunction of registers, `brkOwn`, `physMem`, `vaSlotsAt`, signals, I/O, and `memPool`. -/
theorem stateBaseWorldAt_eq (g : VaGranularity) (s : State) :
    stateBaseWorldAt g s =
      (regsOwn (MachineRegs.ofState s) ∗
       tpidrOwn .full s.tpidrEl0 ∗
       brkOwn s.brkStart s.brk ∗
       physMem s.physMemAvail ∗
       fdCredit (countFreeDynamicFds s.fs) ∗
       vaSlotsAt g (countFreeVaSlotsAt g s.mem) ∗
       sigActionsOwn s.sigActions ∗
       sigAltStackOwn s.sigAltStack ∗
       sigMaskOwn s.sigMask ∗
       sigPendingOwn s.sigPending ∗
       stdoutStream (ProcessOutcome.traceStreamBytes .stdout s.trace) ∗
       stderrStream (ProcessOutcome.traceStreamBytes .stderr s.trace) ∗
       fsEntries .full s.fs.entries ∗
       memPool s.mem (fun _ => true)) := by
  simp only [stateBaseWorldAt_unseal, stateBaseFragAt, regsOwn_unseal, tpidrOwn_unseal,
    brkOwn_unseal, physMem_unseal, fdCredit_unseal, vaSlotsAt_unseal,
    sigActionsOwn_unseal, sigAltStackOwn_unseal, sigMaskOwn_unseal, sigPendingOwn_unseal,
    stdoutStream_unseal, stderrStream_unseal,
    fsEntries_unseal, memPool_unseal, countFreeDynamicFds, countFreeVaSlotsAt_unseal]
  simp only [Dfrac.toIris_full, ownFragSep_op]
  rfl

/-- Unfold `stateBaseWorld s` (64 GiB VA granularity) into registers, `brkOwn`, `physMem`, `vaSlots`, signals, I/O, and `memPool`. -/
theorem stateBaseWorld_eq (s : State) :
    stateBaseWorld s =
      (regsOwn (MachineRegs.ofState s) ∗
       tpidrOwn .full s.tpidrEl0 ∗
       brkOwn s.brkStart s.brk ∗
       physMem s.physMemAvail ∗
       fdCredit (countFreeDynamicFds s.fs) ∗
       vaSlots (countFreeVaSlots s.mem) ∗
       sigActionsOwn s.sigActions ∗
       sigAltStackOwn s.sigAltStack ∗
       sigMaskOwn s.sigMask ∗
       sigPendingOwn s.sigPending ∗
       stdoutStream (ProcessOutcome.traceStreamBytes .stdout s.trace) ∗
       stderrStream (ProcessOutcome.traceStreamBytes .stderr s.trace) ∗
       fsEntries .full s.fs.entries ∗
       memPool s.mem (fun _ => true)) := by
  simpa only [stateBaseWorldAt_gib64, vaSlotsAt_gib64, countFreeVaSlotsAt_gib64] using
    stateBaseWorldAt_eq .gib64 s

theorem fullStateWorldAt_eq (g : VaGranularity) (s : State) :
    fullStateWorldAt g s =
      (stdinStream s.fs.stdin ∗
       fdOwn 1#64 .full stdioOutFdEntry ∗
       fdOwn 2#64 .full stdioOutFdEntry ∗
       stateBaseWorldAt g s) := by
  simp only [fullStateWorldAt_unseal, fullStateFragAt, stdinStream_unseal, fdOwn_unseal, stdioOutFdEntry, stateBaseWorldAt_unseal]
  simp only [Dfrac.toIris_full, ownFragSep_op]
  rfl

theorem fullStateWorld_eq (s : State) :
    fullStateWorld s =
      (stdinStream s.fs.stdin ∗
       fdOwn 1#64 .full stdioOutFdEntry ∗
       fdOwn 2#64 .full stdioOutFdEntry ∗
       stateBaseWorld s) := by
  simpa only [fullStateWorldAt_gib64, stateBaseWorldAt_gib64] using
    fullStateWorldAt_eq .gib64 s

/-! ## Operational Execution Anchor `ExecAt` & CPS Hoare Judgment `Reaches` -/

private opaque ExecAt_seal :
    { f : (ProcessOutcome → Prop) → BitVec 64 → SepProp // f = fun (onExit : ProcessOutcome → Prop) (pc : BitVec 64) => SepProp.ofU (ExecAtRaw onExit pc) } :=
  ⟨fun (onExit : ProcessOutcome → Prop) (pc : BitVec 64) => SepProp.ofU (ExecAtRaw onExit pc), rfl⟩

/-- Continuation-passing operational execution anchor at `pc`. -/
def ExecAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64) : SepProp :=
  ExecAt_seal.1 onExit pc

private theorem ExecAt_unseal (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    ExecAt onExit pc = (SepProp.ofU (ExecAtRaw onExit pc)) :=
  congrFun (congrFun (ExecAt_seal.2) onExit) pc
@[simp] private theorem ExecAt_toU (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    (ExecAt onExit pc).toU = (ExecAtRaw onExit pc) := by
  rw [ExecAt_unseal, SepProp.toU_ofU]

private opaque Reaches_seal :
    { f : (ProcessOutcome → Prop) → BitVec 64 → SepProp → (BitVec 64 → SepProp) → Prop // f = fun (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (P : SepProp) (post : BitVec 64 → SepProp) => (P ∗ (∀ₛ pc', post pc' -∗ ExecAt onExit pc')) ⊢ ExecAt onExit pc } :=
  ⟨fun (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (P : SepProp) (post : BitVec 64 → SepProp) => (P ∗ (∀ₛ pc', post pc' -∗ ExecAt onExit pc')) ⊢ ExecAt onExit pc, rfl⟩

/-- Continuation-passing total-correctness Hoare judgment: starting from `pc` in any machine state
    satisfying `P`, execution under `Program.pureMem` either terminates cleanly satisfying `onExit`
    or reaches some `pc'` satisfying `post pc'` with all framed resources preserved. -/
def Reaches (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (P : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  Reaches_seal.1 onExit pc P post

private theorem Reaches_unseal (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (P : SepProp) (post : BitVec 64 → SepProp) :
    Reaches onExit pc P post = ((P ∗ (∀ₛ pc', post pc' -∗ ExecAt onExit pc')) ⊢ ExecAt onExit pc) :=
  congrFun (congrFun (congrFun (congrFun (Reaches_seal.2) onExit) pc) P) post

local macro "unseal_exec" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU, sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU, Dfrac.toIris_full, Dfrac.toIris_discarded, ownGhostSep_toU, ghostExclNat_toU, ghostExclBytes_toU, ghostAgreeBytes_toU, ghostDfracNat_toU, ghostDfracBytes_toU, ghostNatMapAuth_toU, ghostNatMapFrag_toU, ownFragSep_toU, regsOwn_toU, tpidrOwn_toU, ptsTo_toU, ptsToUninit_toU, codeAt_toU, protNoneRange_toU, anonRange_toU, vaSlotsAt_toU, vaSlots_toU, vmaTokenAt_toU, vmaToken_toU, sigActionsOwn_toU, sigAltStackOwn_toU, sigMaskOwn_toU, sigPendingOwn_toU, exclFuel_toU, brkOwn_toU, physMem_toU, fdOwn_toU, fdCredit_toU, stdinStream_toU, stdoutStream_toU, stderrStream_toU, fsEntries_toU, memPool_toU, stateBaseWorldAt_toU, stateBaseWorld_toU, fullStateWorldAt_toU, fullStateWorld_toU, stopAllowed_toU, ExecAt_toU, AtomSep.Reaches_unseal] at *)

namespace ExecAt

/-- Absorb a basic update / view shift (`|==>` / `bupd`) into `ExecAt`. -/
theorem bupd {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    (|==> ExecAt onExit pc) ⊢ ExecAt onExit pc := by
  try (unseal_exec)
  first | done | exact (bupd_execAtRaw)

/-- Introduce exclusive step-fuel (`exclFuel k`) into an `ExecAt` precondition for termination induction. -/
theorem intro_exclFuel {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp}
    (h : ∀ k : Nat, (exclFuel k ∗ P) ⊢ ExecAt onExit pc) :
    P ⊢ ExecAt onExit pc := by
  try (unseal_exec)
  first | done | exact (execAtRaw_intro_exclFuel h)

/-- Materialize / extract existential initialized bytes (`ptsTo addr .full bs`, `bs.length = len`) from `ptsToUninit addr len` inside `ExecAt`. -/
theorem materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp}
    (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ P) ⊢ ExecAt onExit pc) :
    (ptsToUninit addr len ∗ P) ⊢ ExecAt onExit pc := by
  unseal_exec
  try (unseal_exec)
  exact execAtRaw_materialize_uninit addr len h

/-- Apply a basic update / view shift (`|==>` / `bupd`) to the precondition of `ExecAt`. -/
theorem bupd_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Q : SepProp}
    (hupd : P ⊢ |==> Q) (hexec : Q ⊢ ExecAt onExit pc) :
    P ⊢ ExecAt onExit pc :=
  Entails.trans hupd (Entails.trans (bupd_mono hexec) bupd)

/-- Apply a frame-preserving basic update `hupd : A ⊢ |==> B` to a right-pulled sub-assertion `A`
    (`hpull : P ⊢ Pre ∗ A`) in an `ExecAt` precondition, continuing from `Pre ∗ B`. -/
theorem bupd_in_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Pre A B : SepProp}
    (hpull : P ⊢ Pre ∗ A) (hupd : A ⊢ |==> B) (hcont : (Pre ∗ B) ⊢ ExecAt onExit pc) :
    P ⊢ ExecAt onExit pc :=
  bupd_left
    (Entails.trans hpull (Entails.trans (sepConj_mono_right Pre hupd) (bupd_frame_l Pre B)))
    hcont

/-- Apply a frame-preserving basic update `hupd : A ⊢ |==> B` to a left-pulled sub-assertion `A`
    (`hpull : P ⊢ A ∗ Pre`) in an `ExecAt` precondition, continuing from `B ∗ Pre`. -/
theorem bupd_in_pre_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Pre A B : SepProp}
    (hpull : P ⊢ A ∗ Pre) (hupd : A ⊢ |==> B) (hcont : (B ∗ Pre) ⊢ ExecAt onExit pc) :
    P ⊢ ExecAt onExit pc :=
  bupd_left
    (Entails.trans hpull (Entails.trans (sepConj_mono_left Pre hupd) (bupd_frame_r B Pre)))
    hcont

/-- Eliminate a top-level basic update modality `|==> P` in an `ExecAt` precondition. -/
theorem bupd_elim {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} (h : P ⊢ ExecAt onExit pc) :
    (|==> P) ⊢ ExecAt onExit pc :=
  bupd_left Entails.rfl h

/-- Eliminate a basic update modality `|==> P` on the left of a separating conjunction in an
    `ExecAt` precondition. -/
theorem bupd_elim_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (h : (P ∗ R) ⊢ ExecAt onExit pc) :
    ((|==> P) ∗ R) ⊢ ExecAt onExit pc :=
  bupd_left (bupd_frame_r P R) h

/-- Eliminate a basic update modality `|==> P` on the right of a separating conjunction in an
    `ExecAt` precondition. -/
theorem bupd_elim_pre_right {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R P : SepProp} (h : (R ∗ P) ⊢ ExecAt onExit pc) :
    (R ∗ (|==> P)) ⊢ ExecAt onExit pc :=
  bupd_left (bupd_frame_l R P) h

/-- Monotonicity of `ExecAt` in its exit-outcome predicate `onExit`. -/
theorem mono {onExit1 onExit2 : ProcessOutcome → Prop}
    (himp : ∀ out, onExit1 out → onExit2 out) (pc : BitVec 64) :
    ExecAt onExit1 pc ⊢ ExecAt onExit2 pc := by
  try (unseal_exec)
  first | done | exact (execAtRaw_mono himp pc)

/-- Eliminate a leading pure precondition (`⌜φ⌝`) in an `ExecAt` proof. -/
theorem pure_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {φ : Prop} {P : SepProp}
    (h : φ → (P ⊢ ExecAt onExit pc)) :
    (⌜φ⌝ ∗ P) ⊢ ExecAt onExit pc :=
  pure_sepConj_elim_left h

/-- Eliminate an existential quantifier (`∃ₛ`) in an `ExecAt` precondition. -/
theorem exists_left {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Φ : α → SepProp} (h : ∀ x, Φ x ⊢ ExecAt onExit pc) :
    (∃ₛ x, Φ x) ⊢ ExecAt onExit pc :=
  sepExists_elim h

/-- Affine frame-dropping rule for `ExecAt`: discard an unused right-hand resource `R`. -/
theorem frame_drop {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} (R : SepProp)
    (h : P ⊢ ExecAt onExit pc) :
    (P ∗ R) ⊢ ExecAt onExit pc :=
  Entails.trans (sepConj_elim_left P R) h

/-- `SYS_exit` (`93`) and `SYS_exit_group` (`94`) terminate execution immediately with
    `exitCode = rb.x0`. -/
theorem step_sys_exit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := rb.x0, signal := none, stdout := outBytes, stderr := errBytes, fs := fs }) :
    (codeAt pc (leBytes32 svc0InstrWord) ∗
     regsOwn rb ∗
     stdoutStream outBytes ∗
     stderrStream errBytes ∗
     fsEntries dq entries) ⊢ ExecAt onExit pc := by
  try (unseal_exec)
  first | done | exact (AtomSep.step_sys_exit halign hnr hexit)

/-- `SYS_tkill` (`130`) sending unblocked `SIGABRT` (`6`) under `SIG_DFL` terminates immediately
    with `.Signaled 6#7` (`exitCode = 134#64`, `signal = some 6`). -/
theorem step_sys_tkill_sigabrt_deliver {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {mask : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_TKILL)
    (htid : rb.x0.truncate 32 = 1#32)
    (hsig : rb.x1.truncate 32 = LINUX_SIGABRT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hunblk : (mask &&& SIGABRT_BIT) = 0#64)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    (codeAt pc (leBytes32 svc0InstrWord) ∗
     regsOwn rb ∗
     sigActionsOwn acts ∗
     sigMaskOwn mask ∗
     stdoutStream outBytes ∗
     stderrStream errBytes ∗
     fsEntries dq entries) ⊢ ExecAt onExit pc := by
  try (unseal_exec)
  first | done | exact (AtomSep.step_sys_tkill_sigabrt_deliver (dq := dq.toIris) halign (Or.inl ⟨hnr, htid, hsig⟩)
    hdfl hunblk hexit)

/-- `SYS_rt_sigprocmask` (`135`, `oldset = 0`) unblocking a pending `SIGABRT` under `SIG_DFL`
    terminates immediately with `.Signaled 6#7`. -/
theorem step_sys_rt_sigprocmask_deliver_sigabrt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqSet dqFs : Dfrac} {setBs : List (BitVec 8)}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = SIGABRT_BIT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    (codeAt pc (leBytes32 svc0InstrWord) ∗
     regsOwn rb ∗
     ptsTo rb.x1 dqSet setBs ∗
     sigActionsOwn acts ∗
     sigMaskOwn mask ∗
     sigPendingOwn pend ∗
     stdoutStream outBytes ∗
     stderrStream errBytes ∗
     fsEntries dqFs entries) ⊢ ExecAt onExit pc := by
  try (unseal_exec)
  first | done | exact (AtomSep.step_sys_rt_sigprocmask_deliver_sigabrt (dqSet := dqSet.toIris) (dqFs := dqFs.toIris)
    halign hnr hhow hset_ne hset_len hold hsz hdeliv hdfl hexit)

/-- `SYS_rt_sigprocmask` (`135`, `oldset ≠ 0`) unblocking a pending `SIGABRT` under `SIG_DFL`
    writes `leBytes64 mask` and terminates immediately with `.Signaled 6#7`. -/
theorem step_sys_rt_sigprocmask_deliver_sigabrt_old {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqSet dqFs : Dfrac} {setBs : List (BitVec 8)}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = SIGABRT_BIT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    (codeAt pc (leBytes32 svc0InstrWord) ∗
     regsOwn rb ∗
     ptsTo rb.x1 dqSet setBs ∗
     ptsToUninit rb.x2 8 ∗
     sigActionsOwn acts ∗
     sigMaskOwn mask ∗
     sigPendingOwn pend ∗
     stdoutStream outBytes ∗
     stderrStream errBytes ∗
     fsEntries dqFs entries) ⊢ ExecAt onExit pc := by
  try (unseal_exec)
  first | done | exact (AtomSep.step_sys_rt_sigprocmask_deliver_sigabrt_old (dqSet := dqSet.toIris) (dqFs := dqFs.toIris)
    halign hnr hhow hset_ne hset_len hold_ne hsz hdeliv hdfl hexit)

/-- Stop execution cleanly at `pc` whenever `onStop u` follows purely from
    `u.status = .Running ∧ u.pc = pc`. -/
theorem stop_here {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {onStop : State → Prop}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc → onStop u) :
    stopAllowed onStop ⊢ ExecAt onExit pc := by
  try (unseal_exec)
  first | done | exact (execAtRaw_stop_here hstop)

/-- Stop execution cleanly at `pc`, observing `MachineRegs.ofState u = rb` from `regsOwn rb`. -/
theorem stop_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb → onStop u) :
    (stopAllowed onStop ∗ regsOwn rb) ⊢ ExecAt onExit pc := by
  try (unseal_exec)
  first | done | exact (execAtRaw_stop_regs hstop)

/-- Stop execution cleanly at `pc`, observing `MachineRegs.ofState u = rb` and
    `u.mem.readBytes ptr bs.length = bs` from `regsOwn rb ∗ ptsTo ptr dq bs`. -/
theorem stop_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb → u.mem.readBytes ptr bs.length = bs → onStop u) :
    (stopAllowed onStop ∗ regsOwn rb ∗ ptsTo ptr dq bs) ⊢ ExecAt onExit pc := by
  try (unseal_exec)
  first | done | exact (execAtRaw_stop_ptsTo (dq := dq.toIris) hstop)

/-- Stop execution cleanly at `pc`, observing `regsOwn rb` and two `ptsTo` slices. -/
theorem stop_ptsTo2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs}
    {ptr1 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)}
    {ptr2 : BitVec 64} {dq2 : Dfrac} {bs2 : List (BitVec 8)}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb →
      u.mem.readBytes ptr1 bs1.length = bs1 →
      u.mem.readBytes ptr2 bs2.length = bs2 → onStop u) :
    (stopAllowed onStop ∗ regsOwn rb ∗ ptsTo ptr1 dq1 bs1 ∗ ptsTo ptr2 dq2 bs2) ⊢
      ExecAt onExit pc := by
  try (unseal_exec)
  first | done | exact (execAtRaw_stop_ptsTo2 (dq1 := dq1.toIris) (dq2 := dq2.toIris) hstop)

/-- Turnkey excused-stop + non-terminating loop divergence rule at `pc_entry` (pure PC witness):
    if `P_entry` enters an infinite `pc_hdr ↔ pc_mid r` (`pc_mid r ≠ pc_hdr`) `Reaches (fun _ => False)`
    cycle, every state `sf` reachable from `u` has `sf.status = .Running`. -/
theorem stop_diverge_loop_here {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [hp : SepNoStop P_entry]
    {Inv Mid : Nat → SepProp}
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State,
      u.status = .Running → u.pc = pc_entry →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    (stopAllowed onStop ∗ P_entry) ⊢ ExecAt onExit pc_entry := by
  try (unseal_exec)
  first | done | exact (execAtRaw_stop_diverge_loop_of_obs
    (pc_hdr := pc_hdr) (pc_mid := pc_mid)
    (Inv := fun r => (Inv r).toU) (Mid := fun r => (Mid r).toU)
    (onStopCore := fun _ => True) hp.noStop
    (fun _ _ _ => Iris.BI.pure_intro trivial)
    hEntry hMid hBack hne
    (fun u hrun hpc _ hdiv => hstop u hrun hpc hdiv))

/-- Turnkey excused-stop + non-terminating loop divergence rule observing `regsOwn rb`. -/
theorem stop_diverge_loop_regs {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [hp : SepNoStop P_entry]
    {Inv Mid : Nat → SepProp} {rb : MachineRegs}
    (hobs : P_entry ⊢ regsOwn rb)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State,
      u.status = .Running → u.pc = pc_entry →
      MachineRegs.ofState u = rb →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    (stopAllowed onStop ∗ P_entry) ⊢ ExecAt onExit pc_entry := by
  try (unseal_exec)
  first | done | exact (execAtRaw_stop_diverge_loop_of_obs
    (pc_hdr := pc_hdr) (pc_mid := pc_mid)
    (Inv := fun r => (Inv r).toU) (Mid := fun r => (Mid r).toU)
    (onStopCore := fun u => MachineRegs.ofState u = rb) hp.noStop
    (fun u _ _ =>
      (Iris.BI.sep_mono .rfl hobs).trans
        ((stateInterp_ownFrag_rel u (fragRegs rb)).trans (Iris.BI.pure_mono fun hr => hr.1)))
    hEntry hMid hBack hne
    (fun u hrun hpc hrb hdiv => hstop u hrun hpc hrb hdiv))

/-- Turnkey excused-stop + non-terminating loop divergence rule observing `regsOwn rb ∗ ptsTo ptr dq bs`
    and proving `∀ sf, Steps Program.pureMem u sf → sf.status = .Running` from an oscillating
    `pc_hdr ↔ pc_mid r` (`pc_mid r ≠ pc_hdr`) `Reaches (fun _ => False)` cycle. -/
theorem stop_diverge_loop {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [hp : SepNoStop P_entry]
    {Inv Mid : Nat → SepProp}
    {rb : MachineRegs} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hobs : P_entry ⊢ regsOwn rb ∗ ptsTo ptr dq bs)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State,
      u.status = .Running → u.pc = pc_entry →
      MachineRegs.ofState u = rb →
      u.mem.readBytes ptr bs.length = bs →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    (stopAllowed onStop ∗ P_entry) ⊢ ExecAt onExit pc_entry := by
  try (unseal_exec)
  first | done | exact (execAtRaw_stop_diverge_loop_of_obs
    (pc_hdr := pc_hdr) (pc_mid := pc_mid)
    (Inv := fun r => (Inv r).toU) (Mid := fun r => (Mid r).toU)
    (onStopCore := fun u => MachineRegs.ofState u = rb ∧ u.mem.readBytes ptr bs.length = bs)
    hp.noStop
    (fun u _ _ =>
      (Iris.BI.sep_mono .rfl hobs).trans
        (stateInterp_regs_ptsTo_obs u rb ptr dq.toIris bs))
    hEntry hMid hBack hne
    (fun u hrun hpc ⟨hrb, hbs⟩ hdiv => hstop u hrun hpc hrb hbs hdiv))

/-- Turnkey excused-stop + non-terminating loop divergence rule observing `regsOwn rb` and two
    `ptsTo` slices. -/
theorem stop_diverge_loop_ptsTo2 {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [hp : SepNoStop P_entry]
    {Inv Mid : Nat → SepProp}
    {rb : MachineRegs}
    {ptr1 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)}
    {ptr2 : BitVec 64} {dq2 : Dfrac} {bs2 : List (BitVec 8)}
    (hobs : P_entry ⊢ regsOwn rb ∗ ptsTo ptr1 dq1 bs1 ∗ ptsTo ptr2 dq2 bs2)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State,
      u.status = .Running → u.pc = pc_entry →
      MachineRegs.ofState u = rb →
      u.mem.readBytes ptr1 bs1.length = bs1 →
      u.mem.readBytes ptr2 bs2.length = bs2 →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    (stopAllowed onStop ∗ P_entry) ⊢ ExecAt onExit pc_entry := by
  try (unseal_exec)
  first | done | exact (execAtRaw_stop_diverge_loop_of_obs
    (pc_hdr := pc_hdr) (pc_mid := pc_mid)
    (Inv := fun r => (Inv r).toU) (Mid := fun r => (Mid r).toU)
    (onStopCore := fun u => MachineRegs.ofState u = rb ∧
      u.mem.readBytes ptr1 bs1.length = bs1 ∧
      u.mem.readBytes ptr2 bs2.length = bs2)
    hp.noStop
    (fun u _ _ =>
      (Iris.BI.sep_mono .rfl hobs).trans
        (stateInterp_regs_ptsTo2_obs u rb ptr1 dq1.toIris bs1 ptr2 dq2.toIris bs2))
    hEntry hMid hBack hne
    (fun u hrun hpc ⟨hrb, hbs1, hbs2⟩ hdiv => hstop u hrun hpc hrb hbs1 hbs2 hdiv))

/-- Turnkey excused-stop + step-productive non-terminating loop rule at `pc_entry`: proves both
    `sf.status = .Running` and `∃ sf', Step Program.pureMem sf sf'` for every reachable `sf`
    from an oscillating `pc_hdr ↔ pc_mid r` (`pc_mid r ≠ pc_hdr`) `Reaches (fun _ => False)` cycle. -/
theorem stop_diverge_loop_step {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [hp : SepNoStop P_entry]
    {Inv Mid : Nat → SepProp}
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State,
      u.status = .Running → u.pc = pc_entry →
      (∀ sf, Steps Program.pureMem u sf →
        sf.status = .Running ∧ ∃ sf', Step Program.pureMem sf sf') → onStop u) :
    (stopAllowed onStop ∗ P_entry) ⊢ ExecAt onExit pc_entry := by
  try (unseal_exec)
  first | done | exact (execAtRaw_stop_diverge_loop_step_of_obs
    (pc_hdr := pc_hdr) (pc_mid := pc_mid)
    (Inv := fun r => (Inv r).toU) (Mid := fun r => (Mid r).toU)
    (onStopCore := fun _ => True) hp.noStop
    (fun _ _ _ => Iris.BI.pure_intro trivial)
    hEntry hMid hBack hne
    (fun u hrun hpc _ hdiv => hstop u hrun hpc hdiv))

end ExecAt

namespace Reaches

/-- CPS definition of `Reaches` in terms of `ExecAt` and a universal magic-wand continuation (`∀ₛ pc', post pc' -∗ ExecAt onExit pc'`). -/
theorem iff_execAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} :
    Reaches onExit pc P post ↔
      ((P ∗ (∀ₛ pc', post pc' -∗ ExecAt onExit pc')) ⊢ ExecAt onExit pc) := by
  rw [AtomSep.Reaches_unseal]

/-- Zero-step reflexivity for `Reaches`: `P` at `pc` reaches `fun pc' => ⌜pc' = pc⌝ ∗ P`. -/
theorem refl (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (P : SepProp) :
    Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ P) := by
  simp only [AtomSep.Reaches_unseal] at *
  refine Entails.trans (sepConj_mono_right P (sepForall_elim _ pc)) ?_
  rw [sepConj_comm]
  exact Entails.trans
    (sepConj_mono_right _ (pure_sepConj_intro_left rfl Entails.rfl))
    (sepImp_mp (⌜pc = pc⌝ ∗ P) (ExecAt onExit pc))

/-- Zero-step postcondition reflexivity for `Reaches`: `post pc` at `pc` immediately satisfies `post`. -/
theorem refl_post (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (post : BitVec 64 → SepProp) :
    Reaches onExit pc (post pc) post := by
  simp only [AtomSep.Reaches_unseal] at *
  refine Entails.trans (sepConj_mono_right (post pc) (sepForall_elim _ pc)) ?_
  exact sepImp_mp_symm _ _

/-- Rule of consequence for `Reaches`: strengthen precondition (`P ⊢ P'`) and weaken postcondition (`post' ⊢ post`). -/
theorem conseq {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post post' : BitVec 64 → SepProp}
    (hpre : P ⊢ P')
    (hpost : ∀ pc', post' pc' ⊢ post pc')
    (h : Reaches onExit pc P' post') :
    Reaches onExit pc P post := by
  simp only [AtomSep.Reaches_unseal] at h ⊢
  refine Entails.trans (sepConj_mono hpre ?_) h
  apply sepForall_intro; intro pc'
  exact Entails.trans (sepForall_elim _ pc') (sepImp_mono (hpost pc') Entails.rfl)

/-- Strengthen the precondition of a `Reaches` judgment (`P ⊢ P'`). -/
theorem mono_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hpre : P ⊢ P') (h : Reaches onExit pc P' post) :
    Reaches onExit pc P post :=
  conseq hpre (fun _ => Entails.rfl) h

/-- Weaken the postcondition of a `Reaches` judgment (`∀ pc', post' pc' ⊢ post pc'`). -/
theorem mono_post {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post post' : BitVec 64 → SepProp}
    (hpost : ∀ pc', post' pc' ⊢ post pc') (h : Reaches onExit pc P post') :
    Reaches onExit pc P post :=
  conseq Entails.rfl hpost h

/-- Frame rule for `Reaches`: preserve an untouched separation-logic resource `R` on the right. -/
theorem frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (R : SepProp)
    (h : Reaches onExit pc P post) :
    Reaches onExit pc (P ∗ R) (fun pc' => post pc' ∗ R) := by
  simp only [AtomSep.Reaches_unseal] at h ⊢
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right P ?_) h
  apply sepForall_intro; intro pc'
  apply sepImp_intro
  rw [sepConj_comm R _, sepConj_assoc]
  refine Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc')) ?_
  rw [sepConj_comm R (post pc')]
  exact sepImp_mp _ _

/-- Left frame rule for `Reaches`: preserve an untouched separation-logic resource `L` on the left. -/
theorem frame_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (L : SepProp)
    (h : Reaches onExit pc P post) :
    Reaches onExit pc (L ∗ P) (fun pc' => L ∗ post pc') := by
  rw [sepConj_comm L P]
  exact mono_post (fun pc' => Entails.of_eq (sepConj_comm (post pc') L)) (frame L h)

/-- Transitivity / sequential composition of two `Reaches` executions via an intermediate postcondition `mid`. -/
theorem trans {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {mid post : BitVec 64 → SepProp}
    (h1 : Reaches onExit pc P mid)
    (h2 : ∀ pc1, Reaches onExit pc1 (mid pc1) post) :
    Reaches onExit pc P post := by
  simp only [AtomSep.Reaches_unseal] at h1 h2 ⊢
  refine Entails.trans (sepConj_mono_right P ?_) h1
  apply sepForall_intro; intro pc1
  apply sepImp_intro
  rw [sepConj_comm]
  exact h2 pc1

/-- Monadic bind alias for `Reaches.trans` sequencing execution through an intermediate postcondition `mid`. -/
theorem bind {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {mid post : BitVec 64 → SepProp}
    (h1 : Reaches onExit pc P mid)
    (h2 : ∀ pc1, Reaches onExit pc1 (mid pc1) post) :
    Reaches onExit pc P post :=
  trans h1 h2

/-- Eliminate a leading pure precondition (`⌜φ⌝`) in a `Reaches` judgment. -/
theorem pure_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {φ : Prop} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc P post) :
    Reaches onExit pc (⌜φ⌝ ∗ P) post := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  exact pure_sepConj_elim_left h

/-- Extract a pure fact `φ` entailed by `P` (`P ⊢ ⌜φ⌝`) as a Lean hypothesis while retaining `P`. -/
theorem assert_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {φ : Prop} {P : SepProp} {post : BitVec 64 → SepProp}
    (hφ : P ⊢ ⌜φ⌝) (h : φ → Reaches onExit pc P post) :
    Reaches onExit pc P post :=
  mono_pre (assert_pure_left hφ) (pure_left h)

/-- Eliminate a separation-logic existential quantifier (`∃ₛ`) in a `Reaches` precondition. -/
theorem exists_left {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ x, Reaches onExit pc (Φ x) post) :
    Reaches onExit pc (∃ₛ x, Φ x) post := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepExists_sepConj_left]
  exact sepExists_elim h

/-- Ex falso rule for `Reaches`: a contradictory precondition `⌜False⌝` entails any postcondition. -/
theorem false_left (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (post : BitVec 64 → SepProp) :
    Reaches onExit pc ⌜False⌝ post := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [pure_false_sepConj]
  exact false_elim _

/-- Duplicate a leading persistent precondition (`SepPersistent C`) inside a `Reaches` judgment. -/
theorem dupl_pers {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C P : SepProp} [SepPersistent C] {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (C ∗ C ∗ P) post) :
    Reaches onExit pc (C ∗ P) post := by
  rw [pers_dup C, sepConj_assoc]
  exact h

/-- Apply a basic update / view shift (`|==>` / `bupd`) to the precondition of a `Reaches` judgment. -/
theorem bupd_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hupd : P ⊢ |==> Q)
    (h : Reaches onExit pc Q post) :
    Reaches onExit pc P post := by
  simp only [AtomSep.Reaches_unseal] at h ⊢
  exact ExecAt.bupd_left (Entails.trans (sepConj_mono_left _ hupd) (bupd_frame_r _ _)) h

/-- Apply a frame-preserving basic update `hupd : A ⊢ |==> B` to a right-pulled sub-assertion `A`
    (`hpull : P ⊢ Pre ∗ A`) in a `Reaches` precondition, continuing from `Pre ∗ B`. -/
theorem bupd_in_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Pre A B : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ Pre ∗ A) (hupd : A ⊢ |==> B) (hcont : Reaches onExit pc (Pre ∗ B) post) :
    Reaches onExit pc P post :=
  bupd_left
    (Entails.trans hpull (Entails.trans (sepConj_mono_right Pre hupd) (bupd_frame_l Pre B)))
    hcont

/-- Apply a frame-preserving basic update `hupd : A ⊢ |==> B` to a left-pulled sub-assertion `A`
    (`hpull : P ⊢ A ∗ Pre`) in a `Reaches` precondition, continuing from `B ∗ Pre`. -/
theorem bupd_in_pre_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Pre A B : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ A ∗ Pre) (hupd : A ⊢ |==> B) (hcont : Reaches onExit pc (B ∗ Pre) post) :
    Reaches onExit pc P post :=
  bupd_left
    (Entails.trans hpull (Entails.trans (sepConj_mono_left Pre hupd) (bupd_frame_r B Pre)))
    hcont

/-- Eliminate a top-level basic update modality `|==> P` in a `Reaches` precondition. -/
theorem bupd_elim {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc P post) :
    Reaches onExit pc (|==> P) post :=
  bupd_left Entails.rfl h

/-- Eliminate a basic update modality `|==> P` on the left of a separating conjunction in a
    `Reaches` precondition. -/
theorem bupd_elim_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (P ∗ R) post) :
    Reaches onExit pc ((|==> P) ∗ R) post :=
  bupd_left (bupd_frame_r P R) h

/-- Eliminate a basic update modality `|==> P` on the right of a separating conjunction in a
    `Reaches` precondition. -/
theorem bupd_elim_pre_right {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (R ∗ P) post) :
    Reaches onExit pc (R ∗ (|==> P)) post :=
  bupd_left (bupd_frame_l R P) h

/-- Materialize `ptsToUninit addr len` into `ptsTo addr .full bs` (`bs.length = len`) from the
    concrete machine memory state, preserving frame `R`. -/
theorem materialize_uninit {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len → Reaches onExit pc (ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc (ptsToUninit addr len ∗ R) post := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine ExecAt.materialize_uninit addr len fun bs hbs => ?_
  rw [← sepConj_assoc]
  exact h bs hbs

/-- Eliminate a basic update / view shift (`|==>` / `bupd`) from the postcondition of `Reaches`. -/
theorem bupd_post {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc P (fun pc' => |==> post pc')) :
    Reaches onExit pc P post := by
  simp only [AtomSep.Reaches_unseal] at h ⊢
  refine Entails.trans (sepConj_mono_right P ?_) h
  apply sepForall_intro; intro pc'
  apply sepImp_intro
  refine ExecAt.bupd_left (Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc')) (bupd_frame_l _ _)) ?_
  exact sepImp_mp _ _

/-- Lift a terminating `ExecAt` proof into `Reaches` for any postcondition `post`. -/
theorem of_execAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} (post : BitVec 64 → SepProp)
    (h : P ⊢ ExecAt onExit pc) :
    Reaches onExit pc P post := by
  simp only [AtomSep.Reaches_unseal] at *
  exact ExecAt.frame_drop _ h

/-- Discharge a `Reaches` judgment into `ExecAt` by supplying an `ExecAt` continuation for every postcondition PC. -/
theorem to_execAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc P post)
    (hcont : ∀ pc', post pc' ⊢ ExecAt onExit pc') :
    P ⊢ ExecAt onExit pc := by
  simp only [AtomSep.Reaches_unseal] at h
  have h1 : (P ∗ emp) ⊢ ExecAt onExit pc := by
    refine Entails.trans (sepConj_mono_right P (sepForall_intro fun pc' => sepImp_intro ?_)) h
    rw [emp_sepConj]
    exact hcont pc'
  rwa [sepConj_emp] at h1

/-- Well-founded loop rule for `Reaches`: if from any `inv a pc` execution reaches either `post` or
    a strictly smaller `inv a' pc'` under well-founded relation `r`, then `inv a0 pc0` reaches `post`. -/
theorem loop_wf {α : Type _} {r : α → α → Prop} (hwf : WellFounded r)
    {onExit : ProcessOutcome → Prop} {inv : α → BitVec 64 → SepProp}
    {post : BitVec 64 → SepProp}
    (hstep : ∀ a pc,
      Reaches onExit pc (inv a pc) (fun pc' => post pc' ∨ₛ ∃ₛ a', ⌜r a' a⌝ ∗ inv a' pc'))
    (a0 : α) (pc0 : BitVec 64) :
    Reaches onExit pc0 (inv a0 pc0) post := by
  revert pc0
  refine hwf.induction (C := fun a => ∀ pc, Reaches onExit pc (inv a pc) post) a0 (fun a ih pc => ?_)
  simp only [AtomSep.Reaches_unseal] at ih hstep ⊢
  have hbody :
      (inv a pc ∗ (∀ₛ pc', (post pc' ∨ₛ ∃ₛ a', ⌜r a' a⌝ ∗ inv a' pc') -∗ ExecAt onExit pc')) ⊢
        ExecAt onExit pc := hstep a pc
  refine Entails.trans (sepConj_mono_right (inv a pc) ?_) hbody
  apply sepForall_intro; intro pc'
  apply sepImp_intro
  rw [sepOr_sepConj_right]
  apply sepOr_elim
  · refine Entails.trans (sepConj_mono_left (post pc') (sepForall_elim _ pc')) ?_
    exact sepImp_mp _ _
  · rw [sepExists_sepConj_right]
    apply sepExists_elim; intro a'
    rw [sepConj_left_comm, sepConj_comm _ (inv a' pc')]
    exact pure_sepConj_elim_left fun hr => ih a' hr pc'

/-- `Nat`-measure loop rule for `Reaches`. -/
theorem loop {α : Type _} (measure : α → Nat)
    {onExit : ProcessOutcome → Prop} {inv : α → BitVec 64 → SepProp}
    {post : BitVec 64 → SepProp}
    (hstep : ∀ a pc,
      Reaches onExit pc (inv a pc)
        (fun pc' => post pc' ∨ₛ ∃ₛ a', ⌜measure a' < measure a⌝ ∗ inv a' pc'))
    (a0 : α) (pc0 : BitVec 64) :
    Reaches onExit pc0 (inv a0 pc0) post :=
  loop_wf (InvImage.wf measure Nat.lt_wfRel.wf) hstep a0 pc0

/-- Discharge any `Reaches onExit pc` goal via an excused stop at `pc`. -/
theorem stop_here {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {onStop : State → Prop}
    (post : BitVec 64 → SepProp)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc → onStop u) :
    Reaches onExit pc (stopAllowed onStop) post :=
  of_execAt post (ExecAt.stop_here hstop)

/-- Discharge any `Reaches onExit pc` goal via an excused stop observing `regsOwn rb`. -/
theorem stop_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs}
    (post : BitVec 64 → SepProp)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb → onStop u) :
    Reaches onExit pc (stopAllowed onStop ∗ regsOwn rb) post :=
  of_execAt post (ExecAt.stop_regs hstop)

/-- Discharge any `Reaches onExit pc` goal via an excused stop observing `regsOwn rb ∗ ptsTo ptr dq bs`. -/
theorem stop_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (post : BitVec 64 → SepProp)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb → u.mem.readBytes ptr bs.length = bs → onStop u) :
    Reaches onExit pc (stopAllowed onStop ∗ regsOwn rb ∗ ptsTo ptr dq bs) post :=
  of_execAt post (ExecAt.stop_ptsTo hstop)

/-- Discharge any `Reaches onExit pc` goal via an excused stop observing `regsOwn rb` and two
    `ptsTo` slices. -/
theorem stop_ptsTo2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs}
    {ptr1 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)}
    {ptr2 : BitVec 64} {dq2 : Dfrac} {bs2 : List (BitVec 8)}
    (post : BitVec 64 → SepProp)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb →
      u.mem.readBytes ptr1 bs1.length = bs1 →
      u.mem.readBytes ptr2 bs2.length = bs2 → onStop u) :
    Reaches onExit pc (stopAllowed onStop ∗ regsOwn rb ∗ ptsTo ptr1 dq1 bs1 ∗ ptsTo ptr2 dq2 bs2) post :=
  of_execAt post (ExecAt.stop_ptsTo2 hstop)

/-- Discharge any `Reaches onExit pc_entry` goal via an excused non-terminating loop cycle
    `pc_hdr ↔ pc_mid r` (`pc_mid r ≠ pc_hdr`, pure PC witness). -/
theorem stop_diverge_loop_here {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [SepNoStop P_entry]
    {Inv Mid : Nat → SepProp}
    (post : BitVec 64 → SepProp)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State,
      u.status = .Running → u.pc = pc_entry →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    Reaches onExit pc_entry (stopAllowed onStop ∗ P_entry) post :=
  of_execAt post (ExecAt.stop_diverge_loop_here hEntry hMid hBack hne hstop)

/-- Discharge any `Reaches onExit pc_entry` goal via an excused step-productive non-terminating
    loop cycle `pc_hdr ↔ pc_mid r` (`pc_mid r ≠ pc_hdr`). -/
theorem stop_diverge_loop_step {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [SepNoStop P_entry]
    {Inv Mid : Nat → SepProp}
    (post : BitVec 64 → SepProp)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State,
      u.status = .Running → u.pc = pc_entry →
      (∀ sf, Steps Program.pureMem u sf →
        sf.status = .Running ∧ ∃ sf', Step Program.pureMem sf sf') → onStop u) :
    Reaches onExit pc_entry (stopAllowed onStop ∗ P_entry) post :=
  of_execAt post (ExecAt.stop_diverge_loop_step hEntry hMid hBack hne hstop)

/-- Discharge any `Reaches onExit pc_entry` goal via an excused non-terminating loop cycle
    observing `regsOwn rb`. -/
theorem stop_diverge_loop_regs {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [SepNoStop P_entry]
    {Inv Mid : Nat → SepProp} {rb : MachineRegs}
    (post : BitVec 64 → SepProp)
    (hobs : P_entry ⊢ regsOwn rb)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State,
      u.status = .Running → u.pc = pc_entry →
      MachineRegs.ofState u = rb →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    Reaches onExit pc_entry (stopAllowed onStop ∗ P_entry) post :=
  of_execAt post (ExecAt.stop_diverge_loop_regs hobs hEntry hMid hBack hne hstop)

/-- Discharge any `Reaches onExit pc_entry` goal via an excused non-terminating loop cycle
    `pc_hdr ↔ pc_mid r` (`pc_mid r ≠ pc_hdr`). -/
theorem stop_diverge_loop {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [SepNoStop P_entry]
    {Inv Mid : Nat → SepProp}
    {rb : MachineRegs} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (post : BitVec 64 → SepProp)
    (hobs : P_entry ⊢ regsOwn rb ∗ ptsTo ptr dq bs)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State,
      u.status = .Running → u.pc = pc_entry →
      MachineRegs.ofState u = rb →
      u.mem.readBytes ptr bs.length = bs →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    Reaches onExit pc_entry (stopAllowed onStop ∗ P_entry) post :=
  of_execAt post (ExecAt.stop_diverge_loop hobs hEntry hMid hBack hne hstop)

/-- Discharge any `Reaches onExit pc_entry` goal via an excused non-terminating loop cycle
    observing `regsOwn rb` and two `ptsTo` slices. -/
theorem stop_diverge_loop_ptsTo2 {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [SepNoStop P_entry]
    {Inv Mid : Nat → SepProp}
    {rb : MachineRegs}
    {ptr1 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)}
    {ptr2 : BitVec 64} {dq2 : Dfrac} {bs2 : List (BitVec 8)}
    (post : BitVec 64 → SepProp)
    (hobs : P_entry ⊢ regsOwn rb ∗ ptsTo ptr1 dq1 bs1 ∗ ptsTo ptr2 dq2 bs2)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State,
      u.status = .Running → u.pc = pc_entry →
      MachineRegs.ofState u = rb →
      u.mem.readBytes ptr1 bs1.length = bs1 →
      u.mem.readBytes ptr2 bs2.length = bs2 →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    Reaches onExit pc_entry (stopAllowed onStop ∗ P_entry) post :=
  of_execAt post (ExecAt.stop_diverge_loop_ptsTo2 hobs hEntry hMid hBack hne hstop)

/-- Partial-correctness loop rule (`pc_hdr ↔ pc_mid`, `pc_mid ≠ pc_hdr`) under `stopAllowed onStop`
    for arbitrary (including non-deterministic `SYS_getrandom`) rejection-sampling loops.

    Requires `onStop` to characterize partial-correctness states
    (`ProcessPartialRunsTo Program.pureMem · onExit (fun _ => False)`), such as
    `AtomSep.partialStop onExit` (see `Reaches.partial_loop_here_partialStop`).
    Supports sequential and nested partial loops without `[SepNoStop]` constraints. -/
theorem partial_loop_here
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_hdr pc_mid : BitVec 64}
    {Inv Mid : SepProp}
    {post : BitVec 64 → SepProp}
    (hne : pc_mid ≠ pc_hdr)
    (hMid : Reaches onExit pc_hdr Inv (fun pc => (⌜pc = pc_mid⌝ ∗ Mid) ∨ₛ post pc))
    (hBack : Reaches onExit pc_mid Mid (fun pc => (⌜pc = pc_hdr⌝ ∗ Inv) ∨ₛ post pc))
    (hstop_elim : ∀ u : State, u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem u onExit (fun _ => False))
    (hstop_intro : ∀ u : State, u.status = .Running → u.pc = pc_hdr →
      ProcessPartialRunsTo Program.pureMem u onExit (fun _ => False) → onStop u) :
    Reaches onExit pc_hdr (stopAllowed onStop ∗ Inv) post := by
  try (unseal_exec)
  first | done | exact (reachesRaw_partial_loop_here hne hMid hBack hstop_elim hstop_intro)

private theorem cont_spec_at {onExit : ProcessOutcome → Prop} {nextPc : BitVec 64} {R : SepProp} :
    (∀ₛ pc', (⌜pc' = nextPc⌝ ∗ R) -∗ ExecAt onExit pc') ⊢ (R -∗ ExecAt onExit nextPc) := by
  apply sepImp_intro
  refine Entails.trans (sepConj_mono_left R (sepForall_elim _ nextPc)) ?_
  exact Entails.trans
    (sepConj_mono_right _ (pure_sepConj_intro_left rfl Entails.rfl))
    (sepImp_mp (⌜nextPc = nextPc⌝ ∗ R) (ExecAt onExit nextPc))

/-! ### Primitive Instruction & Syscall Step Rules (`Reaches`) -/

/-- Introduce persistent `STXR`/`STLXR` exclusive-monitor failure fuel `exclFuel k` on demand
    without adding any precondition to callers. -/
theorem intro_exclFuel {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ k : Nat, Reaches onExit pc (exclFuel k ∗ P) post) :
    Reaches onExit pc P post := by
  simp only [AtomSep.Reaches_unseal] at *
  refine ExecAt.intro_exclFuel fun k => ?_
  rw [← sepConj_assoc]
  exact h k

/-- Pure/branching register-only instruction step (`ADD`, `SUB`, `MOV`, `ADR`, `ADRP`, `CMP`,
    `B`, `B.cond`, `CBZ`, `CBNZ`, `TBZ`, `TBNZ`, `BL`, `BLR`, `BR`, `RET`, SIMD ALU, etc.). -/
theorem step_pure_instr {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb') := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact AtomSep.step_pure_instr halign hdec heval h_not_svc

/-- Memory load instruction step over `ptsTo ea dq bs` for ANY `dq : Dfrac` (including
    `.discarded`). -/
theorem step_mem_read {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwn rb ∗ ptsTo ea dq bs)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ ptsTo ea dq bs) := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_mem_read (dq := dq.toIris) halign hdec heval h_not_svc)

/-- Memory store instruction step onto uninitialized writable bytes `ptsToUninit ea newBs.length`,
    initializing them to `ptsTo ea .full newBs`. -/
theorem step_mem_write_uninit {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwn rb ∗ ptsToUninit ea newBs.length)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ ptsTo ea .full newBs) := by
  simp only [AtomSep.Reaches_unseal, ptsTo_unseal] at *
  rw [Dfrac.toIris_full, sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_mem_write_uninit halign hdec heval h_not_svc)

/-- Memory store instruction step overwriting `ptsTo ea .full oldBs` (`oldBs.length = newBs.length`). -/
theorem step_mem_write_ptsTo {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwn rb ∗ ptsTo ea .full oldBs)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ ptsTo ea .full newBs) := by
  simp only [AtomSep.Reaches_unseal, ptsTo_unseal] at *
  rw [Dfrac.toIris_full, sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_mem_write_ptsTo halign hdec hlen heval h_not_svc)

/-- `MRS Xt, TPIDR_EL0` (`Instr.sysReg true 0x5e82#15 rt`) step for ANY `dq : Dfrac`. -/
theorem step_mrs_tpidr {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {rt : Reg} {rb : MachineRegs} {dq : Dfrac} {tp : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt)) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwn rb ∗ tpidrOwn dq tp)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn (rb.writeReg64 rt tp) ∗ tpidrOwn dq tp) := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_mrs_tpidr (rb := rb) (dq := dq.toIris) (tp := tp) halign hdec)

/-- `MSR TPIDR_EL0, Xt` (`Instr.sysReg false 0x5e82#15 rt`) step over `tpidrOwn .full oldTp`. -/
theorem step_msr_tpidr {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {rt : Reg} {rb : MachineRegs} {oldTp : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg false 0x5e82#15 rt)) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwn rb ∗ tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb ∗ tpidrOwn .full (rb.readReg64 rt)) := by
  simp only [AtomSep.Reaches_unseal, tpidrOwn_unseal] at *
  rw [Dfrac.toIris_full, sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_msr_tpidr (rb := rb) (oldTp := oldTp) halign hdec)

/-- `SYS_exit` / `SYS_exit_group` in `Reaches` form (satisfies any postcondition `post` because
    execution exits cleanly satisfying `onExit`). -/
theorem step_sys_exit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (post : BitVec 64 → SepProp)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := rb.x0, signal := none, stdout := outBytes, stderr := errBytes, fs := fs }) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗
       stdoutStream outBytes ∗
       stderrStream errBytes ∗
       fsEntries dq entries) post :=
  of_execAt post (ExecAt.step_sys_exit halign hnr hexit)

/-- `SYS_set_tid_address` (`96`), `SYS_getpid` (`172`), and `SYS_gettid` (`178`) return `SIM_TID`. -/
theorem step_sys_tid {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SET_TID_ADDRESS ∨ rb.x8 = SYS_GETPID ∨ rb.x8 = SYS_GETTID) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := SIM_TID }) := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact AtomSep.step_sys_tid halign hnr

/-- `SYS_futex` (`98`) with `FUTEX_WAKE_PRIVATE` (`129`) on a 4-byte-aligned user address
    (`uaddr + 4 ≤ USER_VA_LIMIT`) returns `0` without touching memory. -/
theorem step_sys_futex_wake_private {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAKE_PRIVATE)
    (haddr_align : rb.x0.toNat % 4 = 0)
    (haddr_va : rb.x0.toNat + 4 ≤ USER_VA_LIMIT := by omega) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 }) := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact AtomSep.step_sys_futex_wake_private halign hnr hop haddr_align haddr_va

/-- `SYS_write` (`64`) on `stdout` (`W0 = 1`) for ANY fraction `dq : Dfrac`. -/
theorem step_sys_write_stdout {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {bs outBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        regsOwn { rb with x0 := rb.x2 } ∗ ptsTo rb.x1 dq bs ∗ stdoutStream (outBytes ++ bs)) := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_sys_write_stdout (dq := dq.toIris) (outBytes := outBytes) halign hnr hfd hlen hmax hzero)

/-- `SYS_write` (`64`) on `stdout` (`W0 = 1`), clamped to `MAX_RW_COUNT`, for ANY fraction `dq : Dfrac`. -/
theorem step_sys_write_stdout_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {bs outBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min bs.length MAX_RW_COUNT
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 n } ∗
        ptsTo rb.x1 dq bs ∗
        stdoutStream (outBytes ++ bs.take n)) := by
  intro n
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_sys_write_stdout_clamped (dq := dq.toIris) (outBytes := outBytes) halign hnr hfd hlen hzero)

/-- `SYS_write` (`64`) on `stderr` (`W0 = 2`) for ANY fraction `dq : Dfrac`. -/
theorem step_sys_write_stderr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {bs errBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 2#32)
    (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stderrStream errBytes)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        regsOwn { rb with x0 := rb.x2 } ∗ ptsTo rb.x1 dq bs ∗ stderrStream (errBytes ++ bs)) := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_sys_write_stderr (dq := dq.toIris) (errBytes := errBytes) halign hnr hfd hlen hmax hzero)

/-- `SYS_write` (`64`) on `stderr` (`W0 = 2`), clamped to `MAX_RW_COUNT`, for ANY fraction `dq : Dfrac`. -/
theorem step_sys_write_stderr_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {bs errBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 2#32)
    (hlen : rb.x2.toNat = bs.length)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min bs.length MAX_RW_COUNT
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stderrStream errBytes)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 n } ∗
        ptsTo rb.x1 dq bs ∗
        stderrStream (errBytes ++ bs.take n)) := by
  intro n
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_sys_write_stderr_clamped (dq := dq.toIris) (errBytes := errBytes) halign hnr hfd hlen hzero)

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`) into `ptsToUninit rb.x1 rb.x2.toNat`. -/
theorem step_sys_read_stdin {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
        stdinStream (rem.drop rb.x2.toNat)) := by
  intro chunk
  simp only [AtomSep.Reaches_unseal, ptsTo_unseal] at *
  rw [Dfrac.toIris_full, sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_sys_read_stdin (rem := rem) halign hnr hfd hmax hzero)

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`) into initialized `ptsTo rb.x1 .full oldBs`. -/
theorem step_sys_read_stdin_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {oldBs rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
        stdinStream (rem.drop rb.x2.toNat)) := by
  intro chunk
  refine bupd_left ?_ (step_sys_read_stdin halign hnr hfd hmax hzero)
  rw [← hlen]
  have h1 : (ptsTo rb.x1 .full oldBs ∗ stdinStream rem) ⊢
      |==> (ptsToUninit rb.x1 oldBs.length ∗ stdinStream rem) :=
    Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full rb.x1 oldBs)) (bupd_frame_r _ _)
  have h2 : (regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem) ⊢
      |==> (regsOwn rb ∗ ptsToUninit rb.x1 oldBs.length ∗ stdinStream rem) :=
    Entails.trans (sepConj_mono_right _ h1) (bupd_frame_l _ _)
  exact Entails.trans (sepConj_mono_right _ h2) (bupd_frame_l _ _)

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`), clamped to `MAX_RW_COUNT`, into `ptsToUninit rb.x1 rb.x2.toNat`. -/
theorem step_sys_read_stdin_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min rb.x2.toNat MAX_RW_COUNT
    let chunk := rem.take n
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
        stdinStream (rem.drop n)) := by
  intro n chunk
  simp only [AtomSep.Reaches_unseal, ptsTo_unseal] at *
  rw [Dfrac.toIris_full, sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_sys_read_stdin_clamped (rem := rem) halign hnr hfd hzero)

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`), clamped to `MAX_RW_COUNT`, into initialized `ptsTo rb.x1 .full oldBs`. -/
theorem step_sys_read_stdin_clamped_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {oldBs rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min rb.x2.toNat MAX_RW_COUNT
    let chunk := rem.take n
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
        stdinStream (rem.drop n)) := by
  intro n chunk
  refine bupd_left ?_ (step_sys_read_stdin_clamped halign hnr hfd hzero)
  rw [← hlen]
  have h1 : (ptsTo rb.x1 .full oldBs ∗ stdinStream rem) ⊢
      |==> (ptsToUninit rb.x1 oldBs.length ∗ stdinStream rem) :=
    Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full rb.x1 oldBs)) (bupd_frame_r _ _)
  have h2 : (regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem) ⊢
      |==> (regsOwn rb ∗ ptsToUninit rb.x1 oldBs.length ∗ stdinStream rem) :=
    Entails.trans (sepConj_mono_right _ h1) (bupd_frame_l _ _)
  exact Entails.trans (sepConj_mono_right _ h2) (bupd_frame_l _ _)

/-- `SYS_rt_sigprocmask` (`135`) with `set = 0` and `oldset = 0` (`sigsetsize = 8`). -/
theorem step_sys_rt_sigprocmask_null {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hset : rb.x1 = 0#64)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 }) := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact AtomSep.step_sys_rt_sigprocmask_null halign hnr hset hold hsz

/-- `SYS_ioctl` (`29`) on an open `.localFile` descriptor (`fdOwn fd dq entry`) returns `-ENOTTY`. -/
theorem step_sys_ioctl_file {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {entry : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_IOCTL)
    (hnonneg : (rb.x0.truncate 32).slt 0#32 = false)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hkind : entry.kind = .localFile)
    (hcmd : isTtyOnlyIoctl (rb.x1.truncate 32) = true := by decide +revert) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ fdOwn fd dq entry)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := -ENOTTY } ∗ fdOwn fd dq entry) := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_sys_ioctl_file (dq := dq.toIris) halign hnr hnonneg hfd hkind hcmd)

/-- `SYS_close` (`57`) on an exclusive open dynamic descriptor `fdOwn fd .full entry`
    (`3 ≤ fd.toNat < 1024`, `.localFile` or `.localDir`) restores `fdCredit 1` and returns `0`. -/
theorem step_sys_close {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {entry : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLOSE)
    (hnonneg : (rb.x0.truncate 32).slt 0#32 = false)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hrange : 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds)
    (hkind : entry.kind = .localFile ∨ entry.kind = .localDir) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ fdOwn fd .full entry)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 } ∗ fdCredit 1) := by
  simp only [AtomSep.Reaches_unseal, fdOwn_unseal] at *
  rw [Dfrac.toIris_full, sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_sys_close halign hnr hnonneg hfd hrange hkind)

end Reaches

/-- Extract the canonical user virtual-address bound `ptr.toNat + bs.length ≤ USER_VA_LIMIT`
    from any non-empty `ptsTo ptr dq bs` in the precondition of `Reaches`. -/
theorem Reaches_ptsTo_va_bound {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {R : SepProp} {Q : BitVec 64 → SepProp}
    (hne : bs ≠ [])
    (h : ptr.toNat + bs.length ≤ USER_VA_LIMIT → Reaches onExit pc (ptsTo ptr dq bs ∗ R) Q) :
    Reaches onExit pc (ptsTo ptr dq bs ∗ R) Q :=
  Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _) (ptsTo_va_bound hne)) h

/-- Extract the canonical user virtual-address bound `ptr.toNat + len ≤ USER_VA_LIMIT`
    from any positive-length `ptsToUninit ptr len` in the precondition of `Reaches`. -/
theorem Reaches_ptsToUninit_va_bound {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {len : Nat} {R : SepProp} {Q : BitVec 64 → SepProp}
    (hpos : 0 < len)
    (h : ptr.toNat + len ≤ USER_VA_LIMIT → Reaches onExit pc (ptsToUninit ptr len ∗ R) Q) :
    Reaches onExit pc (ptsToUninit ptr len ∗ R) Q :=
  Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _) (ptsToUninit_va_bound hpos)) h

/-! ### Composable `MunmapRegion` & Wave 0 Syscall Step Rules (`Reaches`) -/

private opaque ptsToLazyFree_seal :
    { f : BitVec 64 → Nat → SepProp // f = fun (addr : BitVec 64) (len : Nat) => ownFragSep (fragLazyFree addr len) } :=
  ⟨fun (addr : BitVec 64) (len : Nat) => ownFragSep (fragLazyFree addr len), rfl⟩

/-- Exclusive writable byte range `[addr, addr + len)` marked `MADV_FREE` (or lazy-free capable):
    `s.mem.perm a = some Perm.rw` with unconstrained `lazyFree` bit. Reading before an intervening
    store faults in the trusted ISA semantics, whereas writing (`step_mem_write_lazyFree`),
    `MADV_DONTNEED`, `MAP_FIXED` `mmap`, or `munmap` succeeds cleanly. -/
def ptsToLazyFree (addr : BitVec 64) (len : Nat) : SepProp :=
  ptsToLazyFree_seal.1 addr len

private theorem ptsToLazyFree_unseal (addr : BitVec 64) (len : Nat) :
    ptsToLazyFree addr len = (ownFragSep (fragLazyFree addr len)) :=
  congrFun (congrFun (ptsToLazyFree_seal.2) addr) len
@[simp] private theorem ptsToLazyFree_toU (addr : BitVec 64) (len : Nat) :
    (ptsToLazyFree addr len).toU = ownFrag (fragLazyFree addr len) := by
  rw [ptsToLazyFree_unseal, ownFragSep_toU]

local macro "unseal_late" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU, sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU, Dfrac.toIris_full, Dfrac.toIris_discarded, ownGhostSep_toU, ghostExclNat_toU, ghostExclBytes_toU, ghostAgreeBytes_toU, ghostDfracNat_toU, ghostDfracBytes_toU, ghostNatMapAuth_toU, ghostNatMapFrag_toU, ownFragSep_toU, regsOwn_toU, tpidrOwn_toU, ptsTo_toU, ptsToUninit_toU, codeAt_toU, protNoneRange_toU, anonRange_toU, vaSlotsAt_toU, vaSlots_toU, vmaTokenAt_toU, vmaToken_toU, sigActionsOwn_toU, sigAltStackOwn_toU, sigMaskOwn_toU, sigPendingOwn_toU, exclFuel_toU, brkOwn_toU, physMem_toU, fdOwn_toU, fdCredit_toU, stdinStream_toU, stdoutStream_toU, stderrStream_toU, fsEntries_toU, memPool_toU, stateBaseWorldAt_toU, stateBaseWorld_toU, fullStateWorldAt_toU, fullStateWorld_toU, stopAllowed_toU, ExecAt_toU, AtomSep.Reaches_unseal, ptsToLazyFree_toU] at *)

/-- Composable contiguous non-frozen mapped region `[addr, addr + size)` with physical-memory
    writable byte count `refund`, accepted by `step_sys_munmap`, `step_sys_mmap_fixed_protNone`,
    `step_sys_mmap_fixed_rw`, `step_sys_mmap_fixed_rw_zero`, and `step_sys_madvise_*`. -/
inductive MunmapRegion : SepProp → BitVec 64 → Nat → Nat → Prop where
  | emp (addr : BitVec 64) :
      MunmapRegion emp addr 0 0
  | uninit (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      MunmapRegion (ptsToUninit addr len) addr len len
  | lazyFree (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      MunmapRegion (ptsToLazyFree addr len) addr len len
  | protNone (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      MunmapRegion (protNoneRange addr len) addr len 0
  | ptsTo (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
      MunmapRegion (ptsTo addr .full bs) addr bs.length bs.length
  | sep {P1 P2 : SepProp} {addr : BitVec 64} {n1 n2 r1 r2 : Nat}
      (h1 : MunmapRegion P1 addr n1 r1)
      (h2 : MunmapRegion P2 (addr + BitVec.ofNat 64 n1) n2 r2)
      (hsum : n1 + n2 ≤ 2 ^ 64) :
      MunmapRegion (P1 ∗ P2) addr (n1 + n2) (r1 + r2)

private theorem munmapRegion_to_raw {P : SepProp} {addr : BitVec 64} {size refund : Nat}
    (h : MunmapRegion P addr size refund) :
    ∃ f : MachineFrag, RawMunmapRegion f addr size refund ∧ P = ownFragSep f := by
  induction h with
  | emp addr => exact ⟨{}, .zero addr, ownFragSep_unit.symm⟩
  | uninit addr len hlen => exact ⟨fragPtsToUninit addr len, .uninit addr len hlen, ptsToUninit_unseal addr len⟩
  | lazyFree addr len hlen => exact ⟨fragLazyFree addr len, .lazyFree addr len hlen, ptsToLazyFree_unseal addr len⟩
  | protNone addr len hlen => exact ⟨fragProtNone addr len, .protNone addr len hlen, protNoneRange_unseal addr len⟩
  | ptsTo addr bs hlen =>
    exact ⟨fragPtsTo addr (.own 1) bs, .ptsTo addr bs hlen, by simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]⟩
  | sep _ _ hsum ih1 ih2 =>
    obtain ⟨f1, hr1, he1⟩ := ih1
    obtain ⟨f2, hr2, he2⟩ := ih2
    exact ⟨f1 • f2, .sep hr1 hr2 hsum, by rw [ownFragSep_op, ← he1, ← he2]⟩

theorem MunmapRegion.bounds {P : SepProp} {addr : BitVec 64} {size refund : Nat}
    (h : MunmapRegion P addr size refund) :
    size ≤ 2 ^ 64 ∧ refund ≤ size := by
  obtain ⟨_, hr, _⟩ := munmapRegion_to_raw h
  exact rawMunmapRegion_bounds hr

/-- Composable readable segment-buffer bundle `P` backing `segs` for `SYS_writev` (`66`). -/
inductive IovecReadable : SepProp → List (BitVec 64 × List (BitVec 8)) → Prop where
  | nil_emp :
      IovecReadable emp []
  | single (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
      (hva : addr.toNat + bs.length ≤ USER_VA_LIMIT) :
      IovecReadable (ptsTo addr dq bs) [(addr, bs)]
  | cons {P : SepProp} {rest : List (BitVec 64 × List (BitVec 8))}
      (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
      (hva : addr.toNat + bs.length ≤ USER_VA_LIMIT)
      (hrest : IovecReadable P rest) :
      IovecReadable (ptsTo addr dq bs ∗ P) ((addr, bs) :: rest)
  | append {P1 P2 : SepProp} {s1 s2 : List (BitVec 64 × List (BitVec 8))}
      (h1 : IovecReadable P1 s1)
      (h2 : IovecReadable P2 s2) :
      IovecReadable (P1 ∗ P2) (s1 ++ s2)
  | frame_ptsTo {P : SepProp} {segs : List (BitVec 64 × List (BitVec 8))}
      (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
      (h : IovecReadable P segs) :
      IovecReadable (ptsTo addr dq bs ∗ P) segs
  | eq {P P' : SepProp} {segs : List (BitVec 64 × List (BitVec 8))}
      (heq : P' = P) (h : IovecReadable P segs) :
      IovecReadable P' segs

private theorem iovecReadable_to_raw {P : SepProp} {segs : List (BitVec 64 × List (BitVec 8))}
    (h : IovecReadable P segs) :
    ∃ f : MachineFrag, RawIovecReadable f segs ∧ P = ownFragSep f := by
  induction h with
  | nil_emp => exact ⟨{}, .nil {}, ownFragSep_unit.symm⟩
  | single addr dq bs hva =>
    refine ⟨fragPtsTo addr dq.toIris bs, ?_, ptsTo_unseal addr dq bs⟩
    have hc := RawIovecReadable.cons (fRest := Iris.UCMRA.unit) (dq := dq.toIris) hva
      (.nil Iris.UCMRA.unit)
    rwa [Iris.CMRA.comm, Iris.UCMRA.unit_left_id] at hc
  | cons addr dq bs hva _ ih =>
    obtain ⟨fRest, hrRest, heRest⟩ := ih
    exact ⟨fragPtsTo addr dq.toIris bs • fRest, .cons hva hrRest,
      by simp only [ptsTo_unseal]; rw [ownFragSep_op, ← heRest]⟩
  | append _ _ ih1 ih2 =>
    obtain ⟨f1, hr1, he1⟩ := ih1
    obtain ⟨f2, hr2, he2⟩ := ih2
    exact ⟨f1 • f2, .append hr1 hr2, by rw [ownFragSep_op, ← he1, ← he2]⟩
  | frame_ptsTo addr dq bs _ ih =>
    obtain ⟨f, hr, he⟩ := ih
    exact ⟨fragPtsTo addr dq.toIris bs • f, .frame_left _ hr,
      by simp only [ptsTo_unseal]; rw [ownFragSep_op, ← he]⟩
  | eq heq _ ih =>
    obtain ⟨f, hr, he⟩ := ih
    exact ⟨f, hr, heq.trans he⟩

namespace Reaches

local macro "unseal_late_step" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU, sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU, Dfrac.toIris_full, Dfrac.toIris_discarded, ownGhostSep_toU, ghostExclNat_toU, ghostExclBytes_toU, ghostAgreeBytes_toU, ghostDfracNat_toU, ghostDfracBytes_toU, ghostNatMapAuth_toU, ghostNatMapFrag_toU, ownFragSep_toU, regsOwn_toU, tpidrOwn_toU, ptsTo_toU, ptsToUninit_toU, codeAt_toU, protNoneRange_toU, anonRange_toU, vaSlotsAt_toU, vaSlots_toU, vmaTokenAt_toU, vmaToken_toU, sigActionsOwn_toU, sigAltStackOwn_toU, sigMaskOwn_toU, sigPendingOwn_toU, exclFuel_toU, brkOwn_toU, physMem_toU, fdOwn_toU, fdCredit_toU, stdinStream_toU, stdoutStream_toU, stderrStream_toU, fsEntries_toU, memPool_toU, stateBaseWorldAt_toU, stateBaseWorld_toU, fullStateWorldAt_toU, fullStateWorld_toU, stopAllowed_toU, ExecAt_toU, AtomSep.Reaches_unseal, ptsToLazyFree_toU])

private theorem of_rawStepAt4 {onExit : ProcessOutcome → Prop}
    {word : BitVec 32} {pc : BitVec 64} {P Q : SepProp}
    {Pu Qu : Iris.UPred WorldUR}
    (h : RawStepAt4 word pc Pu Qu)
    (hP : P.toU = Pu := by (try unseal_late_step); (try rfl); (try (simp +zetaDelta; try rfl)))
    (hQ : Q.toU = Qu := by (try unseal_late_step); (try rfl); (try (simp +zetaDelta; try rfl))) :
    Reaches onExit pc (codeAt pc (leBytes32 word) ∗ P)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ Q) := by
  obtain ⟨halign, inst, hdec, hstep⟩ := h
  rw [AtomSep.Reaches_unseal, sepConj_assoc, Entails_unseal]
  simp only [sepConj_toU, codeAt_toU, sepForall_toU, sepImp_toU, pure_toU, ExecAt_toU, hP, hQ]
  exact step_exec_rel_raw halign hdec hstep

/-- `SYS_ppoll` (`73`) with `nfds = 0`, zero `timespec`, and `sigmask = 0`. -/
theorem step_sys_ppoll_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqTsp : Dfrac} {tspBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_PPOLL)
    (hnfds0 : (rb.x1.truncate 32).toNat = 0)
    (htsp_ne : rb.x2 ≠ 0#64)
    (htsp_nowrap : rb.x2.toNat + 16 ≤ 2 ^ 64)
    (htsp_len : tspBs.length = 16)
    (htsp_sec : word64OfBytesLE tspBs 0 = 0#64)
    (htsp_nsec : word64OfBytesLE tspBs 8 = 0#64)
    (hsigmask : rb.x3 = 0#64)
    (hufds_va : rb.x0.toNat ≤ USER_VA_LIMIT := by omega) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ ptsTo rb.x2 dqTsp tspBs)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 } ∗ ptsTo rb.x2 dqTsp tspBs) :=
  of_rawStepAt4 (step_sys_ppoll_zero_raw (dqTsp := dqTsp.toIris)
    halign hnr hnfds0 htsp_ne htsp_nowrap htsp_len htsp_sec htsp_nsec hsigmask hufds_va)

/-- `SYS_ppoll` (`73`) on open stdio descriptors `{0, 1, 2}` with zero `timespec` and `sigmask = 0`
    (clearing `revents` in `ufdsBs` via `ppollClearRevents` when no readiness bits are requested). -/
theorem step_sys_ppoll_stdio {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {ufdsBs tspBs rem : List (BitVec 8)}
    {dqTsp dq1 dq2 : Dfrac} {e1 e2 : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_PPOLL)
    (hnfds_pos : 0 < (rb.x1.truncate 32).toNat)
    (hnfds_max : (rb.x1.truncate 32).toNat ≤ FsState.maxOpenFds)
    (hufds_nowrap : rb.x0.toNat + (rb.x1.truncate 32).toNat * 8 ≤ 2 ^ 64)
    (hufds_valid : ValidPpollStdioBuf (rb.x1.truncate 32).toNat ufdsBs)
    (htsp_ne : rb.x2 ≠ 0#64)
    (htsp_nowrap : rb.x2.toNat + 16 ≤ 2 ^ 64)
    (htsp_len : tspBs.length = 16)
    (htsp_sec : word64OfBytesLE tspBs 0 = 0#64)
    (htsp_nsec : word64OfBytesLE tspBs 8 = 0#64)
    (hsigmask : rb.x3 = 0#64)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile)
    (he2 : e2.kind = .stdio ∨ e2.kind = .localFile) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full ufdsBs ∗ ptsTo rb.x2 dqTsp tspBs ∗
         stdinStream rem ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ ptsTo rb.x0 .full (ppollClearRevents ufdsBs) ∗
         ptsTo rb.x2 dqTsp tspBs ∗ stdinStream rem ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2)) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_ppoll_stdio_raw (dqTsp := dqTsp.toIris) (dq1 := dq1.toIris) (dq2 := dq2.toIris)
      halign hnr hnfds_pos hnfds_max hufds_nowrap hufds_valid
      htsp_ne htsp_nowrap htsp_len htsp_sec htsp_nsec hsigmask he1 he2)

/-- `SYS_rt_sigaction` (`134`) query with `act = 0` and `oldact = 0` (`sigsetsize = 8`). -/
theorem step_sys_rt_sigaction_query_null {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hsig_pos : (rb.x0.truncate 32).sle 0#32 = false)
    (hsig_le : (rb.x0.truncate 32).toNat ≤ 64)
    (hact : rb.x1 = 0#64)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 }) :=
  of_rawStepAt4 (step_sys_rt_sigaction_query_null_raw halign hnr hsig_pos hsig_le hact hold hsz)

/-- `SYS_rt_sigaction` (`134`) installing `actBs` with `oldact = 0` (`sigsetsize = 8`). -/
theorem step_sys_rt_sigaction_set_null {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {dq : Dfrac} {actBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hact_ne : rb.x1 ≠ 0#64)
    (hact_nowrap : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet (rb.x0.truncate 32) actBs)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hnoflush : rb.x0.truncate 32 ≠ LINUX_SIGABRT ∨ word64OfBytesLE actBs 0 ≠ SIG_IGN := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide) | assumption) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigActionsOwn acts ∗ ptsTo rb.x1 dq actBs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate actBs)) ∗
         ptsTo rb.x1 dq actBs)) :=
  of_rawStepAt4 (step_sys_rt_sigaction_set_null_raw (dq := dq.toIris)
    halign hnr hact_ne hact_nowrap hvalid hold hsz hnoflush)

/-- `SYS_rt_sigaction` (`134`) installing `actBs` and writing previous `acts (rb.x0.truncate 32)`
    into `oldact` (`32` B). -/
theorem step_sys_rt_sigaction_set_old {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {dq : Dfrac} {actBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hact_ne : rb.x1 ≠ 0#64)
    (hact_nowrap : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet (rb.x0.truncate 32) actBs)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 32 ≤ 2 ^ 64)
    (hsz : rb.x3 = 8#64)
    (hnoflush : rb.x0.truncate 32 ≠ LINUX_SIGABRT ∨ word64OfBytesLE actBs 0 ≠ SIG_IGN := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide) | assumption) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigActionsOwn acts ∗ ptsTo rb.x1 dq actBs ∗ ptsToUninit rb.x2 32))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate actBs)) ∗
         ptsTo rb.x1 dq actBs ∗
         ptsTo rb.x2 .full (SigAction.toBytes (acts (rb.x0.truncate 32))))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_rt_sigaction_set_old_raw (dq := dq.toIris)
      halign hnr hact_ne hact_nowrap hvalid hold_ne hold_nowrap hsz hnoflush)

/-- `SYS_rt_sigaction` (`134`) querying previous action (`act = 0`) into `oldact` (`32` B). -/
theorem step_sys_rt_sigaction_query_old {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hsig_pos : (rb.x0.truncate 32).sle 0#32 = false)
    (hsig_le : (rb.x0.truncate 32).toNat ≤ 64)
    (hact : rb.x1 = 0#64)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 32 ≤ 2 ^ 64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ ptsToUninit rb.x2 32))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ oldSa : SigAction,
          regsOwn { rb with x0 := 0#64 } ∗ ptsTo rb.x2 .full (SigAction.toBytes oldSa))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_rt_sigaction_query_old_raw halign hnr hsig_pos hsig_le hact hold_ne hold_nowrap hsz)

/-- `SYS_rt_sigaction` (`134`) querying `acts (rb.x0.truncate 32)` (`act = 0`) into `oldact` (`32` B)
    under `sigActionsOwn acts`. -/
theorem step_sys_rt_sigaction_query_old_own {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hsig_pos : (rb.x0.truncate 32).sle 0#32 = false)
    (hsig_le : (rb.x0.truncate 32).toNat ≤ 64)
    (hact : rb.x1 = 0#64)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 32 ≤ 2 ^ 64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigActionsOwn acts ∗ ptsToUninit rb.x2 32))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ sigActionsOwn acts ∗
         ptsTo rb.x2 .full (SigAction.toBytes (acts (rb.x0.truncate 32))))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_rt_sigaction_query_old_own_raw halign hnr hsig_pos hsig_le hact hold_ne hold_nowrap hsz)

/-- `SYS_sigaltstack` (`132`) query with `uss = 0` and `uoss = 0`. -/
theorem step_sys_sigaltstack_query_null {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {sas : SigAltStack}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SIGALTSTACK)
    (huss : rb.x0 = 0#64)
    (huoss : rb.x1 = 0#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ sigAltStackOwn sas))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rb with x0 := 0#64 } ∗ sigAltStackOwn sas)) :=
  of_rawStepAt4 (step_sys_sigaltstack_query_null_raw halign hnr huss huoss)

/-- `SYS_sigaltstack` (`132`) query with `uss = 0` writing `sas.toBytes rb.sp` into `uoss` (`24` B). -/
theorem step_sys_sigaltstack_query_uoss {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {sas : SigAltStack}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SIGALTSTACK)
    (huss : rb.x0 = 0#64)
    (huoss_ne : rb.x1 ≠ 0#64)
    (huoss_nowrap : rb.x1.toNat + 24 ≤ 2 ^ 64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigAltStackOwn sas ∗ ptsToUninit rb.x1 24))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ sigAltStackOwn sas ∗
         ptsTo rb.x1 .full (sas.toBytes rb.sp))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_sigaltstack_query_uoss_raw halign hnr huss huoss_ne huoss_nowrap)

/-- `SYS_sigaltstack` (`132`) installing `ussBs` with `uoss = 0`. -/
theorem step_sys_sigaltstack_set_null {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {sas : SigAltStack} {dq : Dfrac} {ussBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SIGALTSTACK)
    (huss_ne : rb.x0 ≠ 0#64)
    (huss_nowrap : rb.x0.toNat + 24 ≤ 2 ^ 64)
    (hvalid : ValidSigAltStackSet sas rb.sp ussBs)
    (huoss : rb.x1 = 0#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigAltStackOwn sas ∗ ptsTo rb.x0 dq ussBs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigAltStackOwn (evalSigAltStackUpdate ussBs) ∗ ptsTo rb.x0 dq ussBs)) :=
  of_rawStepAt4 (step_sys_sigaltstack_set_null_raw (dq := dq.toIris)
    halign hnr huss_ne huss_nowrap hvalid huoss)

/-- `SYS_sigaltstack` (`132`) installing `ussBs` and writing previous `sas.toBytes rb.sp` into `uoss`. -/
theorem step_sys_sigaltstack_set_uoss {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {sas : SigAltStack} {dq : Dfrac} {ussBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SIGALTSTACK)
    (huss_ne : rb.x0 ≠ 0#64)
    (huss_nowrap : rb.x0.toNat + 24 ≤ 2 ^ 64)
    (hvalid : ValidSigAltStackSet sas rb.sp ussBs)
    (huoss_ne : rb.x1 ≠ 0#64)
    (huoss_nowrap : rb.x1.toNat + 24 ≤ 2 ^ 64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigAltStackOwn sas ∗ ptsTo rb.x0 dq ussBs ∗ ptsToUninit rb.x1 24))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigAltStackOwn (evalSigAltStackUpdate ussBs) ∗
         ptsTo rb.x0 dq ussBs ∗ ptsTo rb.x1 .full (sas.toBytes rb.sp))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_sigaltstack_set_uoss_raw (dq := dq.toIris)
      halign hnr huss_ne huss_nowrap hvalid huoss_ne huoss_nowrap)

/-- `SYS_brk` (`214`) query (`rb.x0 = 0` or `rb.x0 < brkStart`): returns `curBrk`. -/
theorem step_sys_brk_query {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hq : rb.x0 = 0#64 ∨ rb.x0.ult brkStart = true) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ brkOwn brkStart curBrk))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rb with x0 := curBrk } ∗ brkOwn brkStart curBrk)) :=
  of_rawStepAt4 (step_sys_brk_query_raw halign hnr hq)

/-- `SYS_brk` (`214`) same-page or grow at VA granularity `g`: consumes `physMem growBytes` and `vaSlotsAt g 2`, producing `ptsToUninit ∗ anonRange` on success or preserving inputs on failure. -/
theorem step_sys_brk_at (g : VaGranularity) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hnosh : Arm64.pageAlignUp curBrk.toNat ≤ Arm64.pageAlignUp rb.x0.toNat)
    (hgrow_slot : Arm64.pageAlignUp rb.x0.toNat - Arm64.pageAlignUp curBrk.toNat ≤ g.slotBytes) :
    let oldPage := Arm64.pageAlignUp curBrk.toNat
    let newPage := Arm64.pageAlignUp rb.x0.toNat
    let growBytes := newPage - oldPage
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ brkOwn brkStart curBrk ∗ physMem growBytes ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((regsOwn { rb with x0 := rb.x0 } ∗ brkOwn brkStart rb.x0 ∗
          ptsToUninit (BitVec.ofNat 64 oldPage) growBytes ∗
          anonRange (BitVec.ofNat 64 oldPage) growBytes) ∨ₛ
         (regsOwn { rb with x0 := curBrk } ∗ brkOwn brkStart curBrk ∗
          physMem growBytes ∗ vaSlotsAt g 2))) :=
  of_rawStepAt4 (step_sys_brk_raw_at g halign hnr hne0 hge_start hnosh hgrow_slot)

/-- `SYS_brk` (`214`) same-page or grow (`brkStart ≤ rb.x0`, `oldPage ≤ newPage`,
    `newPage - oldPage ≤ 2 ^ 36`): disjunctively either succeeds (mapping `[oldPage, newPage)` as
    `ptsToUninit ∗ anonRange`) or fails on VMA collision (preserving `brkOwn`, `physMem`, `vaSlots`
    and returning `curBrk`). -/
theorem step_sys_brk {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hnosh : Arm64.pageAlignUp curBrk.toNat ≤ Arm64.pageAlignUp rb.x0.toNat)
    (hgrow36 : Arm64.pageAlignUp rb.x0.toNat - Arm64.pageAlignUp curBrk.toNat ≤ 2 ^ 36) :
    let oldPage := Arm64.pageAlignUp curBrk.toNat
    let newPage := Arm64.pageAlignUp rb.x0.toNat
    let growBytes := newPage - oldPage
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ brkOwn brkStart curBrk ∗ physMem growBytes ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((regsOwn { rb with x0 := rb.x0 } ∗ brkOwn brkStart rb.x0 ∗
          ptsToUninit (BitVec.ofNat 64 oldPage) growBytes ∗
          anonRange (BitVec.ofNat 64 oldPage) growBytes) ∨ₛ
         (regsOwn { rb with x0 := curBrk } ∗ brkOwn brkStart curBrk ∗
          physMem growBytes ∗ vaSlots 2))) := by
  simpa only [vaSlotsAt_gib64] using step_sys_brk_at .gib64 halign hnr hne0 hge_start hnosh hgrow36

/-- Anonymous `SYS_mmap` (`222`) with `PROT_NONE` at VA granularity `g`: consumes `vaSlotsAt g 2` (zero `physMem`), producing `protNoneRange base size ∗ anonRange base size`. -/
theorem step_sys_mmap_anon_protNone_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize_slot : Arm64.pageAlignUp rb.x1.toNat ≤ g.slotBytes)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          protNoneRange base size ∗
          anonRange base size)) :=
  of_rawStepAt4 (step_sys_mmap_anon_protNone_raw_at g halign hnr hlen_pos
    (Nat.le_trans hsize_slot g.slotBytes_le_maxVmaBytes) hprot hflags hoff0)

/-- Anonymous `SYS_mmap` (`222`) with `PROT_NONE`: consumes `0` `physMem` and `vaSlots 2`,
    producing `protNoneRange base size ∗ anonRange base size`. -/
theorem step_sys_mmap_anon_protNone {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize36 : Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          protNoneRange base size ∗
          anonRange base size)) := by
  simpa only [vaSlotsAt_gib64] using
    step_sys_mmap_anon_protNone_at .gib64 halign hnr hlen_pos hsize36 hprot hflags hoff0

/-- Anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE` at VA granularity `g`: consumes `physMem size` and `vaSlotsAt g 2`, producing `ptsToUninit base size ∗ anonRange base size`. -/
theorem step_sys_mmap_anon_rw_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize_slot : Arm64.pageAlignUp rb.x1.toNat ≤ g.slotBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsToUninit base size ∗
          anonRange base size)) :=
  of_rawStepAt4 (step_sys_mmap_anon_rw_raw_at g halign hnr hlen_pos
    (Nat.le_trans hsize_slot g.slotBytes_le_maxVmaBytes) hprot hflags hoff0)

/-- Anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE`: consumes `physMem size` and
    `vaSlots 2`, producing `ptsToUninit base size ∗ anonRange base size`. -/
theorem step_sys_mmap_anon_rw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize36 : Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsToUninit base size ∗
          anonRange base size)) := by
  simpa only [vaSlotsAt_gib64] using
    step_sys_mmap_anon_rw_at .gib64 halign hnr hlen_pos hsize36 hprot hflags hoff0

/-- Zero-filled anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) at VA granularity `g`: consumes `physMem size` and `vaSlotsAt g 2`, producing zeroed `ptsTo base .full` and `anonRange`. -/
theorem step_sys_mmap_anon_rw_zero_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize_slot : Arm64.pageAlignUp rb.x1.toNat ≤ g.slotBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsTo base .full (List.replicate size 0#8) ∗
          anonRange base size)) := by
  intro size
  simp only [ptsTo_unseal]; simp only [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_mmap_anon_rw_zero_raw_at g halign hnr hlen_pos
    (Nat.le_trans hsize_slot g.slotBytes_le_maxVmaBytes) hprot hflags hoff0)

/-- Anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE`: consumes `physMem size` and
    `vaSlots 2`, producing zero-filled `ptsTo base .full (List.replicate size 0#8) ∗ anonRange base size`. -/
theorem step_sys_mmap_anon_rw_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize36 : Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsTo base .full (List.replicate size 0#8) ∗
          anonRange base size)) := by
  simpa only [vaSlotsAt_gib64] using
    step_sys_mmap_anon_rw_zero_at .gib64 halign hnr hlen_pos hsize36 hprot hflags hoff0

/-- Anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE` up to `3 * VaGranularity.gib2.slotBytes`
    (`6 GiB`) under `87,380`-slot `.gib2` pigeonhole reserve (`87380 ≤ k + 4`): consumes `physMem size`
    and `4` `.gib2` VA slots (`vaSlotsAt .gib2 (k + 4)` → `vaSlotsAt .gib2 k`), producing
    `ptsToUninit base size ∗ anonRange base size`. -/
theorem step_sys_mmap_anon_rw_gib2_triple {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : Arm64.pageAlignUp rb.x1.toNat ≤ 3 * VaGranularity.gib2.slotBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64)
    (hk : 87380 ≤ k + 4 := by omega) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlotsAt .gib2 (k + 4)))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsToUninit base size ∗
          anonRange base size ∗
          vaSlotsAt .gib2 k)) :=
  of_rawStepAt4
    (step_sys_mmap_anon_rw_gib2_triple_raw halign hnr hlen_pos hsize hprot hflags hoff0 hk)

/-- Anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE` up to `3 * VaGranularity.gib2.slotBytes`
    (`6 GiB`) under `87,380`-slot `.gib2` pigeonhole reserve (`87380 ≤ k + 4`): consumes `physMem size`
    and `4` `.gib2` VA slots (`vaSlotsAt .gib2 (k + 4)` → `vaSlotsAt .gib2 k`), producing zero-filled
    `ptsTo base .full (List.replicate size 0#8) ∗ anonRange base size`. -/
theorem step_sys_mmap_anon_rw_zero_gib2_triple {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : Arm64.pageAlignUp rb.x1.toNat ≤ 3 * VaGranularity.gib2.slotBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64)
    (hk : 87380 ≤ k + 4 := by omega) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlotsAt .gib2 (k + 4)))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsTo base .full (List.replicate size 0#8) ∗
          anonRange base size ∗
          vaSlotsAt .gib2 k)) := by
  intro size
  simp only [ptsTo_unseal]; simp only [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_mmap_anon_rw_zero_gib2_triple_raw halign hnr hlen_pos hsize hprot hflags hoff0 hk)

/-- Anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) up to `g.maxVmaBytes` with redeemable
    `vmaTokenAt g`. -/
theorem step_sys_mmap_anon_rw_vma_max_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize_max : Arm64.pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsToUninit base size ∗
          anonRange base size ∗
          vmaTokenAt g base size)) :=
  of_rawStepAt4 (step_sys_mmap_anon_rw_vma_raw_at g halign hnr hlen_pos hsize_max hprot hflags hoff0)

/-- Anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) up to `g.maxLargeVmaBytes` with
    redeemable `vmaTokenAt g` and multi-slot VA accounting (`vmaTokenSlotCost g size` consumed
    from `k + vmaTokenSlotCost g size`). -/
theorem step_sys_mmap_anon_rw_vma_large_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : Arm64.pageAlignUp rb.x1.toNat ≤ g.maxLargeVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64)
    (hk_res : g.largeMmapReserve (Arm64.pageAlignUp rb.x1.toNat) ≤
      k + vmaTokenSlotCost g (Arm64.pageAlignUp rb.x1.toNat)) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ physMem size ∗ vaSlotsAt g (k + vmaTokenSlotCost g size)))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsToUninit base size ∗
          anonRange base size ∗
          vmaTokenAt g base size ∗
          vaSlotsAt g k)) :=
  of_rawStepAt4
    (step_sys_mmap_anon_rw_vma_large_raw_at g halign hnr hlen_pos hsize hprot hflags hoff0 hk_res)

/-- Anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) at VA granularity `g` minting a redeemable `vmaTokenAt g base size` in exchange for `vaSlotsAt g 2`. -/
theorem step_sys_mmap_anon_rw_vma_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize_slot : Arm64.pageAlignUp rb.x1.toNat ≤ g.slotBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsToUninit base size ∗
          anonRange base size ∗
          vmaTokenAt g base size)) :=
  step_sys_mmap_anon_rw_vma_max_at g halign hnr hlen_pos
    (Nat.le_trans hsize_slot g.slotBytes_le_maxVmaBytes) hprot hflags hoff0

/-- Anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) with redeemable `vmaToken`:
    exchanges `vaSlots 2` for `vmaToken base size`, redeemable back into `vaSlots 2` upon
    `step_sys_munmap_vma`. -/
theorem step_sys_mmap_anon_rw_vma {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize36 : Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsToUninit base size ∗
          anonRange base size ∗
          vmaToken base size)) := by
  simpa only [vaSlotsAt_gib64, vmaTokenAt_gib64] using
    step_sys_mmap_anon_rw_vma_at .gib64 halign hnr hlen_pos hsize36 hprot hflags hoff0

/-- Zero-filled anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) up to `g.maxVmaBytes` with
    redeemable `vmaTokenAt g`. -/
theorem step_sys_mmap_anon_rw_zero_vma_max_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize_max : Arm64.pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsTo base .full (List.replicate size 0#8) ∗
          anonRange base size ∗
          vmaTokenAt g base size)) := by
  intro size
  simp only [ptsTo_unseal]; simp only [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_mmap_anon_rw_zero_vma_raw_at g halign hnr hlen_pos hsize_max hprot hflags hoff0)

/-- Zero-filled anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) up to `g.maxLargeVmaBytes`
    with redeemable `vmaTokenAt g` and multi-slot VA accounting (`vmaTokenSlotCost g size`
    consumed from `k + vmaTokenSlotCost g size`). -/
theorem step_sys_mmap_anon_rw_zero_vma_large_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : Arm64.pageAlignUp rb.x1.toNat ≤ g.maxLargeVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64)
    (hk_res : g.largeMmapReserve (Arm64.pageAlignUp rb.x1.toNat) ≤
      k + vmaTokenSlotCost g (Arm64.pageAlignUp rb.x1.toNat)) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ physMem size ∗ vaSlotsAt g (k + vmaTokenSlotCost g size)))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsTo base .full (List.replicate size 0#8) ∗
          anonRange base size ∗
          vmaTokenAt g base size ∗
          vaSlotsAt g k)) := by
  intro size
  simp only [ptsTo_unseal]; simp only [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_mmap_anon_rw_zero_vma_large_raw_at g halign hnr hlen_pos hsize hprot hflags hoff0 hk_res)

/-- Zero-filled anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) at VA granularity `g` minting a redeemable `vmaTokenAt g base size` in exchange for `vaSlotsAt g 2`. -/
theorem step_sys_mmap_anon_rw_zero_vma_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize_slot : Arm64.pageAlignUp rb.x1.toNat ≤ g.slotBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsTo base .full (List.replicate size 0#8) ∗
          anonRange base size ∗
          vmaTokenAt g base size)) :=
  step_sys_mmap_anon_rw_zero_vma_max_at g halign hnr hlen_pos
    (Nat.le_trans hsize_slot g.slotBytes_le_maxVmaBytes) hprot hflags hoff0

/-- Zero-filled anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) with redeemable `vmaToken`:
    exchanges `vaSlots 2` for `vmaToken base size`, redeemable back into `vaSlots 2` upon
    `step_sys_munmap_vma`. -/
theorem step_sys_mmap_anon_rw_zero_vma {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize36 : Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsTo base .full (List.replicate size 0#8) ∗
          anonRange base size ∗
          vmaToken base size)) := by
  simpa only [vaSlotsAt_gib64, vmaTokenAt_gib64] using
    step_sys_mmap_anon_rw_zero_vma_at .gib64 halign hnr hlen_pos hsize36 hprot hflags hoff0

/-- `MAP_FIXED` anonymous `SYS_mmap` (`222`) with `PROT_NONE` overwriting `MunmapRegion P`:
    consumes `0` `vaSlots`, refunds `physMem refund`, and produces `protNoneRange ∗ anonRange`. -/
theorem step_sys_mmap_fixed_protNone {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : rb.x5 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ rb.x0.toNat)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := rb.x0 } ∗ protNoneRange rb.x0 size ∗
         anonRange rb.x0 size ∗ physMem refund)) := by
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  exact of_rawStepAt4
    (step_sys_mmap_fixed_protNone_raw halign hnr hprot hflags hoff0 hpg hmin hlen_pos hlim hraw)

/-- `MAP_FIXED` anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE` overwriting
    `MunmapRegion P`: consumes `0` `vaSlots` and net `physMem (size - refund)`, producing
    `ptsToUninit ∗ anonRange`. -/
theorem step_sys_mmap_fixed_rw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : rb.x5 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ rb.x0.toNat)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P ∗ physMem (size - refund)))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := rb.x0 } ∗ ptsToUninit rb.x0 size ∗ anonRange rb.x0 size)) := by
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  exact of_rawStepAt4
    (step_sys_mmap_fixed_rw_raw halign hnr hprot hflags hoff0 hpg hmin hlen_pos hlim hraw)

/-- `SYS_mprotect` (`226`) with `len = 0`: returns `0` without modifying memory. -/
theorem step_sys_mprotect_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_NONE ∨ rb.x2 = MMAP_PROT_RW)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen0 : rb.x1 = 0#64)
    (hlim : rb.x0.toNat ≤ USER_VA_LIMIT) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 }) :=
  of_rawStepAt4 (step_sys_mprotect_zero_raw halign hnr hprot hpg hlen0 hlim)

/-- `SYS_mprotect` (`226`) setting `PROT_NONE` on `ptsToUninit`: `0` charge, `0` refund,
    produces `protNoneRange`. -/
theorem step_sys_mprotect_uninit_to_protNone {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ ptsToUninit rb.x0 size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ protNoneRange rb.x0 size)) :=
  of_rawStepAt4 (step_sys_mprotect_uninit_to_protNone_raw halign hnr hprot hpg hlen_pos hlim)

/-- `SYS_mprotect` (`226`) setting `PROT_READ | PROT_WRITE` on `protNoneRange`: charges
    `physMem size` and produces `ptsToUninit`. -/
theorem step_sys_mprotect_protNone_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ protNoneRange rb.x0 size ∗ physMem size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ ptsToUninit rb.x0 size)) :=
  of_rawStepAt4 (step_sys_mprotect_protNone_to_uninit_raw halign hnr hprot hpg hlen_pos hlim)

/-- `SYS_mprotect` (`226`) setting `PROT_READ | PROT_WRITE` on `ptsToUninit`: `0` charge,
    preserves `ptsToUninit`. -/
theorem step_sys_mprotect_uninit_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ ptsToUninit rb.x0 size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ ptsToUninit rb.x0 size)) :=
  of_rawStepAt4 (step_sys_mprotect_uninit_to_uninit_raw halign hnr hprot hpg hlen_pos hlim)

/-- `SYS_mprotect` (`226`) with `PROT_READ | PROT_EXEC` (`0x5`) on `codeAt rb.x0 bs`
    (`bs.length = Arm64.pageAlignUp rb.x1.toNat`): returns `0` without modifying memory or
    charging `physMem` (handles both `rb.x1 = 0` and `0 < rb.x1.toNat`). -/
theorem step_sys_mprotect_rx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_RX)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_len : bs.length = Arm64.pageAlignUp rb.x1.toNat) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ codeAt rb.x0 bs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ codeAt rb.x0 bs)) :=
  of_rawStepAt4 (step_sys_mprotect_rx_raw halign hnr hprot hpg hlim hbs_len)

/-- `SYS_munmap` (`215`) on any composable `MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund`:
    unmaps the region, refunds `physMem refund`, and returns `0`. -/
theorem step_sys_munmap {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rb with x0 := 0#64 } ∗ physMem refund)) := by
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  exact of_rawStepAt4 (step_sys_munmap_raw halign hnr hpg hlen_pos hlim hraw)

/-- `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) growing a mapping up to `g.slotBytes` at VA granularity `g`: moves or grows `ptsTo` + `ptsToUninit` + `anonRange`, or fails with `-ENOMEM` / `EFAULT_RET`. -/
theorem step_sys_mremap_maymove_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : Arm64.pageAlignUp rb.x1.toNat ≤ Arm64.pageAlignUp rb.x2.toNat)
    (hnew_slot : Arm64.pageAlignUp rb.x2.toNat ≤ g.slotBytes)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ physMem (newAligned - oldAligned) ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full bs ∗
            ptsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length) ∗
            anonRange newBase newAligned) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ physMem (newAligned - oldAligned) ∗ vaSlotsAt g 2))) := by
  intro oldAligned newAligned
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_mremap_maymove_raw_at g halign hnr hflags hpg hold_pos hnew_pos hgrow
      (Nat.le_trans hnew_slot g.slotBytes_le_maxVmaBytes) hold_lim hbs_le)

/-- `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) growing `[rb.x0, rb.x0 + oldAligned)` (`ptsTo` prefix +
    `ptsToUninit` tail + `anonRange`) to `newAligned ≤ 2 ^ 36`: disjunctively either succeeds at
    `newBase` (preserving `bs` and zero-initializing the grown tail) or fails with `-ENOMEM` /
    `EFAULT_RET` leaving the old mapping, `physMem`, and `vaSlots 2` intact. -/
theorem step_sys_mremap_maymove {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : Arm64.pageAlignUp rb.x1.toNat ≤ Arm64.pageAlignUp rb.x2.toNat)
    (hnew36 : Arm64.pageAlignUp rb.x2.toNat ≤ 2 ^ 36)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ physMem (newAligned - oldAligned) ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full bs ∗
            ptsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length) ∗
            anonRange newBase newAligned) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ physMem (newAligned - oldAligned) ∗ vaSlots 2))) := by
  simpa only [vaSlotsAt_gib64] using
    step_sys_mremap_maymove_at .gib64 halign hnr hflags hpg hold_pos hnew_pos hgrow hnew36 hold_lim hbs_le

/-- `SYS_munmap` (`215`) at VA granularity `g` redeeming `vmaTokenAt g` alongside `MunmapRegion P`: refunds both `physMem refund` and `vaSlotsAt g 2`. -/
theorem step_sys_munmap_vma_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P ∗ vmaTokenAt g rb.x0 size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ physMem refund ∗ vaSlotsAt g 2)) := by
  intro size
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  exact of_rawStepAt4 (step_sys_munmap_vma_raw_at g halign hnr hpg hlen_pos hlim hraw)

/-- `SYS_munmap` (`215`) redeeming `vmaTokenAt g` into its exact `vmaTokenSlotCost g size`
    `vaSlotsAt g` credits (`2` everywhere except `.mib64` multi-slot mappings `> 64 MiB`, where
    it refunds `6`). -/
theorem step_sys_munmap_vma_exact_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P ∗ vmaTokenAt g rb.x0 size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ physMem refund ∗
          vaSlotsAt g (vmaTokenSlotCost g size))) := by
  intro size
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  exact of_rawStepAt4 (step_sys_munmap_vma_exact_raw_at g halign hnr hpg hlen_pos hlim hraw)

/-- `SYS_munmap` (`215`) redeeming `vmaToken rb.x0 (Arm64.pageAlignUp rb.x1.toNat)` alongside
    `MunmapRegion P`: refunds both `physMem refund` and `vaSlots 2`. -/
theorem step_sys_munmap_vma {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P ∗ vmaToken rb.x0 size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ physMem refund ∗ vaSlots 2)) := by
  simpa only [vaSlotsAt_gib64, vmaTokenAt_gib64] using
    step_sys_munmap_vma_at .gib64 halign hnr hpg hlen_pos hlim hreg

/-- `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) up to `g.maxVmaBytes` with redeemable `vmaTokenAt g`. -/
theorem step_sys_mremap_maymove_vma_max_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : Arm64.pageAlignUp rb.x1.toNat ≤ Arm64.pageAlignUp rb.x2.toNat)
    (hnew_max : Arm64.pageAlignUp rb.x2.toNat ≤ g.maxVmaBytes)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
         physMem (newAligned - oldAligned) ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full bs ∗
            ptsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length) ∗
            anonRange newBase newAligned ∗ vmaTokenAt g newBase newAligned ∗ vaSlotsAt g 2) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
            physMem (newAligned - oldAligned) ∗ vaSlotsAt g 2))) := by
  intro oldAligned newAligned
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_mremap_maymove_vma_raw_at g halign hnr hflags hpg hold_pos hnew_pos hgrow hnew_max hold_lim hbs_le)

/-- `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) up to `g.maxLargeVmaBytes` with redeemable
    `vmaTokenAt g` and multi-slot VA accounting (`delta := vmaTokenSlotCost g newAligned -
    vmaTokenSlotCost g oldAligned` slots consumed from `k + delta`). -/
theorem step_sys_mremap_maymove_vma_large_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : Arm64.pageAlignUp rb.x1.toNat ≤ Arm64.pageAlignUp rb.x2.toNat)
    (hnew : Arm64.pageAlignUp rb.x2.toNat ≤ g.maxLargeVmaBytes)
    (hk_pos : 0 < k + (vmaTokenSlotCost g (Arm64.pageAlignUp rb.x2.toNat) -
      vmaTokenSlotCost g (Arm64.pageAlignUp rb.x1.toNat)))
    (hk_res : g.largeMmapReserve (Arm64.pageAlignUp rb.x2.toNat) ≤
      k + (vmaTokenSlotCost g (Arm64.pageAlignUp rb.x2.toNat) -
        vmaTokenSlotCost g (Arm64.pageAlignUp rb.x1.toNat)))
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    let delta := vmaTokenSlotCost g newAligned - vmaTokenSlotCost g oldAligned
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
         physMem (newAligned - oldAligned) ∗ vaSlotsAt g (k + delta)))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full bs ∗
            ptsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length) ∗
            anonRange newBase newAligned ∗ vmaTokenAt g newBase newAligned ∗ vaSlotsAt g k) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
            physMem (newAligned - oldAligned) ∗ vaSlotsAt g (k + delta)))) := by
  intro oldAligned newAligned delta
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_mremap_maymove_vma_large_raw_at g halign hnr hflags hpg hold_pos hnew_pos hgrow
      hnew hk_pos hk_res hold_lim hbs_le)

/-- `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) up to `g.slotBytes` with redeemable `vmaTokenAt g`: moves the token on success returning `vaSlotsAt g 2`, or preserves all resources on failure. -/
theorem step_sys_mremap_maymove_vma_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : Arm64.pageAlignUp rb.x1.toNat ≤ Arm64.pageAlignUp rb.x2.toNat)
    (hnew_slot : Arm64.pageAlignUp rb.x2.toNat ≤ g.slotBytes)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
         physMem (newAligned - oldAligned) ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full bs ∗
            ptsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length) ∗
            anonRange newBase newAligned ∗ vmaTokenAt g newBase newAligned ∗ vaSlotsAt g 2) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
            physMem (newAligned - oldAligned) ∗ vaSlotsAt g 2))) :=
  step_sys_mremap_maymove_vma_max_at g halign hnr hflags hpg hold_pos hnew_pos hgrow
    (Nat.le_trans hnew_slot g.slotBytes_le_maxVmaBytes) hold_lim hbs_le

/-- `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) with redeemable `vmaToken`: moves
    `vmaToken rb.x0 oldAligned` onto `vmaToken newBase newAligned` on success while returning
    `vaSlots 2` (`0` net `vaSlots` consumed), and preserves all input resources on refusal
    (`-ENOMEM` or `EFAULT_RET`). -/
theorem step_sys_mremap_maymove_vma {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : Arm64.pageAlignUp rb.x1.toNat ≤ Arm64.pageAlignUp rb.x2.toNat)
    (hnew36 : Arm64.pageAlignUp rb.x2.toNat ≤ 2 ^ 36)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ vmaToken rb.x0 oldAligned ∗
         physMem (newAligned - oldAligned) ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full bs ∗
            ptsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length) ∗
            anonRange newBase newAligned ∗ vmaToken newBase newAligned ∗ vaSlots 2) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ vmaToken rb.x0 oldAligned ∗
            physMem (newAligned - oldAligned) ∗ vaSlots 2))) := by
  simpa only [vaSlotsAt_gib64, vmaTokenAt_gib64] using
    step_sys_mremap_maymove_vma_at .gib64 halign hnr hflags hpg hold_pos hnew_pos hgrow hnew36 hold_lim hbs_le

/-- `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) shrinking an anonymous writable allocation
    (`newAligned ≤ oldAligned`, `bs.length ≤ oldAligned`) with redeemable `vmaTokenAt g`:
    moves `vmaTokenAt g rb.x0 oldAligned` onto `vmaTokenAt g newBase newAligned`, truncates `bs` to
    `bs.take newAligned`, refunds `physMem (oldAligned - newAligned)`, and returns `vaSlotsAt g 2`
    on success, while preserving all input resources (including full `bs`) on refusal
    (`-ENOMEM` or `EFAULT_RET`). -/
theorem step_sys_mremap_maymove_shrink_vma_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hshrink : Arm64.pageAlignUp rb.x2.toNat ≤ Arm64.pageAlignUp rb.x1.toNat)
    (hnew_slot : Arm64.pageAlignUp rb.x2.toNat ≤ g.slotBytes)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full (bs.take newAligned) ∗
            ptsToUninit (newBase + BitVec.ofNat 64 (bs.take newAligned).length)
              (newAligned - (bs.take newAligned).length) ∗
            anonRange newBase newAligned ∗ vmaTokenAt g newBase newAligned ∗
            physMem (oldAligned - newAligned) ∗ vaSlotsAt g 2) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗ vaSlotsAt g 2))) := by
  intro oldAligned newAligned
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_mremap_maymove_shrink_vma_raw_at g halign hnr hflags hpg hold_pos hnew_pos hshrink
      (Nat.le_trans hnew_slot g.slotBytes_le_maxVmaBytes) hold_lim hbs_le)

/-- `.gib64` specialization of `step_sys_mremap_maymove_shrink_vma_at`. -/
theorem step_sys_mremap_maymove_shrink_vma {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hshrink : Arm64.pageAlignUp rb.x2.toNat ≤ Arm64.pageAlignUp rb.x1.toNat)
    (hnew36 : Arm64.pageAlignUp rb.x2.toNat ≤ 2 ^ 36)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ vmaToken rb.x0 oldAligned ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full (bs.take newAligned) ∗
            ptsToUninit (newBase + BitVec.ofNat 64 (bs.take newAligned).length)
              (newAligned - (bs.take newAligned).length) ∗
            anonRange newBase newAligned ∗ vmaToken newBase newAligned ∗
            physMem (oldAligned - newAligned) ∗ vaSlots 2) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ vmaToken rb.x0 oldAligned ∗ vaSlots 2))) := by
  simpa only [vaSlotsAt_gib64, vmaTokenAt_gib64] using
    step_sys_mremap_maymove_shrink_vma_at .gib64 halign hnr hflags hpg hold_pos hnew_pos hshrink
      hnew36 hold_lim hbs_le

/-- `SYS_mremap` (`216`, `flags = 0`) shrinking an anonymous writable allocation
    `[rb.x0, rb.x0 + oldAligned)` in-place (`newAligned ≤ oldAligned`, `bs.length ≤ oldAligned`):
    truncates `bs` to `bs.take newAligned` at `rb.x0` and refunds `physMem (oldAligned - newAligned)`
    with `0` `vaSlots` / `vmaToken` needed on success, or fails with `-ENOMEM` / `EFAULT_RET`
    leaving the old mapping (including full `bs`) intact. -/
theorem step_sys_mremap_shrink_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hshrink : Arm64.pageAlignUp rb.x2.toNat ≤ Arm64.pageAlignUp rb.x1.toNat)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((regsOwn { rb with x0 := rb.x0 } ∗
          ptsTo rb.x0 .full (bs.take newAligned) ∗
          ptsToUninit (rb.x0 + BitVec.ofNat 64 (bs.take newAligned).length)
            (newAligned - (bs.take newAligned).length) ∗
          anonRange rb.x0 newAligned ∗
          physMem (oldAligned - newAligned)) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned))) := by
  intro oldAligned newAligned
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_mremap_shrink_zero_raw halign hnr hflags hpg hold_pos hnew_pos hshrink hold_lim hbs_le)

/-! ### Atomic Read-Modify-Write & Exclusive Store (`STXR*`/`STLXR*`) Rules -/

/-- Generic sealed `Reaches` step for any deterministic atomic read-modify-write instruction
    (`CAS*`, `SWP*`, `LD<op>*`, `ST<op>*`) at `pc -> pc + 4#64` over `ptsTo ea .full oldBs`. -/
theorem step_mem_rmw_ptsTo {onExit : ProcessOutcome → Prop} {pc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea oldBs.length = true →
      s.mem.canWrite ea oldBs.length = true →
      (∀ (i : Nat) (hi : i < oldBs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = oldBs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = pc + 4#64 ∧
      MachineRegs.ofState s' = rb' ∧
      ((s'.mem = s.mem ∧ newBs = oldBs) ∨ s'.mem = s.mem.writeBytes ea newBs) ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ (regsOwn rb ∗ ptsTo ea .full oldBs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn rb' ∗ ptsTo ea .full newBs)) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_mem_rmw_ptsTo_raw halign hdec hlen heval h_not_svc)

/-- `STXR*` / `STLXR*` step on uninitialized writable memory `ptsToUninit ea sz.bytes`
    with persistent `exclFuel k`. -/
theorem step_stxr_uninit {onExit : ProcessOutcome → Prop} {pc ea : BitVec 64}
    {word : BitVec 32} {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {newBs : List (BitVec 8)} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hea : rb.readReg64 rn = ea)
    (hsp : (match rn with | .sp => rb.spAligned | _ => true) = true)
    (hal : sz.isAligned ea = true)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : Memory, m.writeSized sz ea (rb.readReg64 rt) = m.writeBytes ea newBs) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ (regsOwn rb ∗ ptsToUninit ea sz.bytes ∗ exclFuel k))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo ea .full newBs ∗ exclFuel k) ∨ₛ
         (⌜0 < k⌝ ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗
          ptsToUninit ea sz.bytes ∗ exclFuel (k - 1)))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_stxr_uninit_raw halign hdec hea hsp hal hlen_new hwrite)

/-- `STXR*` / `STLXR*` step on initialized writable memory `ptsTo ea .full oldBs`
    (`oldBs.length = sz.bytes`) with persistent `exclFuel k`. -/
theorem step_stxr_ptsTo {onExit : ProcessOutcome → Prop} {pc ea : BitVec 64}
    {word : BitVec 32} {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {oldBs newBs : List (BitVec 8)} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hea : rb.readReg64 rn = ea)
    (hsp : (match rn with | .sp => rb.spAligned | _ => true) = true)
    (hal : sz.isAligned ea = true)
    (hlen_old : oldBs.length = sz.bytes)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : Memory, m.writeSized sz ea (rb.readReg64 rt) = m.writeBytes ea newBs) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ (regsOwn rb ∗ ptsTo ea .full oldBs ∗ exclFuel k))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo ea .full newBs ∗ exclFuel k) ∨ₛ
         (⌜0 < k⌝ ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗
          ptsTo ea .full oldBs ∗ exclFuel (k - 1)))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_stxr_ptsTo_raw halign hdec hea hsp hal hlen_old hlen_new hwrite)

/-! ### Non-Deterministic, Descriptor-Control, Metadata, & Seek Syscalls -/

/-- `SYS_getrandom` (`278`) into uninitialized `ptsToUninit rb.x0 rb.x1.toNat`. -/
theorem step_sys_getrandom_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_GETRANDOM)
    (hflags_mask : rb.x2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      rb.x2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount : rb.x1.toNat ≤ MAX_RW_COUNT)
    (hpos : 0 < rb.x1.toNat := by omega) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsToUninit rb.x0 rb.x1.toNat))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ bytes : List (BitVec 8),
          ⌜bytes.length = rb.x1.toNat⌝ ∗
          regsOwn { rb with x0 := rb.x1 } ∗
          ptsTo rb.x0 .full bytes)) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_getrandom_uninit_raw halign hnr hflags_mask hflags_excl hcount hpos)

/-- `SYS_getrandom` (`278`) overwriting initialized `ptsTo rb.x0 .full oldBytes`. -/
theorem step_sys_getrandom {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {oldBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_GETRANDOM)
    (hflags_mask : rb.x2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      rb.x2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount : rb.x1.toNat ≤ MAX_RW_COUNT)
    (hlen : oldBytes.length = rb.x1.toNat)
    (hpos : 0 < rb.x1.toNat := by omega) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full oldBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ bytes : List (BitVec 8),
          ⌜bytes.length = rb.x1.toNat⌝ ∗
          regsOwn { rb with x0 := rb.x1 } ∗
          ptsTo rb.x0 .full bytes)) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_getrandom_raw halign hnr hflags_mask hflags_excl hcount hlen hpos)

/-- `SYS_getrandom` (`278`) with `count = 0` (`rb.x1 = 0#64`) and `rb.x0.toNat ≤ USER_VA_LIMIT`,
    returning `0#64` in `x0` without touching memory. -/
theorem step_sys_getrandom_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_GETRANDOM)
    (hflags_mask : rb.x2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      rb.x2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount0 : rb.x1 = 0#64)
    (hva : rb.x0.toNat ≤ USER_VA_LIMIT := by omega) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 }) :=
  of_rawStepAt4 (step_sys_getrandom_zero_raw halign hnr hflags_mask hflags_excl hcount0 hva)

/-- `SYS_clock_gettime` (`113`) into uninitialized `ptsToUninit rb.x1 16` (`W0 ≤ 7`). -/
theorem step_sys_clock_gettime_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLOCK_GETTIME)
    (hclk : (rb.x0.truncate 32).toNat ≤ 7) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsToUninit rb.x1 16))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ ts : Timespec,
          regsOwn { rb with x0 := 0#64 } ∗
          ptsTo rb.x1 .full (encodeTimespec ts))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_clock_gettime_uninit_raw halign hnr hclk)

/-- `SYS_clock_gettime` (`113`) overwriting initialized 16-byte `ptsTo rb.x1 .full oldBytes`. -/
theorem step_sys_clock_gettime {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {oldBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLOCK_GETTIME)
    (hclk : (rb.x0.truncate 32).toNat ≤ 7)
    (hlen : oldBytes.length = 16) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x1 .full oldBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ ts : Timespec,
          regsOwn { rb with x0 := 0#64 } ∗
          ptsTo rb.x1 .full (encodeTimespec ts))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_clock_gettime_raw halign hnr hclk hlen)

/-- `SYS_fcntl` (`25`) `F_GETFD` (`1`) on an open `.localFile` or `.localDir` descriptor. -/
theorem step_sys_fcntl_getfd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = F_GETFD_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd dq desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := if desc.cloexec then 1#64 else 0#64 } ∗ fdOwn fd dq desc)) :=
  of_rawStepAt4 (step_sys_fcntl_getfd_raw (dq := dq.toIris) halign hnr hfd hfd_pos hfd_lt hcmd hkind)

/-- `SYS_fcntl` (`25`) `F_SETFD` (`2`) on an open `.localFile` or `.localDir` descriptor. -/
theorem step_sys_fcntl_setfd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = F_SETFD_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd .full desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         fdOwn fd .full { desc with cloexec := (rb.x2 &&& 1#64) != 0#64 })) := by
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_fcntl_setfd_raw halign hnr hfd hfd_pos hfd_lt hcmd hkind)

/-- `SYS_fcntl` (`25`) on a negative 32-bit descriptor (`W0 <s 0`), returning `-EBADF`. -/
theorem step_sys_fcntl_neg_ebadf {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hneg : (rb.x0.truncate 32).slt 0#32 = true) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := -EBADF }) :=
  of_rawStepAt4 (step_sys_fcntl_neg_ebadf_raw halign hnr hneg)

/-- `SYS_fstat` (`80`) on an open `.localFile` or `.localDir` descriptor into `ptsToUninit rb.x1 128`. -/
theorem step_sys_fstat_file_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqFd dqFs : Dfrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FSTAT)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    let entry :=
      if desc.kind == .localDir then FsEntry.dir
      else (({ entries := entries } : FsState).files desc.path).getD (.file [])
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd dqFd desc ∗ fsEntries dqFs entries ∗ ptsToUninit rb.x1 128))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ fdOwn fd dqFd desc ∗ fsEntries dqFs entries ∗
         ptsTo rb.x1 .full (encodeLinuxStat entry))) := by
  intro entry
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_fstat_file_uninit_raw (dqFd := dqFd.toIris) (dqFs := dqFs.toIris)
      halign hnr hfd hfd_pos hfd_lt hkind)

/-- `SYS_fstat` (`80`) overwriting initialized 128-byte `ptsTo rb.x1 .full oldBytes`. -/
theorem step_sys_fstat_file {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqFd dqFs : Dfrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {oldBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FSTAT)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hlen : oldBytes.length = 128) :
    let entry :=
      if desc.kind == .localDir then FsEntry.dir
      else (({ entries := entries } : FsState).files desc.path).getD (.file [])
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd dqFd desc ∗ fsEntries dqFs entries ∗ ptsTo rb.x1 .full oldBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ fdOwn fd dqFd desc ∗ fsEntries dqFs entries ∗
         ptsTo rb.x1 .full (encodeLinuxStat entry))) := by
  intro entry
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_fstat_file_raw (dqFd := dqFd.toIris) (dqFs := dqFs.toIris)
      halign hnr hfd hfd_pos hfd_lt hkind hlen)

/-- `SYS_fstat` (`80`) on a negative 32-bit descriptor (`W0 <s 0`), returning `-EBADF`. -/
theorem step_sys_fstat_neg_ebadf {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FSTAT)
    (hneg : (rb.x0.truncate 32).slt 0#32 = true) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := -EBADF }) :=
  of_rawStepAt4 (step_sys_fstat_neg_ebadf_raw halign hnr hneg)

/-- `SYS_lseek` (`62`) `SEEK_SET` (`0`) on an open `.localFile` descriptor. -/
theorem step_sys_lseek_set {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hwhence : rb.x2.truncate 32 = SEEK_SET_W32)
    (hoff : rb.x1.toNat < FS_SAFE_MAX_FILESIZE) :
    let newPos := rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd .full desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos })) := by
  intro newPos
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_lseek_set_raw halign hnr hfd hfd_pos hfd_lt hkind hwhence hoff)

/-- `SYS_lseek` (`62`) `SEEK_CUR` (`1`) on an open `.localFile` descriptor. -/
theorem step_sys_lseek_cur {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32)
    (hnew_nonneg : 0 ≤ (desc.offset : Int) + rb.x1.toInt)
    (hnew_lt : (desc.offset : Int) + rb.x1.toInt < (FS_SAFE_MAX_FILESIZE : Int)) :
    let newPos := ((desc.offset : Int) + rb.x1.toInt).toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd .full desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos })) := by
  intro newPos
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_lseek_cur_raw halign hnr hfd hfd_pos hfd_lt hkind hwhence hnew_nonneg hnew_lt)

/-- Unified `SYS_lseek` (`62`) (`SEEK_SET` / `SEEK_CUR` / `SEEK_END`) on `.localFile`. -/
theorem step_sys_lseek_file {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqFs : Dfrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {base : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hbase : lseekBaseOffset entries desc (rb.x2.truncate 32) = some base)
    (hnew_nonneg : 0 ≤ (base : Int) + rb.x1.toInt)
    (hnew_lt : (base : Int) + rb.x1.toInt < (FS_SAFE_MAX_FILESIZE : Int)) :
    let newPos := ((base : Int) + rb.x1.toInt).toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ fsEntries dqFs entries))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos } ∗
         fsEntries dqFs entries)) := by
  intro newPos
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_lseek_file_raw (dqFs := dqFs.toIris)
      halign hnr hfd hfd_pos hfd_lt hkind hbase hnew_nonneg hnew_lt)

/-- `SYS_lseek` (`62`) `SEEK_END` (`2`) on an open `.localFile` descriptor. -/
theorem step_sys_lseek_end {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqFs : Dfrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hwhence : rb.x2.truncate 32 = SEEK_END_W32)
    (hnew_nonneg :
      0 ≤ ((({ entries := entries } : FsState).fileBytes desc.path).length : Int) + rb.x1.toInt)
    (hnew_lt :
      ((({ entries := entries } : FsState).fileBytes desc.path).length : Int) + rb.x1.toInt <
        (FS_SAFE_MAX_FILESIZE : Int)) :
    let fileLen := (({ entries := entries } : FsState).fileBytes desc.path).length
    let newPos := ((fileLen : Int) + rb.x1.toInt).toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ fsEntries dqFs entries))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos } ∗
         fsEntries dqFs entries)) := by
  intro fileLen newPos
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_lseek_end_raw (dqFs := dqFs.toIris)
      halign hnr hfd hfd_pos hfd_lt hkind hwhence hnew_nonneg hnew_lt)

/-- `SYS_lseek` (`62`) on a negative 32-bit descriptor (`W0 <s 0`), returning `-EBADF`. -/
theorem step_sys_lseek_neg_ebadf {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hneg : (rb.x0.truncate 32).slt 0#32 = true) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := -EBADF }) :=
  of_rawStepAt4 (step_sys_lseek_neg_ebadf_raw halign hnr hneg)

/-! ### Working-Directory `SYS_openat`, `.localFile` `read`/`write`, & `SYS_writev` -/

/-- `SYS_openat` (`56`, `AT_FDCWD`) `O_RDONLY` on an existing regular file. -/
theorem step_sys_openat_rdonly {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqFs dqPath : Dfrac}
    {entries : FsPath → Option FsEntry} {pathBytes content : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hplen : pathBytes.length < PATH_MAX)
    (hpath : ValidRelFilePath (cStringOfBytes pathBytes))
    (hfile : entries (normalizePath (cStringOfBytes pathBytes)) = some (.file content))
    (hanc : ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none := by rfl) :
    let rawPath := cStringOfBytes pathBytes
    let cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsTo rb.x1 dqPath (pathBytes ++ [0#8])))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ fd : Nat,
          ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds⌝ ∗
          regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗
          fdOwn (BitVec.ofNat 64 fd) .full
            { path := rawPath, accMode := .rdonly, append := false,
              cloexec := cloexec, offset := 0 } ∗
          fsEntries dqFs entries ∗
          ptsTo rb.x1 dqPath (pathBytes ++ [0#8]))) := by
  intro rawPath cloexec
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_openat_rdonly_raw (dqFs := dqFs.toIris) (dqPath := dqPath.toIris)
      halign hnr hdfd hflags hnul hplen hpath hfile hanc)

/-- `SYS_openat` (`56`, `AT_FDCWD`) without `O_CREAT` on a missing path, returning `-ENOENT`. -/
theorem step_sys_openat_enoent {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqFs dqPath : Dfrac}
    {entries : FsPath → Option FsEntry} {pathBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : checkOpenFlags (rb.x2.truncate 32) = none)
    (hnocreat : rb.x2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hplen : pathBytes.length < PATH_MAX)
    (hpath : ValidRelFilePath (cStringOfBytes pathBytes))
    (hmiss : entries (normalizePath (cStringOfBytes pathBytes)) = none)
    (hanc : ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none := by rfl) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsTo rb.x1 dqPath (pathBytes ++ [0#8])))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := -ENOENT } ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsTo rb.x1 dqPath (pathBytes ++ [0#8]))) :=
  of_rawStepAt4
    (step_sys_openat_enoent_raw (dqFs := dqFs.toIris) (dqPath := dqPath.toIris)
      halign hnr hdfd hflags_ok hnocreat hnul hplen hpath hmiss hanc)

/-- `SYS_openat` (`56`, `AT_FDCWD`) `O_WRONLY | O_CREAT | O_TRUNC`, creating or truncating to `[]`. -/
theorem step_sys_openat_wronly_creat_trunc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqPath : Dfrac}
    {entries : FsPath → Option FsEntry} {pathBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = OPEN_WRONLY_CREAT_TRUNC_BASE)
    (hnul : 0#8 ∉ pathBytes)
    (hplen : pathBytes.length < PATH_MAX)
    (hpath : ValidRelFilePath (cStringOfBytes pathBytes))
    (hnotdir : entries (normalizePath (cStringOfBytes pathBytes)) ≠ some .dir)
    (hanc : ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none := by rfl)
    (hmode : rb.x3.truncate 32 &&& O_CREAT_OWNER_RW_MASK = O_CREAT_OWNER_RW_MASK := by decide +revert) :
    let rawPath := cStringOfBytes pathBytes
    let normPath := normalizePath rawPath
    let cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdCredit 1 ∗ fsEntries .full entries ∗
         ptsTo rb.x1 dqPath (pathBytes ++ [0#8])))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ fd : Nat,
          ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds⌝ ∗
          regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗
          fdOwn (BitVec.ofNat 64 fd) .full
            { path := rawPath, accMode := .wronly, append := false,
              cloexec := cloexec, offset := 0 } ∗
          fsEntries .full (updateFsEntries entries normPath (some (.file []))) ∗
          ptsTo rb.x1 dqPath (pathBytes ++ [0#8]))) := by
  intro rawPath normPath cloexec
  simp only [fdOwn_unseal, fsEntries_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_openat_wronly_creat_trunc_raw (dqPath := dqPath.toIris)
      halign hnr hdfd hflags hnul hplen hpath hnotdir hanc hmode)

/-- `SYS_read` (`63`) on an open readable `.localFile` descriptor into `ptsToUninit rb.x1 rb.x2.toNat`. -/
theorem step_sys_read_file_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqFs : Dfrac}
    {desc : FdEntry} {entries : FsPath → Option FsEntry} {content : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hreadable : desc.accMode.canRead = true)
    (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hlfs : desc.offset + rb.x2.toNat ≤ MAX_LFS_FILESIZE := by omega)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := (content.drop desc.offset).take rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ fsEntries dqFs entries ∗
         ptsToUninit rb.x1 rb.x2.toNat))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
         fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
         fsEntries dqFs entries ∗
         ptsTo rb.x1 .full chunk ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length))) := by
  intro chunk
  simp only [fdOwn_unseal, ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_read_file_uninit_raw (dqFs := dqFs.toIris)
      halign hnr hfd hfd_3 hfd_lt hkind hreadable hpath hfile hlfs hmax hzero)

/-- `SYS_read` (`63`) on an open readable `.localFile` descriptor into initialized `ptsTo rb.x1 .full oldBuf`. -/
theorem step_sys_read_file {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqFs : Dfrac}
    {desc : FdEntry} {entries : FsPath → Option FsEntry} {content oldBuf : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hreadable : desc.accMode.canRead = true)
    (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hlen : oldBuf.length = rb.x2.toNat)
    (hlfs : desc.offset + rb.x2.toNat ≤ MAX_LFS_FILESIZE := by omega)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := (content.drop desc.offset).take rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ fsEntries dqFs entries ∗
         ptsTo rb.x1 .full oldBuf))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
         fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
         fsEntries dqFs entries ∗
         ptsTo rb.x1 .full chunk ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length))) := by
  intro chunk
  simp only [fdOwn_unseal, ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_read_file_raw (dqFs := dqFs.toIris)
      halign hnr hfd hfd_3 hfd_lt hkind hreadable hpath hfile hlen hlfs hmax hzero)

/-- `SYS_write` (`64`) on an open writable non-append `.localFile` descriptor. -/
theorem step_sys_write_file {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqBuf : Dfrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {content writeBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hwritable : desc.accMode.canWrite = true)
    (happend : desc.append = false)
    (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hlen : writeBytes.length = rb.x2.toNat)
    (hsafe : desc.offset + writeBytes.length ≤ FS_SAFE_MAX_FILESIZE := by omega)
    (hmax : writeBytes.length ≤ MAX_RW_COUNT := by omega)
    (hzero : writeBytes = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let normPath := normalizePath desc.path
    let newContent := spliceFileWrite content desc.offset writeBytes
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ fsEntries .full entries ∗
         ptsTo rb.x1 dqBuf writeBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := rb.x2 } ∗
         fdOwn fd .full { desc with offset := desc.offset + writeBytes.length } ∗
         fsEntries .full (updateFsEntries entries normPath (some (.file newContent))) ∗
         ptsTo rb.x1 dqBuf writeBytes)) := by
  intro normPath newContent
  simp only [fdOwn_unseal, fsEntries_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_write_file_raw (dqBuf := dqBuf.toIris)
      halign hnr hfd hfd_3 hfd_lt hkind hwritable happend hpath hfile hlen hsafe hmax hzero)

/-- `SYS_writev` (`66`) on `stdout` (`W0 = 1`) over `segs` backed by `IovecReadable Pbufs segs`. -/
theorem step_sys_writev_stdout {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqFd dqIov : Dfrac} {desc : FdEntry}
    {outBytes : List (BitVec 8)} {segs : List (BitVec 64 × List (BitVec 8))} {Pbufs : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITEV)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hiovcnt : (rb.x2.truncate 32).toNat = segs.length)
    (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → rb.x1.toNat + 16 * segs.length ≤ USER_VA_LIMIT)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : IovecReadable Pbufs segs)
    (hdesc : desc.kind ≠ .localFile ∨ desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE := by decide) :
    let written := concatIovecBytes segs
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn 1#64 dqFd desc ∗ stdoutStream outBytes ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
         fdOwn 1#64 dqFd desc ∗ stdoutStream (outBytes ++ written) ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs)) := by
  intro written
  obtain ⟨fBufs, hraw, rfl⟩ := iovecReadable_to_raw hbufs
  exact of_rawStepAt4
    (step_sys_writev_stdout_raw (dqFd := dqFd.toIris) (dqIov := dqIov.toIris)
      halign hnr hfd hiovcnt hmax_iov hvec_va htotal hraw hdesc)

/-- `SYS_writev` (`66`) on `stderr` (`W0 = 2`) over `segs` backed by `IovecReadable Pbufs segs`. -/
theorem step_sys_writev_stderr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqFd dqIov : Dfrac} {desc : FdEntry}
    {errBytes : List (BitVec 8)} {segs : List (BitVec 64 × List (BitVec 8))} {Pbufs : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITEV)
    (hfd : rb.x0.truncate 32 = 2#32)
    (hiovcnt : (rb.x2.truncate 32).toNat = segs.length)
    (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → rb.x1.toNat + 16 * segs.length ≤ USER_VA_LIMIT)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : IovecReadable Pbufs segs)
    (hdesc : desc.kind ≠ .localFile ∨ desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE := by decide) :
    let written := concatIovecBytes segs
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn 2#64 dqFd desc ∗ stderrStream errBytes ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
         fdOwn 2#64 dqFd desc ∗ stderrStream (errBytes ++ written) ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs)) := by
  intro written
  obtain ⟨fBufs, hraw, rfl⟩ := iovecReadable_to_raw hbufs
  exact of_rawStepAt4
    (step_sys_writev_stderr_raw (dqFd := dqFd.toIris) (dqIov := dqIov.toIris)
      halign hnr hfd hiovcnt hmax_iov hvec_va htotal hraw hdesc)

/-- `SYS_writev` (`66`) on an open writable non-append `.localFile` descriptor. -/
theorem step_sys_writev_file {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqIov : Dfrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {content : List (BitVec 8)}
    {segs : List (BitVec 64 × List (BitVec 8))} {Pbufs : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITEV)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hwritable : desc.accMode.canWrite = true)
    (happend : desc.append = false)
    (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hiovcnt : (rb.x2.truncate 32).toNat = segs.length)
    (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → rb.x1.toNat + 16 * segs.length ≤ USER_VA_LIMIT)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hsafe : desc.offset + (concatIovecBytes segs).length ≤ FS_SAFE_MAX_FILESIZE)
    (hbufs : IovecReadable Pbufs segs) :
    let written := concatIovecBytes segs
    let normPath := normalizePath desc.path
    let newContent := spliceFileWrite content desc.offset written
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ fsEntries .full entries ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
         fdOwn fd .full { desc with offset := desc.offset + written.length } ∗
         fsEntries .full (updateFsEntries entries normPath (some (.file newContent))) ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs)) := by
  intro written normPath newContent
  obtain ⟨fBufs, hraw, rfl⟩ := iovecReadable_to_raw hbufs
  simp only [fdOwn_unseal, fsEntries_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_writev_file_raw (dqIov := dqIov.toIris)
      halign hnr hfd hfd_3 hfd_lt hkind hwritable happend hpath hfile
      hiovcnt hmax_iov hvec_va htotal hsafe hraw)

end Reaches

/-! ## Initial-State & ELF Process Adequacy -/

/-- Canonical 48-bit user virtual-address mapping invariant: every mapped byte in `m` lies strictly
    below `USER_VA_LIMIT` (`2 ^ 48`). -/
@[expose] def UserVaMappedMem (m : Memory) : Prop :=
  ∀ a : BitVec 64, (m.perm a).mapped = true → a.toNat < USER_VA_LIMIT

/-- Pending-signal invariant: every pending bit in `s.sigPending` is currently blocked in
    `s.sigMask` and at most `SIGABRT_BIT` (`0x20#64`) is ever pending. -/
@[expose] def SigStateInvState (s : State) : Prop :=
  (s.sigPending &&& ~~~s.sigMask) = 0#64 ∧ (s.sigPending &&& ~~~SIGABRT_BIT) = 0#64

/-- Any state `s0` produced by `ElfImage.loadState` with `inputs.init.stackTop.toNat ≤ USER_VA_LIMIT`
    satisfies `UserVaMappedMem s0.mem`. -/
theorem elf_loadState_userVaMapped {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0) :
    UserVaMappedMem s0.mem :=
  loadState_userVaMapped htop hload

/-- Adequacy for any running initial state `s0` from `stateBaseWorldAt g s0`. -/
theorem stateBaseWorldAt_adequacy (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hexec : stateBaseWorldAt g s0 ⊢ ExecAt onExit entryPc)
    (hsig : SigStateInvState s0 := by decide) :
    ProcessRunsTo Program.pureMem s0 onExit oom := by
  try (unseal_late)
  first | done | exact (adequacy_processRunsTo_raw hrun hpc hva (machineRelProp_stateBaseFragAt g s0) hexec hsig)

/-- Adequacy for any running initial state `s0` from `stateBaseWorld s0`. -/
theorem stateBaseWorld_adequacy {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hexec : stateBaseWorld s0 ⊢ ExecAt onExit entryPc)
    (hsig : SigStateInvState s0 := by decide) :
    ProcessRunsTo Program.pureMem s0 onExit oom := by
  apply stateBaseWorldAt_adequacy .gib64 hrun hpc hva ?_ hsig
  rwa [stateBaseWorldAt_gib64]

/-- End-to-end ELF process adequacy at VA slot granularity `g`: if `img.loadState inputs = .ok s0`
    (`inputs.init.stackTop.toNat ≤ USER_VA_LIMIT`) and `fullStateWorldAt g s0 ⊢ ExecAt onExit img.entry`,
    then `ProcessRunsTo Program.pureMem s0 onExit oom` holds unconditionally. -/
theorem elf_loadState_adequacy_at (g : VaGranularity) {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State} {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec : fullStateWorldAt g s0 ⊢ ExecAt onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom := by
  try (unseal_late)
  first | done | exact (elf_loadState_adequacy_raw_at g htop hload hexec)

/-- End-to-end ELF process adequacy: if `img.loadState inputs = .ok s0`
    (`inputs.init.stackTop.toNat ≤ USER_VA_LIMIT`) and `fullStateWorld s0 ⊢ ExecAt onExit img.entry`,
    then `ProcessRunsTo Program.pureMem s0 onExit oom` holds unconditionally (with zero OOM occurs). -/
theorem elf_loadState_adequacy {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec : fullStateWorld s0 ⊢ ExecAt onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom := by
  apply elf_loadState_adequacy_at .gib64 htop hload
  rwa [fullStateWorldAt_gib64]

/-- Adequacy with excused stop (`onStop`) for any running initial state `s0` from
    `stateBaseWorldAt g s0 ∗ stopAllowed onStop`. -/
theorem stateBaseWorldAt_adequacy_or_stop (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hexec : (stateBaseWorldAt g s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit entryPc)
    (hsig : SigStateInvState s0 := by decide) :
    ProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) := by
  try (unseal_late)
  first | done | exact (adequacy_processRunsTo_or_stop_raw hrun hpc hva (machineRelProp_stateBaseFragAt g s0) hexec hsig)

/-- Adequacy with excused stop (`onStop`) for any running initial state `s0` from
    `stateBaseWorld s0 ∗ stopAllowed onStop`. -/
theorem stateBaseWorld_adequacy_or_stop {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hexec : (stateBaseWorld s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit entryPc)
    (hsig : SigStateInvState s0 := by decide) :
    ProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) := by
  apply stateBaseWorldAt_adequacy_or_stop .gib64 hrun hpc hva ?_ hsig
  rwa [stateBaseWorldAt_gib64]

/-- End-to-end ELF process adequacy with excused stop (`onStop`) at VA slot granularity `g`:
    if `img.loadState inputs = .ok s0` (`inputs.init.stackTop.toNat ≤ USER_VA_LIMIT`) and
    `(fullStateWorldAt g s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit img.entry`, then execution
    either satisfies `ProcessRunsTo Program.pureMem s0 onExit oom` or reaches a `.Running` state
    `u` satisfying `onStop u`. -/
theorem elf_loadState_adequacy_or_stop_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State} {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec : (fullStateWorldAt g s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) := by
  try (unseal_late)
  first | done | exact (elf_loadState_adequacy_or_stop_raw_at g htop hload hexec)

/-- End-to-end ELF process adequacy with excused stop (`onStop`). -/
theorem elf_loadState_adequacy_or_stop {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec : (fullStateWorld s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) := by
  apply elf_loadState_adequacy_or_stop_at .gib64 htop hload
  rwa [fullStateWorldAt_gib64]

/-- Deterministic non-termination witness: if `Program.pureMem` steps from `s0` to `u` and every
    state reachable from `u` has `.status = .Running`, then `s0` cannot satisfy
    `ProcessRunsTo Program.pureMem s0 onExit oom` for any `onExit` and `oom`. -/
theorem pureMem_not_processRunsTo_of_steps_diverges {s0 u : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (hsteps : Steps Program.pureMem s0 u)
    (hdiv : ∀ sf, Steps Program.pureMem u sf → sf.status = .Running) :
    ¬ ProcessRunsTo Program.pureMem s0 onExit oom :=
  not_processRunsTo_of_steps_diverges hsteps hdiv

/-- Partial-correctness adequacy (`ProcessPartialRunsTo Program.pureMem`) from
    `stateBaseWorldAt g s0 ∗ stopAllowed onStop` when excused stops preserve `ProcessPartialRunsTo`. -/
theorem stateBaseWorldAt_partial_adequacy (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hexec : (stateBaseWorldAt g s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit entryPc)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem u onExit oom)
    (hsig : SigStateInvState s0 := by decide) :
    ProcessPartialRunsTo Program.pureMem s0 onExit oom := by
  try (unseal_late)
  first | done | exact (adequacy_processPartialRunsTo_or_stop_raw hrun hpc hva (machineRelProp_stateBaseFragAt g s0)
    hexec hstop_part hsig)

/-- Partial-correctness adequacy (`ProcessPartialRunsTo Program.pureMem`) from
    `stateBaseWorld s0 ∗ stopAllowed onStop` when excused stops preserve `ProcessPartialRunsTo`. -/
theorem stateBaseWorld_partial_adequacy {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hexec : (stateBaseWorld s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit entryPc)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem u onExit oom)
    (hsig : SigStateInvState s0 := by decide) :
    ProcessPartialRunsTo Program.pureMem s0 onExit oom := by
  apply stateBaseWorldAt_partial_adequacy .gib64 hrun hpc hva ?_ hstop_part hsig
  rwa [stateBaseWorldAt_gib64]

/-- End-to-end ELF partial-correctness adequacy (`ProcessPartialRunsTo`) at VA slot granularity `g`. -/
theorem elf_loadState_partial_adequacy_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State} {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec : (fullStateWorldAt g s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit img.entry)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem u onExit oom) :
    ProcessPartialRunsTo Program.pureMem s0 onExit oom := by
  try (unseal_late)
  first | done | exact (elf_loadState_partial_adequacy_raw_at g htop hload hexec hstop_part)

/-- Canonical partial-correctness stop predicate for `Program.pureMem`: `u` satisfies
    `ProcessPartialRunsTo Program.pureMem u onExit (fun _ => False)`. Plugs directly into
    `elf_loadState_partial_adequacy` and `Reaches.partial_loop_here`, and strictly subsumes
    unconditional divergence (`partialStop_of_diverging`). -/
@[expose] def partialStop (onExit : ProcessOutcome → Prop) : State → Prop :=
  fun u => ProcessPartialRunsTo Program.pureMem u onExit (fun _ => False)

/-- Any diverging state (`∀ sf, Steps Program.pureMem u sf → sf.status = .Running`) satisfies
    `partialStop onExit u`. -/
theorem partialStop_of_diverging {onExit : ProcessOutcome → Prop} {u : State}
    (hdiv : ∀ sf, Steps Program.pureMem u sf → sf.status = .Running) :
    partialStop onExit u := by
  intro sf _ htr
  have hrun : sf.status = .Running := hdiv sf (stepsTrace_to_steps htr)
  exact Or.inr (Or.inr ⟨hrun, step_pureMem_exists_of_running hrun⟩)

/-- Weaken `partialStop onExit u` (`oom := False`) to `ProcessPartialRunsTo` with any `oom`. -/
theorem partialStop_to_processPartialRunsTo {onExit : ProcessOutcome → Prop}
    {oom : State → Prop} {u : State} (h : partialStop onExit u) :
    ProcessPartialRunsTo Program.pureMem u onExit oom := by
  intro sf tr htr
  rcases h sf tr htr with hterm | ⟨_, hf⟩ | hrun
  · exact Or.inl hterm
  · exact False.elim hf
  · exact Or.inr (Or.inr hrun)

/-- Specialization of `Reaches.partial_loop_here` to `stopAllowed (partialStop onExit)` with zero
    `onStop` side obligations. -/
theorem Reaches.partial_loop_here_partialStop
    {onExit : ProcessOutcome → Prop}
    {pc_hdr pc_mid : BitVec 64}
    {Inv Mid : SepProp}
    {post : BitVec 64 → SepProp}
    (hne : pc_mid ≠ pc_hdr)
    (hMid : Reaches onExit pc_hdr Inv (fun pc => (⌜pc = pc_mid⌝ ∗ Mid) ∨ₛ post pc))
    (hBack : Reaches onExit pc_mid Mid (fun pc => (⌜pc = pc_hdr⌝ ∗ Inv) ∨ₛ post pc)) :
    Reaches onExit pc_hdr (stopAllowed (partialStop onExit) ∗ Inv) post :=
  Reaches.partial_loop_here hne hMid hBack (fun _ _ h => h) (fun _ _ _ h => h)

/-- End-to-end ELF partial-correctness adequacy (`ProcessPartialRunsTo`). -/
theorem elf_loadState_partial_adequacy {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec : (fullStateWorld s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit img.entry)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem u onExit oom) :
    ProcessPartialRunsTo Program.pureMem s0 onExit oom := by
  apply elf_loadState_partial_adequacy_at .gib64 htop hload ?_ hstop_part
  rwa [fullStateWorldAt_gib64]

/-- Initial state projection properties of `ElfImage.loadState`. -/
theorem elf_loadState_props {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hload : img.loadState inputs = .ok s0) :
    s0.status = .Running ∧
    s0.pc = img.entry ∧
    s0.fs = initFsState inputs ∧
    s0.trace = [] :=
  loadState_status_and_fs hload

/-- Initial dynamic free-FD count on `initFsState inputs` is `FsState.maxOpenFds - 3` (`1021`). -/
theorem countFreeDynamicFds_initFsState (inputs : ProcessInputs) :
    countFreeDynamicFds (initFsState inputs) = FsState.maxOpenFds - 3 :=
  freeDynamicFds_initFsState inputs

/-- `Memory.write16` equals `Memory.writeBytes` of `leBytes16`. -/
theorem mem_write16_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 16) :
    m.write16 addr v = m.writeBytes addr (leBytes16 v) :=
  write16_eq_writeBytes m addr v

/-- `Memory.write32` equals `Memory.writeBytes` of `leBytes32`. -/
theorem mem_write32_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 32) :
    m.write32 addr v = m.writeBytes addr (leBytes32 v) :=
  write32_eq_writeBytes m addr v

/-- `Memory.write64` equals `Memory.writeBytes` of `leBytes64`. -/
theorem mem_write64_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 64) :
    m.write64 addr v = m.writeBytes addr (leBytes64 v) :=
  write64_eq_writeBytes m addr v

/-- `Memory.write128` equals `Memory.writeBytes` of `leBytes128`. -/
theorem mem_write128_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 128) :
    m.write128 addr v = m.writeBytes addr (leBytes128 v) :=
  write128_eq_writeBytes m addr v

/-- Sequential `Memory.writeBytes` at adjacent offsets equals `writeBytes` of `++`. -/
theorem mem_writeBytes_append (m : Memory) (addr : BitVec 64) (bs1 bs2 : List (BitVec 8)) :
    (m.writeBytes addr bs1).writeBytes (addr + BitVec.ofNat 64 bs1.length) bs2 =
      m.writeBytes addr (bs1 ++ bs2) :=
  writeBytes_append m addr bs1 bs2

/-! ## Exclusive `SYS_brk` Window, `MADV_FREE` Ownership, & `MAP_FIXED` / `madvise` Base Rules -/

private opaque brkUnmapped_seal :
    { f : Nat → Nat → SepProp // f = fun (lo : Nat) (hi : Nat) => ownFragSep (fragBrkUnmapped lo hi) } :=
  ⟨fun (lo : Nat) (hi : Nat) => ownFragSep (fragBrkUnmapped lo hi), rfl⟩

/-- Exclusive witness that virtual-address window `[lo, hi)` (`hi ≤ USER_VA_LIMIT`) is unmapped
    and reserved for deterministic `SYS_brk` growth (mutually exclusive with `vaSlots` / `vmaToken`). -/
def brkUnmapped (lo : Nat) (hi : Nat) : SepProp :=
  brkUnmapped_seal.1 lo hi

private theorem brkUnmapped_unseal (lo : Nat) (hi : Nat) :
    brkUnmapped lo hi = (ownFragSep (fragBrkUnmapped lo hi)) :=
  congrFun (congrFun (brkUnmapped_seal.2) lo) hi
@[simp] private theorem brkUnmapped_toU (lo : Nat) (hi : Nat) :
    (brkUnmapped lo hi).toU = ownFrag (fragBrkUnmapped lo hi) := by
  rw [brkUnmapped_unseal, ownFragSep_toU]

local macro "unseal_brk0" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU, sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU, Dfrac.toIris_full, Dfrac.toIris_discarded, ownGhostSep_toU, ghostExclNat_toU, ghostExclBytes_toU, ghostAgreeBytes_toU, ghostDfracNat_toU, ghostDfracBytes_toU, ghostNatMapAuth_toU, ghostNatMapFrag_toU, ownFragSep_toU, regsOwn_toU, tpidrOwn_toU, ptsTo_toU, ptsToUninit_toU, codeAt_toU, protNoneRange_toU, anonRange_toU, vaSlotsAt_toU, vaSlots_toU, vmaTokenAt_toU, vmaToken_toU, sigActionsOwn_toU, sigAltStackOwn_toU, sigMaskOwn_toU, sigPendingOwn_toU, exclFuel_toU, brkOwn_toU, physMem_toU, fdOwn_toU, fdCredit_toU, stdinStream_toU, stdoutStream_toU, stderrStream_toU, fsEntries_toU, memPool_toU, stateBaseWorldAt_toU, stateBaseWorld_toU, fullStateWorldAt_toU, fullStateWorld_toU, stopAllowed_toU, ExecAt_toU, AtomSep.Reaches_unseal, ptsToLazyFree_toU, brkUnmapped_toU] at *)

/-- Convenience alias for `brkUnmapped lo.toNat hi` starting at a 64-bit address `lo`. -/
abbrev brkUnmappedTo (lo : BitVec 64) (hi : Nat) : SepProp :=
  brkUnmapped lo.toNat hi

/-- Narrow an exclusive unmapped `SYS_brk` window `[lo, hi)` to any sub-interval `[lo', hi')`. -/
theorem brkUnmapped_shrink {lo hi lo' hi' : Nat}
    (hlo : lo ≤ lo') (hmid : lo' ≤ hi') (hhi : hi' ≤ hi) :
    brkUnmapped lo hi ⊢ |==> brkUnmapped lo' hi' := by
  try (unseal_brk0)
  first | done | exact (ownFrag_fragBrkUnmapped_shrink hlo hmid hhi)

/-- Extract pure interval bounds `lo ≤ hi ∧ hi ≤ USER_VA_LIMIT` from `brkUnmapped lo hi`. -/
theorem brkUnmapped_bounds (lo hi : Nat) :
    brkUnmapped lo hi ⊢ ⌜lo ≤ hi ∧ hi ≤ USER_VA_LIMIT⌝ := by
  try (unseal_brk0)
  first | done | exact (ownFrag_pure_of_rel fun _ hrel => by
    rcases hrel with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hr_vas, _, _, _, _, _⟩
    exact ⟨hr_vas.2.1, hr_vas.2.2.1⟩)

/-- Zero-length `MADV_FREE` writable memory (`ptsToLazyFree addr 0`) simplifies to `emp`. -/
@[simp] theorem ptsToLazyFree_zero (addr : BitVec 64) : ptsToLazyFree addr 0 = emp := by
  simp only [ptsToLazyFree_unseal]; rw [fragLazyFree_zero, ownFragSep_unit]

/-- Split or combine `MADV_FREE` writable memory (`ptsToLazyFree`) across contiguous ranges (`m + n`). -/
theorem ptsToLazyFree_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    ptsToLazyFree addr (m + n) =
      (ptsToLazyFree addr m ∗ ptsToLazyFree (addr + BitVec.ofNat 64 m) n) := by
  simp only [ptsToLazyFree_unseal]; rw [fragLazyFree_add h, ownFragSep_op]

/-- Extract the 64-bit address-space length bound (`len ≤ 2 ^ 64`) from `ptsToLazyFree`. -/
theorem ptsToLazyFree_length_le (addr : BitVec 64) (len : Nat) :
    ptsToLazyFree addr len ⊢ ⌜len ≤ 2 ^ 64⌝ := by
  try (unseal_brk0)
  first | done | exact (ownFrag_pure_of_rel fun s hrel => by
    have hrel' : MachineRelProp s (fragLazyFree addr len • Iris.UCMRA.unit) := by
      rwa [Iris.CMRA.comm, Iris.UCMRA.unit_left_id]
    exact (canWrite_of_fragLazyFree hrel').1)

/-- Weaken uninitialized writable memory (`ptsToUninit`) to `MADV_FREE` state (`ptsToLazyFree`) via `|==>`. -/
theorem ptsToUninit_lazyFree (addr : BitVec 64) (len : Nat) :
    ptsToUninit addr len ⊢ |==> ptsToLazyFree addr len := by
  try (unseal_brk0)
  first | done | exact (ownFrag_fragPtsToUninit_lazyFree addr len)

/-- Reclaim / weaken exclusive initialized bytes (`ptsTo addr .full bs`) to `MADV_FREE` state (`ptsToLazyFree`) via `|==>`. -/
theorem ptsTo_lazyFree_of_full (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs ⊢ |==> ptsToLazyFree addr bs.length := by
  simp only [ptsTo_unseal, ptsToLazyFree_unseal]
  rw [Dfrac.toIris_full]
  try (unseal_brk0)
  exact ownFrag_fragPtsTo_lazyFree_of_full addr bs

private noncomputable opaque stateBaseWorldBrk_seal :
    { f : Nat → Nat → State → SepProp // f = fun (lo : Nat) (hi : Nat) (s : State) => ownFragSep (stateBaseFragBrk lo hi s) } :=
  ⟨fun (lo : Nat) (hi : Nat) (s : State) => ownFragSep (stateBaseFragBrk lo hi s), rfl⟩

/-- Initial separation-logic world for `s : State` (excluding `fds 0/1/2`) seeded with an exclusive
    unmapped `SYS_brk` window `brkUnmapped lo hi` instead of `vaSlots`. -/
noncomputable def stateBaseWorldBrk (lo : Nat) (hi : Nat) (s : State) : SepProp :=
  stateBaseWorldBrk_seal.1 lo hi s

private theorem stateBaseWorldBrk_unseal (lo : Nat) (hi : Nat) (s : State) :
    stateBaseWorldBrk lo hi s = (ownFragSep (stateBaseFragBrk lo hi s)) :=
  congrFun (congrFun (congrFun (stateBaseWorldBrk_seal.2) lo) hi) s
@[simp] private theorem stateBaseWorldBrk_toU (lo : Nat) (hi : Nat) (s : State) :
    (stateBaseWorldBrk lo hi s).toU = ownFrag (stateBaseFragBrk lo hi s) := by
  rw [stateBaseWorldBrk_unseal, ownFragSep_toU]

private noncomputable opaque fullStateWorldBrk_seal :
    { f : Nat → Nat → State → SepProp // f = fun (lo : Nat) (hi : Nat) (s : State) => ownFragSep (fullStateFragBrk lo hi s) } :=
  ⟨fun (lo : Nat) (hi : Nat) (s : State) => ownFragSep (fullStateFragBrk lo hi s), rfl⟩

/-- Full initial separation-logic world for a freshly loaded process state `s : State` seeded with
    an exclusive unmapped `SYS_brk` window `brkUnmapped lo hi` instead of `vaSlots`. -/
noncomputable def fullStateWorldBrk (lo : Nat) (hi : Nat) (s : State) : SepProp :=
  fullStateWorldBrk_seal.1 lo hi s

private theorem fullStateWorldBrk_unseal (lo : Nat) (hi : Nat) (s : State) :
    fullStateWorldBrk lo hi s = (ownFragSep (fullStateFragBrk lo hi s)) :=
  congrFun (congrFun (congrFun (fullStateWorldBrk_seal.2) lo) hi) s
@[simp] private theorem fullStateWorldBrk_toU (lo : Nat) (hi : Nat) (s : State) :
    (fullStateWorldBrk lo hi s).toU = ownFrag (fullStateFragBrk lo hi s) := by
  rw [fullStateWorldBrk_unseal, ownFragSep_toU]

local macro "unseal_brk" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU, sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU, Dfrac.toIris_full, Dfrac.toIris_discarded, ownGhostSep_toU, ghostExclNat_toU, ghostExclBytes_toU, ghostAgreeBytes_toU, ghostDfracNat_toU, ghostDfracBytes_toU, ghostNatMapAuth_toU, ghostNatMapFrag_toU, ownFragSep_toU, regsOwn_toU, tpidrOwn_toU, ptsTo_toU, ptsToUninit_toU, codeAt_toU, protNoneRange_toU, anonRange_toU, vaSlotsAt_toU, vaSlots_toU, vmaTokenAt_toU, vmaToken_toU, sigActionsOwn_toU, sigAltStackOwn_toU, sigMaskOwn_toU, sigPendingOwn_toU, exclFuel_toU, brkOwn_toU, physMem_toU, fdOwn_toU, fdCredit_toU, stdinStream_toU, stdoutStream_toU, stderrStream_toU, fsEntries_toU, memPool_toU, stateBaseWorldAt_toU, stateBaseWorld_toU, fullStateWorldAt_toU, fullStateWorld_toU, stopAllowed_toU, ExecAt_toU, AtomSep.Reaches_unseal, ptsToLazyFree_toU, brkUnmapped_toU, brkUnmappedTo, stateBaseWorldBrk_toU, fullStateWorldBrk_toU] at *)

/-- `SepNoStop` instance for `ptsToLazyFree`. -/
instance sepNoStop_ptsToLazyFree (addr : BitVec 64) (len : Nat) :
    SepNoStop (ptsToLazyFree addr len) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `brkUnmapped`. -/
instance sepNoStop_brkUnmapped (lo hi : Nat) : SepNoStop (brkUnmapped lo hi) :=
  ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `stateBaseWorldBrk`. -/
instance sepNoStop_stateBaseWorldBrk (lo hi : Nat) (s : State) :
    SepNoStop (stateBaseWorldBrk lo hi s) := ⟨by simp; exact noStopUPred_ownFrag _⟩
/-- `SepNoStop` instance for `fullStateWorldBrk`. -/
instance sepNoStop_fullStateWorldBrk (lo hi : Nat) (s : State) :
    SepNoStop (fullStateWorldBrk lo hi s) := ⟨by simp; exact noStopUPred_ownFrag _⟩

/-- Unfold `stateBaseWorldBrk lo hi s` into registers, `brkOwn`, `physMem`, `brkUnmapped lo hi`, signals, I/O, and `memPool`. -/
theorem stateBaseWorldBrk_eq (lo hi : Nat) (s : State) :
    stateBaseWorldBrk lo hi s =
      (regsOwn (MachineRegs.ofState s) ∗
       tpidrOwn .full s.tpidrEl0 ∗
       brkOwn s.brkStart s.brk ∗
       physMem s.physMemAvail ∗
       fdCredit (countFreeDynamicFds s.fs) ∗
       brkUnmapped lo hi ∗
       sigActionsOwn s.sigActions ∗
       sigAltStackOwn s.sigAltStack ∗
       sigMaskOwn s.sigMask ∗
       sigPendingOwn s.sigPending ∗
       stdoutStream (ProcessOutcome.traceStreamBytes .stdout s.trace) ∗
       stderrStream (ProcessOutcome.traceStreamBytes .stderr s.trace) ∗
       fsEntries .full s.fs.entries ∗
       memPool s.mem (fun _ => true)) := by
  simp only [stateBaseWorldBrk_unseal, stateBaseFragBrk, regsOwn_unseal, tpidrOwn_unseal,
    brkOwn_unseal, physMem_unseal, fdCredit_unseal, brkUnmapped_unseal,
    sigActionsOwn_unseal, sigAltStackOwn_unseal, sigMaskOwn_unseal, sigPendingOwn_unseal,
    stdoutStream_unseal, stderrStream_unseal,
    fsEntries_unseal, memPool_unseal, countFreeDynamicFds]
  simp only [Dfrac.toIris_full, ownFragSep_op]
  rfl

/-- Unfold `fullStateWorldBrk lo hi s` into `stdinStream`, stdout/stderr FDs, and `stateBaseWorldBrk lo hi s`. -/
theorem fullStateWorldBrk_eq (lo hi : Nat) (s : State) :
    fullStateWorldBrk lo hi s =
      (stdinStream s.fs.stdin ∗
       fdOwn 1#64 .full stdioOutFdEntry ∗
       fdOwn 2#64 .full stdioOutFdEntry ∗
       stateBaseWorldBrk lo hi s) := by
  simp only [fullStateWorldBrk_unseal, fullStateFragBrk, stdinStream_unseal, fdOwn_unseal, stdioOutFdEntry, stateBaseWorldBrk_unseal]
  simp only [Dfrac.toIris_full, ownFragSep_op]
  rfl

/-- Adequacy for `stateBaseWorldBrk`: `stateBaseWorldBrk lo hi s0 ⊢ ExecAt onExit entryPc` implies `ProcessRunsTo`. -/
theorem stateBaseWorldBrk_adequacy {lo hi : Nat} {onExit : ProcessOutcome → Prop}
    {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hlo : lo ≤ hi) (hhi : hi ≤ USER_VA_LIMIT)
    (hun : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → s0.mem.perm a = none)
    (hexec : stateBaseWorldBrk lo hi s0 ⊢ ExecAt onExit entryPc)
    (hsig : SigStateInvState s0 := by decide) :
    ProcessRunsTo Program.pureMem s0 onExit oom := by
  try (unseal_brk)
  first | done | exact (adequacy_processRunsTo_raw hrun hpc hva (machineRelProp_stateBaseFragBrk hlo hhi hun) hexec hsig)

/-- ELF adequacy with an unmapped `SYS_brk` window: `fullStateWorldBrk lo hi s0 ⊢ ExecAt onExit img.entry` implies `ProcessRunsTo`. -/
theorem elf_loadState_adequacy_brk {lo hi : Nat} {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State} {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hlo : lo ≤ hi) (hhi : hi ≤ USER_VA_LIMIT)
    (hun : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → s0.mem.perm a = none)
    (hexec : fullStateWorldBrk lo hi s0 ⊢ ExecAt onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom := by
  try (unseal_brk)
  first | done | exact (elf_loadState_adequacy_raw_brk htop hload hlo hhi hun hexec)

namespace Reaches

/-- Memory store instruction step onto `MADV_FREE` writable bytes `ptsToLazyFree ea newBs.length`,
    dirtying the PTE (`lazyFree := false`) and initializing them to `ptsTo ea .full newBs`. -/
theorem step_mem_write_lazyFree {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwn rb ∗ ptsToLazyFree ea newBs.length)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ ptsTo ea .full newBs) := by
  simp only [AtomSep.Reaches_unseal, ptsTo_unseal] at *
  rw [Dfrac.toIris_full, sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_brk)
  exact (AtomSep.execAtRaw_of_bupd_nextPc halign hdec (AtomSep.step_mem_write_lazyFree_bupd heval) h_not_svc)

/-- Deterministic same-page `SYS_brk` (`214`) adjustment (`rb.x0 ≠ 0#64`, `rb.x0 ≥ brkStart`,
    `pageAlignUp rb.x0.toNat = pageAlignUp curBrk.toNat`): updates `brkOwn` to `rb.x0` and returns
    `x0 = rb.x0` with `0` physical-memory or VA-slot cost. -/
theorem step_sys_brk_same_det {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hsame_pg : Arm64.pageAlignUp rb.x0.toNat = Arm64.pageAlignUp curBrk.toNat) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ brkOwn brkStart curBrk))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := rb.x0 } ∗ brkOwn brkStart rb.x0)) :=
  of_rawStepAt4 (step_sys_brk_same_det_raw halign hnr hne0 hge_start hsame_pg)

/-- Exclusive deterministic zero-filled `SYS_brk` (`214`) growth: when `lo ≤ oldPage`,
    `oldPage < newPage`, and `newPage + BRK_GUARD_GAP ≤ hi` inside `brkUnmapped lo hi`,
    `SYS_brk(rb.x0)` deterministically updates `brkOwn` to `rb.x0`, advances `brkUnmapped` to
    `[newPage, hi)`, consumes `physMem growBytes` (`0` `vaSlots`), returns `x0 = rb.x0`, and yields
    exclusive zero-initialized RW memory `ptsTo (BitVec.ofNat 64 oldPage) .full (List.replicate growBytes 0#8)`
    paired with `anonRange`. -/
theorem step_sys_brk_grow_zero_det {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {brkStart curBrk : BitVec 64} {lo hi : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hlo : lo ≤ Arm64.pageAlignUp curBrk.toNat)
    (hgrow : Arm64.pageAlignUp curBrk.toNat < Arm64.pageAlignUp rb.x0.toNat)
    (hhi : Arm64.pageAlignUp rb.x0.toNat + BRK_GUARD_GAP ≤ hi) :
    let oldPage := Arm64.pageAlignUp curBrk.toNat
    let newPage := Arm64.pageAlignUp rb.x0.toNat
    let growBytes := newPage - oldPage
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ brkOwn brkStart curBrk ∗ brkUnmapped lo hi ∗ physMem growBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := rb.x0 } ∗
         brkOwn brkStart rb.x0 ∗
         brkUnmapped newPage hi ∗
         ptsTo (BitVec.ofNat 64 oldPage) .full (List.replicate growBytes 0#8) ∗
         anonRange (BitVec.ofNat 64 oldPage) growBytes)) :=
  of_rawStepAt4 (step_sys_brk_grow_zero_det_raw halign hnr hne0 hge_start hlo hgrow hhi)

/-- `MAP_FIXED` anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE` overwriting
    `MunmapRegion P`: consumes `0` `vaSlots` and net `physMem (size - refund)`, producing
    zero-initialized `ptsTo rb.x0 .full (List.replicate size 0#8) ∗ anonRange rb.x0 size`. -/
theorem step_sys_mmap_fixed_rw_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : rb.x5 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ rb.x0.toNat)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P ∗ physMem (size - refund)))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := rb.x0 } ∗
         ptsTo rb.x0 .full (List.replicate size 0#8) ∗
         anonRange rb.x0 size)) := by
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  exact of_rawStepAt4
    (step_sys_mmap_fixed_rw_zero_raw halign hnr hprot hflags hoff0 hpg hmin hlen_pos hlim hraw)

/-- `SYS_madvise` (`233`) with any `advice` whose sign-extended 32-bit `W2` value fails Linux `7.3`'s
    upfront `madvise_behavior_valid` check (`isMadviseBehaviorValid ((rb.x2.truncate 32).signExtend 64) = false`):
    returns `-EINVAL` immediately before alignment, length, or VMA checks, preserving memory and `physMem`. -/
theorem step_sys_madvise_invalid_advice {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hinv : isMadviseBehaviorValid ((rb.x2.truncate 32).signExtend 64) = false) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := -EINVAL }) :=
  of_rawStepAt4 (step_sys_madvise_invalid_advice_raw halign hnr hinv)

/-- `SYS_madvise` (`233`) with `len = 0` (`rb.x1 = 0#64`) and any modeled `advice`: returns `0`
    without modifying memory or `physMem`. -/
theorem step_sys_madvise_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hadv : rb.x2 = MADV_DONTNEED ∨ rb.x2 = MADV_FREE ∨ rb.x2 = MADV_WIPEONFORK ∨
      isMadviseNoopHint rb.x2 = true)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen0 : rb.x1 = 0#64)
    (hlim : rb.x0.toNat ≤ USER_VA_LIMIT) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 }) :=
  of_rawStepAt4 (step_sys_madvise_zero_raw halign hnr hadv hpg hlen0 hlim)

/-- `SYS_madvise` (`233`) with any behavioral, transparent-hugepage (`MADV_HUGEPAGE = 14`,
    `MADV_NOHUGEPAGE = 15`), coredump, or `MADV_KEEPONFORK = 19` hint
    (`isMadviseNoopHint rb.x2 = true`) on `MunmapRegion P`: returns `0` preserving `P` and `physMem`. -/
theorem step_sys_madvise_noop {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hadv : isMadviseNoopHint rb.x2 = true)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rb with x0 := 0#64 } ∗ P)) := by
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  exact of_rawStepAt4 (step_sys_madvise_noop_raw halign hnr hadv hpg hlen_pos hlim hraw)

/-- `SYS_madvise` (`233`) with `MADV_WIPEONFORK` (`18`) on an owned anonymous mapped region
    `MunmapRegion P rb.x0 size refund ∗ anonRange rb.x0 size`: returns `0` preserving `P`,
    `anonRange`, and `physMem`. -/
theorem step_sys_madvise_wipeonfork {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hadv : rb.x2 = MADV_WIPEONFORK)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P ∗ anonRange rb.x0 size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ P ∗ anonRange rb.x0 size)) := by
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  exact of_rawStepAt4 (step_sys_madvise_wipeonfork_raw halign hnr hadv hpg hlen_pos hlim hraw)

/-- `SYS_madvise` (`233`) with `MADV_DONTNEED` (`4`) on an owned RW anonymous region
    `MunmapRegion P rb.x0 size size ∗ anonRange rb.x0 size`: zeroes `[rb.x0, rb.x0 + size)` to
    `ptsTo rb.x0 .full (List.replicate size 0#8)`, preserves `anonRange` and `physMem`, and returns `0`. -/
theorem step_sys_madvise_dontneed {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hadv : rb.x2 = MADV_DONTNEED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) (Arm64.pageAlignUp rb.x1.toNat)) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P ∗ anonRange rb.x0 size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         ptsTo rb.x0 .full (List.replicate size 0#8) ∗
         anonRange rb.x0 size)) := by
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  exact of_rawStepAt4 (step_sys_madvise_dontneed_raw halign hnr hadv hpg hlen_pos hlim hraw)

/-- `SYS_madvise` (`233`) with `MADV_FREE` (`8`) on an owned RW anonymous region
    `MunmapRegion P rb.x0 size size ∗ anonRange rb.x0 size`: transitions `P` to
    `ptsToLazyFree rb.x0 size`, preserves `anonRange` and `physMem`, and returns `0`. -/
theorem step_sys_madvise_free {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hadv : rb.x2 = MADV_FREE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) (Arm64.pageAlignUp rb.x1.toNat)) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P ∗ anonRange rb.x0 size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         ptsToLazyFree rb.x0 size ∗
         anonRange rb.x0 size)) := by
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  exact of_rawStepAt4 (step_sys_madvise_free_raw halign hnr hadv hpg hlen_pos hlim hraw)

/-! ### Blocked Signal Mask, Pending Flush, & `SIGABRT` Delivery Rules (`Reaches`) -/

/-- `SYS_rt_sigaction` (`134`) installing `actBs` (`oldact = 0`) with `sigPendingOwn pend`
    (flushing any pending bit for `signum` when `SIG_IGN` is installed). -/
theorem step_sys_rt_sigaction_set_null_pending {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {pend : BitVec 64}
    {dq : Dfrac} {actBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hact_ne : rb.x1 ≠ 0#64)
    (hact_nowrap : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet (rb.x0.truncate 32) actBs)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigActionsOwn acts ∗ sigPendingOwn pend ∗ ptsTo rb.x1 dq actBs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate actBs)) ∗
         sigPendingOwn (evalRtSigactionPending (rb.x0.truncate 32) pend actBs) ∗
         ptsTo rb.x1 dq actBs)) :=
  of_rawStepAt4 (step_sys_rt_sigaction_set_null_pending_raw (dq := dq.toIris)
    halign hnr hact_ne hact_nowrap hvalid hold hsz)

/-- `SYS_rt_sigaction` (`134`) installing `actBs` and writing `oldact` (`32` B) with `sigPendingOwn pend`. -/
theorem step_sys_rt_sigaction_set_old_pending {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {pend : BitVec 64}
    {dq : Dfrac} {actBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hact_ne : rb.x1 ≠ 0#64)
    (hact_nowrap : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet (rb.x0.truncate 32) actBs)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 32 ≤ 2 ^ 64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigActionsOwn acts ∗ sigPendingOwn pend ∗
         ptsTo rb.x1 dq actBs ∗ ptsToUninit rb.x2 32))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate actBs)) ∗
         sigPendingOwn (evalRtSigactionPending (rb.x0.truncate 32) pend actBs) ∗
         ptsTo rb.x1 dq actBs ∗
         ptsTo rb.x2 .full (SigAction.toBytes (acts (rb.x0.truncate 32))))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_rt_sigaction_set_old_pending_raw (dq := dq.toIris)
      halign hnr hact_ne hact_nowrap hvalid hold_ne hold_nowrap hsz)

/-- `SYS_rt_sigprocmask` (`135`) query (`set = 0`, `oldset ≠ 0`) without signal ownership. -/
theorem step_sys_rt_sigprocmask_query_old {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hset : rb.x1 = 0#64)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ ptsToUninit rb.x2 8))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ mask : BitVec 64,
          regsOwn { rb with x0 := 0#64 } ∗ ptsTo rb.x2 .full (leBytes64 mask))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_rt_sigprocmask_query_old_raw halign hnr hset hold_ne hsz)

/-- `SYS_rt_sigprocmask` (`135`) query (`set = 0`, `oldset ≠ 0`) under `sigMaskOwn mask`. -/
theorem step_sys_rt_sigprocmask_query_old_own {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {mask : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hset : rb.x1 = 0#64)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigMaskOwn mask ∗ ptsToUninit rb.x2 8))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ sigMaskOwn mask ∗
         ptsTo rb.x2 .full (leBytes64 mask))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_rt_sigprocmask_query_old_own_raw halign hnr hset hold_ne hsz)

/-- `SYS_rt_sigprocmask` (`135`, `oldset = 0`) updating `sigMaskOwn mask` when `(pend &&& ~~~newMask) = 0#64`. -/
theorem step_sys_rt_sigprocmask_set_mask {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {mask pend : BitVec 64} {dq : Dfrac} {setBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hnodeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = 0#64 := by
      first | simp | decide | assumption) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigMaskOwn mask ∗ sigPendingOwn pend ∗ ptsTo rb.x1 dq setBs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigMaskOwn (evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) ∗
         sigPendingOwn pend ∗ ptsTo rb.x1 dq setBs)) :=
  of_rawStepAt4 (step_sys_rt_sigprocmask_set_mask_raw (dq := dq.toIris)
    halign hnr hhow hset_ne hset_len hold hsz hnodeliv)

/-- Zero-pending corollary of `step_sys_rt_sigprocmask_set_mask` (`pend = 0#64`). -/
theorem step_sys_rt_sigprocmask_set_mask_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {mask : BitVec 64} {dq : Dfrac} {setBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗ ptsTo rb.x1 dq setBs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigMaskOwn (evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) ∗
         sigPendingOwn 0#64 ∗ ptsTo rb.x1 dq setBs)) :=
  step_sys_rt_sigprocmask_set_mask halign hnr hhow hset_ne hset_len hold hsz (by simp)

/-- `SYS_rt_sigprocmask` (`135`, `oldset ≠ 0`) writing `leBytes64 mask` to `rb.x2` and updating `sigMaskOwn`. -/
theorem step_sys_rt_sigprocmask_set_mask_old {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {mask pend : BitVec 64} {dq : Dfrac} {setBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64)
    (hnodeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = 0#64 := by
      first | simp | decide | assumption) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigMaskOwn mask ∗ sigPendingOwn pend ∗
         ptsTo rb.x1 dq setBs ∗ ptsToUninit rb.x2 8))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigMaskOwn (evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) ∗
         sigPendingOwn pend ∗ ptsTo rb.x1 dq setBs ∗
         ptsTo rb.x2 .full (leBytes64 mask))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_rt_sigprocmask_set_mask_old_raw (dq := dq.toIris)
    halign hnr hhow hset_ne hset_len hold_ne hsz hnodeliv)

/-- Zero-pending corollary of `step_sys_rt_sigprocmask_set_mask_old` (`pend = 0#64`). -/
theorem step_sys_rt_sigprocmask_set_mask_old_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {mask : BitVec 64} {dq : Dfrac} {setBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗
         ptsTo rb.x1 dq setBs ∗ ptsToUninit rb.x2 8))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigMaskOwn (evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) ∗
         sigPendingOwn 0#64 ∗ ptsTo rb.x1 dq setBs ∗
         ptsTo rb.x2 .full (leBytes64 mask))) :=
  step_sys_rt_sigprocmask_set_mask_old halign hnr hhow hset_ne hset_len hold_ne hsz (by simp)

/-- `SYS_rt_sigprocmask` (`135`) `SIG_UNBLOCK` (`how = 1#32`, `oldset = 0`) not clearing `SIGABRT_BIT`
    (requires `sigMaskOwn` without `sigPendingOwn`). -/
theorem step_sys_rt_sigprocmask_unblock_nonabrt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {mask : BitVec 64} {dq : Dfrac} {setBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : rb.x0.truncate 32 = 1#32)
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hnoabrt : (word64OfBytesLE setBs 0 &&& SIGABRT_BIT) = 0#64 := by decide) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigMaskOwn mask ∗ ptsTo rb.x1 dq setBs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigMaskOwn ((mask &&& ~~~word64OfBytesLE setBs 0) &&& ~~~SIG_UNBLOCKABLE_MASK) ∗
         ptsTo rb.x1 dq setBs)) :=
  of_rawStepAt4 (step_sys_rt_sigprocmask_unblock_nonabrt_raw (dq := dq.toIris)
    halign hnr hhow hset_ne hset_len hold hsz hnoabrt)

/-- `SYS_rt_sigprocmask` (`135`, `oldset = 0`) unblocking a pending `SIGABRT` under `SIG_DFL`
    in `Reaches` form (satisfies any `post`). -/
theorem step_sys_rt_sigprocmask_deliver_sigabrt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqSet dqFs : Dfrac} {setBs : List (BitVec 8)}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    (post : BitVec 64 → SepProp)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = SIGABRT_BIT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗
       ptsTo rb.x1 dqSet setBs ∗
       sigActionsOwn acts ∗
       sigMaskOwn mask ∗
       sigPendingOwn pend ∗
       stdoutStream outBytes ∗
       stderrStream errBytes ∗
       fsEntries dqFs entries) post :=
  of_execAt post (ExecAt.step_sys_rt_sigprocmask_deliver_sigabrt
    halign hnr hhow hset_ne hset_len hold hsz hdeliv hdfl hexit)

/-- `SYS_rt_sigprocmask` (`135`, `oldset ≠ 0`) unblocking a pending `SIGABRT` under `SIG_DFL`
    in `Reaches` form (satisfies any `post`). -/
theorem step_sys_rt_sigprocmask_deliver_sigabrt_old {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqSet dqFs : Dfrac} {setBs : List (BitVec 8)}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    (post : BitVec 64 → SepProp)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = SIGABRT_BIT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗
       ptsTo rb.x1 dqSet setBs ∗
       ptsToUninit rb.x2 8 ∗
       sigActionsOwn acts ∗
       sigMaskOwn mask ∗
       sigPendingOwn pend ∗
       stdoutStream outBytes ∗
       stderrStream errBytes ∗
       fsEntries dqFs entries) post :=
  of_execAt post (ExecAt.step_sys_rt_sigprocmask_deliver_sigabrt_old
    halign hnr hhow hset_ne hset_len hold_ne hsz hdeliv hdfl hexit)

/-- `SYS_tkill` (`130`) queuing blocked `SIGABRT` (`6`) on `tid = 1` under `SIG_DFL`. -/
theorem step_sys_tkill_sigabrt_blocked {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_TKILL)
    (htid : rb.x0.truncate 32 = 1#32)
    (hsig : rb.x1.truncate 32 = LINUX_SIGABRT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hblk : (mask &&& SIGABRT_BIT) ≠ 0#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn pend))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ sigActionsOwn acts ∗
         sigMaskOwn mask ∗ sigPendingOwn (pend ||| SIGABRT_BIT))) :=
  of_rawStepAt4 (step_sys_tkill_sigabrt_blocked_raw halign hnr htid hsig hdfl hblk)

/-- `SYS_tgkill` (`131`) queuing blocked `SIGABRT` (`6`) on `(tgid, tid) = (1, 1)` under `SIG_DFL`. -/
theorem step_sys_tgkill_sigabrt_blocked {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_TGKILL)
    (htgid : rb.x0.truncate 32 = 1#32)
    (htid : rb.x1.truncate 32 = 1#32)
    (hsig : rb.x2.truncate 32 = LINUX_SIGABRT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hblk : (mask &&& SIGABRT_BIT) ≠ 0#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn pend))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ sigActionsOwn acts ∗
         sigMaskOwn mask ∗ sigPendingOwn (pend ||| SIGABRT_BIT))) :=
  of_rawStepAt4 (step_sys_tgkill_sigabrt_blocked_raw halign hnr htgid htid hsig hdfl hblk)

/-- `SYS_tkill` (`130`) delivering unblocked `SIGABRT` (`6`) on `tid = 1` under `SIG_DFL`
    in `Reaches` form (satisfies any `post`). -/
theorem step_sys_tkill_sigabrt_deliver {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {mask : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (post : BitVec 64 → SepProp)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_TKILL)
    (htid : rb.x0.truncate 32 = 1#32)
    (hsig : rb.x1.truncate 32 = LINUX_SIGABRT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hunblk : (mask &&& SIGABRT_BIT) = 0#64)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗
       sigActionsOwn acts ∗
       sigMaskOwn mask ∗
       stdoutStream outBytes ∗
       stderrStream errBytes ∗
       fsEntries dq entries) post :=
  of_execAt post (ExecAt.step_sys_tkill_sigabrt_deliver halign hnr htid hsig hdfl hunblk hexit)

end Reaches

/-! ## Sealed Ground Partial-Heap Bridge (`GroundHoldsExact`, `GroundHoldsAt`, `Reaches.ground_adequacy`) -/

/-- Sealed state-independent exact ground-heap satisfaction (`P` holds directly at `groundWorld h`). -/
def GroundHoldsExact (h : GroundHeap) (P : SepProp) : Prop :=
  GroundHoldsExactRaw h P.toU

/-- Sealed state-indexed ground-heap satisfaction (`P` holds at some valid `(f, g)` matching `s`
    and projecting to `h` with `f.regs = none`). -/
def GroundHoldsAt (s : State) (h : GroundHeap) (P : SepProp) : Prop :=
  GroundHoldsAtRaw s h P.toU

namespace GroundHoldsExact

theorem ghostValid {h : GroundHeap} {P : SepProp} (hp : GroundHoldsExact h P) :
    h.GhostValid := GroundHoldsExactRaw.ghostValid hp

theorem entails {h : GroundHeap} {P Q : SepProp}
    (hent : P ⊢ Q) (hp : GroundHoldsExact h P) : GroundHoldsExact h Q := by
  unfold GroundHoldsExact at hp ⊢
  unseal_late
  exact GroundHoldsExactRaw.entails hent hp

theorem emp : GroundHoldsExact GroundHeap.empty AtomSep.emp := by
  unfold GroundHoldsExact; unseal_late; exact GroundHoldsExactRaw.emp

theorem pure {φ : Prop} (hφ : φ) : GroundHoldsExact GroundHeap.empty ⌜φ⌝ := by
  unfold GroundHoldsExact; unseal_late; exact GroundHoldsExactRaw.pure hφ

theorem sep {h1 h2 : GroundHeap} {P1 P2 : SepProp}
    (hd : h1.Disjoint h2) (hp1 : GroundHoldsExact h1 P1) (hp2 : GroundHoldsExact h2 P2) :
    GroundHoldsExact (h1.union h2) (P1 ∗ P2) := by
  unfold GroundHoldsExact at hp1 hp2 ⊢; unseal_late
  exact GroundHoldsExactRaw.sep hd hp1 hp2

theorem exists_intro {α : Sort _} {h : GroundHeap} {Φ : α → SepProp}
    (x : α) (hp : GroundHoldsExact h (Φ x)) :
    GroundHoldsExact h (∃ₛ y, Φ y) := by
  unfold GroundHoldsExact at hp ⊢; unseal_late
  exact GroundHoldsExactRaw.exists_intro x hp

theorem or_intro_left {h : GroundHeap} {P Q : SepProp}
    (hp : GroundHoldsExact h P) : GroundHoldsExact h (P ∨ₛ Q) := by
  unfold GroundHoldsExact at hp ⊢; unseal_late
  exact GroundHoldsExactRaw.or_intro_left hp

theorem or_intro_right {h : GroundHeap} {P Q : SepProp}
    (hq : GroundHoldsExact h Q) : GroundHoldsExact h (P ∨ₛ Q) := by
  unfold GroundHoldsExact at hq ⊢; unseal_late
  exact GroundHoldsExactRaw.or_intro_right hq

theorem to_holdsAt {s : State} {h : GroundHeap} {P : SepProp}
    (hva : UserVaMappedMem s.mem) (hsig : SigStateInvState s) (hm : h.Matches s.mem)
    (hp : GroundHoldsExact h P) :
    GroundHoldsAt s h P :=
  GroundHoldsExactRaw.to_holdsAt hva hsig hm hp

theorem sep_holdsAt {s : State} {h1 h2 : GroundHeap} {P1 P2 : SepProp}
    (hd : h1.Disjoint h2) (hm1 : h1.Matches s.mem)
    (hp1 : GroundHoldsExact h1 P1) (hp2 : GroundHoldsAt s h2 P2) :
    GroundHoldsAt s (h1.union h2) (P1 ∗ P2) := by
  unfold GroundHoldsExact at hp1
  unfold GroundHoldsAt at hp2 ⊢
  unseal_late
  exact GroundHoldsExactRaw.sep_holdsAt hd hm1 hp1 hp2

theorem ptsTo_full (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    GroundHoldsExact
      { phys := fun a => if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none }
      (ptsTo addr .full bs) := by
  unfold GroundHoldsExact; unseal_late
  have hv : ({ phys := fun a => if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none } : GroundHeap).GhostValid :=
    GroundHeap.empty_ghostValid
  have heq : groundWorld
      { phys := fun a => if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none } hv =
      machineFragWorld (fragPtsTo addr (.own 1) bs) := by
    refine Prod.ext (congrArg View.Frag (groundPhysFrag_fragPtsTo_full addr bs hlen))
      (Prod.ext rfl groundGhostUR_empty)
  have hown := GroundHoldsExactRaw.ownM hv
  rwa [heq] at hown

theorem ptsTo_discarded (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    GroundHoldsExact
      { phys := fun a => if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none }
      (ptsTo addr .discarded bs) := by
  unfold GroundHoldsExact; unseal_late
  have hv : ({ phys := fun a => if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none } : GroundHeap).GhostValid :=
    GroundHeap.empty_ghostValid
  have heq : groundWorld
      { phys := fun a => if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none } hv =
      machineFragWorld (fragPtsTo addr .discard bs) := by
    refine Prod.ext (congrArg View.Frag (groundPhysFrag_fragPtsTo_discarded addr bs hlen))
      (Prod.ext rfl groundGhostUR_empty)
  have hown := GroundHoldsExactRaw.ownM hv
  rwa [heq] at hown

theorem protNoneRange (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    GroundHoldsExact
      { phys := fun a => if (a - addr).toNat < len then some .protNone else none }
      (AtomSep.protNoneRange addr len) := by
  unfold GroundHoldsExact; unseal_late
  have hv : ({ phys := fun a => if (a - addr).toNat < len then some .protNone else none } : GroundHeap).GhostValid :=
    GroundHeap.empty_ghostValid
  have heq : groundWorld
      { phys := fun a => if (a - addr).toNat < len then some .protNone else none } hv =
      machineFragWorld (fragProtNone addr len) := by
    refine Prod.ext (congrArg View.Frag (groundPhysFrag_fragProtNone addr len hlen))
      (Prod.ext rfl groundGhostUR_empty)
  have hown := GroundHoldsExactRaw.ownM hv
  rwa [heq] at hown

theorem ptsToLazyFree (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    GroundHoldsExact
      { phys := fun a => if (a - addr).toNat < len then some .lazy else none }
      (AtomSep.ptsToLazyFree addr len) := by
  unfold GroundHoldsExact; unseal_late
  have hv : ({ phys := fun a => if (a - addr).toNat < len then some .lazy else none } : GroundHeap).GhostValid :=
    GroundHeap.empty_ghostValid
  have heq : groundWorld
      { phys := fun a => if (a - addr).toNat < len then some .lazy else none } hv =
      machineFragWorld (fragLazyFree addr len) := by
    refine Prod.ext (congrArg View.Frag (groundPhysFrag_fragLazyFree addr len hlen))
      (Prod.ext rfl groundGhostUR_empty)
  have hown := GroundHoldsExactRaw.ownM hv
  rwa [heq] at hown

theorem ghostNatMapFrag_full (γ : GName) (k : Nat) (bs : List (BitVec 8)) :
    GroundHoldsExact
      { frag := fun γ' k' => if γ' = γ ∧ k' = k then some bs else none }
      (AtomSep.ghostNatMapFrag γ k .full bs) := by
  unfold GroundHoldsExact; unseal_late
  let h : GroundHeap := { frag := fun γ' k' => if γ' = γ ∧ k' = k then some bs else none }
  have hv : h.GhostValid :=
    ⟨⟨γ + 1, fun γ' hγ' => ⟨rfl, fun k' => by simp [h]; omega⟩⟩,
     fun γ' => ⟨k + 1, fun k' hk' => by simp [h]; omega⟩,
     fun _ _ _ _ ha => nomatch ha⟩
  have heq : groundWorld h hv =
      ghostWorld (ghostSingleton .authNatMap γ
        (View.Frag (Iris.GenMap.singleton k ((.own 1 : Iris.DFrac), Iris.toAgree ⟨bs⟩)))) := by
    refine Prod.ext (congrArg View.Frag groundPhysFrag_empty)
      (Prod.ext rfl (groundGhostUR_singletonFrag γ k bs))
  have hown := GroundHoldsExactRaw.ownM hv
  rwa [heq] at hown

theorem ghostNatMapAuth (γ : GName) (m : Nat → Option (List (BitVec 8))) :
    GroundHoldsExact
      { auth := fun γ' => if γ' = γ then some m else none }
      (AtomSep.ghostNatMapAuth γ m) := by
  unfold GroundHoldsExact; unseal_late
  let h : GroundHeap := { auth := fun γ' => if γ' = γ then some m else none }
  have hv : h.GhostValid :=
    ⟨⟨γ + 1, fun γ' hγ' => ⟨by simp [h]; omega, fun _ => rfl⟩⟩,
     fun _ => ⟨0, fun _ _ => rfl⟩,
     fun _ _ _ _ _ hf => nomatch hf⟩
  have heq : groundWorld h hv =
      ghostWorld (ghostSingleton .authNatMap γ (View.Auth (.own 1) ⟨m⟩)) := by
    refine Prod.ext (congrArg View.Frag groundPhysFrag_empty)
      (Prod.ext rfl (groundGhostUR_singletonAuth γ m))
  have hown := GroundHoldsExactRaw.ownM hv
  rwa [heq] at hown

end GroundHoldsExact

namespace GroundHoldsAt

theorem matches_mem {s : State} {h : GroundHeap} {P : SepProp} (hp : GroundHoldsAt s h P) :
    h.Matches s.mem := GroundHoldsAtRaw.matches_mem hp

theorem entails {s : State} {h : GroundHeap} {P Q : SepProp}
    (hent : P ⊢ Q) (hp : GroundHoldsAt s h P) : GroundHoldsAt s h Q := by
  unfold GroundHoldsAt at hp ⊢; unseal_late
  exact GroundHoldsAtRaw.entails hent hp

theorem exists_elim {α : Sort _} {s : State} {h : GroundHeap} {Φ : α → SepProp}
    (hp : GroundHoldsAt s h (∃ₛ x, Φ x)) :
    ∃ x : α, GroundHoldsAt s h (Φ x) := by
  unfold GroundHoldsAt at hp ⊢; unseal_late
  exact GroundHoldsAtRaw.exists_elim hp

theorem or_elim {s : State} {h : GroundHeap} {P Q : SepProp}
    (hp : GroundHoldsAt s h (P ∨ₛ Q)) :
    GroundHoldsAt s h P ∨ GroundHoldsAt s h Q := by
  unfold GroundHoldsAt at hp ⊢; unseal_late
  exact GroundHoldsAtRaw.or_elim hp

theorem pure_elim {s : State} {h : GroundHeap} {φ : Prop}
    (hp : GroundHoldsAt s h ⌜φ⌝) : φ := by
  unfold GroundHoldsAt at hp; unseal_late
  exact GroundHoldsAtRaw.pure_elim hp

theorem pure_sep_elim {s : State} {h : GroundHeap} {φ : Prop} {P : SepProp}
    (hp : GroundHoldsAt s h (⌜φ⌝ ∗ P)) : φ ∧ GroundHoldsAt s h P := by
  unfold GroundHoldsAt at hp ⊢; unseal_late
  exact GroundHoldsAtRaw.pure_sep_elim hp

theorem peel_ptsTo_full {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    {P2 : SepProp}
    (hp : GroundHoldsAt s h (ptsTo addr .full bs ∗ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none }
    bs.length ≤ 2 ^ 64 ∧ ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 := by
  intro h1
  unfold GroundHoldsAt at hp ⊢; unseal_late
  have hlen : bs.length ≤ 2 ^ 64 := GroundHoldsAtRaw.fragPtsTo_len_le hp
  have hv1 : h1.GhostValid := GroundHeap.empty_ghostValid
  have heq : machineFragWorld (fragPtsTo addr (.own 1) bs) = groundWorld h1 hv1 := by
    refine Prod.ext (congrArg View.Frag (groundPhysFrag_fragPtsTo_full addr bs hlen).symm)
      (Prod.ext rfl groundGhostUR_empty.symm)
  change GroundHoldsAtRaw s h (Iris.BI.BIBase.sep (UPred.ownM (machineFragWorld (fragPtsTo addr (.own 1) bs))) P2.toU) at hp
  rw [heq] at hp
  exact ⟨hlen, GroundHoldsAtRaw.peel_ownM hp⟩

theorem peel_ptsTo_discarded {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    {P2 : SepProp}
    (hp : GroundHoldsAt s h (ptsTo addr .discarded bs ∗ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none }
    bs.length ≤ 2 ^ 64 ∧ ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 := by
  intro h1
  unfold GroundHoldsAt at hp ⊢; unseal_late
  have hlen : bs.length ≤ 2 ^ 64 := GroundHoldsAtRaw.fragPtsTo_len_le hp
  have hv1 : h1.GhostValid := GroundHeap.empty_ghostValid
  have heq : machineFragWorld (fragPtsTo addr .discard bs) = groundWorld h1 hv1 := by
    refine Prod.ext (congrArg View.Frag (groundPhysFrag_fragPtsTo_discarded addr bs hlen).symm)
      (Prod.ext rfl groundGhostUR_empty.symm)
  change GroundHoldsAtRaw s h (Iris.BI.BIBase.sep (UPred.ownM (machineFragWorld (fragPtsTo addr .discard bs))) P2.toU) at hp
  rw [heq] at hp
  exact ⟨hlen, GroundHoldsAtRaw.peel_ownM hp⟩

theorem peel_ptsToUninit {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : SepProp}
    (hp : GroundHoldsAt s h (ptsToUninit addr len ∗ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if (a - addr).toNat < len then some (.rw (s.mem.read8 a)) else none }
    len ≤ 2 ^ 64 ∧ ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 := by
  unfold GroundHoldsAt at hp ⊢; unseal_late
  have hlen : len ≤ 2 ^ 64 := GroundHoldsAtRaw.fragPtsToUninit_len_le hp
  exact ⟨hlen, GroundHoldsAtRaw.peel_fragPtsToUninit hlen hp⟩

theorem peel_protNoneRange {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : SepProp}
    (hp : GroundHoldsAt s h (protNoneRange addr len ∗ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if (a - addr).toNat < len then some .protNone else none }
    len ≤ 2 ^ 64 ∧ ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 := by
  intro h1
  unfold GroundHoldsAt at hp ⊢; unseal_late
  have hlen : len ≤ 2 ^ 64 := GroundHoldsAtRaw.fragProtNone_len_le hp
  have hv1 : h1.GhostValid := GroundHeap.empty_ghostValid
  have heq : machineFragWorld (fragProtNone addr len) = groundWorld h1 hv1 := by
    refine Prod.ext (congrArg View.Frag (groundPhysFrag_fragProtNone addr len hlen).symm)
      (Prod.ext rfl groundGhostUR_empty.symm)
  change GroundHoldsAtRaw s h (Iris.BI.BIBase.sep (UPred.ownM (machineFragWorld (fragProtNone addr len))) P2.toU) at hp
  rw [heq] at hp
  exact ⟨hlen, GroundHoldsAtRaw.peel_ownM hp⟩

theorem peel_ptsToLazyFree {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : SepProp}
    (hp : GroundHoldsAt s h (ptsToLazyFree addr len ∗ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if (a - addr).toNat < len then some .lazy else none }
    len ≤ 2 ^ 64 ∧ ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 := by
  intro h1
  unfold GroundHoldsAt at hp ⊢; unseal_late
  have hlen : len ≤ 2 ^ 64 := GroundHoldsAtRaw.fragLazyFree_len_le hp
  have hv1 : h1.GhostValid := GroundHeap.empty_ghostValid
  have heq : machineFragWorld (fragLazyFree addr len) = groundWorld h1 hv1 := by
    refine Prod.ext (congrArg View.Frag (groundPhysFrag_fragLazyFree addr len hlen).symm)
      (Prod.ext rfl groundGhostUR_empty.symm)
  change GroundHoldsAtRaw s h (Iris.BI.BIBase.sep (UPred.ownM (machineFragWorld (fragLazyFree addr len))) P2.toU) at hp
  rw [heq] at hp
  exact ⟨hlen, GroundHoldsAtRaw.peel_ownM hp⟩

theorem peel_ghostNatMapFrag_full {s : State} {h : GroundHeap} {γ : GName} {k : Nat}
    {bs : List (BitVec 8)} {P2 : SepProp}
    (hp : GroundHoldsAt s h (ghostNatMapFrag γ k .full bs ∗ P2)) :
    let h1 : GroundHeap := { frag := fun γ' k' => if γ' = γ ∧ k' = k then some bs else none }
    ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 := by
  intro h1
  unfold GroundHoldsAt at hp ⊢; unseal_late
  have hv1 : h1.GhostValid :=
    ⟨⟨γ + 1, fun γ' hγ' => ⟨rfl, fun k' => by simp [h1]; omega⟩⟩,
     fun γ' => ⟨k + 1, fun k' hk' => by simp [h1]; omega⟩,
     fun _ _ _ _ ha => nomatch ha⟩
  have heq : ghostWorld (ghostSingleton .authNatMap γ
      (View.Frag (Iris.GenMap.singleton k ((.own 1 : Iris.DFrac), Iris.toAgree ⟨bs⟩)))) =
      groundWorld h1 hv1 := by
    refine Prod.ext (congrArg View.Frag groundPhysFrag_empty.symm)
      (Prod.ext rfl (groundGhostUR_singletonFrag γ k bs).symm)
  change GroundHoldsAtRaw s h (Iris.BI.BIBase.sep (UPred.ownM _) P2.toU) at hp
  rw [heq] at hp
  exact GroundHoldsAtRaw.peel_ownM hp

theorem of_stateBaseWorldAt_bupd (g : VaGranularity) {s0 : State} {rb : MachineRegs}
    {P : SepProp} [hns : SepNoStop P]
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hupd : stateBaseWorldAt g s0 ⊢ |==> (regsOwn rb ∗ P)) :
    rb = MachineRegs.ofState s0 ∧ ∃ h, h.Matches s0.mem ∧ GroundHoldsAt s0 h P := by
  unfold GroundHoldsAt
  unseal_late
  exact GroundHoldsAtRaw.of_frag_bupd hns.noStop hva hsig (machineRelProp_stateBaseFragAt g s0) hupd

theorem of_memPool_bupd {s0 : State} {dom : BitVec 64 → Bool}
    {P : SepProp} [hns : SepNoStop P]
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hupd : memPool s0.mem dom ⊢ |==> P) :
    ∃ h, h.Matches s0.mem ∧ GroundHoldsAt s0 h P := by
  have hupd' : (regsOwn (MachineRegs.ofState s0) ∗ memPool s0.mem dom) ⊢
      |==> (regsOwn (MachineRegs.ofState s0) ∗ P) :=
    Entails.trans (sepConj_mono (Entails.refl _) hupd) (bupd_frame_l _ _)
  unfold GroundHoldsAt
  unseal_late
  have hrel_all : MachineRelProp s0 (memPoolFrag s0.mem (fun _ => true)) := by
    refine ⟨trivial, trivial,
      fun a c hc => memPoolFrag_dataCellRel s0.mem a c hc,
      fun a ag hag => memPoolFrag_codeMem_rel s0.mem a ag hag,
      ?_, trivial, Nat.zero_le _, ?_, Nat.zero_le _,
      trivial, trivial, trivial, trivial, ?_, trivial, trivial, ?_,
      trivial, trivial⟩
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · exact ⟨.gib64, fun g' _ => by cases g' <;> exact VaPool.empty_unit,
        Or.inl VaPool.empty_unit⟩
    · intro _ h; cases h
  have hrel_dom : MachineRelProp s0 (memPoolFrag s0.mem dom) := by
    have hcarve := memPoolFrag_carve s0.mem (dom := fun _ => true) (sub := dom) (fun _ _ => rfl)
    exact machineRelProp_mono (hcarve ▸ hrel_all) ⟨_, rfl⟩
  have hrel_regs : MachineRelProp s0 (fragRegs (MachineRegs.ofState s0) • memPoolFrag s0.mem dom) :=
    machineRelProp_op_regs rfl hrel_dom
  rw [← ownFrag_op] at hupd'
  exact (GroundHoldsAtRaw.of_frag_bupd hns.noStop hva hsig hrel_regs hupd').2

theorem codeAt_sound {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hp : GroundHoldsAt s h (codeAt addr bs)) :
    bs.length ≤ 2 ^ 64 ∧
    ∀ i (hi : i < bs.length),
      s.mem.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      s.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  unfold GroundHoldsAt at hp; unseal_late
  exact GroundHoldsAtRaw.codeAt_sound hp

theorem ptsTo_discarded_sound {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hp : GroundHoldsAt s h (ptsTo addr .discarded bs)) :
    bs.length ≤ 2 ^ 64 ∧
    ∀ i (hi : i < bs.length),
      (s.mem.perm (addr + BitVec.ofNat 64 i)).r = true ∧
      s.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  unfold GroundHoldsAt at hp; unseal_late
  exact GroundHoldsAtRaw.ptsTo_discarded_sound hp

theorem tpidrOwn_sound {s : State} {h : GroundHeap} {dq : Dfrac} {tp : BitVec 64}
    (hp : GroundHoldsAt s h (tpidrOwn dq tp)) :
    s.tpidrEl0 = tp := by
  unfold GroundHoldsAt at hp; unseal_late
  exact GroundHoldsAtRaw.tpidrOwn_sound hp

theorem tpidrOwn_full_holdsAt {s : State}
    (hva : UserVaMappedMem s.mem) (hsig : SigStateInvState s) :
    GroundHoldsAt s GroundHeap.empty (tpidrOwn .full s.tpidrEl0) := by
  unfold GroundHoldsAt; unseal_late
  exact GroundHoldsAtRaw.tpidrOwn_full_holdsAt hva hsig

end GroundHoldsAt

private theorem memPoolFrag_eq_frozenPoolFrag {m : Memory} {frozenDom : BitVec 64 → Bool}
    (hfrozen : ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false) :
    memPoolFrag m frozenDom = frozenPoolFrag m frozenDom := by
  refine MachineFrag.ext rfl rfl ?_ (funext fun _ => rfl) (funext fun _ => rfl)
    rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  funext a
  dsimp only [memPoolFrag, frozenPoolFrag]
  cases hdom : frozenDom a with
  | false => rfl
  | true =>
    obtain ⟨hperm, hnlf⟩ := hfrozen a hdom
    have hrw_f : (m.perm a == some Perm.rw) = false := by
      rcases hperm with h | h <;> rw [h] <;> decide
    have hro_t : (m.perm a == some Perm.ro || m.perm a == some Perm.rx) = true := by
      rcases hperm with h | h <;> rw [h] <;> decide
    simp [hrw_f, hro_t, hnlf]

/-- Any frozen (`Perm.rx` / `Perm.ro`, non-`lazyFree`) memory pool is idempotent / duplicable. -/
theorem memPool_frozen_dup (m : Memory) {frozenDom : BitVec 64 → Bool}
    (hfrozen : ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false) :
    memPool m frozenDom = (memPool m frozenDom ∗ memPool m frozenDom) := by
  simp only [memPool_unseal]
  rw [← ownFragSep_op, memPoolFrag_eq_frozenPoolFrag hfrozen, frozenPoolFrag_idemp]

/-- Restrict a `memPool` to a sub-domain in the affine separation logic. -/
theorem memPool_sub (m : Memory) {dom sub : BitVec 64 → Bool}
    (hsub : ∀ a, sub a = true → dom a = true) :
    memPool m dom ⊢ memPool m sub := by
  rw [memPool_carve m hsub]
  exact sepConj_elim_left _ _

/-- Ground adequacy (demonic `StepReaches`) for sealed `Reaches`: discharges a
    `Reaches (fun _ => False)` proof with frozen code/rodata context `ctx`, precondition `P_pre`
    holding at `h_pre`, and arbitrary ground caller frame `h_frame` into a demonic
    `StepReaches Program.pureMem` reachability witness preserving `h_frame` along every branch. -/
theorem Reaches.ground_adequacy_stepReaches {s0 : State} {entryPc : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp}
    {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → SepProp}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hctx : memPool s0.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0 h_pre P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb')) :
    StepReaches Program.pureMem (fun sf =>
      ∃ h_post : GroundHeap,
        sf.status = .Running ∧
        P_reg sf.pc (MachineRegs.ofState sf) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf))) s0 := by
  unfold GroundHoldsAt at hpre ⊢
  unseal_late
  have hm_frame : h_frame.Matches s0.mem := GroundHeap.matches_union_right hd hm
  let onStop : State → Prop := fun sf =>
    ∃ h_post : GroundHeap,
      P_reg sf.pc (MachineRegs.ofState sf) ∧
      h_post.Disjoint h_frame ∧
      (h_post.union h_frame).Matches sf.mem ∧
      GroundHoldsAtRaw sf h_post (R_post sf.pc (MachineRegs.ofState sf)).toU
  let frameW : Iris.UPred WorldUR := UPred.ownM (groundWorld h_frame hm_frame.2)
  let postU : BitVec 64 → Iris.UPred WorldUR := fun pc' =>
    Iris.BI.BIBase.exists fun rb' =>
      Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (P_reg pc' rb'))
        (Iris.BI.BIBase.sep (ownFrag (fragRegs rb')) (R_post pc' rb').toU)
  have hcont :
      Iris.BI.Entails
        (Iris.BI.BIBase.sep (ownStopAllowed onStop) frameW)
        (Iris.BI.BIBase.forall fun pc' =>
          Iris.BI.BIBase.wand (postU pc') (ExecAtRaw (fun _ => False) pc')) := by
    refine Iris.BI.forall_intro fun pc' => Iris.BI.wand_intro ?_
    unfold ExecAtRaw
    refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
      Iris.BI.forall_intro fun tr =>
      Iris.BI.forall_intro fun sf => Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
    have hextr := ground_continuation_extract_raw (h_frame := h_frame)
      (hm_frame_ghost := hm_frame.2) (P_reg := P_reg) (R_post := fun p r => (R_post p r).toU)
      (fun p r => (hns p r).noStop) (pc' := pc') (box := box) (horizon := horizon) (tr := tr) (sf := sf)
    refine (hextr.trans ?_).trans Iris.BIUpdate.intro
    exact Iris.BI.pure_elim' fun ⟨hsf_run, hbox⟩ =>
      Iris.BI.pure_intro (SafeRunTrace.stop hsf_run (Or.inl hbox))
  let PreAll : Iris.UPred WorldUR :=
    Iris.BI.BIBase.sep
      (Iris.BI.BIBase.sep (ownFrag (memPoolFrag s0.mem frozenDom))
        (Iris.BI.BIBase.sep (ownFrag (fragRegs (MachineRegs.ofState s0))) P_pre.toU))
      (Iris.BI.BIBase.sep (ownStopAllowed onStop) frameW)
  have hstep : Iris.BI.Entails PreAll (ExecAtRaw (fun _ => False) entryPc) := by
    have hbupd_pre :
        Iris.BI.Entails PreAll
          (Iris.bupd
            (Iris.BI.BIBase.sep
              (Iris.BI.BIBase.sep ctx.toU
                (Iris.BI.BIBase.sep (ownFrag (fragRegs (MachineRegs.ofState s0))) P_pre.toU))
              (Iris.BI.BIBase.forall fun pc' =>
                Iris.BI.BIBase.wand (postU pc') (ExecAtRaw (fun _ => False) pc')))) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono hctx .rfl) hcont).trans ?_
      exact (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans Iris.BIUpdate.frame_right
    exact hbupd_pre.trans ((Iris.BIUpdate.mono hreaches).trans bupd_execAtRaw)
  let onStopFull : StopPred := fun _ st => onStop st
  have h1 :
      Iris.BI.Entails PreAll
        (Iris.BI.BIBase.wand
          (Iris.BI.BIBase.pure (s0.status = .Running ∧ s0.pc = entryPc ∧ ([s0] : List State).getLast? = some s0))
          (Iris.BI.BIBase.wand
            (StateInterpTrace onStopFull [s0] s0)
            (Iris.bupd (Iris.BI.BIBase.pure (SafeRunTrace (fun _ => False) (addHorizon onStopFull none) [s0] s0))))) := by
    unfold ExecAtRaw at hstep
    exact ((((hstep.trans (Iris.BI.forall_elim (DiscreteVal.mk onStopFull))).trans
      (Iris.BI.forall_elim (none : Option Nat))).trans
      (Iris.BI.forall_elim [s0])).trans (Iris.BI.forall_elim s0))
  have h3 :
      Iris.BI.Entails
        (Iris.BI.BIBase.sep (StateInterpTrace onStopFull [s0] s0) PreAll)
        (Iris.BI.BIBase.pure (SafeRunTrace (fun _ => False) onStopFull [s0] s0)) := by
    have h1' :
        Iris.BI.Entails PreAll
          (Iris.BI.BIBase.wand
            (StateInterpTrace onStopFull [s0] s0)
            (Iris.bupd (Iris.BI.BIBase.pure (SafeRunTrace (fun _ => False) (addHorizon onStopFull none) [s0] s0)))) :=
      (pure_sep_intro_l ⟨hrun, hpc, rfl⟩ h1).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact ((Iris.BI.sep_symm.trans ((Iris.BI.sep_mono h1' .rfl).trans (Iris.BI.wand_elim .rfl))).trans
      bupd_pure_elim).trans
      (Iris.BI.pure_mono (SafeRunTrace.mono_stop fun _ _ h =>
        h.elim id fun ⟨_, hsome, _⟩ => nomatch hsome))
  obtain ⟨x0, hv0, hsat0⟩ := ground_initial_sat_raw (onStop := onStop) hva hsig hd hm hfrozen hpre
  rw [← memPoolFrag_eq_frozenPoolFrag hfrozen] at hsat0
  have hsafe : SafeRunOr (fun _ => False) onStop s0 :=
    SafeRunTrace.to_safeRunOr (h3 0 ⟨x0, hv0⟩ hsat0)
  have hto : ∀ s, SafeRunOr (fun _ => False) onStop s →
      StepReaches Program.pureMem (fun sf =>
        ∃ h_post : GroundHeap,
          sf.status = .Running ∧
          P_reg sf.pc (MachineRegs.ofState sf) ∧
          h_post.Disjoint h_frame ∧
          (h_post.union h_frame).Matches sf.mem ∧
          GroundHoldsAtRaw sf h_post (R_post sf.pc (MachineRegs.ofState sf)).toU) s := by
    intro s hs
    induction hs with
    | exited _ hout => exact False.elim hout
    | signaled _ hout => exact False.elim hout
    | stop hsf_run hstop =>
      obtain ⟨h_post, hPreg, hd_post, hm_post, hRPost⟩ := hstop
      exact .here ⟨h_post, hsf_run, hPreg, hd_post, hm_post, hRPost⟩
    | step hrun' hprog _ ih =>
      exact .step hrun' hprog ih
  exact hto s0 hsafe

/-- Ground adequacy for sealed `Reaches`: discharges a `Reaches (fun _ => False)` proof with
    frozen code/rodata context `ctx`, precondition `P_pre` holding at `h_pre`, and arbitrary
    ground caller frame `h_frame` (physical memory and `.authNatMap` ghost state) into a concrete
    `Steps Program.pureMem s0 sf` transition preserving `h_frame`. -/
theorem Reaches.ground_adequacy {s0 : State} {entryPc : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp}
    {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → SepProp}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hctx : memPool s0.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0 h_pre P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb')) :
    ∃ (sf : State) (h_post : GroundHeap),
      Steps Program.pureMem s0 sf ∧
      sf.status = .Running ∧
      P_reg sf.pc (MachineRegs.ofState sf) ∧
      h_post.Disjoint h_frame ∧
      (h_post.union h_frame).Matches sf.mem ∧
      GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf)) := by
  have hreach := Reaches.ground_adequacy_stepReaches hrun hpc hva hsig hd hm hfrozen hctx hpre hreaches
  have hto : ∀ s, StepReaches Program.pureMem (fun sf =>
      ∃ h_post : GroundHeap,
        sf.status = .Running ∧
        P_reg sf.pc (MachineRegs.ofState sf) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf))) s →
      ∃ (sf : State) (h_post : GroundHeap),
        Steps Program.pureMem s sf ∧
        sf.status = .Running ∧
        P_reg sf.pc (MachineRegs.ofState sf) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf)) := by
    intro s hr
    induction hr with
    | here hdone =>
      obtain ⟨h_post, hsf_run, hPreg, hd_post, hm_post, hRPost⟩ := hdone
      exact ⟨_, h_post, .refl _, hsf_run, hPreg, hd_post, hm_post, hRPost⟩
    | step _ hprog _ ih =>
      obtain ⟨s', hstep⟩ := hprog
      obtain ⟨sf, h_post, hsteps, rest⟩ := ih s' hstep
      exact ⟨sf, h_post, .step hstep hsteps, rest⟩
  exact hto s0 hreach

/-! ## Effect-Trace Ownership, Orthogonal Channels, Traced Anchor (`ExecAtEff`), & Judgment (`ReachesEff`) -/

private theorem sepProp_eq_of_toU {P Q : SepProp} (h : P.toU = Q.toU) : P = Q := by
  rw [← SepProp.ofU_toU P, ← SepProp.ofU_toU Q, h]

private opaque effectsOwn_seal :
    { f : List Effect → SepProp // f = fun eff => SepProp.ofU (ownEffects eff) } :=
  ⟨fun eff => SepProp.ofU (ownEffects eff), rfl⟩

/-- Exclusive ownership of the accumulated raw execution effect trace `eff : List Effect`. -/
def effectsOwn (eff : List Effect) : SepProp :=
  effectsOwn_seal.1 eff

private theorem effectsOwn_unseal (eff : List Effect) :
    effectsOwn eff = SepProp.ofU (ownEffects eff) :=
  congrFun effectsOwn_seal.2 eff

@[simp] private theorem effectsOwn_toU (eff : List Effect) :
    (effectsOwn eff).toU = ownEffects eff := by
  rw [effectsOwn_unseal, SepProp.toU_ofU]

private opaque effectsIgnored_seal :
    { x : SepProp // x = SepProp.ofU ownEffectsIgnored } :=
  ⟨SepProp.ofU ownEffectsIgnored, rfl⟩

/-- Persistent witness that the raw `effectsOwn` channel has been permanently discarded. -/
def effectsIgnored : SepProp :=
  effectsIgnored_seal.1

private theorem effectsIgnored_unseal :
    effectsIgnored = SepProp.ofU ownEffectsIgnored :=
  effectsIgnored_seal.2

@[simp] private theorem effectsIgnored_toU :
    effectsIgnored.toU = ownEffectsIgnored := by
  rw [effectsIgnored_unseal, SepProp.toU_ofU]

instance sepPersistent_effectsIgnored : SepPersistent effectsIgnored :=
  sepPersistent_of_coreId coreId_stopTraceWorld_fragEffectsIgnored

private opaque ctTraceOwn_seal :
    { f : List Effect → SepProp // f = fun ct => SepProp.ofU (ownCtTrace ct) } :=
  ⟨fun ct => SepProp.ofU (ownCtTrace ct), rfl⟩

/-- Exclusive ownership of the projected constant-time trace `ct : List Effect`
    (`ctTrace? eff = some ct`, ruling out any `.varTime` event). -/
def ctTraceOwn (ct : List Effect) : SepProp :=
  ctTraceOwn_seal.1 ct

private theorem ctTraceOwn_unseal (ct : List Effect) :
    ctTraceOwn ct = SepProp.ofU (ownCtTrace ct) :=
  congrFun ctTraceOwn_seal.2 ct

@[simp] private theorem ctTraceOwn_toU (ct : List Effect) :
    (ctTraceOwn ct).toU = ownCtTrace ct := by
  rw [ctTraceOwn_unseal, SepProp.toU_ofU]

private opaque ctTraceIgnored_seal :
    { x : SepProp // x = SepProp.ofU ownCtTraceIgnored } :=
  ⟨SepProp.ofU ownCtTraceIgnored, rfl⟩

/-- Persistent witness that the `ctTraceOwn` channel has been permanently discarded. -/
def ctTraceIgnored : SepProp :=
  ctTraceIgnored_seal.1

private theorem ctTraceIgnored_unseal :
    ctTraceIgnored = SepProp.ofU ownCtTraceIgnored :=
  ctTraceIgnored_seal.2

@[simp] private theorem ctTraceIgnored_toU :
    ctTraceIgnored.toU = ownCtTraceIgnored := by
  rw [ctTraceIgnored_unseal, SepProp.toU_ofU]

instance sepPersistent_ctTraceIgnored : SepPersistent ctTraceIgnored :=
  sepPersistent_of_coreId coreId_stopTraceWorld_fragCtTraceIgnored

private opaque syscallTraceOwn_seal :
    { f : List SyscallEvent → SepProp // f = fun st => SepProp.ofU (ownSyscallTrace st) } :=
  ⟨fun st => SepProp.ofU (ownSyscallTrace st), rfl⟩

/-- Exclusive ownership of the projected logical syscall trace `st : List SyscallEvent`
    (`syscallTrace eff = st`). Non-syscall instructions preserve this channel automatically. -/
def syscallTraceOwn (st : List SyscallEvent) : SepProp :=
  syscallTraceOwn_seal.1 st

private theorem syscallTraceOwn_unseal (st : List SyscallEvent) :
    syscallTraceOwn st = SepProp.ofU (ownSyscallTrace st) :=
  congrFun syscallTraceOwn_seal.2 st

@[simp] private theorem syscallTraceOwn_toU (st : List SyscallEvent) :
    (syscallTraceOwn st).toU = ownSyscallTrace st := by
  rw [syscallTraceOwn_unseal, SepProp.toU_ofU]

private opaque syscallTraceIgnored_seal :
    { x : SepProp // x = SepProp.ofU ownSyscallTraceIgnored } :=
  ⟨SepProp.ofU ownSyscallTraceIgnored, rfl⟩

/-- Persistent witness that the `syscallTraceOwn` channel has been permanently discarded. -/
def syscallTraceIgnored : SepProp :=
  syscallTraceIgnored_seal.1

private theorem syscallTraceIgnored_unseal :
    syscallTraceIgnored = SepProp.ofU ownSyscallTraceIgnored :=
  syscallTraceIgnored_seal.2

@[simp] private theorem syscallTraceIgnored_toU :
    syscallTraceIgnored.toU = ownSyscallTraceIgnored := by
  rw [syscallTraceIgnored_unseal, SepProp.toU_ofU]

instance sepPersistent_syscallTraceIgnored : SepPersistent syscallTraceIgnored :=
  sepPersistent_of_coreId coreId_stopTraceWorld_fragSyscallTraceIgnored

private opaque ditOwn_seal :
    { f : Dfrac → Bool → SepProp // f = fun dq d => SepProp.ofU (ownDit dq.toIris d) } :=
  ⟨fun dq d => SepProp.ofU (ownDit dq.toIris d), rfl⟩

/-- Discardable-fraction ownership of `PSTATE.DIT` (`Armv8.4` Data Independent Timing) during
    traced execution (`ExecAtEff` / `ReachesEff`). -/
def ditOwn (dq : Dfrac) (d : Bool) : SepProp :=
  ditOwn_seal.1 dq d

private theorem ditOwn_unseal (dq : Dfrac) (d : Bool) :
    ditOwn dq d = SepProp.ofU (ownDit dq.toIris d) :=
  congrFun (congrFun ditOwn_seal.2 dq) d

@[simp] private theorem ditOwn_toU (dq : Dfrac) (d : Bool) :
    (ditOwn dq d).toU = ownDit dq.toIris d := by
  rw [ditOwn_unseal, SepProp.toU_ofU]

instance sepPersistent_ditOwn_discarded (d : Bool) :
    SepPersistent (ditOwn .discarded d) :=
  sepPersistent_of_coreId (coreId_stopTraceWorld_fragDit_discard d)

private opaque memBoundCap_seal :
    { f : Nat → SepProp // f = fun B => SepProp.ofU (ownMemCap (some B)) } :=
  ⟨fun B => SepProp.ofU (ownMemCap (some B)), rfl⟩

/-- Persistent witness that the whole-run memory-access budget cap is `B` bytes
    (`memAccessBytes eff ≤ B`). -/
def memBoundCap (B : Nat) : SepProp :=
  memBoundCap_seal.1 B

private theorem memBoundCap_unseal (B : Nat) :
    memBoundCap B = SepProp.ofU (ownMemCap (some B)) :=
  congrFun memBoundCap_seal.2 B

@[simp] private theorem memBoundCap_toU (B : Nat) :
    (memBoundCap B).toU = ownMemCap (some B) := by
  rw [memBoundCap_unseal, SepProp.toU_ofU]

instance sepPersistent_memBoundCap (B : Nat) : SepPersistent (memBoundCap B) :=
  sepPersistent_of_coreId (coreId_stopTraceWorld_fragMemCap (some B))

private opaque memCredits_seal :
    { f : Nat → SepProp // f = fun k => SepProp.ofU (ownMemCredits k) } :=
  ⟨fun k => SepProp.ofU (ownMemCredits k), rfl⟩

/-- Additive splittable memory-access byte credits (`memCredits (a + b) = memCredits a ∗ memCredits b`).
    Each `k`-byte load, store, or memory-touching syscall spends `memCredits k` and produces
    `memSpent k`; 0-byte instructions spend nothing and frame `memCredits` unchanged. -/
def memCredits (k : Nat) : SepProp :=
  memCredits_seal.1 k

private theorem memCredits_unseal (k : Nat) :
    memCredits k = SepProp.ofU (ownMemCredits k) :=
  congrFun memCredits_seal.2 k

@[simp] private theorem memCredits_toU (k : Nat) :
    (memCredits k).toU = ownMemCredits k := by
  rw [memCredits_unseal, SepProp.toU_ofU]

private opaque memCreditsUnbounded_seal :
    { x : SepProp // x = SepProp.ofU ownMemCreditsUnbounded } :=
  ⟨SepProp.ofU ownMemCreditsUnbounded, rfl⟩

/-- Persistent unbounded memory-access credit token (available when no finite `memBoundCap B` is
    active). Mints any `memCredits k` on demand (`memCreditsUnbounded = memCreditsUnbounded ∗ memCredits k`). -/
def memCreditsUnbounded : SepProp :=
  memCreditsUnbounded_seal.1

private theorem memCreditsUnbounded_unseal :
    memCreditsUnbounded = SepProp.ofU ownMemCreditsUnbounded :=
  memCreditsUnbounded_seal.2

@[simp] private theorem memCreditsUnbounded_toU :
    memCreditsUnbounded.toU = ownMemCreditsUnbounded := by
  rw [memCreditsUnbounded_unseal, SepProp.toU_ofU]

instance sepPersistent_memCreditsUnbounded : SepPersistent memCreditsUnbounded :=
  sepPersistent_of_coreId coreId_stopTraceWorld_fragMemCreditsUnbounded

private opaque memSpent_seal :
    { f : Nat → SepProp // f = fun k => SepProp.ofU (ownMemSpent k) } :=
  ⟨fun k => SepProp.ofU (ownMemSpent k), rfl⟩

/-- Additive receipt of `k` memory-access bytes already spent (`k ≤ memAccessBytes eff`).
    Droppable for upper bounds, or retained alongside `memBoundCap B` to prove exact bounds
    (`memAccessBytes eff = B`). -/
def memSpent (k : Nat) : SepProp :=
  memSpent_seal.1 k

private theorem memSpent_unseal (k : Nat) :
    memSpent k = SepProp.ofU (ownMemSpent k) :=
  congrFun memSpent_seal.2 k

@[simp] private theorem memSpent_toU (k : Nat) :
    (memSpent k).toU = ownMemSpent k := by
  rw [memSpent_unseal, SepProp.toU_ofU]

/-- Permanently discard raw `effectsOwn eff` into persistent `effectsIgnored`. -/
theorem effectsOwn_discard (eff : List Effect) :
    effectsOwn eff ⊢ |==> effectsIgnored := by
  rw [Entails_unseal, effectsOwn_toU, bupd_toU, effectsIgnored_toU]
  exact ownEffects_discard eff

/-- Permanently discard `ctTraceOwn ct` into persistent `ctTraceIgnored`. -/
theorem ctTraceOwn_discard (ct : List Effect) :
    ctTraceOwn ct ⊢ |==> ctTraceIgnored := by
  rw [Entails_unseal, ctTraceOwn_toU, bupd_toU, ctTraceIgnored_toU]
  exact ownCtTrace_discard ct

/-- Permanently discard `syscallTraceOwn st` into persistent `syscallTraceIgnored`. -/
theorem syscallTraceOwn_discard (st : List SyscallEvent) :
    syscallTraceOwn st ⊢ |==> syscallTraceIgnored := by
  rw [Entails_unseal, syscallTraceOwn_toU, bupd_toU, syscallTraceIgnored_toU]
  exact ownSyscallTrace_discard st

/-- Exclusivity: `effectsOwn eff` and `effectsIgnored` cannot co-occur. -/
theorem effectsOwn_ignored_false (eff : List Effect) :
    (effectsOwn eff ∗ effectsIgnored) ⊢ ⌜False⌝ := by
  rw [Entails_unseal, sepConj_toU, effectsOwn_toU, effectsIgnored_toU, pure_toU]
  exact ownEffects_ignored_false eff

/-- Exclusivity: `ctTraceOwn ct` and `ctTraceIgnored` cannot co-occur. -/
theorem ctTraceOwn_ignored_false (ct : List Effect) :
    (ctTraceOwn ct ∗ ctTraceIgnored) ⊢ ⌜False⌝ := by
  rw [Entails_unseal, sepConj_toU, ctTraceOwn_toU, ctTraceIgnored_toU, pure_toU]
  exact ownCtTrace_ignored_false ct

/-- Exclusivity: `syscallTraceOwn st` and `syscallTraceIgnored` cannot co-occur. -/
theorem syscallTraceOwn_ignored_false (st : List SyscallEvent) :
    (syscallTraceOwn st ∗ syscallTraceIgnored) ⊢ ⌜False⌝ := by
  rw [Entails_unseal, sepConj_toU, syscallTraceOwn_toU, syscallTraceIgnored_toU, pure_toU]
  exact ownSyscallTrace_ignored_false st

/-- Persist `ditOwn dq d` into persistent `ditOwn .discarded d`. -/
theorem ditOwn_persist (dq : Dfrac) (d : Bool) :
    ditOwn dq d ⊢ |==> ditOwn .discarded d := by
  rw [Entails_unseal, ditOwn_toU, bupd_toU, ditOwn_toU, Dfrac.toIris_discarded]
  exact ownDit_persist dq.toIris d

/-- Agreement of two co-occurring `ditOwn` shares (`d1 = d2`). -/
theorem ditOwn_agree {dq1 dq2 : Dfrac} {d1 d2 : Bool} :
    (ditOwn dq1 d1 ∗ ditOwn dq2 d2) ⊢ ⌜d1 = d2⌝ := by
  rw [Entails_unseal, sepConj_toU, ditOwn_toU, ditOwn_toU, pure_toU]
  exact ownDit_agree

/-- Fractional splitting and joining of `ditOwn (.own (q1 + q2)) d`. -/
theorem ditOwn_split_own (q1 q2 : Qp) (d : Bool) :
    ditOwn (.own (q1 + q2)) d = (ditOwn (.own q1) d ∗ ditOwn (.own q2) d) := by
  apply sepProp_eq_of_toU
  rw [ditOwn_toU, sepConj_toU, ditOwn_toU, ditOwn_toU]
  change ownDit (.own (q1.toIris + q2.toIris)) d = _
  exact ownDit_split_own q1.toIris q2.toIris d

/-- Agreement of two co-occurring `memBoundCap` witnesses (`B1 = B2`). -/
theorem memBoundCap_agree {B1 B2 : Nat} :
    (memBoundCap B1 ∗ memBoundCap B2) ⊢ ⌜B1 = B2⌝ := by
  rw [Entails_unseal, sepConj_toU, memBoundCap_toU, memBoundCap_toU, pure_toU]
  refine ownMemCap_agree.trans ?_
  exact Iris.BI.pure_elim' fun h => Iris.BI.pure_intro (Option.some.inj h)

/-- Exclusivity: a finite `memBoundCap B` and `memCreditsUnbounded` cannot co-occur. -/
theorem memBoundCap_unbounded_false (B : Nat) :
    (memBoundCap B ∗ memCreditsUnbounded) ⊢ ⌜False⌝ := by
  rw [Entails_unseal, sepConj_toU, memBoundCap_toU, memCreditsUnbounded_toU, pure_toU]
  exact ownMemCap_unbounded_false B

/-- Zero memory-access credits equal `emp`. -/
theorem memCredits_zero : memCredits 0 = emp := by
  apply sepProp_eq_of_toU
  rw [memCredits_toU, emp_toU]
  exact ownMemCredits_zero

/-- Additive splitting and joining of `memCredits`. -/
theorem memCredits_add (a b : Nat) :
    memCredits (a + b) = (memCredits a ∗ memCredits b) := by
  apply sepProp_eq_of_toU
  rw [memCredits_toU, sepConj_toU, memCredits_toU, memCredits_toU]
  exact ownMemCredits_add a b

/-- Monotonicity of `memCredits` via affine weakening (`a ≤ b`). -/
theorem memCredits_mono {a b : Nat} (h : a ≤ b) :
    memCredits b ⊢ memCredits a := by
  have hb : b = a + (b - a) := by omega
  rw [hb, memCredits_add]
  exact sepConj_elim_left _ _

/-- Persistent `memCreditsUnbounded` mints any finite `memCredits k` while remaining intact. -/
theorem memCreditsUnbounded_split (k : Nat) :
    memCreditsUnbounded = (memCreditsUnbounded ∗ memCredits k) := by
  apply sepProp_eq_of_toU
  rw [memCreditsUnbounded_toU, sepConj_toU, memCreditsUnbounded_toU, memCredits_toU]
  exact ownMemCreditsUnbounded_split k

/-- Mint `memCredits k` from `memCreditsUnbounded`. -/
theorem memCreditsUnbounded_mint (k : Nat) :
    memCreditsUnbounded ⊢ memCredits k := by
  rw [memCreditsUnbounded_split k]
  exact sepConj_elim_right _ _

/-- Zero spent memory-access receipt equals `emp`. -/
theorem memSpent_zero : memSpent 0 = emp := by
  apply sepProp_eq_of_toU
  rw [memSpent_toU, emp_toU]
  exact ownMemSpent_zero

/-- Additive splitting and joining of `memSpent`. -/
theorem memSpent_add (a b : Nat) :
    memSpent (a + b) = (memSpent a ∗ memSpent b) := by
  apply sepProp_eq_of_toU
  rw [memSpent_toU, sepConj_toU, memSpent_toU, memSpent_toU]
  exact ownMemSpent_add a b

/-- Monotonicity of `memSpent` via affine weakening (`a ≤ b`). -/
theorem memSpent_mono {a b : Nat} (h : a ≤ b) :
    memSpent b ⊢ memSpent a := by
  have hb : b = a + (b - a) := by omega
  rw [hb, memSpent_add]
  exact sepConj_elim_left _ _

private opaque ExecAtEff_seal :
    { f : (ProcessOutcome → List Effect → Prop) → BitVec 64 → SepProp //
      f = fun onExit pc => SepProp.ofU (ExecAtEffRaw onExit pc) } :=
  ⟨fun onExit pc => SepProp.ofU (ExecAtEffRaw onExit pc), rfl⟩

/-- Continuation-passing traced operational execution anchor at `pc`. -/
def ExecAtEff (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64) : SepProp :=
  ExecAtEff_seal.1 onExit pc

private theorem ExecAtEff_unseal (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64) :
    ExecAtEff onExit pc = SepProp.ofU (ExecAtEffRaw onExit pc) :=
  congrFun (congrFun ExecAtEff_seal.2 onExit) pc

@[simp] private theorem ExecAtEff_toU (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64) :
    (ExecAtEff onExit pc).toU = ExecAtEffRaw onExit pc := by
  rw [ExecAtEff_unseal, SepProp.toU_ofU]

private opaque ReachesEff_seal :
    { f : (ProcessOutcome → List Effect → Prop) → BitVec 64 → SepProp → (BitVec 64 → SepProp) → Prop //
      f = fun onExit pc P post => (P ∗ (∀ₛ pc', post pc' -∗ ExecAtEff onExit pc')) ⊢ ExecAtEff onExit pc } :=
  ⟨fun onExit pc P post => (P ∗ (∀ₛ pc', post pc' -∗ ExecAtEff onExit pc')) ⊢ ExecAtEff onExit pc, rfl⟩

/-- Continuation-passing traced Hoare judgment over `SepProp` and orthogonal effect channels. -/
def ReachesEff (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64)
    (P : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  ReachesEff_seal.1 onExit pc P post

private theorem ReachesEff_unseal (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64)
    (P : SepProp) (post : BitVec 64 → SepProp) :
    ReachesEff onExit pc P post =
      ((P ∗ (∀ₛ pc', post pc' -∗ ExecAtEff onExit pc')) ⊢ ExecAtEff onExit pc) :=
  congrFun (congrFun (congrFun (congrFun ReachesEff_seal.2 onExit) pc) P) post

private opaque EffStep_seal :
    { f : (List Effect → Prop) → (Bool → Prop) → (Bool → Bool) → SepProp → SepProp → Prop //
      f = fun Pdelta Pdit ditNext Rpre Rpost =>
        ∃ fPre fPost : EffFrag,
          (Rpre ⊢ SepProp.ofU (ownEffFrag fPre)) ∧
          (SepProp.ofU (ownEffFrag fPost) ⊢ Rpost) ∧
          EffFragStep Pdelta Pdit ditNext fPre fPost } :=
  ⟨fun Pdelta Pdit ditNext Rpre Rpost =>
    ∃ fPre fPost : EffFrag,
      (Rpre ⊢ SepProp.ofU (ownEffFrag fPre)) ∧
      (SepProp.ofU (ownEffFrag fPost) ⊢ Rpost) ∧
      EffFragStep Pdelta Pdit ditNext fPre fPost, rfl⟩

/-- Sealed single-step effect-channel transition specification connecting pre-step effect
    resources `Rpre` to post-step resources `Rpost` whenever the step emits a `delta` satisfying
    `Pdelta`, starts with `Pdit s.dit`, and updates `PSTATE.DIT` by `ditNext`. -/
def EffStep (Pdelta : List Effect → Prop) (Pdit : Bool → Prop) (ditNext : Bool → Bool)
    (Rpre Rpost : SepProp) : Prop :=
  EffStep_seal.1 Pdelta Pdit ditNext Rpre Rpost

private theorem EffStep_unseal (Pdelta : List Effect → Prop) (Pdit : Bool → Prop)
    (ditNext : Bool → Bool) (Rpre Rpost : SepProp) :
    EffStep Pdelta Pdit ditNext Rpre Rpost =
      ∃ fPre fPost : EffFrag,
        (Rpre ⊢ SepProp.ofU (ownEffFrag fPre)) ∧
        (SepProp.ofU (ownEffFrag fPost) ⊢ Rpost) ∧
        EffFragStep Pdelta Pdit ditNext fPre fPost :=
  congrFun (congrFun (congrFun (congrFun (congrFun EffStep_seal.2 Pdelta) Pdit) ditNext) Rpre) Rpost

private opaque EffExitObs_seal :
    { f : SepProp → (List Effect → Prop) → Prop //
      f = fun Robs Pobs =>
        ∃ fObs : EffFrag,
          (Robs ⊢ SepProp.ofU (ownEffFrag fObs)) ∧
          EffExitObsRaw fObs Pobs } :=
  ⟨fun Robs Pobs =>
    ∃ fObs : EffFrag,
      (Robs ⊢ SepProp.ofU (ownEffFrag fObs)) ∧
      EffExitObsRaw fObs Pobs, rfl⟩

/-- Sealed exit-time effect observation extracting a pure predicate `Pobs eff` about the
    pre-exit accumulated effect trace from effect resources `Robs`. -/
def EffExitObs (Robs : SepProp) (Pobs : List Effect → Prop) : Prop :=
  EffExitObs_seal.1 Robs Pobs

private theorem EffExitObs_unseal (Robs : SepProp) (Pobs : List Effect → Prop) :
    EffExitObs Robs Pobs =
      ∃ fObs : EffFrag,
        (Robs ⊢ SepProp.ofU (ownEffFrag fObs)) ∧
        EffExitObsRaw fObs Pobs :=
  congrFun (congrFun EffExitObs_seal.2 Robs) Pobs

local macro "unseal_eff" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU,
    sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU,
    Dfrac.toIris_full, Dfrac.toIris_discarded, ownFragSep_toU, regsOwn_toU, tpidrOwn_toU,
    ptsTo_toU, ptsToUninit_toU, codeAt_toU, stdinStream_toU, stdoutStream_toU, stderrStream_toU,
    fsEntries_toU, fullStateWorldAt_toU, fullStateWorld_toU,
    effectsOwn_toU, effectsIgnored_toU, ctTraceOwn_toU, ctTraceIgnored_toU,
    syscallTraceOwn_toU, syscallTraceIgnored_toU, ditOwn_toU,
    memBoundCap_toU, memCredits_toU, memCreditsUnbounded_toU, memSpent_toU,
    ExecAtEff_toU, ReachesEff_unseal] at *)

private theorem ownEffFrag_decompose_6
    (r : TrackSlot (List Effect)) (c : TrackSlot (List Effect))
    (s : TrackSlot (List SyscallEvent))
    (d : Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool)))
    (mc : MemCredit) (ms : NatAdd) :
    ownEffFrag { eff := r, ct := c, sysc := s, dit := d, memCred := mc, memSpent := ms } =
      Iris.BI.BIBase.sep (ownEffFrag { eff := r })
        (Iris.BI.BIBase.sep (ownEffFrag { ct := c })
          (Iris.BI.BIBase.sep (ownEffFrag { sysc := s })
            (Iris.BI.BIBase.sep (ownEffFrag { dit := d })
              (Iris.BI.BIBase.sep (ownEffFrag { memCred := mc })
                (ownEffFrag { memSpent := ms }))))) := by
  have heq :
      ({ eff := r, ct := c, sysc := s, dit := d, memCred := mc, memSpent := ms } : EffFrag) =
        ({ eff := r } : EffFrag) •
        (({ ct := c } : EffFrag) •
        (({ sysc := s } : EffFrag) •
        (({ dit := d } : EffFrag) •
        (({ memCred := mc } : EffFrag) •
         ({ memSpent := ms } : EffFrag))))) := by
    apply EffFrag.ext
    · cases r <;> rfl
    · cases c <;> rfl
    · cases s <;> rfl
    · cases d <;> rfl
    · rfl
    · cases mc with
      | finite n =>
        change MemCredit.finite n = MemCredit.finite (0 + (0 + (0 + (0 + (n + 0)))))
        exact congrArg MemCredit.finite (by omega)
      | unbounded => rfl
    · apply NatAdd.ext; change ms.val = 0 + (0 + (0 + (0 + (0 + ms.val)))); omega
  rw [heq]
  simp only [ownEffFrag_op]

namespace EffStep

/-- Consequence rule for `EffStep`: strengthen precondition, weaken postcondition, weaken `Pdelta`,
    and strengthen `Pdit`. -/
theorem conseq {Pdelta1 Pdelta2 : List Effect → Prop} {Pdit1 Pdit2 : Bool → Prop}
    {ditNext : Bool → Bool} {Rpre1 Rpre2 Rpost1 Rpost2 : SepProp}
    (hpre : Rpre2 ⊢ Rpre1) (hpost : Rpost1 ⊢ Rpost2)
    (hpd : ∀ d, Pdelta2 d → Pdelta1 d) (hdit : ∀ d, Pdit1 d → Pdit2 d)
    (h : EffStep Pdelta1 Pdit1 ditNext Rpre1 Rpost1) :
    EffStep Pdelta2 Pdit2 ditNext Rpre2 Rpost2 := by
  rw [EffStep_unseal] at h ⊢
  rcases h with ⟨fPre, fPost, h1, h2, hstep⟩
  exact ⟨fPre, fPost, Entails.trans hpre h1, Entails.trans h2 hpost,
    { dit_ok := fun a hrel => hdit a.dit (hstep.dit_ok a hrel)
      upd := fun eff delta d cap bf hp hrel => hstep.upd eff delta d cap bf (hpd delta hp) hrel }⟩

/-- Raw-trace channel mode for `EffStep.ofChannels`. -/
inductive RawMode (Pdelta : List Effect → Prop) : SepProp → SepProp → Prop where
  | own (eff0 d0 : List Effect) (heq : ∀ d, Pdelta d → d = d0) :
      RawMode Pdelta (effectsOwn eff0) (effectsOwn (eff0 ++ d0))
  | ignored : RawMode Pdelta effectsIgnored effectsIgnored

/-- Constant-time trace channel mode for `EffStep.ofChannels`. -/
inductive CtMode (Pdelta : List Effect → Prop) : SepProp → SepProp → Prop where
  | own (ct0 ctD : List Effect) (hct : ∀ d, Pdelta d → ctTrace? d = some ctD) :
      CtMode Pdelta (ctTraceOwn ct0) (ctTraceOwn (ct0 ++ ctD))
  | ignored : CtMode Pdelta ctTraceIgnored ctTraceIgnored

/-- Syscall-trace channel mode for `EffStep.ofChannels`. -/
inductive SyscMode (Pdelta : List Effect → Prop) : SepProp → SepProp → Prop where
  | own (st0 stD : List SyscallEvent) (hsy : ∀ d, Pdelta d → syscallTrace d = stD) :
      SyscMode Pdelta (syscallTraceOwn st0) (syscallTraceOwn (st0 ++ stD))
  | ignored : SyscMode Pdelta syscallTraceIgnored syscallTraceIgnored
  | unchanged (hnil : ∀ d, Pdelta d → syscallTrace d = []) :
      SyscMode Pdelta emp emp

/-- Memory-access credit/spent channel mode for `EffStep.ofChannels`. -/
inductive MemMode (Pdelta : List Effect → Prop) : SepProp → SepProp → Prop where
  | spend (k : Nat) (hk : ∀ d, Pdelta d → memAccessBytes d = k) :
      MemMode Pdelta (memCredits k) (memSpent k)
  | spendLe (k : Nat) (hle : ∀ d, Pdelta d → memAccessBytes d ≤ k) :
      MemMode Pdelta (memCredits k) emp
  | unbounded : MemMode Pdelta memCreditsUnbounded memCreditsUnbounded
  | zero (hz : ∀ d, Pdelta d → memAccessBytes d = 0) :
      MemMode Pdelta emp emp

/-- `PSTATE.DIT` channel mode for `EffStep.ofChannels`. -/
inductive DitMode : (Bool → Prop) → (Bool → Bool) → SepProp → SepProp → Prop where
  | any : DitMode (fun _ => True) id emp emp
  | read (dq : Dfrac) (d : Bool) : DitMode (fun dit => dit = d) id (ditOwn dq d) (ditOwn dq d)
  | write (oldDit newDit : Bool) :
      DitMode (fun dit => dit = oldDit) (fun _ => newDit)
        (ditOwn .full oldDit) (ditOwn .full newDit)

/-- General orthogonal 5-channel `EffStep` constructor combining any raw, CT, syscall, memory,
    and `PSTATE.DIT` channel modes. -/
theorem ofChannels {Pdelta : List Effect → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {Rr1 Rr2 Rc1 Rc2 Rs1 Rs2 Rd1 Rd2 Rm1 Rm2 : SepProp}
    (hr : RawMode Pdelta Rr1 Rr2)
    (hc : CtMode Pdelta Rc1 Rc2)
    (hs : SyscMode Pdelta Rs1 Rs2)
    (hd : DitMode Pdit ditNext Rd1 Rd2)
    (hm : MemMode Pdelta Rm1 Rm2) :
    EffStep Pdelta Pdit ditNext
      (Rr1 ∗ Rc1 ∗ Rs1 ∗ Rd1 ∗ Rm1)
      (Rr2 ∗ Rc2 ∗ Rs2 ∗ Rd2 ∗ Rm2) := by
  have hr' : ∃ r1 r2 : TrackSlot (List Effect),
      (Rr1 ⊢ SepProp.ofU (ownEffFrag { eff := r1 })) ∧
      (SepProp.ofU (ownEffFrag { eff := r2 }) ⊢ Rr2) ∧
      RawSlotSpec Pdelta r1 r2 := by
    cases hr with
    | own eff0 d0 heq =>
      exact ⟨.own eff0, .own (eff0 ++ d0),
        by unseal_eff; exact .rfl, by unseal_eff; exact .rfl, .own eff0 d0 heq⟩
    | ignored =>
      exact ⟨.ignored, .ignored,
        by unseal_eff; exact .rfl, by unseal_eff; exact .rfl, .ignored⟩
  have hc' : ∃ c1 c2 : TrackSlot (List Effect),
      (Rc1 ⊢ SepProp.ofU (ownEffFrag { ct := c1 })) ∧
      (SepProp.ofU (ownEffFrag { ct := c2 }) ⊢ Rc2) ∧
      CtSlotSpec Pdelta c1 c2 := by
    cases hc with
    | own ct0 ctD hct =>
      exact ⟨.own ct0, .own (ct0 ++ ctD),
        by unseal_eff; exact .rfl, by unseal_eff; exact .rfl, .own ct0 ctD hct⟩
    | ignored =>
      exact ⟨.ignored, .ignored,
        by unseal_eff; exact .rfl, by unseal_eff; exact .rfl, .ignored⟩
  have hs' : ∃ s1 s2 : TrackSlot (List SyscallEvent),
      (Rs1 ⊢ SepProp.ofU (ownEffFrag { sysc := s1 })) ∧
      (SepProp.ofU (ownEffFrag { sysc := s2 }) ⊢ Rs2) ∧
      SyscSlotSpec Pdelta s1 s2 := by
    cases hs with
    | own st0 stD hsy =>
      exact ⟨.own st0, .own (st0 ++ stD),
        by unseal_eff; exact .rfl, by unseal_eff; exact .rfl, .own st0 stD hsy⟩
    | ignored =>
      exact ⟨.ignored, .ignored,
        by unseal_eff; exact .rfl, by unseal_eff; exact .rfl, .ignored⟩
    | unchanged hnil =>
      exact ⟨.none, .none,
        by unseal_eff; rw [ownEffFrag_unit],
        by unseal_eff; rw [ownEffFrag_unit], .unchanged hnil⟩
  have hd' : ∃ d1 d2 : Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool)),
      (Rd1 ⊢ SepProp.ofU (ownEffFrag { dit := d1 })) ∧
      (SepProp.ofU (ownEffFrag { dit := d2 }) ⊢ Rd2) ∧
      DitSlotSpec Pdit ditNext d1 d2 := by
    cases hd with
    | any =>
      exact ⟨none, none,
        by unseal_eff; rw [ownEffFrag_unit],
        by unseal_eff; rw [ownEffFrag_unit], .any⟩
    | read dq d =>
      exact ⟨some (dq.toIris, Iris.toAgree ⟨d⟩), some (dq.toIris, Iris.toAgree ⟨d⟩),
        by unseal_eff; exact .rfl, by unseal_eff; exact .rfl, .read dq.toIris d⟩
    | write oldDit newDit =>
      exact ⟨some (.own 1, Iris.toAgree ⟨oldDit⟩), some (.own 1, Iris.toAgree ⟨newDit⟩),
        by unseal_eff; exact .rfl, by unseal_eff; exact .rfl, .write oldDit newDit⟩
  have hm' : ∃ mc1 mc2 : MemCredit, ∃ ms1 ms2 : NatAdd,
      (Rm1 ⊢ SepProp.ofU (Iris.BI.BIBase.sep (ownEffFrag { memCred := mc1 }) (ownEffFrag { memSpent := ms1 }))) ∧
      (SepProp.ofU (Iris.BI.BIBase.sep (ownEffFrag { memCred := mc2 }) (ownEffFrag { memSpent := ms2 })) ⊢ Rm2) ∧
      MemSlotSpec Pdelta mc1 ms1 mc2 ms2 := by
    cases hm with
    | spend k hk =>
      refine ⟨.finite k, .finite 0, ⟨0⟩, ⟨k⟩, ?_, ?_, .spend k hk⟩
      · unseal_eff; rw [ownEffFrag_unit]; exact Iris.BI.sep_emp.mpr
      · unseal_eff; rw [ownEffFrag_unit]; exact Iris.BI.emp_sep.mp
    | spendLe k hle =>
      refine ⟨.finite k, .finite 0, ⟨0⟩, ⟨0⟩, ?_, ?_, .spendLe k hle⟩
      · unseal_eff; rw [ownEffFrag_unit]; exact Iris.BI.sep_emp.mpr
      · unseal_eff; rw [ownEffFrag_unit]; exact Iris.BI.emp_sep.mp
    | unbounded =>
      refine ⟨.unbounded, .unbounded, ⟨0⟩, ⟨0⟩, ?_, ?_, .unbounded⟩
      · unseal_eff; rw [ownEffFrag_unit]; exact Iris.BI.sep_emp.mpr
      · unseal_eff; rw [ownEffFrag_unit]; exact Iris.BI.sep_emp.mp
    | zero hz =>
      refine ⟨.finite 0, .finite 0, ⟨0⟩, ⟨0⟩, ?_, ?_, .zero hz⟩
      · unseal_eff; rw [ownEffFrag_unit]; exact Iris.BI.sep_emp.mpr
      · unseal_eff; rw [ownEffFrag_unit]; exact Iris.BI.sep_emp.mp
  rcases hr' with ⟨r1, r2, hr1, hr2, hrs⟩
  rcases hc' with ⟨c1, c2, hc1, hc2, hcs⟩
  rcases hs' with ⟨s1, s2, hs1, hs2, hss⟩
  rcases hd' with ⟨d1, d2, hd1, hd2, hds⟩
  rcases hm' with ⟨mc1, mc2, ms1, ms2, hm1, hm2, hms⟩
  rw [EffStep_unseal]
  refine ⟨{ eff := r1, ct := c1, sysc := s1, dit := d1, memCred := mc1, memSpent := ms1 },
    { eff := r2, ct := c2, sysc := s2, dit := d2, memCred := mc2, memSpent := ms2 },
    ?_, ?_, EffFragStep.of_channels hrs hcs hss hms hds⟩
  · unseal_eff
    rw [ownEffFrag_decompose_6]
    exact Iris.BI.sep_mono hr1 (Iris.BI.sep_mono hc1 (Iris.BI.sep_mono hs1 (Iris.BI.sep_mono hd1 hm1)))
  · unseal_eff
    rw [ownEffFrag_decompose_6]
    exact Iris.BI.sep_mono hr2 (Iris.BI.sep_mono hc2 (Iris.BI.sep_mono hs2 (Iris.BI.sep_mono hd2 hm2)))

/-- Constant-time + exact memory-credit spending step for non-syscall instructions. -/
theorem ct_spend {Pdelta : List Effect → Prop} {ct0 ctD : List Effect} {dq : Dfrac} {dit : Bool}
    {k : Nat}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD)
    (hsy : ∀ d, Pdelta d → syscallTrace d = [])
    (hmem : ∀ d, Pdelta d → memAccessBytes d = k) :
    EffStep Pdelta (fun d => d = dit) id
      (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq dit ∗ memCredits k)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ ctD) ∗ ditOwn dq dit ∗ memSpent k) := by
  refine conseq (by simp only [emp_sepConj]; exact Entails.rfl)
    (by simp only [emp_sepConj]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored (.own ct0 ctD hct) (.unchanged hsy) (.read dq dit) (.spend k hmem))

/-- Zero-byte constant-time step for non-syscall pure/branch instructions (zero memory credits). -/
theorem ct_zero {Pdelta : List Effect → Prop} {ct0 ctD : List Effect} {dq : Dfrac} {dit : Bool}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD)
    (hsy : ∀ d, Pdelta d → syscallTrace d = [])
    (hmem : ∀ d, Pdelta d → memAccessBytes d = 0) :
    EffStep Pdelta (fun d => d = dit) id
      (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq dit)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ ctD) ∗ ditOwn dq dit) := by
  refine conseq (by simp only [emp_sepConj, sepConj_emp]; exact Entails.rfl)
    (by simp only [emp_sepConj, sepConj_emp]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored (.own ct0 ctD hct) (.unchanged hsy) (.read dq dit) (.zero hmem))

/-- Unbounded constant-time step for non-syscall instructions (no byte counting). -/
theorem ct_unbounded {Pdelta : List Effect → Prop} {ct0 ctD : List Effect} {dq : Dfrac} {dit : Bool}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD)
    (hsy : ∀ d, Pdelta d → syscallTrace d = []) :
    EffStep Pdelta (fun d => d = dit) id
      (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq dit ∗ memCreditsUnbounded)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ ctD) ∗ ditOwn dq dit ∗ memCreditsUnbounded) := by
  refine conseq (by simp only [emp_sepConj]; exact Entails.rfl)
    (by simp only [emp_sepConj]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored (.own ct0 ctD hct) (.unchanged hsy) (.read dq dit) .unbounded)

/-- Constant-time + exact memory-credit spending step for `SVC #0` (with ignored syscall channel). -/
theorem ct_svc_spend {Pdelta : List Effect → Prop} {ct0 ctD : List Effect} {k : Nat}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD)
    (hmem : ∀ d, Pdelta d → memAccessBytes d = k) :
    EffStep Pdelta (fun _ => True) id
      (effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗ memCredits k)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ ctD) ∗ syscallTraceIgnored ∗ memSpent k) := by
  refine conseq (by simp only [emp_sepConj]; exact Entails.rfl)
    (by simp only [emp_sepConj]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored (.own ct0 ctD hct) .ignored .any (.spend k hmem))

/-- Constant-time + unbounded memory step for `SVC #0` (with ignored syscall channel). -/
theorem ct_svc_unbounded {Pdelta : List Effect → Prop} {ct0 ctD : List Effect}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD) :
    EffStep Pdelta (fun _ => True) id
      (effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗ memCreditsUnbounded)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ ctD) ∗ syscallTraceIgnored ∗ memCreditsUnbounded) := by
  refine conseq (by simp only [emp_sepConj]; exact Entails.rfl)
    (by simp only [emp_sepConj]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored (.own ct0 ctD hct) .ignored .any .unbounded)

/-- Memory-access-only spending step for non-syscall instructions (no `ditOwn`, no CT/raw/syscall). -/
theorem mem_spend {Pdelta : List Effect → Prop} {k : Nat}
    (hsy : ∀ d, Pdelta d → syscallTrace d = [])
    (hmem : ∀ d, Pdelta d → memAccessBytes d = k) :
    EffStep Pdelta (fun _ => True) id
      (effectsIgnored ∗ ctTraceIgnored ∗ memCredits k)
      (effectsIgnored ∗ ctTraceIgnored ∗ memSpent k) := by
  refine conseq (by simp only [emp_sepConj]; exact Entails.rfl)
    (by simp only [emp_sepConj]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored .ignored (.unchanged hsy) .any (.spend k hmem))

/-- Memory-access-only zero-byte step for non-syscall instructions (no `ditOwn`, no credits). -/
theorem mem_zero {Pdelta : List Effect → Prop}
    (hsy : ∀ d, Pdelta d → syscallTrace d = [])
    (hmem : ∀ d, Pdelta d → memAccessBytes d = 0) :
    EffStep Pdelta (fun _ => True) id
      (effectsIgnored ∗ ctTraceIgnored)
      (effectsIgnored ∗ ctTraceIgnored) := by
  refine conseq (by simp only [sepConj_emp]; exact Entails.rfl)
    (by simp only [sepConj_emp]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored .ignored (.unchanged hsy) .any (.zero hmem))

/-- Memory-access-only spending step for `SVC #0` (with ignored syscall channel). -/
theorem mem_svc_spend {Pdelta : List Effect → Prop} {k : Nat}
    (hmem : ∀ d, Pdelta d → memAccessBytes d = k) :
    EffStep Pdelta (fun _ => True) id
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCredits k)
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memSpent k) := by
  refine conseq (by simp only [emp_sepConj]; exact Entails.rfl)
    (by simp only [emp_sepConj]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored .ignored .ignored .any (.spend k hmem))

/-- Syscall-equivalence step for non-syscall instructions (`syscallTraceOwn` frames unchanged,
    zero `ditOwn` needed). -/
theorem sysc_unchanged {Pdelta : List Effect → Prop}
    (hsy : ∀ d, Pdelta d → syscallTrace d = []) :
    EffStep Pdelta (fun _ => True) id
      (effectsIgnored ∗ ctTraceIgnored ∗ memCreditsUnbounded)
      (effectsIgnored ∗ ctTraceIgnored ∗ memCreditsUnbounded) := by
  refine conseq (by simp only [emp_sepConj]; exact Entails.rfl)
    (by simp only [emp_sepConj]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored .ignored (.unchanged hsy) .any .unbounded)

/-- Syscall-equivalence step for `SVC #0` appending `stD` to `syscallTraceOwn st0`. -/
theorem sysc_svc {Pdelta : List Effect → Prop} {st0 stD : List SyscallEvent}
    (hsy : ∀ d, Pdelta d → syscallTrace d = stD) :
    EffStep Pdelta (fun _ => True) id
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceOwn st0 ∗ memCreditsUnbounded)
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceOwn (st0 ++ stD) ∗ memCreditsUnbounded) := by
  refine conseq (by simp only [emp_sepConj]; exact Entails.rfl)
    (by simp only [emp_sepConj]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored .ignored (.own st0 stD hsy) .any .unbounded)

/-- `MSR DIT, #imm` step updating `ditOwn .full oldDit` to `ditOwn .full newDit` in CT mode
    (zero memory bytes, unchanged syscall trace). -/
theorem dit_write_ct {Pdelta : List Effect → Prop} {ct0 ctD : List Effect} {oldDit newDit : Bool}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD)
    (hsy : ∀ d, Pdelta d → syscallTrace d = [])
    (hmem : ∀ d, Pdelta d → memAccessBytes d = 0) :
    EffStep Pdelta (fun d => d = oldDit) (fun _ => newDit)
      (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .full oldDit)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ ctD) ∗ ditOwn .full newDit) := by
  refine conseq (by simp only [emp_sepConj, sepConj_emp]; exact Entails.rfl)
    (by simp only [emp_sepConj, sepConj_emp]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored (.own ct0 ctD hct) (.unchanged hsy) (.write oldDit newDit) (.zero hmem))

/-- `MSR DIT, #imm` step updating `ditOwn .full oldDit` to `ditOwn .full newDit` when CT/raw
    channels are ignored. -/
theorem dit_write_ignored {Pdelta : List Effect → Prop} {oldDit newDit : Bool}
    (hsy : ∀ d, Pdelta d → syscallTrace d = [])
    (hmem : ∀ d, Pdelta d → memAccessBytes d = 0) :
    EffStep Pdelta (fun d => d = oldDit) (fun _ => newDit)
      (effectsIgnored ∗ ctTraceIgnored ∗ ditOwn .full oldDit)
      (effectsIgnored ∗ ctTraceIgnored ∗ ditOwn .full newDit) := by
  refine conseq (by simp only [emp_sepConj, sepConj_emp]; exact Entails.rfl)
    (by simp only [emp_sepConj, sepConj_emp]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored .ignored (.unchanged hsy) (.write oldDit newDit) (.zero hmem))

end EffStep

namespace EffExitObs

theorem emp : EffExitObs AtomSep.emp (fun _ => True) := by
  rw [EffExitObs_unseal]
  exact ⟨{}, by unseal_eff; rw [ownEffFrag_unit], EffExitObsRaw.emp⟩

theorem raw (eff : List Effect) : EffExitObs (effectsOwn eff) (fun e => e = eff) := by
  rw [EffExitObs_unseal]
  exact ⟨{ eff := .own eff }, by unseal_eff; exact .rfl, EffExitObsRaw.raw eff⟩

theorem ct (ct : List Effect) : EffExitObs (ctTraceOwn ct) (fun e => ctTrace? e = some ct) := by
  rw [EffExitObs_unseal]
  exact ⟨{ ct := .own ct }, by unseal_eff; exact .rfl, EffExitObsRaw.ct ct⟩

theorem sysc (st : List SyscallEvent) :
    EffExitObs (syscallTraceOwn st) (fun e => syscallTrace e = st) := by
  rw [EffExitObs_unseal]
  exact ⟨{ sysc := .own st }, by unseal_eff; exact .rfl, EffExitObsRaw.sysc st⟩

theorem memBound (B : Nat) : EffExitObs (memBoundCap B) (fun e => memAccessBytes e ≤ B) := by
  rw [EffExitObs_unseal]
  exact ⟨{ memCap := some (Iris.toAgree ⟨some B⟩) },
    by unseal_eff; exact .rfl, EffExitObsRaw.memBound B⟩

theorem memBoundCredits (B r : Nat) :
    EffExitObs (memBoundCap B ∗ memCredits r) (fun e => memAccessBytes e + r ≤ B) := by
  rw [EffExitObs_unseal]
  refine ⟨{ memCap := some (Iris.toAgree ⟨some B⟩), memCred := .finite r }, ?_,
    EffExitObsRaw.memBoundCredits B r⟩
  have heq : ({ memCap := some (Iris.toAgree ⟨some B⟩), memCred := .finite r } : EffFrag) =
      ({ memCap := some (Iris.toAgree ⟨some B⟩) } : EffFrag) • ({ memCred := .finite r } : EffFrag) := by
    apply EffFrag.ext
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change MemCredit.finite r = MemCredit.finite (0 + r)
      exact congrArg MemCredit.finite (Nat.zero_add r).symm
    · rfl
  unseal_eff
  rw [heq, ownEffFrag_op]
  exact .rfl

theorem memSpent (k : Nat) : EffExitObs (AtomSep.memSpent k) (fun e => k ≤ memAccessBytes e) := by
  rw [EffExitObs_unseal]
  exact ⟨{ memSpent := ⟨k⟩ }, by unseal_eff; exact .rfl, EffExitObsRaw.memSpent k⟩

theorem sep {R1 R2 : SepProp} {P1 P2 : List Effect → Prop}
    (h1 : EffExitObs R1 P1) (h2 : EffExitObs R2 P2) :
    EffExitObs (R1 ∗ R2) (fun e => P1 e ∧ P2 e) := by
  rw [EffExitObs_unseal] at h1 h2 ⊢
  rcases h1 with ⟨f1, hf1, ho1⟩
  rcases h2 with ⟨f2, hf2, ho2⟩
  refine ⟨f1 • f2, ?_, ho1.sep ho2⟩
  unseal_eff
  rw [ownEffFrag_op]
  exact Iris.BI.sep_mono hf1 hf2

theorem conseq {R1 R2 : SepProp} {P1 P2 : List Effect → Prop}
    (hR : R2 ⊢ R1) (hP : ∀ e, P1 e → P2 e) (h : EffExitObs R1 P1) :
    EffExitObs R2 P2 := by
  rw [EffExitObs_unseal] at h ⊢
  rcases h with ⟨f, hf, ho⟩
  exact ⟨f, Entails.trans hR hf, ⟨fun e d cap hr => hP e (ho.extract e d cap hr)⟩⟩

/-- Exact memory-access byte count observation: `memBoundCap B ∗ memSpent B` implies
    `memAccessBytes eff = B`. -/
theorem memExact (B : Nat) :
    EffExitObs (memBoundCap B ∗ AtomSep.memSpent B) (fun e => memAccessBytes e = B) :=
  conseq Entails.rfl (fun _ ⟨hle, hge⟩ => by omega) ((memBound B).sep (memSpent B))

end EffExitObs

private theorem cont_spec_at_eff {onExit : ProcessOutcome → List Effect → Prop}
    {nextPc : BitVec 64} {Q : SepProp} :
    (∀ₛ pc', (⌜pc' = nextPc⌝ ∗ Q) -∗ ExecAtEff onExit pc') ⊢ (Q -∗ ExecAtEff onExit nextPc) := by
  refine Entails.trans (sepForall_elim _ nextPc) ?_
  apply sepImp_intro
  refine Entails.trans
    (sepConj_mono_right _ (pure_sepConj_intro_left (φ := nextPc = nextPc) rfl Entails.rfl))
    (sepImp_elim Entails.rfl)

namespace ExecAtEff

theorem bupd {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64} :
    (|==> ExecAtEff onExit pc) ⊢ ExecAtEff onExit pc := by
  unseal_eff
  exact bupd_execAtEffRaw

theorem bupd_left {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P Q : SepProp} (hupd : P ⊢ |==> Q) (hexec : Q ⊢ ExecAtEff onExit pc) :
    P ⊢ ExecAtEff onExit pc :=
  Entails.trans hupd (Entails.trans (bupd_mono hexec) bupd)

theorem mono {onExit1 onExit2 : ProcessOutcome → List Effect → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr) (pc : BitVec 64) :
    ExecAtEff onExit1 pc ⊢ ExecAtEff onExit2 pc := by
  unseal_eff
  exact execAtEffRaw_mono himp pc

theorem pure_left {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {φ : Prop} {P : SepProp} (h : φ → (P ⊢ ExecAtEff onExit pc)) :
    (⌜φ⌝ ∗ P) ⊢ ExecAtEff onExit pc :=
  pure_sepConj_elim_left h

theorem exists_left {α : Sort _} {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {Φ : α → SepProp} (h : ∀ x, Φ x ⊢ ExecAtEff onExit pc) :
    (∃ₛ x, Φ x) ⊢ ExecAtEff onExit pc :=
  sepExists_elim h

theorem frame_drop {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} (R : SepProp) (h : P ⊢ ExecAtEff onExit pc) :
    (P ∗ R) ⊢ ExecAtEff onExit pc :=
  Entails.trans (sepConj_elim_left P R) h

/-- General traced `SYS_exit` (`93`) and `SYS_exit_group` (`94`) using any `EffExitObs Robs Pobs`,
    appending `[.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit rb.x0)]` to the final effect trace. -/
theorem step_sys_exit_obs {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {Robs : SepProp} {Pobs : List Effect → Prop}
    {outBytes errBytes : List (BitVec 8)} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hobs : EffExitObs Robs Pobs)
    (hexit : ∀ eff (fs : FsState), Pobs eff → fs.entries = entries →
      onExit { exitCode := rb.x0, signal := none, stdout := outBytes, stderr := errBytes, fs := fs }
        (eff ++ [.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit rb.x0)])) :
    (codeAt pc (leBytes32 svc0InstrWord) ∗
     Robs ∗
     regsOwn rb ∗
     stdoutStream outBytes ∗
     stderrStream errBytes ∗
     fsEntries dq entries) ⊢ ExecAtEff onExit pc := by
  rw [EffExitObs_unseal] at hobs
  rcases hobs with ⟨fObs, hfObs, hraw⟩
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hfObs)) ?_
  unseal_eff
  exact AtomSep.step_sys_exit_eff_obs halign hnr hraw (fun fs eff hfs hp => hexit eff fs hp hfs)

/-- Backward-compatible traced `SYS_exit`/`SYS_exit_group` directly over `effectsOwn eff`. -/
theorem step_sys_exit {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {eff : List Effect}
    {outBytes errBytes : List (BitVec 8)} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := rb.x0, signal := none, stdout := outBytes, stderr := errBytes, fs := fs }
        (eff ++ [.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit rb.x0)])) :
    (codeAt pc (leBytes32 svc0InstrWord) ∗
     effectsOwn eff ∗
     regsOwn rb ∗
     stdoutStream outBytes ∗
     stderrStream errBytes ∗
     fsEntries dq entries) ⊢ ExecAtEff onExit pc :=
  step_sys_exit_obs halign hnr (EffExitObs.raw eff) (fun _ fs heq hfs => heq ▸ hexit fs hfs)

end ExecAtEff

namespace ReachesEff

theorem iff_execAtEff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} :
    ReachesEff onExit pc P post ↔
      ((P ∗ (∀ₛ pc', post pc' -∗ ExecAtEff onExit pc')) ⊢ ExecAtEff onExit pc) := by
  rw [ReachesEff_unseal]

theorem of_exec {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : P ⊢ ExecAtEff onExit pc) : ReachesEff onExit pc P post := by
  rw [ReachesEff_unseal]
  exact ExecAtEff.frame_drop _ h

theorem to_exec {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (hr : ReachesEff onExit pc P post)
    (hcont : ∀ pc', post pc' ⊢ ExecAtEff onExit pc') :
    P ⊢ ExecAtEff onExit pc := by
  rw [ReachesEff_unseal] at hr
  refine Entails.trans ?_ hr
  rw (occs := [1]) [← sepConj_emp P]
  refine sepConj_mono_right P ?_
  refine sepForall_intro fun pc' => sepImp_intro ?_
  exact Entails.trans (sepConj_elim_right emp (post pc')) (hcont pc')

theorem refl {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64} {P : SepProp} :
    ReachesEff onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ P) := by
  rw [ReachesEff_unseal]
  refine Entails.trans (sepConj_mono_right P (sepForall_elim _ pc)) ?_
  rw [sepConj_comm P _]
  refine Entails.trans
    (sepConj_mono_right _ (pure_sepConj_intro_left (φ := pc = pc) rfl Entails.rfl))
    (sepImp_elim Entails.rfl)

theorem conseq {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post post' : BitVec 64 → SepProp}
    (hpre : P' ⊢ P)
    (hr : ReachesEff onExit pc P post)
    (hpost : ∀ pc', post pc' ⊢ post' pc') :
    ReachesEff onExit pc P' post' := by
  rw [ReachesEff_unseal] at hr ⊢
  refine Entails.trans (sepConj_mono hpre ?_) hr
  refine sepForall_intro fun pc' => sepImp_intro ?_
  refine Entails.trans (sepConj_mono (sepForall_elim _ pc') (hpost pc')) ?_
  exact sepImp_elim Entails.rfl

theorem frame {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (R : SepProp)
    (hr : ReachesEff onExit pc P post) :
    ReachesEff onExit pc (P ∗ R) (fun pc' => post pc' ∗ R) := by
  rw [ReachesEff_unseal] at hr ⊢
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right P ?_) hr
  refine sepForall_intro fun pc' => sepImp_intro ?_
  have h1 :
      ((R ∗ (∀ₛ pc', (post pc' ∗ R) -∗ ExecAtEff onExit pc')) ∗ post pc') ⊢
      (((∀ₛ pc', (post pc' ∗ R) -∗ ExecAtEff onExit pc')) ∗ (post pc' ∗ R)) := by
    rw [sepConj_comm R _, sepConj_assoc, sepConj_comm R (post pc')]
    exact Entails.rfl
  exact Entails.trans h1
    (Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc')) (sepImp_elim Entails.rfl))

theorem frame_l {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (R : SepProp)
    (hr : ReachesEff onExit pc P post) :
    ReachesEff onExit pc (R ∗ P) (fun pc' => R ∗ post pc') := by
  refine conseq (by rw [sepConj_comm]; exact Entails.rfl) (frame R hr)
    (fun pc' => by rw [sepConj_comm]; exact Entails.rfl)

theorem bind {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {mid post : BitVec 64 → SepProp}
    (h1 : ReachesEff onExit pc P mid)
    (h2 : ∀ pc', ReachesEff onExit pc' (mid pc') post) :
    ReachesEff onExit pc P post := by
  rw [ReachesEff_unseal] at h1
  rw [ReachesEff_unseal]
  refine Entails.trans (sepConj_mono_right P ?_) h1
  refine sepForall_intro fun pc' => sepImp_intro ?_
  have h2' := h2 pc'
  rw [ReachesEff_unseal] at h2'
  rw [sepConj_comm]
  exact h2'

theorem bind_at {onExit : ProcessOutcome → List Effect → Prop} {pc pc1 : BitVec 64}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h1 : ReachesEff onExit pc P (fun pc' => ⌜pc' = pc1⌝ ∗ Q))
    (h2 : ReachesEff onExit pc1 Q post) :
    ReachesEff onExit pc P post := by
  refine bind h1 fun pc' => ?_
  rw [ReachesEff_unseal]
  rw [sepConj_assoc]
  refine ExecAtEff.pure_left fun hpc' => ?_
  subst hpc'
  rw [ReachesEff_unseal] at h2
  exact h2

theorem pure_left {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {φ : Prop} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → ReachesEff onExit pc P post) :
    ReachesEff onExit pc (⌜φ⌝ ∗ P) post := by
  rw [ReachesEff_unseal]
  rw [sepConj_assoc]
  refine ExecAtEff.pure_left fun hφ => ?_
  have hr := h hφ
  rwa [ReachesEff_unseal] at hr

theorem exists_left {α : Sort _} {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ x, ReachesEff onExit pc (Φ x) post) :
    ReachesEff onExit pc (∃ₛ x, Φ x) post := by
  rw [ReachesEff_unseal]
  rw [sepExists_sepConj_left]
  refine ExecAtEff.exists_left fun x => ?_
  have hr := h x
  rwa [ReachesEff_unseal] at hr

theorem bupd_left {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hupd : P ⊢ |==> Q) (hr : ReachesEff onExit pc Q post) :
    ReachesEff onExit pc P post := by
  rw [ReachesEff_unseal] at hr ⊢
  exact ExecAtEff.bupd_left
    (Entails.trans (sepConj_mono_left _ hupd) (bupd_frame_r Q _)) hr

/-- Generalized traced `MSR DIT, #<imm4>` (`Instr.msrDitImm imm4`) step over any `EffStep`. -/
theorem step_msr_dit_imm_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {imm4 : BitVec 4}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.msrDitImm imm4))
    (heff : EffStep Pdelta Pdit (fun _ => imm4.getLsbD 0) Rpre Rpost)
    (hpd : Pdelta [.pc pc]) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ Rpost) := by
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (Entails.trans cont_spec_at_eff
      (sepImp_intro (Entails.trans (sepConj_mono_right _ h2) (sepImp_elim Entails.rfl)))))) ?_
  unseal_eff
  exact AtomSep.step_msr_dit_imm_eff_frag halign hdec hstep hpd

/-- Generalized traced pure/branching register-only instruction step over any `EffStep`. -/
theorem step_pure_instr_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre ∗ regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (Rpost ∗ regsOwn rb')) := by
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_pure_instr_eff_frag halign hdec hstep heval h_not_svc

/-- Value observed in destination register `rt` after writing `v` via `MRS`. -/
def mrsWriteVal (rt : Reg) (v : BitVec 64) : BitVec 64 :=
  match rt with
  | .xzr => 0#64
  | .gpr idx => if idx == 31#5 then 0#64 else v
  | .sp => v

/-- Generalized traced `MRS Xt, TPIDR_EL0` step over `tpidrOwn dqTp tp` and any `EffStep`. -/
theorem step_mrs_tpidr_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {rt : Reg} {rb : MachineRegs}
    {dqTp : Dfrac} {tp : BitVec 64}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt))
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (hpd : ∀ d, Pdit d →
      Pdelta [.pc pc, .nonDit [mrsWriteVal rt tp]]) :
    let rb' := rb.writeReg64 rt tp
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre ∗ (regsOwn rb ∗ tpidrOwn dqTp tp))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (Rpost ∗ (regsOwn rb' ∗ tpidrOwn dqTp tp))) := by
  intro rb'
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_mrs_tpidr_eff_frag halign hdec hstep hpd

/-- Generalized traced memory load instruction step over `ptsTo ea dq bs` and any `EffStep`. -/
theorem step_mem_read_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {bs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre ∗ (regsOwn rb ∗ ptsTo ea dq bs))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (Rpost ∗ (regsOwn rb' ∗ ptsTo ea dq bs))) := by
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_mem_read_eff_frag halign hdec hstep heval h_not_svc

/-- Generalized traced memory store instruction step initializing uninitialized writable bytes
    `ptsToUninit ea newBs.length` into `ptsTo ea .full newBs`, over any `EffStep`. -/
theorem step_mem_write_uninit_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre ∗ (regsOwn rb ∗ ptsToUninit ea newBs.length))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (Rpost ∗ (regsOwn rb' ∗ ptsTo ea .full newBs))) := by
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_mem_write_uninit_eff_frag halign hdec hstep heval h_not_svc

/-- Generalized traced memory store instruction step overwriting initialized writable bytes
    `ptsTo ea .full oldBs` over any `EffStep`. -/
theorem step_mem_write_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre ∗ (regsOwn rb ∗ ptsTo ea .full oldBs))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (Rpost ∗ (regsOwn rb' ∗ ptsTo ea .full newBs))) := by
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_mem_write_eff_frag halign hdec hlen hstep heval h_not_svc

/-- Generalized traced `SYS_write` (`64`) on `stdout` (`W0 = 1`) over any `EffStep`. -/
theorem step_sys_write_stdout_eff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {bs outBytes : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (hpd : Pdelta
      (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
        ((if bs.length > 0 then [.memRead rb.x1 bs.length] else []) ++
         [.syscall (.write 1#32 (some bs) (BitVec.ofNat 64 bs.length))])))
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ Rpre ∗
        (regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (Rpost ∗
          (regsOwn { rb with x0 := BitVec.ofNat 64 bs.length } ∗
           ptsTo rb.x1 dq bs ∗
           stdoutStream (outBytes ++ bs)))) := by
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_sys_write_stdout_eff_frag halign hnr hfd hlen hstep hpd hmax hzero

/-- Generalized traced `SYS_read` (`63`) on `stdin` (`W0 = 0`) over `ptsToUninit` and any `EffStep`. -/
theorem step_sys_read_stdin_eff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {rem : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (hpd :
      let chunk := rem.take rb.x2.toNat
      Pdelta
        (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
          ((if chunk.length > 0 then [.memWrite rb.x1 chunk.length] else []) ++
           [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length))])))
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEff onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ Rpre ∗
        (regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (Rpost ∗
          (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
           ptsTo rb.x1 .full chunk ∗
           ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
           stdinStream (rem.drop rb.x2.toNat)))) := by
  intro chunk
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_sys_read_stdin_eff_frag halign hnr hfd hstep hpd hmax hzero

/-- Generalized traced `SYS_read` (`63`) on `stdin` (`W0 = 0`) over initialized writable `ptsTo`
    and any `EffStep`. -/
theorem step_sys_read_stdin_ptsTo_eff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {oldBs rem : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (hpd :
      let chunk := rem.take rb.x2.toNat
      Pdelta
        (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
          ((if chunk.length > 0 then [.memWrite rb.x1 chunk.length] else []) ++
           [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length))])))
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEff onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ Rpre ∗
        (regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (Rpost ∗
          (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
           ptsTo rb.x1 .full chunk ∗
           ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
           stdinStream (rem.drop rb.x2.toNat)))) := by
  intro chunk
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_sys_read_stdin_ptsTo_eff_frag halign hnr hfd hlen hstep hpd hmax hzero

end ReachesEff

/-- Unified traced ELF process adequacy with finite memory-access budget `B` at VA granularity `g`:
    seeds all orthogonal effect channels (`effectsOwn []`, `ctTraceOwn []`, `syscallTraceOwn []`,
    `ditOwn .full false`, `memBoundCap B`, and `memCredits B`). -/
theorem elf_loadState_adequacy_eff_budget_at (g : VaGranularity) (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorldAt g s0 ∗
        (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
          ditOwn .full false ∗ memBoundCap B ∗ memCredits B)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost := by
  unseal_eff
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  have hdit : s0.dit = false := loadState_dit hload
  refine adequacy_processRunsTo_eff_raw_budget (f0 := fullStateFragAt g s0) (memCap := some B)
    hrun hpc (loadState_userVaMapped htop hload) ?_ ?_ (loadState_sigStateInv hload)
  · apply machineRelProp_fullStateFragAt g
    · rw [hfs, initFsState_fds]; rfl
    · rw [hfs, initFsState_fds]; rfl
    · rw [hfs, initFsState_fds]; rfl
  · rw [ownEffFrag_initEffFrag, hdit]
    exact hexec

/-- Unified traced ELF process adequacy with unbounded memory credits at VA granularity `g`:
    seeds all orthogonal effect channels (`effectsOwn []`, `ctTraceOwn []`, `syscallTraceOwn []`,
    `ditOwn .full false`, and persistent `memCreditsUnbounded`). -/
theorem elf_loadState_adequacy_eff_unbounded_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorldAt g s0 ∗
        (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
          ditOwn .full false ∗ memCreditsUnbounded)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost := by
  unseal_eff
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  have hdit : s0.dit = false := loadState_dit hload
  refine adequacy_processRunsTo_eff_raw_budget (f0 := fullStateFragAt g s0) (memCap := none)
    hrun hpc (loadState_userVaMapped htop hload) ?_ ?_ (loadState_sigStateInv hload)
  · apply machineRelProp_fullStateFragAt g
    · rw [hfs, initFsState_fds]; rfl
    · rw [hfs, initFsState_fds]; rfl
    · rw [hfs, initFsState_fds]; rfl
  · rw [ownEffFrag_initEffFrag, hdit]
    exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right))))).trans hexec

/-- Unified traced ELF process adequacy with finite memory-access budget `B` (default `.gib64`). -/
theorem elf_loadState_adequacy_eff_budget (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorld s0 ∗
        (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
          ditOwn .full false ∗ memBoundCap B ∗ memCredits B)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost := by
  apply elf_loadState_adequacy_eff_budget_at .gib64 B htop hload
  rwa [fullStateWorldAt_gib64]

/-- Unified traced ELF process adequacy with unbounded memory credits (default `.gib64`). -/
theorem elf_loadState_adequacy_eff_unbounded {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorld s0 ∗
        (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
          ditOwn .full false ∗ memCreditsUnbounded)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost := by
  apply elf_loadState_adequacy_eff_unbounded_at .gib64 htop hload
  rwa [fullStateWorldAt_gib64]

end AtomSep
