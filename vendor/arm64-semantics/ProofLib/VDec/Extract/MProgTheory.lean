/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.MonadicSound
public import ProofLib.Pure.Bytes
import ProofLib.Sep.Focus
import ProofLib.Sep.StackFrame
import ProofLib.Sep.Tactics
import ProofLib.BV.Addr

/-!
# Generic `MProgOk` Theory (`VDec.Extract.MProgTheory`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Reusable, placement-agnostic Hoare-logic and memory-focusing combinators over
  `MProgOk`, exported automatically through `ProofLib.VDec.Extract.MonadicBridge` and
  `ProofLib.VDec.Extract.MProgAuto`:
  1. **Structural & separation-logic combinators**: `MProgOk.conseq_sub` (`mprog_conseq_sub`),
     `MProgOk.{bupd_sub,exists_sub,pull_pure,or_left_sep,or_left_ent,or_sub_eq,false_left}`,
     `MProgOk.{pure_single,exists_sub_eq,pure_sub_eq}`.
  2. **`ptsTo` → `ptsToUninit` reclamation**: `MProgOk.reclaim_ptsTo` (`mprog_reclaim_ptsTo`) and
     typed `u8`/`u16`/`u32`/`u64`/`pair64` specializations.
  3. **`RWRegion` & stack-alloca manipulation**: `rwRegionsOwn_perm`, `MProgOk.{rw_perm,rw_swap}`,
     `MProgOk.{push_rw_init,pop_rw_init,push_rw_uninit,pop_rw_uninit}`,
     `MProgOk.{uninit_alloca_to_pre,uninit_alloca_to_pre_emp}`,
     `MProgOk.{unpack_allocas,unpack_alloca1,unpack_alloca2}`.
  4. **Exact `hpre`-first load/store combinators**: `MProgOk.load{,16,32,N}_ptsTo` (arbitrary `dq`)
     and `MProgOk.store_ptsTo{,Uninit}`.
  5. **Sub-slice `ptsTo` loads (zero `2^64` obligation, arbitrary `dq`)**:
     `MProgOk.readMem{,16,32,N}_ptsTo_slice_at{,_eq}` / `*_zero`,
     `MProgOk.readMem_ptsTo_byte_at{,_eq}` / `*_zero`.
  6. **Sub-slice `ptsTo` & `ptsToUninit` stores (zero `2^64` obligation)**:
     `MProgOk.writeMem_ptsTo_slice_at{,_eq}` / `*_zero`,
     `MProgOk.writeMem_ptsToUninit_{exact,prefix,suffix,at}`,
     `MProgOk.writeMem_ptsToUninit_keep_{at,zero}`.
  7. **Read-only (`ro`) `base + off` loads (zero `2^64` obligation)**:
     `MProgOk.readMem{,16,32,N}_ro_mem_at` (`mprog_load{,16,32,N}_ro_mem_at`) and
     `MProgOk.readMem_ro_byte_at` (`mprog_load_ro_byte_at`).
-/

set_option autoImplicit false

public section

namespace VDec.Extract

open Arm64 AtomSep VDec.IR

/-! ## 0. Missing `MProg` Bind `@[simp]` Law -/

/-- `MProg.loadN` binds directly into `MProg.readMemN`. -/
@[simp] theorem MProg.bind_loadN {β : Type} (addr : BitVec 64) (len : Nat)
    (f : List (BitVec 8) → MProg β) :
    (MProg.loadN addr len >>= f) = .readMemN addr len f := rfl

/-! ## 1. Sub-resource Consequence, Pure/Existential/Disjunction Elimination -/

/-- Rewrite a sub-resource `A` inside `P` (`P ⊢ A ∗ R`) via a pure entailment `A ⊢ B`, preserving
    `rw`, `ro`, and frame `R`. -/
theorem MProgOk.conseq_sub {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P A B R : SepProp}
    {Q : α → List RWRegion → SepProp}
    (hpre : P ⊢ A ∗ R)
    (hent : A ⊢ B)
    (hk : MProgOk callees ro tailPost p rw (B ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  MProgOk.conseq_pre (Entails.trans hpre (sepConj_mono_left R hent)) hk

/-- Alias for `MProgOk.conseq_sub`, mirroring `mprog_bupd_sub` and `mprog_exists_sub`. -/
theorem mprog_conseq_sub {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P A B R : SepProp}
    {Q : α → List RWRegion → SepProp}
    (hpre : P ⊢ A ∗ R)
    (hent : A ⊢ B)
    (hk : MProgOk callees ro tailPost p rw (B ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  MProgOk.conseq_sub hpre hent hk

/-- Dot-notation mirror of `mprog_bupd_sub`. -/
theorem MProgOk.bupd_sub {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P A B R : SepProp}
    {Q : α → List RWRegion → SepProp}
    (hpre : P ⊢ A ∗ R)
    (hupd : A ⊢ |==> B)
    (hk : MProgOk callees ro tailPost p rw (B ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  mprog_bupd_sub hpre hupd hk

/-- Dot-notation mirror of `mprog_exists_sub`. -/
theorem MProgOk.exists_sub {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α β : Type} {p : MProg α} {rw : List RWRegion} {P R : SepProp}
    {Φ : β → SepProp} {Q : α → List RWRegion → SepProp}
    (hpre : P ⊢ (∃ₛ x, Φ x) ∗ R)
    (hk : ∀ x : β, MProgOk callees ro tailPost p rw (Φ x ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  mprog_exists_sub hpre hk

/-- Dot-notation mirror of `mprog_pull_pure` / `mprog_pure_left_ent`. -/
theorem MProgOk.pull_pure {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {φ : Prop} {P R : SepProp}
    {Q : α → List RWRegion → SepProp}
    (hpre : P ⊢ ⌜φ⌝ ∗ R)
    (hk : φ → MProgOk callees ro tailPost p rw R Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  mprog_pull_pure hpre hk

/-- Dot-notation mirror of `mprog_or_left_sep`. -/
theorem MProgOk.or_left_sep {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P1 P2 R : SepProp}
    {Q : α → List RWRegion → SepProp}
    (h1 : MProgOk callees ro tailPost p rw (P1 ∗ R) Q tailReclaim)
    (h2 : MProgOk callees ro tailPost p rw (P2 ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost p rw ((P1 ∨ₛ P2) ∗ R) Q tailReclaim :=
  mprog_or_left_sep h1 h2

/-- Dot-notation mirror of `mprog_or_left_ent`. -/
theorem MProgOk.or_left_ent {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P P1 P2 R : SepProp}
    {Q : α → List RWRegion → SepProp}
    (hpre : P ⊢ (P1 ∨ₛ P2) ∗ R)
    (h1 : MProgOk callees ro tailPost p rw (P1 ∗ R) Q tailReclaim)
    (h2 : MProgOk callees ro tailPost p rw (P2 ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  mprog_or_left_ent hpre h1 h2

/-- Eliminate a standalone pure precondition `⌜φ⌝`, leaving `emp`. -/
theorem MProgOk.pure_single {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {φ : Prop}
    {Q : α → List RWRegion → SepProp}
    (h : φ → MProgOk callees ro tailPost p rw emp Q tailReclaim) :
    MProgOk callees ro tailPost p rw ⌜φ⌝ Q tailReclaim :=
  MProgOk.conseq_pre (Entails.of_eq (sepConj_emp ⌜φ⌝).symm) (MProgOk.pure_left h)

/-- Eliminate a standalone contradictory precondition `⌜False⌝`. -/
theorem MProgOk.false_left {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion}
    {Q : α → List RWRegion → SepProp} :
    MProgOk callees ro tailPost p rw ⌜False⌝ Q tailReclaim :=
  MProgOk.pure_single False.elim

/-- Equality-framed existential elimination (`P = (∃ₛ x, Φ x) ∗ R`). -/
theorem MProgOk.exists_sub_eq {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α β : Type} {p : MProg α} {rw : List RWRegion} {P R : SepProp}
    {Φ : β → SepProp} {Q : α → List RWRegion → SepProp}
    (hpre : P = (∃ₛ x, Φ x) ∗ R)
    (hk : ∀ x : β, MProgOk callees ro tailPost p rw (Φ x ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  mprog_exists_sub (Entails.of_eq hpre) hk

/-- Equality-framed pure extraction (`P = ⌜φ⌝ ∗ R`). -/
theorem MProgOk.pure_sub_eq {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {φ : Prop} {P R : SepProp}
    {Q : α → List RWRegion → SepProp}
    (hpre : P = ⌜φ⌝ ∗ R)
    (hk : φ → MProgOk callees ro tailPost p rw R Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  mprog_pull_pure (Entails.of_eq hpre) hk

/-- Equality-framed disjunction elimination (`P = (P1 ∨ₛ P2) ∗ R`). -/
theorem MProgOk.or_sub_eq {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P P1 P2 R : SepProp}
    {Q : α → List RWRegion → SepProp}
    (hpre : P = (P1 ∨ₛ P2) ∗ R)
    (h1 : MProgOk callees ro tailPost p rw (P1 ∗ R) Q tailReclaim)
    (h2 : MProgOk callees ro tailPost p rw (P2 ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  mprog_or_left_ent (Entails.of_eq hpre) h1 h2

/-! ## 2. Reclaiming `ptsTo` to `ptsToUninit` Inside `P` -/

/-- Reclaim exclusive initialized memory `ptsTo addr .full bs` inside `P` (`P ⊢ ptsTo addr .full bs ∗ R`)
    back into uninitialized memory `ptsToUninit addr n` via `ptsTo_uninit_of_full`.
    `hpre` precedes `hlen` so Lean infers `bs` before discharging `hlen`. -/
theorem MProgOk.reclaim_ptsTo {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P R : SepProp}
    {Q : α → List RWRegion → SepProp}
    {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hpre : P ⊢ ptsTo addr .full bs ∗ R)
    (hlen : bs.length = n := by simp)
    (hk : MProgOk callees ro tailPost p rw (ptsToUninit addr n ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  mprog_bupd_sub hpre (hlen ▸ ptsTo_uninit_of_full addr bs) hk

/-- Alias for `MProgOk.reclaim_ptsTo`. -/
theorem mprog_reclaim_ptsTo {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P R : SepProp}
    {Q : α → List RWRegion → SepProp}
    {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hpre : P ⊢ ptsTo addr .full bs ∗ R)
    (hlen : bs.length = n := by simp)
    (hk : MProgOk callees ro tailPost p rw (ptsToUninit addr n ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  MProgOk.reclaim_ptsTo hpre hlen hk

/-- Reclaim a 1-byte `ptsTo addr .full [b]` cell inside `P` to `ptsToUninit addr 1`. -/
theorem MProgOk.reclaim_ptsTo_u8 {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P R : SepProp}
    {Q : α → List RWRegion → SepProp} {addr : BitVec 64} {b : BitVec 8}
    (hpre : P ⊢ ptsTo addr .full [b] ∗ R)
    (hk : MProgOk callees ro tailPost p rw (ptsToUninit addr 1 ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  MProgOk.reclaim_ptsTo hpre rfl hk

/-- Reclaim a 2-byte `ptsTo addr .full (Arm64.leBytes16 v)` cell inside `P` to `ptsToUninit addr 2`. -/
theorem MProgOk.reclaim_ptsTo_u16 {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P R : SepProp}
    {Q : α → List RWRegion → SepProp} {addr : BitVec 64} {v : BitVec 16}
    (hpre : P ⊢ ptsTo addr .full (Arm64.leBytes16 v) ∗ R)
    (hk : MProgOk callees ro tailPost p rw (ptsToUninit addr 2 ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  MProgOk.reclaim_ptsTo hpre (by simp [Arm64.leBytes16]) hk

/-- Reclaim a 4-byte `ptsTo addr .full (Arm64.leBytes32 v)` cell inside `P` to `ptsToUninit addr 4`. -/
theorem MProgOk.reclaim_ptsTo_u32 {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P R : SepProp}
    {Q : α → List RWRegion → SepProp} {addr : BitVec 64} {v : BitVec 32}
    (hpre : P ⊢ ptsTo addr .full (Arm64.leBytes32 v) ∗ R)
    (hk : MProgOk callees ro tailPost p rw (ptsToUninit addr 4 ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  MProgOk.reclaim_ptsTo hpre (by simp [Arm64.leBytes32]) hk

/-- Reclaim an 8-byte `ptsTo addr .full (Arm64.leBytes64 v)` cell inside `P` to `ptsToUninit addr 8`. -/
theorem MProgOk.reclaim_ptsTo_u64 {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P R : SepProp}
    {Q : α → List RWRegion → SepProp} {addr : BitVec 64} {v : BitVec 64}
    (hpre : P ⊢ ptsTo addr .full (Arm64.leBytes64 v) ∗ R)
    (hk : MProgOk callees ro tailPost p rw (ptsToUninit addr 8 ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  MProgOk.reclaim_ptsTo hpre (by simp [Arm64.leBytes64]) hk

/-- Reclaim a 16-byte `ptsTo addr .full (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2)` cell inside `P`
    to `ptsToUninit addr 16`. -/
theorem MProgOk.reclaim_ptsTo_pair64 {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P R : SepProp}
    {Q : α → List RWRegion → SepProp} {addr : BitVec 64} {v1 v2 : BitVec 64}
    (hpre : P ⊢ ptsTo addr .full (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) ∗ R)
    (hk : MProgOk callees ro tailPost p rw (ptsToUninit addr 16 ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim :=
  MProgOk.reclaim_ptsTo hpre (by simp [Arm64.leBytes64]) hk

/-! ## 3. `RWRegion` & Stack-Alloca Manipulation -/

/-- `rwRegionsOwn` is invariant under arbitrary list permutations of `rw`. -/
theorem rwRegionsOwn_perm {rw1 rw2 : List RWRegion} (h : rw1.Perm rw2) :
    rwRegionsOwn rw1 = rwRegionsOwn rw2 := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
      rcases x with ⟨base, obs⟩
      simp only [rwRegionsOwn, ih]
  | swap x y l =>
      rcases x with ⟨b1, obs1⟩
      rcases y with ⟨b2, obs2⟩
      simp only [rwRegionsOwn]
      sep_perm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Permute the `rw : List RWRegion` list in an `MProgOk` goal by any `List.Perm`. -/
theorem MProgOk.rw_perm {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw1 rw2 : List RWRegion} {P : SepProp}
    {Q : α → List RWRegion → SepProp}
    (hperm : rw1.Perm rw2)
    (hk : MProgOk callees ro tailPost p rw2 P Q tailReclaim) :
    MProgOk callees ro tailPost p rw1 P Q tailReclaim :=
  MProgOk.bupd (rw' := rw2) (P' := P) (by rw [rwRegionsOwn_perm hperm]; exact bupd_intro _) hk

/-- Swap the leading two regions of `rw` in an `MProgOk` goal. -/
theorem MProgOk.rw_swap {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {a b : RWRegion} {rw : List RWRegion} {P : SepProp}
    {Q : α → List RWRegion → SepProp}
    (hk : MProgOk callees ro tailPost p (b :: a :: rw) P Q tailReclaim) :
    MProgOk callees ro tailPost p (a :: b :: rw) P Q tailReclaim :=
  MProgOk.rw_perm (List.Perm.swap b a rw) hk

/-- Move an initialized `ptsTo addr .full bs` resource from `P` (`P ⊢ ptsTo addr .full bs ∗ R`)
    onto the front of `rw` as `RWRegion.init addr bs :: rw`. -/
theorem MProgOk.push_rw_init {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {addr : BitVec 64} {bs : List (BitVec 8)}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    (hpre : P ⊢ ptsTo addr .full bs ∗ R)
    (hk : MProgOk callees ro tailPost p (RWRegion.init addr bs :: rw) R Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim := by
  refine MProgOk.bupd (rw' := RWRegion.init addr bs :: rw) (P' := R) ?_ hk
  refine Entails.trans ?_ (bupd_intro _)
  have h1 : rwRegionsOwn rw ∗ regionsOwn ro ∗ P ⊢
      ptsTo addr .full bs ∗ (rwRegionsOwn rw ∗ regionsOwn ro ∗ R) :=
    Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hpre)) (by sep_perm)
  have h2 : ptsTo addr .full bs ∗ (rwRegionsOwn rw ∗ regionsOwn ro ∗ R) ⊢
      rwBytesOwn addr (bs.map some) ∗ (rwRegionsOwn rw ∗ regionsOwn ro ∗ R) :=
    sepConj_mono (ptsTo_to_rwBytesOwn addr bs) Entails.rfl
  exact Entails.trans h1 (Entails.trans h2 (by simp only [rwRegionsOwn, RWRegion.init]; sep_perm))

/-- Pop a leading initialized `RWRegion.init addr bs` from `rw` into `ptsTo addr .full bs ∗ P`. -/
theorem MProgOk.pop_rw_init {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {addr : BitVec 64} {bs : List (BitVec 8)}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    (hk : MProgOk callees ro tailPost p rw (ptsTo addr .full bs ∗ P) Q tailReclaim) :
    MProgOk callees ro tailPost p (RWRegion.init addr bs :: rw) P Q tailReclaim := by
  refine MProgOk.bupd (rw' := rw) (P' := ptsTo addr .full bs ∗ P) ?_ hk
  refine Entails.trans ?_ (bupd_intro _)
  simp only [rwRegionsOwn, RWRegion.init]
  exact Entails.trans (sepConj_mono (sepConj_mono (rwBytesOwn_to_ptsTo addr bs) Entails.rfl) Entails.rfl)
    (by sep_perm)

/-- Move an uninitialized `ptsToUninit addr n` resource from `P` (`P ⊢ ptsToUninit addr n ∗ R`)
    onto the front of `rw` as `RWRegion.uninit addr n :: rw`. -/
theorem MProgOk.push_rw_uninit {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {addr : BitVec 64} {n : Nat}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    (hpre : P ⊢ ptsToUninit addr n ∗ R)
    (hk : MProgOk callees ro tailPost p (RWRegion.uninit addr n :: rw) R Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim := by
  refine MProgOk.bupd (rw' := RWRegion.uninit addr n :: rw) (P' := R) ?_ hk
  refine Entails.trans ?_ (bupd_intro _)
  have h1 : rwRegionsOwn rw ∗ regionsOwn ro ∗ P ⊢
      ptsToUninit addr n ∗ (rwRegionsOwn rw ∗ regionsOwn ro ∗ R) :=
    Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hpre)) (by sep_perm)
  have h2 : ptsToUninit addr n ∗ (rwRegionsOwn rw ∗ regionsOwn ro ∗ R) ⊢
      rwBytesOwn addr (List.replicate n none) ∗ (rwRegionsOwn rw ∗ regionsOwn ro ∗ R) :=
    sepConj_mono (ptsToUninit_to_rwBytesOwn addr n) Entails.rfl
  exact Entails.trans h1 (Entails.trans h2 (by simp only [rwRegionsOwn, RWRegion.uninit]; sep_perm))

/-- Move a leading uninitialized stack alloca `(base, List.replicate n none)` (defeq to
    `RWRegion.uninit base n`) out of `rw` into the spatial precondition `ptsToUninit base n ∗ P`. -/
theorem MProgOk.uninit_alloca_to_pre {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {base : BitVec 64} {n : Nat} {rw : List RWRegion}
    {P : SepProp} {Q : α → List RWRegion → SepProp}
    (hok : MProgOk callees ro tailPost p rw (ptsToUninit base n ∗ P) Q tailReclaim) :
    MProgOk callees ro tailPost p ((base, List.replicate n none) :: rw) P Q tailReclaim := by
  refine MProgOk.bupd (rw' := rw) (P' := ptsToUninit base n ∗ P) ?_ hok
  refine Entails.trans ?_ (bupd_intro _)
  simp only [rwRegionsOwn]
  exact Entails.trans
    (sepConj_mono (sepConj_mono (rwBytesOwn_to_ptsToUninit_exact base n) Entails.rfl) Entails.rfl)
    (by sep_perm)

/-- Alias for `MProgOk.uninit_alloca_to_pre`, matching `MProgOk.push_rw_uninit`. -/
theorem MProgOk.pop_rw_uninit {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {addr : BitVec 64} {n : Nat} {rw : List RWRegion}
    {P : SepProp} {Q : α → List RWRegion → SepProp}
    (hk : MProgOk callees ro tailPost p rw (ptsToUninit addr n ∗ P) Q tailReclaim) :
    MProgOk callees ro tailPost p (RWRegion.uninit addr n :: rw) P Q tailReclaim :=
  MProgOk.uninit_alloca_to_pre hk

/-- Move a leading uninitialized stack alloca out of `rw` into an `emp` spatial precondition,
    avoiding a trailing `∗ emp`. -/
theorem MProgOk.uninit_alloca_to_pre_emp {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {base : BitVec 64} {n : Nat} {rw : List RWRegion}
    {Q : α → List RWRegion → SepProp}
    (hok : MProgOk callees ro tailPost p rw (ptsToUninit base n) Q tailReclaim) :
    MProgOk callees ro tailPost p ((base, List.replicate n none) :: rw) emp Q tailReclaim :=
  MProgOk.uninit_alloca_to_pre (MProgOk.conseq_pre (Entails.of_eq (sepConj_emp _)) hok)

/-- Convert `rwRegionsOwn (allocasToRWRegions ab allocas idx)` directly into
    `allocasUninit ab allocas idx` (no `|==>` required). -/
theorem rwRegionsOwn_allocasToRWRegions_to_allocasUninit (ab : AllocaId → BitVec 64) :
    ∀ (allocas : List Nat) (idx : Nat),
      rwRegionsOwn (allocasToRWRegions ab allocas idx) ⊢ allocasUninit ab allocas idx
  | [], _ => Entails.rfl
  | sz :: rest, idx =>
      sepConj_mono (rwBytesOwn_to_ptsToUninit_exact (ab idx) sz)
        (rwRegionsOwn_allocasToRWRegions_to_allocasUninit ab rest (idx + 1))

/-- Unpack any prefix `allocasToRWRegions ab allocas idx` from `rw` directly into
    `allocasUninit ab allocas idx ∗ P`. -/
theorem MProgOk.unpack_allocas {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {ab : AllocaId → BitVec 64} {allocas : List Nat} {idx : Nat}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    (hk : MProgOk callees ro tailPost p rw (allocasUninit ab allocas idx ∗ P) Q tailReclaim) :
    MProgOk callees ro tailPost p (allocasToRWRegions ab allocas idx ++ rw) P Q tailReclaim := by
  refine MProgOk.bupd (rw' := rw) (P' := allocasUninit ab allocas idx ∗ P) ?_ hk
  refine Entails.trans ?_ (bupd_intro _)
  rw [rwRegionsOwn_append]
  exact Entails.trans
    (sepConj_mono_left _ (sepConj_mono_left _
      (rwRegionsOwn_allocasToRWRegions_to_allocasUninit ab allocas idx)))
    (by sep_perm)

/-- Unpack a single stack alloca `allocasToRWRegions ab [sz] 0 ++ rw` directly into
    `ptsToUninit (ab 0) sz ∗ P` (stripping the trailing `emp`). -/
theorem MProgOk.unpack_alloca1 {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {ab : AllocaId → BitVec 64} {sz : Nat}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    (hk : MProgOk callees ro tailPost p rw (ptsToUninit (ab 0) sz ∗ P) Q tailReclaim) :
    MProgOk callees ro tailPost p (allocasToRWRegions ab [sz] 0 ++ rw) P Q tailReclaim :=
  MProgOk.unpack_allocas
    (MProgOk.conseq_pre (by simp only [allocasUninit, sepConj_emp]; exact Entails.rfl) hk)

/-- Unpack two stack allocas `allocasToRWRegions ab [sz0, sz1] 0 ++ rw` directly into
    `ptsToUninit (ab 0) sz0 ∗ ptsToUninit (ab 1) sz1 ∗ P` (stripping the trailing `emp`). -/
theorem MProgOk.unpack_alloca2 {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {ab : AllocaId → BitVec 64} {sz0 sz1 : Nat}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    (hk : MProgOk callees ro tailPost p rw
      (ptsToUninit (ab 0) sz0 ∗ ptsToUninit (ab 1) sz1 ∗ P) Q tailReclaim) :
    MProgOk callees ro tailPost p (allocasToRWRegions ab [sz0, sz1] 0 ++ rw) P Q tailReclaim :=
  MProgOk.unpack_allocas
    (MProgOk.conseq_pre (by simp only [allocasUninit, sepConj_emp]; sep_perm) hk)

/-! ## 4. Exact `hpre`-First `ptsTo` / `ptsToUninit` Load & Store Combinators -/

/-- Step `MProg.readMem` from an exact-size `ptsTo addr dq bs` in `P` (arbitrary `dq`),
    taking `hpre` before `hlen` so Lean infers `bs` automatically. -/
theorem MProgOk.load_ptsTo {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr : BitVec 64} {w : MemWidth} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hpre : P ⊢ ptsTo addr dq bs ∗ R)
    (hlen : bs.length = w.bytes := by simp)
    (hk : MProgOk callees ro tailPost (k bs) rw (ptsTo addr dq bs ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem addr w k) rw P Q tailReclaim :=
  mprog_load_ptsTo_dq hlen hpre hk

/-- Step 16-byte `MProg.readMem16` from an exact-size `ptsTo addr dq bs` in `P` (arbitrary `dq`),
    taking `hpre` before `hlen`. -/
theorem MProgOk.load16_ptsTo {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hpre : P ⊢ ptsTo addr dq bs ∗ R)
    (hlen : bs.length = 16 := by simp)
    (hk : MProgOk callees ro tailPost (k bs) rw (ptsTo addr dq bs ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem16 addr k) rw P Q tailReclaim :=
  mprog_load16_ptsTo_dq hlen hpre hk

/-- Step 32-byte `MProg.readMem32` from an exact-size `ptsTo addr dq bs` in `P` (arbitrary `dq`),
    taking `hpre` before `hlen`. -/
theorem MProgOk.load32_ptsTo {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hpre : P ⊢ ptsTo addr dq bs ∗ R)
    (hlen : bs.length = 32 := by simp)
    (hk : MProgOk callees ro tailPost (k bs) rw (ptsTo addr dq bs ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem32 addr k) rw P Q tailReclaim :=
  mprog_load32_ptsTo_dq hlen hpre hk

/-- Step `len`-byte `MProg.readMemN` from an exact-size `ptsTo addr dq bs` in `P` (arbitrary `dq`),
    taking `hpre` before `hlen`. -/
theorem MProgOk.loadN_ptsTo {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr : BitVec 64} {len : Nat} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hpre : P ⊢ ptsTo addr dq bs ∗ R)
    (hlen : bs.length = len := by simp)
    (hk : MProgOk callees ro tailPost (k bs) rw (ptsTo addr dq bs ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.readMemN addr len k) rw P Q tailReclaim :=
  mprog_loadN_ptsTo_dq hlen hpre hk

/-- Step `MProg.writeMem` into an exact-size `ptsTo addr .full oldBs` in `P`, taking `hpre` before
    `hlen` so Lean infers `oldBs` automatically. -/
theorem MProgOk.store_ptsTo {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {oldBs : List (BitVec 8)}
    (hpre : P ⊢ ptsTo addr .full oldBs ∗ R)
    (hlen : patch.length = oldBs.length := by simp)
    (hk : MProgOk callees ro tailPost k rw (ptsTo addr .full patch ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim :=
  mprog_store_ptsTo hlen hpre hk

/-- Step `MProg.writeMem` into an exact-size `ptsToUninit addr n` in `P`, taking `hpre` before
    `hlen` so Lean infers `n` automatically. -/
theorem MProgOk.store_ptsToUninit {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {n : Nat}
    (hpre : P ⊢ ptsToUninit addr n ∗ R)
    (hlen : patch.length = n := by simp)
    (hk : MProgOk callees ro tailPost k rw (ptsTo addr .full patch ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim :=
  mprog_store_ptsToUninit hlen hpre hk

/-! ## 5. Sub-slice `ptsTo` Loads (`readMem`, `readMem16`, `readMem32`, `readMemN`) -/

/-- Read a `w`-byte slice at `addr = base + off` from a contiguous `ptsTo base dq bs` resource in
    `P` (arbitrary `dq`, zero `bs.length ≤ 2 ^ 64` obligation) without mutating or splitting
    `ptsTo base dq bs`. -/
theorem MProgOk.readMem_ptsTo_slice_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {w : MemWidth} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + w.bytes ≤ bs.length)
    (hpre : P ⊢ ptsTo base dq bs ∗ R)
    (hk : MProgOk callees ro tailPost
      (k (AtomSep.Pure.readSlice bs off w.bytes)) rw (ptsTo base dq bs ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem addr w k) rw P Q tailReclaim := by
  have hlen : (AtomSep.Pure.readSlice bs off w.bytes).length = w.bytes :=
    AtomSep.Pure.readSlice_length hbnd
  refine MProgOk.readMemPtsTo (dq := dq) (bs := AtomSep.Pure.readSlice bs off w.bytes)
    (R := AtomSep.PtsToFocusedRest base dq bs off w.bytes ∗ R) hlen ?_ ?_
  · exact Entails.trans hpre
      (Entails.trans (sepConj_mono_left R (Entails.of_eq (AtomSep.ptsTo_focus_eq haddr hbnd)))
        (Entails.of_eq (sepConj_assoc _ _ _)))
  · refine MProgOk.conseq_pre ?_ hk
    rw [← sepConj_assoc]
    exact sepConj_mono_left R (AtomSep.ptsTo_unfocus_ro haddr rfl)

/-- Read a single byte at `addr = base + off` from `ptsTo base dq bs` in `P` (arbitrary `dq`,
    zero `bs.length ≤ 2 ^ 64` obligation), returning `[bs[off]'hoff]` while leaving
    `ptsTo base dq bs ∗ R` intact. -/
theorem MProgOk.readMem_ptsTo_byte_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hoff : off < bs.length)
    (hpre : P ⊢ ptsTo base dq bs ∗ R)
    (hk : MProgOk callees ro tailPost (k [bs[off]'hoff]) rw (ptsTo base dq bs ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem addr .B8 k) rw P Q tailReclaim := by
  have hslice : AtomSep.Pure.readSlice bs off 1 = [bs[off]'hoff] := by
    rw [AtomSep.Pure.readSlice, List.drop_eq_getElem_cons hoff]; rfl
  refine MProgOk.readMem_ptsTo_slice_at haddr (by show off + 1 ≤ bs.length; omega) hpre ?_
  show MProgOk callees ro tailPost
    (k (AtomSep.Pure.readSlice bs off 1)) rw (ptsTo base dq bs ∗ R) Q tailReclaim
  rw [hslice]
  exact hk

/-- Equality-framed variant of `MProgOk.readMem_ptsTo_slice_at` preserving `P` verbatim. -/
theorem MProgOk.readMem_ptsTo_slice_at_eq {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {w : MemWidth} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + w.bytes ≤ bs.length)
    (heq : P = ptsTo base dq bs ∗ R)
    (hk : MProgOk callees ro tailPost
      (k (AtomSep.Pure.readSlice bs off w.bytes)) rw P Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem addr w k) rw P Q tailReclaim :=
  MProgOk.readMem_ptsTo_slice_at haddr hbnd (Entails.of_eq heq)
    (MProgOk.conseq_pre (Entails.of_eq heq.symm) hk)

/-- Equality-framed variant of `MProgOk.readMem_ptsTo_byte_at` preserving `P` verbatim. -/
theorem MProgOk.readMem_ptsTo_byte_at_eq {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hoff : off < bs.length)
    (heq : P = ptsTo base dq bs ∗ R)
    (hk : MProgOk callees ro tailPost (k [bs[off]'hoff]) rw P Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem addr .B8 k) rw P Q tailReclaim :=
  MProgOk.readMem_ptsTo_byte_at haddr hoff (Entails.of_eq heq)
    (MProgOk.conseq_pre (Entails.of_eq heq.symm) hk)

/-- Zero-offset (`addr = base`) specialization of `MProgOk.readMem_ptsTo_slice_at`. -/
theorem MProgOk.readMem_ptsTo_slice_zero {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {base : BitVec 64} {w : MemWidth} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hbnd : w.bytes ≤ bs.length)
    (hpre : P ⊢ ptsTo base dq bs ∗ R)
    (hk : MProgOk callees ro tailPost
      (k (AtomSep.Pure.readSlice bs 0 w.bytes)) rw (ptsTo base dq bs ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem base w k) rw P Q tailReclaim :=
  MProgOk.readMem_ptsTo_slice_at (off := 0) (by simp) (by omega) hpre hk

/-- Zero-offset (`addr = base`) specialization of `MProgOk.readMem_ptsTo_byte_at`. -/
theorem MProgOk.readMem_ptsTo_byte_zero {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hoff : 0 < bs.length)
    (hpre : P ⊢ ptsTo base dq bs ∗ R)
    (hk : MProgOk callees ro tailPost (k [bs[0]'hoff]) rw (ptsTo base dq bs ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem base .B8 k) rw P Q tailReclaim :=
  MProgOk.readMem_ptsTo_byte_at (off := 0) (by simp) hoff hpre hk

/-- Read a 16-byte slice at `addr = base + off` from a contiguous `ptsTo base dq bs` resource in
    `P` (arbitrary `dq`, zero `bs.length ≤ 2 ^ 64` obligation). -/
theorem MProgOk.readMem16_ptsTo_slice_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ bs.length)
    (hpre : P ⊢ ptsTo base dq bs ∗ R)
    (hk : MProgOk callees ro tailPost
      (k (AtomSep.Pure.readSlice bs off 16)) rw (ptsTo base dq bs ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem16 addr k) rw P Q tailReclaim := by
  have hlen : (AtomSep.Pure.readSlice bs off 16).length = 16 :=
    AtomSep.Pure.readSlice_length hbnd
  refine MProgOk.readMem16PtsTo (dq := dq) (bs := AtomSep.Pure.readSlice bs off 16)
    (R := AtomSep.PtsToFocusedRest base dq bs off 16 ∗ R) hlen ?_ ?_
  · exact Entails.trans hpre
      (Entails.trans (sepConj_mono_left R (Entails.of_eq (AtomSep.ptsTo_focus_eq haddr hbnd)))
        (Entails.of_eq (sepConj_assoc _ _ _)))
  · refine MProgOk.conseq_pre ?_ hk
    rw [← sepConj_assoc]
    exact sepConj_mono_left R (AtomSep.ptsTo_unfocus_ro haddr rfl)

/-- Equality-framed variant of `MProgOk.readMem16_ptsTo_slice_at` preserving `P` verbatim. -/
theorem MProgOk.readMem16_ptsTo_slice_at_eq {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ bs.length)
    (heq : P = ptsTo base dq bs ∗ R)
    (hk : MProgOk callees ro tailPost
      (k (AtomSep.Pure.readSlice bs off 16)) rw P Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem16 addr k) rw P Q tailReclaim :=
  MProgOk.readMem16_ptsTo_slice_at haddr hbnd (Entails.of_eq heq)
    (MProgOk.conseq_pre (Entails.of_eq heq.symm) hk)

/-- Zero-offset (`addr = base`) specialization of `MProgOk.readMem16_ptsTo_slice_at`. -/
theorem MProgOk.readMem16_ptsTo_slice_zero {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hbnd : 16 ≤ bs.length)
    (hpre : P ⊢ ptsTo base dq bs ∗ R)
    (hk : MProgOk callees ro tailPost
      (k (AtomSep.Pure.readSlice bs 0 16)) rw (ptsTo base dq bs ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem16 base k) rw P Q tailReclaim :=
  MProgOk.readMem16_ptsTo_slice_at (off := 0) (by simp) (by omega) hpre hk

/-- Read a 32-byte slice at `addr = base + off` from a contiguous `ptsTo base dq bs` resource in
    `P` (arbitrary `dq`, zero `bs.length ≤ 2 ^ 64` obligation). -/
theorem MProgOk.readMem32_ptsTo_slice_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 32 ≤ bs.length)
    (hpre : P ⊢ ptsTo base dq bs ∗ R)
    (hk : MProgOk callees ro tailPost
      (k (AtomSep.Pure.readSlice bs off 32)) rw (ptsTo base dq bs ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem32 addr k) rw P Q tailReclaim := by
  have hlen : (AtomSep.Pure.readSlice bs off 32).length = 32 :=
    AtomSep.Pure.readSlice_length hbnd
  refine MProgOk.readMem32PtsTo (dq := dq) (bs := AtomSep.Pure.readSlice bs off 32)
    (R := AtomSep.PtsToFocusedRest base dq bs off 32 ∗ R) hlen ?_ ?_
  · exact Entails.trans hpre
      (Entails.trans (sepConj_mono_left R (Entails.of_eq (AtomSep.ptsTo_focus_eq haddr hbnd)))
        (Entails.of_eq (sepConj_assoc _ _ _)))
  · refine MProgOk.conseq_pre ?_ hk
    rw [← sepConj_assoc]
    exact sepConj_mono_left R (AtomSep.ptsTo_unfocus_ro haddr rfl)

/-- Equality-framed variant of `MProgOk.readMem32_ptsTo_slice_at` preserving `P` verbatim. -/
theorem MProgOk.readMem32_ptsTo_slice_at_eq {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 32 ≤ bs.length)
    (heq : P = ptsTo base dq bs ∗ R)
    (hk : MProgOk callees ro tailPost
      (k (AtomSep.Pure.readSlice bs off 32)) rw P Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem32 addr k) rw P Q tailReclaim :=
  MProgOk.readMem32_ptsTo_slice_at haddr hbnd (Entails.of_eq heq)
    (MProgOk.conseq_pre (Entails.of_eq heq.symm) hk)

/-- Zero-offset (`addr = base`) specialization of `MProgOk.readMem32_ptsTo_slice_at`. -/
theorem MProgOk.readMem32_ptsTo_slice_zero {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hbnd : 32 ≤ bs.length)
    (hpre : P ⊢ ptsTo base dq bs ∗ R)
    (hk : MProgOk callees ro tailPost
      (k (AtomSep.Pure.readSlice bs 0 32)) rw (ptsTo base dq bs ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem32 base k) rw P Q tailReclaim :=
  MProgOk.readMem32_ptsTo_slice_at (off := 0) (by simp) (by omega) hpre hk

/-- Read a `len`-byte slice at `addr = base + off` from a contiguous `ptsTo base dq bs` resource in
    `P` (arbitrary `dq`, zero `bs.length ≤ 2 ^ 64` obligation). -/
theorem MProgOk.readMemN_ptsTo_slice_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {len : Nat} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ bs.length)
    (hpre : P ⊢ ptsTo base dq bs ∗ R)
    (hk : MProgOk callees ro tailPost
      (k (AtomSep.Pure.readSlice bs off len)) rw (ptsTo base dq bs ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.readMemN addr len k) rw P Q tailReclaim := by
  have hlen : (AtomSep.Pure.readSlice bs off len).length = len :=
    AtomSep.Pure.readSlice_length hbnd
  refine MProgOk.readMemNPtsTo (dq := dq) (bs := AtomSep.Pure.readSlice bs off len)
    (R := AtomSep.PtsToFocusedRest base dq bs off len ∗ R) hlen ?_ ?_
  · exact Entails.trans hpre
      (Entails.trans (sepConj_mono_left R (Entails.of_eq (AtomSep.ptsTo_focus_eq haddr hbnd)))
        (Entails.of_eq (sepConj_assoc _ _ _)))
  · refine MProgOk.conseq_pre ?_ hk
    rw [← sepConj_assoc]
    exact sepConj_mono_left R (AtomSep.ptsTo_unfocus_ro haddr rfl)

/-- Equality-framed variant of `MProgOk.readMemN_ptsTo_slice_at` preserving `P` verbatim. -/
theorem MProgOk.readMemN_ptsTo_slice_at_eq {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {len : Nat} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ bs.length)
    (heq : P = ptsTo base dq bs ∗ R)
    (hk : MProgOk callees ro tailPost
      (k (AtomSep.Pure.readSlice bs off len)) rw P Q tailReclaim) :
    MProgOk callees ro tailPost (.readMemN addr len k) rw P Q tailReclaim :=
  MProgOk.readMemN_ptsTo_slice_at haddr hbnd (Entails.of_eq heq)
    (MProgOk.conseq_pre (Entails.of_eq heq.symm) hk)

/-- Zero-offset (`addr = base`) specialization of `MProgOk.readMemN_ptsTo_slice_at`. -/
theorem MProgOk.readMemN_ptsTo_slice_zero {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {base : BitVec 64} {len : Nat} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hbnd : len ≤ bs.length)
    (hpre : P ⊢ ptsTo base dq bs ∗ R)
    (hk : MProgOk callees ro tailPost
      (k (AtomSep.Pure.readSlice bs 0 len)) rw (ptsTo base dq bs ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.readMemN base len k) rw P Q tailReclaim :=
  MProgOk.readMemN_ptsTo_slice_at (off := 0) (by simp) (by omega) hpre hk

/-! ## 6. Sub-slice `ptsTo` & `ptsToUninit` Stores (`writeMem`) -/

/-- Step `MProg.writeMem` at `addr = base + off` into a sub-slice of `ptsTo base .full bs` in `P`
    (zero `bs.length ≤ 2 ^ 64` obligation), updating it in place to
    `ptsTo base .full (AtomSep.Pure.writeSlice bs off patch)`. -/
theorem MProgOk.writeMem_ptsTo_slice_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + patch.length ≤ bs.length)
    (hpre : P ⊢ ptsTo base .full bs ∗ R)
    (hk : MProgOk callees ro tailPost k rw
      (ptsTo base .full (AtomSep.Pure.writeSlice bs off patch) ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim := by
  have hlen : patch.length = (AtomSep.Pure.readSlice bs off patch.length).length :=
    (AtomSep.Pure.readSlice_length hbnd).symm
  refine mprog_store_ptsTo (oldBs := AtomSep.Pure.readSlice bs off patch.length)
    (R := AtomSep.PtsToFocusedRest base .full bs off patch.length ∗ R) hlen ?_ ?_
  · exact Entails.trans hpre
      (Entails.trans (sepConj_mono_left R (Entails.of_eq (AtomSep.ptsTo_focus_eq haddr hbnd)))
        (Entails.of_eq (sepConj_assoc _ _ _)))
  · refine MProgOk.conseq_pre ?_ hk
    rw [← sepConj_assoc]
    exact sepConj_mono_left R (AtomSep.ptsTo_unfocus_write haddr rfl rfl)

/-- Equality-framed variant of `MProgOk.writeMem_ptsTo_slice_at` for automated tactics. -/
theorem MProgOk.writeMem_ptsTo_slice_at_eq {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + patch.length ≤ bs.length)
    (heq : P = ptsTo base .full bs ∗ R)
    (hk : MProgOk callees ro tailPost k rw
      (ptsTo base .full (AtomSep.Pure.writeSlice bs off patch) ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim :=
  MProgOk.writeMem_ptsTo_slice_at haddr hbnd (Entails.of_eq heq) hk

/-- Zero-offset (`addr = base`) specialization of `MProgOk.writeMem_ptsTo_slice_at`. -/
theorem MProgOk.writeMem_ptsTo_slice_zero {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {base : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {bs : List (BitVec 8)}
    (hbnd : patch.length ≤ bs.length)
    (hpre : P ⊢ ptsTo base .full bs ∗ R)
    (hk : MProgOk callees ro tailPost k rw
      (ptsTo base .full (AtomSep.Pure.writeSlice bs 0 patch) ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.writeMem base patch k) rw P Q tailReclaim :=
  MProgOk.writeMem_ptsTo_slice_at (off := 0) (by simp) (by omega) hpre hk

/-- Step a store directly into an exact-size `ptsToUninit base n` in `P`, initializing it to
    `ptsTo base .full patch` without requiring a separate `n ≤ 2 ^ 64` assumption. -/
theorem MProgOk.writeMem_ptsToUninit_exact {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp} {n : Nat}
    (haddr : addr = base)
    (hlen : patch.length = n)
    (hpre : P ⊢ ptsToUninit base n ∗ R)
    (hk : MProgOk callees ro tailPost k rw (ptsTo base .full patch ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim := by
  subst haddr
  exact mprog_store_ptsToUninit hlen hpre hk

/-- Step a store at `base` into the leading `patch.length` bytes of `ptsToUninit base n`,
    leaving `ptsTo base .full patch ∗ ptsToUninit nextAddr rem ∗ R`. -/
theorem MProgOk.writeMem_ptsToUninit_prefix {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base nextAddr : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp} {n rem : Nat}
    (haddr : addr = base)
    (hbnd : patch.length ≤ n)
    (hrem : n - patch.length = rem)
    (hnext : base + BitVec.ofNat 64 patch.length = nextAddr)
    (hpre : P ⊢ ptsToUninit base n ∗ R)
    (hk : MProgOk callees ro tailPost k rw
      (ptsTo base .full patch ∗ ptsToUninit nextAddr rem ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim := by
  subst haddr
  refine mprog_store_ptsToUninit (n := patch.length) (R := ptsToUninit nextAddr rem ∗ R) rfl ?_ hk
  exact Entails.trans hpre
    (Entails.trans (sepConj_mono_left R (AtomSep.stackFrame_split_step hbnd hrem hnext))
      (Entails.of_eq (sepConj_assoc _ _ _)))

/-- Step a store at `base + off` into the trailing `patch.length` bytes (`off + patch.length = n`)
    of `ptsToUninit base n`, leaving `ptsToUninit base off ∗ ptsTo addr .full patch ∗ R`. -/
theorem MProgOk.writeMem_ptsToUninit_suffix {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp} {n off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (heq : off + patch.length = n)
    (hpre : P ⊢ ptsToUninit base n ∗ R)
    (hk : MProgOk callees ro tailPost k rw
      (ptsToUninit base off ∗ ptsTo addr .full patch ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim := by
  have hle : off ≤ n := by omega
  have hrem : n - off = patch.length := by omega
  refine mprog_store_ptsToUninit (n := patch.length) (R := ptsToUninit base off ∗ R) rfl ?_
    (MProgOk.conseq_pre (by sep_perm) hk)
  exact Entails.trans hpre
    (Entails.trans (sepConj_mono_left R (AtomSep.stackFrame_split_step hle hrem haddr.symm))
      (by sep_perm))

/-- Step a store at `base + off` (`off + patch.length ≤ n`) into an arbitrary interior window of
    `ptsToUninit base n`, leaving `ptsToUninit base off ∗ ptsTo addr .full patch ∗
    ptsToUninit sufAddr sufLen ∗ R` without requiring an external `n ≤ 2 ^ 64` assumption. -/
theorem MProgOk.writeMem_ptsToUninit_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base sufAddr : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {n off sufLen : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + patch.length ≤ n)
    (hsufLen : n - (off + patch.length) = sufLen)
    (hsufAddr : base + BitVec.ofNat 64 (off + patch.length) = sufAddr)
    (hpre : P ⊢ ptsToUninit base n ∗ R)
    (hk : MProgOk callees ro tailPost k rw
      (ptsToUninit base off ∗ ptsTo addr .full patch ∗ ptsToUninit sufAddr sufLen ∗ R)
      Q tailReclaim) :
    MProgOk callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim := by
  have hle1 : off ≤ n := by omega
  have hle2 : patch.length ≤ n - off := by omega
  have hrem2 : (n - off) - patch.length = sufLen := by omega
  have hnext2 : addr + BitVec.ofNat 64 patch.length = sufAddr := by
    rw [haddr, ← hsufAddr, bv64_add_ofNat_add]
  refine mprog_store_ptsToUninit (n := patch.length)
    (R := ptsToUninit base off ∗ ptsToUninit sufAddr sufLen ∗ R) rfl ?_
    (MProgOk.conseq_pre (by sep_perm) hk)
  refine Entails.trans hpre ?_
  refine Entails.trans (sepConj_mono_left R (AtomSep.stackFrame_split_step hle1 rfl haddr.symm)) ?_
  refine Entails.trans
    (sepConj_mono_left R (sepConj_mono_right (ptsToUninit base off)
      (AtomSep.stackFrame_split_step hle2 hrem2 hnext2))) ?_
  sep_perm

/-- Step a store at `base + off` (`off + patch.length ≤ n`) into `ptsToUninit base n` and
    immediately reclaim the written bytes so `ptsToUninit base n ∗ R` stays intact (zero
    `n ≤ 2 ^ 64` obligation). Useful for scratch/padding stores or writes discarded on error paths. -/
theorem MProgOk.writeMem_ptsToUninit_keep_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {n off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + patch.length ≤ n)
    (hpre : P ⊢ ptsToUninit base n ∗ R)
    (hk : MProgOk callees ro tailPost k rw (ptsToUninit base n ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim := by
  refine MProgOk.conseq_pre hpre ?_
  refine mprog_pull_pure_keep
    (Entails.trans (sepConj_elim_left _ _) (ptsToUninit_length_le base n)) fun hn => ?_
  refine MProgOk.writeMem_ptsToUninit_at haddr hbnd rfl rfl Entails.rfl ?_
  refine MProgOk.reclaim_ptsTo (addr := addr) (bs := patch)
    (R := ptsToUninit base off ∗ ptsToUninit (base + BitVec.ofNat 64 (off + patch.length)) (n - (off + patch.length)) ∗ R)
    (by sep_perm) rfl ?_
  refine MProgOk.conseq_pre ?_ hk
  have h12 : off + patch.length ≤ 2 ^ 64 := by omega
  have hmerge1 :
      (ptsToUninit base off ∗ ptsToUninit addr patch.length) =
        ptsToUninit base (off + patch.length) :=
    ptsToUninit_remerge_eq h12 haddr.symm rfl
  have hmerge2 :
      (ptsToUninit base (off + patch.length) ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + patch.length)) (n - (off + patch.length))) =
        ptsToUninit base n :=
    ptsToUninit_remerge_eq hn rfl (by omega)
  have hperm :
      (ptsToUninit addr patch.length ∗
        ptsToUninit base off ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + patch.length)) (n - (off + patch.length)) ∗ R) =
      (((ptsToUninit base off ∗ ptsToUninit addr patch.length) ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + patch.length)) (n - (off + patch.length))) ∗ R) := by
    sep_perm
  rw [hperm, hmerge1, hmerge2]
  exact Entails.rfl

/-- Zero-offset (`addr = base`) specialization of `MProgOk.writeMem_ptsToUninit_keep_at`. -/
theorem MProgOk.writeMem_ptsToUninit_keep_zero {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {base : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : SepProp} {Q : α → List RWRegion → SepProp}
    {n : Nat}
    (hbnd : patch.length ≤ n)
    (hpre : P ⊢ ptsToUninit base n ∗ R)
    (hk : MProgOk callees ro tailPost k rw (ptsToUninit base n ∗ R) Q tailReclaim) :
    MProgOk callees ro tailPost (.writeMem base patch k) rw P Q tailReclaim :=
  MProgOk.writeMem_ptsToUninit_keep_at (off := 0) (by simp) (by omega) hpre hk

/-! ## 7. Read-Only (`ro`) Region `base + off` Loads (Zero `2^64` Obligation) -/

private theorem bv64_add_ofNat_sub_self (base : BitVec 64) (off : Nat) :
    (base + BitVec.ofNat 64 off - base).toNat = off % 2 ^ 64 := by
  have h : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [h, BitVec.toNat_ofNat]

/-- Extract `bs.length ≤ 2 ^ 64` for any entry `(base, dq, bs) ∈ ro` without consuming ownership. -/
theorem MProgOk.extract_ro_length_le {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P : SepProp}
    {Q : α → List RWRegion → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hmem : (base, dq, bs) ∈ ro)
    (hk : bs.length ≤ 2 ^ 64 → MProgOk callees ro tailPost p rw P Q tailReclaim) :
    MProgOk callees ro tailPost p rw P Q tailReclaim := by
  obtain ⟨Rro, hfwd, _⟩ := regionsOwn_focus_mem hmem
  refine MProgOk.assert_pure ?_ hk
  refine Entails.trans (by sep_perm : rwRegionsOwn rw ∗ regionsOwn ro ∗ P ⊢
      regionsOwn ro ∗ (rwRegionsOwn rw ∗ P)) ?_
  exact Entails.trans (sepConj_elim_left _ _)
    (Entails.trans hfwd (Entails.trans (sepConj_elim_left _ _) (ptsTo_length_le base dq bs)))

/-- Step `MProg.readMem` at `addr = base + off` from any `(base, dq, bs) ∈ ro` (zero `off < 2 ^ 64`
    or `bs.length ≤ 2 ^ 64` obligation). -/
theorem MProgOk.readMem_ro_mem_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {w : MemWidth} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    {off : Nat}
    (hmem : (base, dq, bs) ∈ ro)
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + w.bytes ≤ bs.length)
    (hk : MProgOk callees ro tailPost (k (AtomSep.Pure.readSlice bs off w.bytes))
      rw P Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem addr w k) rw P Q tailReclaim := by
  refine MProgOk.extract_ro_length_le hmem fun hlen => ?_
  have hwpos : 1 ≤ w.bytes := by cases w <;> decide
  have hoff64 : off < 2 ^ 64 := by omega
  have hsub : (addr - base).toNat = off := by
    rw [haddr, bv64_add_ofNat_sub_self, Nat.mod_eq_of_lt hoff64]
  refine mprog_load_ro_mem hmem (by rw [hsub]; exact hbnd) ?_
  simpa only [hsub] using hk

/-- Alias for `MProgOk.readMem_ro_mem_at`, matching `mprog_load_ro_mem`. -/
theorem mprog_load_ro_mem_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {w : MemWidth} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    {off : Nat}
    (hmem : (base, dq, bs) ∈ ro)
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + w.bytes ≤ bs.length)
    (hk : MProgOk callees ro tailPost (k (AtomSep.Pure.readSlice bs off w.bytes))
      rw P Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem addr w k) rw P Q tailReclaim :=
  MProgOk.readMem_ro_mem_at hmem haddr hbnd hk

/-- Step a 1-byte `.B8` `MProg.readMem` at `addr = base + off` from any `(base, dq, bs) ∈ ro`,
    delivering `[bs[off]'hoff]` directly (zero `2 ^ 64` obligation). -/
theorem MProgOk.readMem_ro_byte_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    {off : Nat}
    (hmem : (base, dq, bs) ∈ ro)
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hoff : off < bs.length)
    (hk : MProgOk callees ro tailPost (k [bs[off]'hoff]) rw P Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem addr .B8 k) rw P Q tailReclaim := by
  have hslice : AtomSep.Pure.readSlice bs off 1 = [bs[off]'hoff] := by
    rw [AtomSep.Pure.readSlice, List.drop_eq_getElem_cons hoff]; rfl
  refine MProgOk.readMem_ro_mem_at hmem haddr (by show off + 1 ≤ bs.length; omega) ?_
  show MProgOk callees ro tailPost (k (AtomSep.Pure.readSlice bs off 1)) rw P Q tailReclaim
  rw [hslice]
  exact hk

/-- Alias for `MProgOk.readMem_ro_byte_at`. -/
theorem mprog_load_ro_byte_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    {off : Nat}
    (hmem : (base, dq, bs) ∈ ro)
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hoff : off < bs.length)
    (hk : MProgOk callees ro tailPost (k [bs[off]'hoff]) rw P Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem addr .B8 k) rw P Q tailReclaim :=
  MProgOk.readMem_ro_byte_at hmem haddr hoff hk

/-- Step 16-byte `MProg.readMem16` at `addr = base + off` from any `(base, dq, bs) ∈ ro`
    (zero `2 ^ 64` obligation). -/
theorem MProgOk.readMem16_ro_mem_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    {off : Nat}
    (hmem : (base, dq, bs) ∈ ro)
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ bs.length)
    (hk : MProgOk callees ro tailPost (k (AtomSep.Pure.readSlice bs off 16))
      rw P Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem16 addr k) rw P Q tailReclaim := by
  refine MProgOk.extract_ro_length_le hmem fun hlen => ?_
  have hoff64 : off < 2 ^ 64 := by omega
  have hsub : (addr - base).toNat = off := by
    rw [haddr, bv64_add_ofNat_sub_self, Nat.mod_eq_of_lt hoff64]
  refine mprog_load16_ro_mem hmem (by rw [hsub]; exact hbnd) ?_
  simpa only [hsub] using hk

/-- Alias for `MProgOk.readMem16_ro_mem_at`. -/
theorem mprog_load16_ro_mem_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    {off : Nat}
    (hmem : (base, dq, bs) ∈ ro)
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ bs.length)
    (hk : MProgOk callees ro tailPost (k (AtomSep.Pure.readSlice bs off 16))
      rw P Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem16 addr k) rw P Q tailReclaim :=
  MProgOk.readMem16_ro_mem_at hmem haddr hbnd hk

/-- Step 32-byte `MProg.readMem32` at `addr = base + off` from any `(base, dq, bs) ∈ ro`
    (zero `2 ^ 64` obligation). -/
theorem MProgOk.readMem32_ro_mem_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    {off : Nat}
    (hmem : (base, dq, bs) ∈ ro)
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 32 ≤ bs.length)
    (hk : MProgOk callees ro tailPost (k (AtomSep.Pure.readSlice bs off 32))
      rw P Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem32 addr k) rw P Q tailReclaim := by
  refine MProgOk.extract_ro_length_le hmem fun hlen => ?_
  have hoff64 : off < 2 ^ 64 := by omega
  have hsub : (addr - base).toNat = off := by
    rw [haddr, bv64_add_ofNat_sub_self, Nat.mod_eq_of_lt hoff64]
  refine mprog_load32_ro_mem hmem (by rw [hsub]; exact hbnd) ?_
  simpa only [hsub] using hk

/-- Alias for `MProgOk.readMem32_ro_mem_at`. -/
theorem mprog_load32_ro_mem_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    {off : Nat}
    (hmem : (base, dq, bs) ∈ ro)
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 32 ≤ bs.length)
    (hk : MProgOk callees ro tailPost (k (AtomSep.Pure.readSlice bs off 32))
      rw P Q tailReclaim) :
    MProgOk callees ro tailPost (.readMem32 addr k) rw P Q tailReclaim :=
  MProgOk.readMem32_ro_mem_at hmem haddr hbnd hk

/-- Step `len`-byte `MProg.readMemN` at `addr = base + off` from any `(base, dq, bs) ∈ ro`
    (zero `2 ^ 64` obligation, including `len = 0`). -/
theorem MProgOk.readMemN_ro_mem_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {len : Nat} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    {off : Nat}
    (hmem : (base, dq, bs) ∈ ro)
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ bs.length)
    (hk : MProgOk callees ro tailPost (k (AtomSep.Pure.readSlice bs off len))
      rw P Q tailReclaim) :
    MProgOk callees ro tailPost (.readMemN addr len k) rw P Q tailReclaim := by
  refine MProgOk.extract_ro_length_le hmem fun hlen => ?_
  cases len with
  | zero =>
      have hsub_le : (addr - base).toNat ≤ bs.length := by
        rw [haddr, bv64_add_ofNat_sub_self]
        exact Nat.le_trans (Nat.mod_le off (2 ^ 64)) (by omega)
      refine mprog_loadN_ro_mem hmem (by omega) ?_
      simpa [AtomSep.Pure.readSlice] using hk
  | succ n =>
      have hoff64 : off < 2 ^ 64 := by omega
      have hsub : (addr - base).toNat = off := by
        rw [haddr, bv64_add_ofNat_sub_self, Nat.mod_eq_of_lt hoff64]
      refine mprog_loadN_ro_mem hmem (by rw [hsub]; exact hbnd) ?_
      simpa only [hsub] using hk

/-- Alias for `MProgOk.readMemN_ro_mem_at`. -/
theorem mprog_loadN_ro_mem_at {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {addr base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {len : Nat} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    {off : Nat}
    (hmem : (base, dq, bs) ∈ ro)
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ bs.length)
    (hk : MProgOk callees ro tailPost (k (AtomSep.Pure.readSlice bs off len))
      rw P Q tailReclaim) :
    MProgOk callees ro tailPost (.readMemN addr len k) rw P Q tailReclaim :=
  MProgOk.readMemN_ro_mem_at hmem haddr hbnd hk

end VDec.Extract
